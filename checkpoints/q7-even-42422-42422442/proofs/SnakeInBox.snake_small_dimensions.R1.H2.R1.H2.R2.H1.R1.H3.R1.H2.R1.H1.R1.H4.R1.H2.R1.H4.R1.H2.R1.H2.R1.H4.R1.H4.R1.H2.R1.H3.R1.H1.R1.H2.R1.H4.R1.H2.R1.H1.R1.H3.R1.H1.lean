import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s38283 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141303956283625) (lf 6272631653468280750094) (lf 57349)) (node (lf 10773348921001831055364) (lf 954870336271843392) (lf 9002839867066505691184) (lf 10773348921001831055364)) (node (lf 35738356211743) (lf 8264979114614571089974) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056413) (lf 1062972119417978928) (lf 2056413) (lf 2056413))) (node (node (lf 92919001325703) (lf 3473689) (lf 90170691387428) (lf 92919001325703)) (node (lf 8560118009301034107016) (lf 7379517368183718068248) (lf 140753863868476) (lf 8560118009301034107016)) (node (lf 117111478853765) (lf 8855392024062220468288) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258149) (lf 7674476113383164837896) (lf 7047258149) (lf 7047258149))) (node (node (lf 3422740499) (lf 3359055) (lf 1062957274937262148) (lf 3422740499)) (node (lf 925745) (lf 8264979101420431556638) (lf 925745) (lf 925745)) (node (lf 1695823) (lf 1062965519663857672) (lf 1695823) (lf 1695823)) (node (lf 9150634525732254580904) (lf 7231979435594699227144) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7969822186296669536392) (lf 3473791) (lf 828753594928267302) (lf 7969822186296669536392)) (node (lf 35737953558569) (lf 109962437656616) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002018649834406084) (lf 116011631378500) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419347177) (lf 7674611223571009454092) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 1597587) (lf 210014909153390) (lf 7010555459613533536270) (lf 1597587)) (node (lf 1035927981128999074) (lf 1335372) (lf 8707746005082144538672) (lf 1035927981128999074)) (node (lf 106115691405471) (lf 8265096208204882935862) (lf 106115691405471) (lf 106115691405471)) (node (lf 6241820749) (lf 116011227922492) (lf 6241820749) (lf 6241820749))) (node (node (lf 11476770955) (lf 3260711) (lf 93469226270762) (lf 11476770955)) (node (lf 7315218469) (lf 8265042148516679974936) (lf 1153051260133146692) (lf 7315218469)) (node (lf 1646665) (lf 8265096218100487585864) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 87970057519112) (lf 15369543845) (lf 15369543845))) (node (node (lf 14295441557) (lf 3408225) (lf 8707610890496253411364) (lf 14295441557)) (node (lf 11289920815357025861650) (lf 9150485867354883948574) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8191291231262545068174) (lf 116007872462860) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15772246187) (lf 720654015100207116) (lf 15772246187) (lf 15772246187))) (node (node (lf 10805797005) (lf 878294296917508126) (lf 792726996932493354) (lf 10805797005)) (node (lf 12416639129) (lf 136350717116456) (lf 12416639129) (lf 12416639129)) (node (lf 1777863) (lf 1062965521542905892) (lf 1777863) (lf 1777863)) (node (lf 8255348851) (lf 1153018271025725452) (lf 8255348851) (lf 8255348851)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 1098956382189092878) (lf 13221568645)) (node (lf 57727649128485) (lf 6862900447727854010392) (lf 855785088431390776) (lf 57727649128485)) (node (lf 1441187619047702576) (lf 8265042167208377647162) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 123709622460577) (lf 1044957721847988286) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 3154370575) (lf 3178809) (lf 1071953479075741744) (lf 3154370575)) (node (lf 26941189349415) (lf 123155503644696) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107132035271) (lf 1117024657037197388) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870068535266164902) (lf 747672308961034248) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10671562903) (lf 3342697) (lf 8707655926492527198244) (lf 10671562903)) (node (lf 16443023509) (lf 864783491727212584) (lf 16443023509) (lf 16443023509)) (node (lf 62127843418185) (lf 950352989393338382) (lf 62127843418185) (lf 62127843418185)) (node (lf 7449960527) (lf 765699906978791436) (lf 7449960527) (lf 7449960527))) (node (node (lf 1288063580368977934) (lf 107214597963822) (lf 8707691958588081111082) (lf 1288063580368977934)) (node (lf 136901614182553) (lf 105558217064494) (lf 136901614182553) (lf 136901614182553)) (node (lf 8120901717) (lf 950357389318963242) (lf 8120901717) (lf 8120901717)) (node (lf 1675403390463279188) (lf 8707718963693170966540) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 11208302727) (lf 3326217) (lf 6494019607249497178132) (lf 11208302727)) (node (lf 128105521160359) (lf 8264898033328603856920) (lf 936856480001851452) (lf 128105521160359)) (node (lf 1153027620231053472) (lf 136351925076026) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1990885) (lf 140753059438696) (lf 1990885) (lf 1990885))) (node (node (lf 3288457229) (lf 3547567) (lf 107762877497404) (lf 3288457229)) (node (lf 61026049777679) (lf 900806791724908574) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663051) (lf 131956428636256) (lf 1663051) (lf 1663051)) (node (lf 132506789404841) (lf 7674638242969750470664) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10330573028832560971784) (lf 3277173) (lf 8560172045895129923620) (lf 10330573028832560971784)) (node (lf 105015777091763) (lf 8264979106917989695528) (lf 105015777091763) (lf 105015777091763)) (node (lf 1080987069898670280) (lf 116008409333780) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856913457) (lf 8707601870102859120652) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 123705863954585) (lf 107214598144054) (lf 1153029268155433002) (lf 123705863954585)) (node (lf 102816351084699) (lf 1080977167783411758) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564270233) (lf 1098994318964588586) (lf 14564270233) (lf 14564270233)) (node (lf 16712130803) (lf 6272559595874242691086) (lf 16712130803) (lf 16712130803))))) (node (node (node (node (lf 1106053) (lf 9445854497302812360888) (lf 7010510423617259749390) (lf 1106053)) (node (lf 1368103) (lf 12885426211) (lf 936845484885508144) (lf 1368103)) (node (lf 4362592287) (lf 7600923349557583544374) (lf 4362592287) (lf 4362592287)) (node (lf 2056415) (lf 140752455073840) (lf 2056415) (lf 2056415))) (node (node (lf 110512261111941) (lf 3408159) (lf 1062939682751217700) (lf 110512261111941)) (node (lf 129205167022219) (lf 7084387477402337886232) (lf 8781587032269226901566) (lf 129205167022219)) (node (lf 1026930679425286276) (lf 9150593972437638709312) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852564549) (lf 6493893499862860808200) (lf 7852564549) (lf 7852564549))) (node (node (lf 1220629) (lf 3539279) (lf 1071971071261786192) (lf 1220629)) (node (lf 7583834161) (lf 864777994974527518) (lf 7583834161) (lf 7583834161)) (node (lf 12322785372643846045710) (lf 1004380791624548364) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 7449976939) (lf 8707745983091911983112) (lf 7449976939) (lf 7449976939))) (node (node (lf 2080595979) (lf 878294296514854936) (lf 882796790993616934) (lf 2080595979)) (node (lf 66524279136297) (lf 1116985074618302504) (lf 66524279136297) (lf 66524279136297)) (node (lf 9003002017000365523092) (lf 130856850292846) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419347121) (lf 9002776796880513089548) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 1409359877) (lf 1720442135784570942) (lf 9002803819577788989454) (lf 1409359877)) (node (lf 1384489) (lf 14228676692) (lf 1153035865627951152) (lf 1384489)) (node (lf 105565935583414) (lf 9150593966940080570422) (lf 105565935583414) (lf 105565935583414)) (node (lf 1843423) (lf 122609505796156) (lf 1843423) (lf 1843423))) (node (node (lf 13624270987) (lf 3244331) (lf 1044928582776586282) (lf 13624270987)) (node (lf 4094042149) (lf 927825091357147160) (lf 1153052360450097232) (lf 4094042149)) (node (lf 57729796874309) (lf 9150593976835685220424) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 1062937482117349384) (lf 7047274535) (lf 7047274535))) (node (node (lf 1220741) (lf 3514795) (lf 7010528450110397169700) (lf 1220741)) (node (lf 12550824083) (lf 10603823134) (lf 12550824083) (lf 12550824083)) (node (lf 1712209) (lf 950373879980359692) (lf 1712209) (lf 1712209)) (node (lf 7584194637) (lf 6493893502061884063756) (lf 7584194637) (lf 7584194637))) (node (node (lf 14832377997) (lf 900827138461597726) (lf 8560081977201117233194) (lf 14832377997)) (node (lf 136902151184567) (lf 100060658843694) (lf 136902151184567) (lf 136902151184567)) (node (lf 2023635) (lf 140752454975524) (lf 2023635) (lf 2023635)) (node (lf 111830139851395719213236274) (lf 7010591487311040937996) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 1153025967741452302) (lf 11074183301)) (node (lf 31339370061833) (lf 7600770210677578252312) (lf 1062950674377441336) (lf 31339370061833)) (node (lf 106115691389089) (lf 12482871354) (lf 106115691389089) (lf 106115691389089)) (node (lf 8302034753247350751392) (lf 140752455188542) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 25840603750407) (lf 3359035) (lf 855781796473192498) (lf 25840603750407)) (node (lf 26941189316623) (lf 6715371534432717832222) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107132035269) (lf 116562057658446) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642313) (lf 6494019600652427411464) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12282159251) (lf 3244399) (lf 8560118002699601379364) (lf 12282159251)) (node (lf 134152365310100) (lf 1008898681950552104) (lf 134152365310100) (lf 134152365310100)) (node (lf 7583965261) (lf 1004403881503293454) (lf 7583965261) (lf 7583965261)) (node (lf 132507192090831) (lf 855771899526365196) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 105014166282383) (lf 116559171977262) (lf 936842186350624810) (lf 105014166282383)) (node (lf 34638710399019) (lf 1080969471201902638) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510288921) (lf 122606955495466) (lf 6510288921) (lf 6510288921)) (node (lf 16443662549) (lf 8560172032700990390284) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 13355835527) (lf 3440913) (lf 1153014973027663892) (lf 13355835527)) (node (lf 128104984289445) (lf 837753097467314200) (lf 140750642249788) (lf 128104984289445)) (node (lf 1614019) (lf 8855337980866691924032) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 140753327775852) (lf 1990887) (lf 1990887))) (node (node (lf 5436219407) (lf 3293509) (lf 130852622024764) (lf 5436219407)) (node (lf 4362477615) (lf 1080950779504082974) (lf 4362477615) (lf 4362477615)) (node (lf 13893197963) (lf 1004392885984198664) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803301) (lf 7674647250169005228040) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 101715094462601) (lf 3408249) (lf 8707908128071660404772) (lf 101715094462601)) (node (lf 135802505339063) (lf 864783492532666408) (lf 135802505339063) (lf 135802505339063)) (node (lf 1745107) (lf 140751649538068) (lf 1745107) (lf 1745107)) (node (lf 62129454063665) (lf 6272640659568023879692) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 15101075617) (lf 13087719478) (lf 8707908131370195288106) (lf 15101075617)) (node (lf 1126004372998078618) (lf 1080980466318344238) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1007709) (lf 950360688256548912) (lf 1007709) (lf 1007709)) (node (lf 16577781943) (lf 747685508603494414) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1597573) (lf 9445854496202495295672) (lf 765690006005432334) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 109964249628744) (lf 1098975073886765104) (lf 88859811084653856798556166)) (node (lf 34638576082975) (lf 7822320307239519846454) (lf 34638576082975) (lf 34638576082975)) (node (lf 1728667) (lf 140751649783858) (lf 1728667) (lf 1728667))) (node (node (lf 900812293645844612) (lf 3522847) (lf 828753601639153702) (lf 900812293645844612)) (node (lf 1053944578863022218) (lf 102264782405656) (lf 8781713133058793504830) (lf 1053944578863022218)) (node (lf 5302198343) (lf 136352327729216) (lf 5302198343) (lf 5302198343)) (node (lf 16443580645) (lf 8559928836122088685576) (lf 16443580645) (lf 16443580645))) (node (node (lf 10182981044251920580612) (lf 3539285) (lf 1099008062188847212) (lf 10182981044251920580612)) (node (lf 16107577512) (lf 8855301933377975222302) (lf 16107577512) (lf 16107577512)) (node (lf 131405666967755) (lf 950350790235832332) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040960235) (lf 8781587002582412951560) (lf 16040960235) (lf 16040960235))) (node (node (lf 1269899) (lf 107212584878104) (lf 1071947978161750054) (lf 1269899)) (node (lf 66524816023577) (lf 113260972589096) (lf 66524816023577) (lf 66524816023577)) (node (lf 729111) (lf 1004396186398179364) (lf 729111) (lf 729111)) (node (lf 132506789224625) (lf 792710504258076684) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 2483134469) (lf 141303419248833) (lf 8781478919489890746382) (lf 2483134469)) (node (lf 57727112241189) (lf 15033720928) (lf 9003074054247129382960) (lf 57727112241189)) (node (lf 105015844192414) (lf 7379562422871689527354) (lf 105015844192414) (lf 105015844192414)) (node (lf 1585320401323098192) (lf 129756532932668) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 1155085) (lf 3162419) (lf 801737501433020464) (lf 1155085)) (node (lf 7315365937) (lf 10201169944) (lf 1153055660864077932) (lf 7315365937)) (node (lf 57729796874249) (lf 136352864600136) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 6789140484234552836104) (lf 16040927463) (lf 16040927463))) (node (node (lf 2080579607) (lf 3260771) (lf 8707628904894762926116) (lf 2080579607)) (node (lf 12416606373) (lf 9150539910550412492830) (lf 12416606373) (lf 12416606373)) (node (lf 5436465229) (lf 1071979316256817164) (lf 5436465229) (lf 5436465229)) (node (lf 131957302051044) (lf 8781289767206029213708) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 120957017735316) (lf 10940039198) (lf 1153018273038991402) (lf 120957017735316)) (node (lf 12953526441) (lf 864793387331960878) (lf 12953526441) (lf 12953526441)) (node (lf 1826967) (lf 1004403883113906214) (lf 1826967) (lf 1826967)) (node (lf 16577880243) (lf 882782497342455820) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1105927) (lf 3318163) (lf 1153035863346249742) (lf 1105927)) (node (lf 97318121824421) (lf 9150296712871999160344) (lf 1153029269094957112) (lf 97318121824421)) (node (lf 141300197744801) (lf 8265096210403906191418) (lf 141300197744801) (lf 141300197744801)) (node (lf 843877) (lf 1062965524495695952) (lf 843877) (lf 843877))) (node (node (lf 113810124955783) (lf 3244349) (lf 101165807665208) (lf 113810124955783)) (node (lf 34637770743847) (lf 7600815249972386922526) (lf 34637770743847) (lf 34637770743847)) (node (lf 119311039013001) (lf 131955220676686) (lf 119311039013001) (lf 119311039013001)) (node (lf 108807751488355205487820872) (lf 7231889363602151653384) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 6715326495144419672198) (lf 3457393) (lf 936838887815741476) (lf 6715326495144419672198)) (node (lf 31339772796967) (lf 819747496258879528) (lf 31339772796967) (lf 31339772796967)) (node (lf 7584096337) (lf 1004417075643023374) (lf 7584096337) (lf 7584096337)) (node (lf 131957436268750) (lf 6125057699778824273932) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 8191210140627843104918) (lf 136352529055790) (lf 1098971775351881770) (lf 8191210140627843104918)) (node (lf 94902964506261946789871642) (lf 927851479636181038) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15101272277) (lf 950373881993625642) (lf 15101272277) (lf 15101272277)) (node (lf 16443547861) (lf 8707800028486463782924) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1122313) (lf 3195157) (lf 1062930883168141332) (lf 1122313)) (node (lf 101716705222793) (lf 927825091356901400) (lf 140751447654460) (lf 101716705222793)) (node (lf 46734412161093) (lf 1008911876090331200) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 720652915320127496) (lf 1925283) (lf 1925283))) (node (node (lf 5436219401) (lf 3375433) (lf 936853186835775550) (lf 5436219401)) (node (lf 4362477615) (lf 7084369466302363254814) (lf 4362477615) (lf 4362477615)) (node (lf 44535388872717) (lf 1004403881100640264) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835899561) (lf 8707691939896383438856) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 101715094446217) (lf 3539321) (lf 1153055656032239652) (lf 101715094446217)) (node (lf 105015642742935) (lf 8855301938875533361192) (lf 105015642742935) (lf 105015642742935)) (node (lf 1744981) (lf 116010289201200) (lf 1744981) (lf 1744981)) (node (lf 141303419363565) (lf 8781397853597086302220) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 319523) (lf 1008913531397734458) (lf 1153051258388316202) (lf 319523)) (node (lf 4362575931) (lf 1117015860944044078) (lf 4362575931) (lf 4362575931)) (node (lf 679963) (lf 950363986791481392) (lf 679963) (lf 679963)) (node (lf 66528306077753) (lf 87970460172302) (lf 66528306077753) (lf 66528306077753))))) (node (node (node (node (lf 1597575) (lf 1007675) (lf 8707628892800135020558) (lf 1597575)) (node (lf 127005875314855) (lf 1117002671837872200) (lf 8781505959779352690736) (lf 127005875314855)) (node (lf 4228309039) (lf 1116992771199696950) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956932425629850) (lf 1044957721445335096) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 2885787659) (lf 3309861) (lf 1071947981517602854) (lf 2885787659)) (node (lf 3288686605) (lf 8265006119719660945432) (lf 1153035866970128452) (lf 3288686605)) (node (lf 13490512007) (lf 1080973869248512072) (lf 13490512007) (lf 13490512007)) (node (lf 15906676933) (lf 738678308946083848) (lf 15906676933) (lf 15906676933))) (node (node (lf 10268876947) (lf 3490135) (lf 6494001601647080685604) (lf 10268876947)) (node (lf 1466419) (lf 7600959365160463040542) (lf 1466419) (lf 1466419)) (node (lf 113813078204559) (lf 950356287794053132) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846282987) (lf 1153049057083326472) (lf 16846282987) (lf 16846282987))) (node (node (lf 12550660251) (lf 10200834072) (lf 8781713119864653971494) (lf 12550660251)) (node (lf 11511308765289750265880) (lf 9150593959243499175976) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 974871) (lf 116009483075620) (lf 974871) (lf 974871)) (node (lf 8892402629997261095088) (lf 8560081960708442816524) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 4630814725) (lf 141303352131776) (lf 936826793187835918) (lf 4630814725)) (node (lf 31338833174537) (lf 16107724912) (lf 140749434224690) (lf 31338833174537)) (node (lf 35738356228145) (lf 9150449853951027707962) (lf 35738356228145) (lf 35738356228145)) (node (lf 193520556769360) (lf 134154579509308) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 9463480452) (lf 3326259) (lf 882802294725836848) (lf 9463480452)) (node (lf 7315169293) (lf 8855392002071987912728) (lf 7315169293) (lf 7315169293)) (node (lf 99135754527527676485877768) (lf 14227767372) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577847527) (lf 8560027915313891016712) (lf 16577847527) (lf 16577847527))) (node (node (lf 3691241495) (lf 3211625) (lf 792723698397610020) (lf 3691241495)) (node (lf 16443138197) (lf 131951999451166) (lf 16443138197) (lf 16443138197)) (node (lf 62128917192783) (lf 122606285078542) (lf 62128917192783) (lf 62128917192783)) (node (lf 1957999) (lf 666609714691473420) (lf 1957999) (lf 1957999))) (node (node (lf 1302559) (lf 1008913530189774888) (lf 8707664936990316838954) (lf 1302559)) (node (lf 16711622825) (lf 1080966172666970158) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002143725928598) (lf 1071979318001647654) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 66528306159701) (lf 1071933684510588940) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 792721505279934484) (lf 4764852231)) (node (lf 101716705222823) (lf 7084306412609045069848) (lf 1044939574134423612) (lf 101716705222823)) (node (lf 141300197630113) (lf 9150593969139103825978) (lf 141300197630113) (lf 141300197630113)) (node (lf 942147) (lf 140751650029648) (lf 942147) (lf 942147))) (node (node (lf 113260302033034) (lf 3440961) (lf 1044936279357980728) (lf 113260302033034)) (node (lf 61027123585067) (lf 92369580261406) (lf 61027123585067) (lf 61027123585067)) (node (lf 8560226109437932765320) (lf 9150666041026793046100) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751488355205487591464) (lf 1153014972222357512) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10330428896601853558792) (lf 3424627) (lf 1098968476816998436) (lf 10330428896601853558792)) (node (lf 34638307680295) (lf 7084387486198430908456) (lf 34638307680295) (lf 34638307680295)) (node (lf 132506252353737) (lf 1071979316391034894) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946281) (lf 738667308729532428) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10805829785) (lf 1597486) (lf 8707718980185845383210) (lf 10805829785)) (node (lf 105015911276715) (lf 113254932774958) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272265) (lf 1062965521945559082) (lf 15101272265) (lf 15101272265)) (node (lf 8121147447) (lf 1153049057351761932) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 4899151881) (lf 3277079) (lf 747687708834709540) (lf 4899151881)) (node (lf 8560118009301034123428) (lf 1116976278525034520) (lf 1071986461069115452) (lf 8560118009301034123428)) (node (lf 97926681079912863791333380) (lf 7822347334334842257472) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 6789032397843495747592) (lf 1876069) (lf 1876069))) (node (node (lf 1225023082331226120) (lf 3375437) (lf 1098982773421408318) (lf 1225023082331226120)) (node (lf 401449) (lf 7084387480700872769566) (lf 401449) (lf 401449)) (node (lf 100344237589254090412032012) (lf 936823494854443016) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132506789159081) (lf 1044909887320457224) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 119309428007049) (lf 3359103) (lf 6789194543922755797030) (lf 119309428007049)) (node (lf 9076653869361651925142) (lf 7600959370658021179432) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726248130400632852) (lf 14161281084) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192074417) (lf 6789167508031340363788) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1368227) (lf 13087752250) (lf 828759092486406192) (lf 1368227)) (node (lf 35738356244527) (lf 16643981358) (lf 35738356244527) (lf 35738356244527)) (node (lf 12765696388744587329562) (lf 1004417077924724784) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 13872496543862660726840) (lf 1062937482520002574) (lf 13872496543862660726840) (lf 13872496543862660726840)))))) (node (node (node (node (node (lf 155653) (lf 141303956283577) (lf 738668408241160206) (lf 155653)) (node (lf 11342749829) (lf 1008913531800387648) (lf 1153022671488221232) (lf 11342749829)) (node (lf 4362592311) (lf 9150422830154240180278) (lf 4362592311) (lf 4362592311)) (node (lf 1810587) (lf 1071972721602969648) (lf 1810587) (lf 1810587))) (node (node (lf 110511187370119) (lf 3490073) (lf 882795697656070180) (lf 110511187370119)) (node (lf 1400875) (lf 8264961083723387158552) (lf 7674728344649111994430) (lf 1400875)) (node (lf 125907571875973) (lf 9150539929242110165056) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852630117) (lf 8707493781512778776584) (lf 7852630117) (lf 7852630117))) (node (node (lf 10134659219) (lf 3408207) (lf 140750643003460) (lf 10134659219)) (node (lf 4362477609) (lf 9150422816960100646942) (lf 4362477609) (lf 4362477609)) (node (lf 61028331806735) (lf 140751649439752) (lf 61028331806735) (lf 61028331806735)) (node (lf 9150666052579047833768) (lf 7674701293364533772296) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7969822190145161576584) (lf 3506559) (lf 8560118003799113007142) (lf 7969822190145161576584)) (node (lf 35737953558553) (lf 927833887450169384) (lf 35737953558553) (lf 35737953558553)) (node (lf 8117540287063797563540) (lf 129756533358700) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507057856721) (lf 8560054939110678544396) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 7158066364012550996100) (lf 210014909153342) (lf 7231916388498450808846) (lf 7158066364012550996100)) (node (lf 1035920284480454790) (lf 1597516) (lf 1153029268558086192) (lf 1035920284480454790)) (node (lf 106115691372703) (lf 8855392018564662329398) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305045) (lf 122608297689148) (lf 15101305045) (lf 15101305045))) (node (node (lf 13624254603) (lf 3309863) (lf 855777398426681386) (lf 13624254603)) (node (lf 4093992973) (lf 8855337958876459368472) (lf 8707908152260916215888) (lf 4093992973)) (node (lf 57729259987013) (lf 9150539933640156676168) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 855771899257929736) (lf 1892455) (lf 1892455))) (node (node (lf 10268876933) (lf 3440993) (lf 6494019616045590200356) (lf 10268876933)) (node (lf 12550856883) (lf 109961766567966) (lf 12550856883) (lf 12550856883)) (node (lf 8781650092566125297806) (lf 122604942229516) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1941613) (lf 6051171644292049518604) (lf 1941613) (lf 1941613))) (node (node (lf 10403094669) (lf 819744752982736926) (lf 7010555475006696325162) (lf 10403094669)) (node (lf 16711622839) (lf 837769590141796398) (lf 16711622839) (lf 16711622839)) (node (lf 2023641) (lf 1062972118612672548) (lf 2023641) (lf 2023641)) (node (lf 7852679219) (lf 801717703512834060) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 10000375941) (lf 3195139) (lf 140747018305550) (lf 10000375941)) (node (lf 31338833158153) (lf 7084261376612771282968) (lf 882806686598266936) (lf 31338833158153)) (node (lf 1441187619047669808) (lf 109963645616186) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 141302345441441) (lf 1062972120357503038) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 5301854223) (lf 3211577) (lf 1098975076840013872) (lf 5301854223)) (node (lf 26941189349391) (lf 131951596797976) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912455614601) (lf 16107044940) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908841) (lf 7674593206973476683784) (lf 1908841) (lf 1908841))) (node (node (lf 10268893319) (lf 3457387) (lf 9002803831672416895012) (lf 10268893319)) (node (lf 101167016476820) (lf 900812289283047464) (lf 101167016476820) (lf 101167016476820)) (node (lf 5436448841) (lf 1004396184921784334) (lf 5436448841) (lf 5436448841)) (node (lf 7449927727) (lf 792721504743063564) (lf 7449927727) (lf 7449927727))) (node (node (lf 10551816850382935736334) (lf 102259078152238) (lf 1153022671085568042) (lf 10551816850382935736334)) (node (lf 9150449853405433495704) (lf 927847081589604398) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 5973385241) (lf 950360687853895722) (lf 5973385241) (lf 5973385241)) (node (lf 1675405039932047444) (lf 8781505939988143390732) (lf 1675405039932047444) (lf 1675405039932047444)))) (node (node (node (lf 13355786375) (lf 3293455) (lf 765693304540315668) (lf 13355786375)) (node (lf 128104447402121) (lf 9150341748868272947224) (lf 1044942872669356092) (lf 128104447402121)) (node (lf 1153027619828400288) (lf 900825483691229248) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1876163) (lf 1071986467847127148) (lf 1876163) (lf 1876163))) (node (node (lf 5435940877) (lf 3178821) (lf 114359947362364) (lf 5435940877)) (node (lf 61027123585039) (lf 86866519244830) (lf 61027123585039) (lf 61027123585039)) (node (lf 5302231115) (lf 136354475212896) (lf 5302231115) (lf 5302231115)) (node (lf 136904835915977) (lf 8560081958509419560968) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 88520954929301) (lf 3309941) (lf 8560226089090658467876) (lf 88520954929301)) (node (lf 101717107957927) (lf 9150422822457658785832) (lf 101717107957927) (lf 101717107957927)) (node (lf 131956429430984) (lf 1004407180440879124) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129856716849) (lf 8781388846397831544844) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 123708011454623) (lf 1008913531129298998) (lf 8560226092389193351210) (lf 123708011454623)) (node (lf 138001260109995) (lf 1117005965339246638) (lf 138001260109995) (lf 138001260109995)) (node (lf 16711884953) (lf 140751649718314) (lf 16711884953) (lf 16711884953)) (node (lf 16712130791) (lf 6493920524759159963662) (lf 16712130791) (lf 16712130791))))) (node (node (node (node (lf 1138821) (lf 9445854497302812229816) (lf 8707610878401625505806) (lf 1138821)) (node (lf 30239724216359) (lf 12886237248) (lf 1044931877553012784) (lf 30239724216359)) (node (lf 34638576148527) (lf 7822284278442500816950) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826971) (lf 116010422599730) (lf 1826971) (lf 1826971))) (node (node (lf 110512261243017) (lf 3440927) (lf 140748495519780) (lf 110512261243017)) (node (lf 102266058326154) (lf 7379535382582227583000) (lf 1153035866567475262) (lf 102266058326154)) (node (lf 8412670170696942895236) (lf 123158187999296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 6789041405042750504968) (lf 7852564517) (lf 7852564517))) (node (node (lf 46730922074131) (lf 3375445) (lf 140751448309840) (lf 46730922074131)) (node (lf 132504104607913) (lf 7600923336363444011038) (lf 132504104607913) (lf 132504104607913)) (node (lf 12322920481182758551566) (lf 122606285062156) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7315742763) (lf 1153029265873731592) (lf 7315742763) (lf 7315742763))) (node (node (lf 3959676955) (lf 878301993096364056) (lf 936839987327369254) (lf 3959676955)) (node (lf 66524279136281) (lf 11274911784) (lf 66524279136281) (lf 66524279136281)) (node (lf 729171) (lf 17181696160) (lf 729171) (lf 729171)) (node (lf 132507057660081) (lf 1153014972490792972) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 2483101701) (lf 141303956250849) (lf 1153018271159943182) (lf 2483101701)) (node (lf 26940786663461) (lf 1080987068958376032) (lf 8707908134668730171440) (lf 26940786663461)) (node (lf 864796144299327646) (lf 123157516910646) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1827023) (lf 127557509644348) (lf 1827023) (lf 1827023))) (node (node (lf 11476885643) (lf 3375405) (lf 1062942981286101034) (lf 11476885643)) (node (lf 3288637453) (lf 1008889885857775640) (lf 1153051262549065832) (lf 3288637453)) (node (lf 44535120437257) (lf 123158724870216) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927751) (lf 140748226887688) (lf 7449927751) (lf 7449927751))) (node (node (lf 14295408773) (lf 3539297) (lf 7231889378995314442276) (lf 14295408773)) (node (lf 16308986035) (lf 9150512888952648220702) (lf 16308986035) (lf 16308986035)) (node (lf 44535523156041) (lf 1044951121422778380) (lf 44535523156041) (lf 44535523156041)) (node (lf 13429734148749317144652) (lf 639588116927201292) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 14832279693) (lf 954870333990141982) (lf 8707655929791062081578) (lf 14832279693)) (node (lf 101717107875993) (lf 954863182198259758) (lf 101717107875993) (lf 101717107875993)) (node (lf 1728663) (lf 950352991003951142) (lf 1728663) (lf 1728663)) (node (lf 16577896691) (lf 8707691942095406694412) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13221666949) (lf 3260675) (lf 1153029266276384782) (lf 13221666949)) (node (lf 57728186064937) (lf 7822131139562495524888) (lf 140749836877880) (lf 57728186064937)) (node (lf 141300197744825) (lf 8265069188806141919290) (lf 141300197744825) (lf 141300197744825)) (node (lf 9445746397716005191840) (lf 950373883738456132) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 43433863667727) (lf 3391803) (lf 936846589766008882) (lf 43433863667727)) (node (lf 61026184060967) (lf 6862945487022662680606) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912455598217) (lf 8855446074954330406990) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642281) (lf 6789167505832317108232) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10671546503) (lf 3285391) (lf 8707691955289546227748) (lf 10671546503)) (node (lf 134152767963284) (lf 1080956277062221864) (lf 134152767963284) (lf 134152767963284)) (node (lf 62128917192777) (lf 116008006680590) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192058063) (lf 936836692819181580) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 105014032031887) (lf 116561319460910) (lf 1044928579018129450) (lf 105014032031887)) (node (lf 33539064487979) (lf 1116998268757737518) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901705) (lf 950363986388828202) (lf 8120901705) (lf 8120901705)) (node (lf 136905641205973) (lf 8707745985290935238668) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 11208417415) (lf 3457297) (lf 792714902304587796) (lf 11208417415)) (node (lf 101716168319113) (lf 864774695634190360) (lf 1044949469739221052) (lf 101716168319113)) (node (lf 1630403) (lf 9150485886046581620800) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 140753327874156) (lf 1892547) (lf 1892547))) (node (node (lf 3288440841) (lf 3342661) (lf 134151156957244) (lf 3288440841)) (node (lf 401455) (lf 1116979577059917854) (lf 401455) (lf 401455)) (node (lf 15772246155) (lf 950352988990685192) (lf 15772246155) (lf 15772246155)) (node (lf 132506789388489) (lf 828737102253850632) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 88520954912905) (lf 3424633) (lf 1153049058962374692) (lf 88520954912905)) (node (lf 101717107859607) (lf 7600923341861002149928) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728707) (lf 122606553661476) (lf 1728707) (lf 1728707)) (node (lf 13577312605488510795824) (lf 6494001588452941152268) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 123708011454617) (lf 864793387331960867) (lf 1153049059365027882) (lf 123708011454617)) (node (lf 1126004372998013082) (lf 1117009263874179118) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 761883) (lf 1004403883784994864) (lf 761883) (lf 761883)) (node (lf 1117028513516142774) (lf 765699907113009166) (lf 1117028513516142774) (lf 1117028513516142774))))) (node (node (node (node (lf 1138823) (lf 2056315) (lf 7010528438015769264142) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 1008916274136809507) (lf 140749300006960) (lf 88859811120682653817520134)) (node (lf 4228341807) (lf 8265042165009354391606) (lf 4228341807) (lf 4228341807)) (node (lf 2056395) (lf 116010825252920) (lf 2056395) (lf 2056395))) (node (node (lf 900812294652502150) (lf 3178789) (lf 91270203015206) (lf 900812294652502150)) (node (lf 1053944578863022218) (lf 7379562404179991855128) (lf 1153051259730493502) (lf 1053944578863022218)) (node (lf 98531217785703672605851654) (lf 927851479636213832) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241477) (lf 1152999579059339272) (lf 15638241477) (lf 15638241477))) (node (node (lf 1243039678052057092) (lf 3359063) (lf 140753327358060) (lf 1243039678052057092)) (node (lf 16107700401) (lf 9150449838557864919070) (lf 16107700401) (lf 16107700401)) (node (lf 114912858300559) (lf 1004393985764278284) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846266603) (lf 9002947931467330224136) (lf 16846266603) (lf 16846266603))) (node (node (lf 1532059) (lf 954870333587488792) (lf 140748628918310) (lf 1532059)) (node (lf 66524279021593) (lf 8855392010868080934952) (lf 66524279021593) (lf 66524279021593)) (node (lf 680007) (lf 950356289404665892) (lf 680007) (lf 680007)) (node (lf 141303419117745) (lf 7010555458514021908492) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 4630618117) (lf 141303889133792) (lf 1153022669206519822) (lf 4630618117)) (node (lf 31339370061863) (lf 15033172035) (lf 1153051258790969392) (lf 31339370061863)) (node (lf 1581121) (lf 864793388137316410) (lf 1581121) (lf 1581121)) (node (lf 1585320401323098192) (lf 129757338239036) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 5167489035) (lf 3195187) (lf 828759099197292592) (lf 5167489035)) (node (lf 7315267597) (lf 9150512885654113337368) (lf 7315267597) (lf 7315267597)) (node (lf 99135754527527676485877828) (lf 1008919572671742028) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577798375) (lf 738665109706276872) (lf 16577798375) (lf 16577798375))) (node (node (lf 3691192343) (lf 3309923) (lf 8781415881189735350308) (lf 3691192343)) (node (lf 12416606357) (lf 116558836432926) (lf 12416606357) (lf 12416606357)) (node (lf 53331750412361) (lf 1098994316951322636) (lf 53331750412361) (lf 53331750412361)) (node (lf 16108069098) (lf 1152999579327774732) (lf 16108069098) (lf 16108069098))) (node (node (lf 120957017735308) (lf 13087522846) (lf 801734196187250730) (lf 120957017735308)) (node (lf 12953526425) (lf 900822184887795758) (lf 12953526425) (lf 12953526425)) (node (lf 2023623) (lf 116009617293350) (lf 2023623) (lf 2023623)) (node (lf 16846315699) (lf 936825693676208140) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1006706695) (lf 3326211) (lf 8781713106670514438158) (lf 1006706695)) (node (lf 101716168335525) (lf 86871619387416) (lf 1153035866164822072) (lf 101716168335525)) (node (lf 106115288670369) (lf 9150539925943575281722) (lf 106115288670369) (lf 106115288670369)) (node (lf 942181) (lf 1062972121565462608) (lf 942181) (lf 942181))) (node (node (lf 86871016292486) (lf 3350935) (lf 855785095008075832) (lf 86871016292486)) (node (lf 25841409253391) (lf 8264898036627138740254) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107132035209) (lf 136353267253326) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751488355205487820840) (lf 7674611221371986198536) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1253401) (lf 3482023) (lf 1044925280483246116) (lf 1253401)) (node (lf 34638441930791) (lf 8264961092519480180776) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709085573321) (lf 1044957718626762766) (lf 123709085573321) (lf 123709085573321)) (node (lf 131957436235982) (lf 6272631652368769122316) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 8191210140627843104910) (lf 376867) (lf 140748897353770) (lf 8191210140627843104910)) (node (lf 94905178124558541550665770) (lf 1008916274136809518) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564368585) (lf 1004417077522071594) (lf 14564368585) (lf 14564368585)) (node (lf 1117027414004498644) (lf 8781587004781436207116) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 1677795335) (lf 3277077) (lf 140747420958740) (lf 1677795335)) (node (lf 128105521225897) (lf 954846689523777560) (lf 1062977062656868412) (lf 128105521225897)) (node (lf 55531042086981) (lf 1080969471202000960) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990851) (lf 6051162634893771505672) (lf 1990851) (lf 1990851))) (node (node (lf 1225005487863463944) (lf 3408201) (lf 1044939577892864062) (lf 1225005487863463944)) (node (lf 62126769446959) (lf 7379517371482252951582) (lf 62126769446959) (lf 62126769446959)) (node (lf 59928820162573) (lf 116007604027400) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108474212521) (lf 1153022668803866632) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 101715631349897) (lf 3187075) (lf 765703200144965670) (lf 101715631349897)) (node (lf 135802505322663) (lf 9150449844055423057960) (lf 135802505322663) (lf 135802505322663)) (node (lf 64327135043605) (lf 122607358967856) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107217) (lf 1153012773467504652) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 352291) (lf 12482723875) (lf 1153055656434892842) (lf 352291)) (node (lf 173727132655674) (lf 15033172014) (lf 173727132655674) (lf 173727132655674)) (node (lf 1007691) (lf 1004407182319927344) (lf 1007691) (lf 1007691)) (node (lf 66527500640313) (lf 855771899660582926) (lf 66527500640313) (lf 66527500640313))))) (node (node (node (node (lf 1204363) (lf 16846315707) (lf 9002776797980024717326) (lf 1204363)) (node (lf 127004935774343) (lf 13423108168) (lf 1153025970023153712) (lf 127004935774343)) (node (lf 4228309023) (lf 12214435894) (lf 4228309023) (lf 4228309023)) (node (lf 1810525) (lf 1062965522885083192) (lf 1810525) (lf 1810525))) (node (node (lf 2885804043) (lf 3326245) (lf 792727003643379754) (lf 2885804043)) (node (lf 7315267627) (lf 9150449835259330035736) (lf 8707908145663846449220) (lf 7315267627)) (node (lf 15503843527) (lf 13422395464) (lf 15503843527) (lf 15503843527)) (node (lf 15906676901) (lf 765699906710355976) (lf 15906676901) (lf 15906676901))) (node (node (lf 1220755) (lf 3391835) (lf 6789149506826970382372) (lf 1220755)) (node (lf 11289668611578869858322) (lf 7822320294045380313118) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 131405532717199) (lf 1004399483322499084) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943819) (lf 1153051256106614792) (lf 16040943819) (lf 16040943819))) (node (node (lf 12550627475) (lf 10939990040) (lf 1153051258119880742) (lf 12550627475)) (node (lf 11511308769138242289688) (lf 123156577386536) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 12618104419557378146326) (lf 122606552842276) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 9445818464107209818288) (lf 8707655913298387664908) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 9463472261) (lf 1157561459784024256) (lf 1044913185855340558) (lf 9463472261)) (node (lf 57728185999399) (lf 16644595832) (lf 8707718984583891894322) (lf 57728185999399)) (node (lf 35738222010417) (lf 105565599039546) (lf 35738222010417) (lf 35738222010417)) (node (lf 141302345474257) (lf 17180549180) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1171471) (lf 3359031) (lf 936845490254381104) (lf 1171471)) (node (lf 7315365901) (lf 9150539907251877609496) (lf 7315365901) (lf 7315365901)) (node (lf 99135754527527676485861384) (lf 1080987063388209228) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911015) (lf 8707601867903835865096) (lf 16040911015) (lf 16040911015))) (node (node (lf 3691175943) (lf 3228009) (lf 7010555471708161441828) (lf 3691175943)) (node (lf 12416491669) (lf 136350046027806) (lf 12416491669) (lf 12416491669)) (node (lf 6510223439) (lf 950349690858405902) (lf 6510223439) (lf 6510223439)) (node (lf 62129856929871) (lf 8707529812508821061644) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1288046537603203086) (lf 11274616867) (lf 1153019372550635562) (lf 1288046537603203086)) (node (lf 16711622809) (lf 1116994970222805038) (lf 16711622809) (lf 16711622809)) (node (lf 1777753) (lf 140752454991910) (lf 1777753) (lf 1777753)) (node (lf 66528306045013) (lf 1098955282677465100) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 4765048839) (lf 3178761) (lf 87970862825492) (lf 4765048839)) (node (lf 97318121824393) (lf 756688305382555672) (lf 1062953972912341052) (lf 97318121824393)) (node (lf 869299194036617376) (lf 123157785346106) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 106994141370981130044981282) (lf 140752455336016) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 113260302033030) (lf 3473729) (lf 1062950677867495480) (lf 113260302033030)) (node (lf 61026049810447) (lf 819741997224280094) (lf 61026049810447) (lf 61026049810447)) (node (lf 8560262138234951729288) (lf 131955623329876) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751488355205353373736) (lf 6789194527430081380360) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10330573011789929414664) (lf 3178869) (lf 140748494700580) (lf 10330573011789929414664)) (node (lf 93696104730989123407855638) (lf 7379535391378320605224) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159329751240) (lf 140751649488910) (lf 123159329751240) (lf 123159329751240)) (node (lf 62129856946257) (lf 7010501415318493364236) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12953329823) (lf 837769597188259894) (lf 1153025969620500522) (lf 12953329823)) (node (lf 138001528610995) (lf 123151745384494) (lf 138001528610995) (lf 138001528610995)) (node (lf 16711950553) (lf 1062972119015325738) (lf 16711950553) (lf 16711950553)) (node (lf 974963) (lf 9003074034455920082956) (lf 974963) (lf 974963)))) (node (node (node (lf 4899282953) (lf 3375385) (lf 765702107344224292) (lf 4899282953)) (node (lf 8560081976655523119240) (lf 10200924184) (lf 1099008059235991612) (lf 8560081976655523119240)) (node (lf 97926681115941660810297348) (lf 8265069192104676802624) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 630578718649188360) (lf 7315726437) (lf 7315726437))) (node (node (lf 1225023082331209736) (lf 3391821) (lf 140750240350270) (lf 1225023082331209736)) (node (lf 7583703081) (lf 7379535385880762466334) (lf 7583703081) (lf 7583703081)) (node (lf 100344827885064449117683724) (lf 950373879711924232) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136904835670185) (lf 1062924286098374664) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 6789122479188201341064) (lf 3383707) (lf 792724797909237798) (lf 6789122479188201341064)) (node (lf 9076626847213796245654) (lf 7822320299542938452008) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704738771141) (lf 14966587452) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419363537) (lf 765688906493804556) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1400995) (lf 900827140743299136) (lf 7674674293757002055728) (lf 1400995)) (node (lf 35738356244511) (lf 7084387493895012302902) (lf 35738356244511) (lf 35738356244511)) (node (lf 1827037) (lf 1044951123838697520) (lf 1827037) (lf 1827037)) (node (lf 141303956300021) (lf 1071944681774759950) (lf 141303956300021) (lf 141303956300021)))))) (node (node (node (node (node (lf 155655) (lf 141303956185273) (lf 8707601871202370748430) (lf 155655)) (node (lf 15369314469) (lf 1080971125838446656) (lf 855780690384879664) (lf 15369314469)) (node (lf 35738356146207) (lf 102266795671606) (lf 35738356146207) (lf 35738356146207)) (node (lf 1827027) (lf 1098994319367241776) (lf 1827027) (lf 1827027))) (node (node (lf 110512261111943) (lf 3522841) (lf 936838893184614436) (lf 110512261111943)) (node (lf 3959808043) (lf 9150404799263056248856) (lf 8560172060188781084734) (lf 3959808043)) (node (lf 1026937276696404162) (lf 116561118134336) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7315693637) (lf 1152998479547695112) (lf 7315693637) (lf 7315693637))) (node (node (lf 12013707411) (lf 3440975) (lf 1044949473497514064) (lf 12013707411)) (node (lf 62126769446953) (lf 102265185058846) (lf 62126769446953) (lf 62126769446953)) (node (lf 61028197523471) (lf 140752454746120) (lf 61028197523471) (lf 61028197523471)) (node (lf 9150666052578913616040) (lf 8560145008904202862600) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7969822190145161560200) (lf 3539327) (lf 8707691956389057855526) (lf 7969822190145161560200)) (node (lf 66524816023607) (lf 1008898681950797864) (lf 66524816023607) (lf 66524816023607)) (node (lf 9003002018649834406036) (lf 129757338665068) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057856689) (lf 8707628891700623392780) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 1089541) (lf 210014909087806) (lf 7674638246268285353998) (lf 1089541)) (node (lf 8486322021408760414342) (lf 1008919579315667022) (lf 8560226095687728234544) (lf 8486322021408760414342)) (node (lf 105015911309471) (lf 116560447045686) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843421) (lf 116011630624828) (lf 1843421) (lf 1843421))) (node (node (lf 10403045515) (lf 3326247) (lf 882798996190953514) (lf 10403045515)) (node (lf 7315365931) (lf 9150485864056349065240) (lf 1153049061915164752) (lf 7315365931)) (node (lf 57729796874311) (lf 116561655005256) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 882793497022201864) (lf 7449944167) (lf 7449944167))) (node (node (lf 117108257235077) (lf 3473761) (lf 6789167521225479897124) (lf 117108257235077)) (node (lf 12282388627) (lf 927828389892030494) (lf 12282388627) (lf 12282388627)) (node (lf 8781650092566125265038) (lf 1004407179904008204) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722712141) (lf 6124958620587021942796) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 10805747853) (lf 878301993499017246) (lf 7231916403891613597738) (lf 10805747853)) (node (lf 106115288719529) (lf 864791188308672558) (lf 106115288719529) (lf 106115288719529)) (node (lf 1777815) (lf 1071979317867429924) (lf 1777815) (lf 1777815)) (node (lf 7986896947) (lf 7010564465713276665868) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 11074117765) (lf 3219847) (lf 8707718964792682594318) (lf 11074117765)) (node (lf 57728185999397) (lf 7379409281792660979736) (lf 936849882932019256) (lf 57728185999397)) (node (lf 1441187618913452080) (lf 1008908577555447866) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 141302345375905) (lf 1071979319612260414) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 5301985295) (lf 3277113) (lf 140749300826160) (lf 5301985295)) (node (lf 61026184060971) (lf 136349643374616) (lf 61026184060971) (lf 61026184060971)) (node (lf 128106595147913) (lf 16643981388) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642343) (lf 8560036922513145774088) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12282175639) (lf 3309933) (lf 1153018272636338212) (lf 12282175639)) (node (lf 134152768077988) (lf 927833887449923624) (lf 134152768077988) (lf 134152768077988)) (node (lf 62128917192781) (lf 950356287928270862) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449731119) (lf 828750301762093068) (lf 7449731119) (lf 7449731119))) (node (node (lf 88521357582479) (lf 105564055535662) (lf 855777391849996330) (lf 88521357582479)) (node (lf 1531963) (lf 954868679756480558) (lf 1531963) (lf 1531963)) (node (lf 6510288969) (lf 1004403883382341674) (lf 6510288969) (lf 6510288969)) (node (lf 136905641320661) (lf 1153025967607234572) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 10134610055) (lf 3375377) (lf 7010528441314304147476) (lf 10134610055)) (node (lf 101716705222821) (lf 92369177608216) (lf 1062957271447273532) (lf 101716705222821)) (node (lf 565315) (lf 7822320312737077985344) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 1071986468652433516) (lf 1876131) (lf 1876131))) (node (node (lf 3288457225) (lf 3195205) (lf 127554087092284) (lf 3288457225)) (node (lf 91277957943850287122169870) (lf 927828389891784734) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7181295691) (lf 136355548954736) (lf 7181295691) (lf 7181295691)) (node (lf 136904835915945) (lf 8707655911099364409352) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 88520954929289) (lf 3252619) (lf 8707800041680603316260) (lf 88520954929289)) (node (lf 105015777091751) (lf 102265856147496) (lf 105015777091751) (lf 105015777091751)) (node (lf 696403) (lf 950373880517230612) (lf 696403) (lf 696403)) (node (lf 62129722695761) (lf 9002749775282748817420) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12953329817) (lf 1080963977066709046) (lf 8707800044979138199594) (lf 12953329817)) (node (lf 855786745484361882) (lf 13825065006) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9150593986187708924056) (lf 140752455024682) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16712130743) (lf 666610814203101198) (lf 16712130743) (lf 16712130743))))) (node (node (node (node (lf 1204357) (lf 9187586568371679461560) (lf 8781397854696597929998) (lf 1204357)) (node (lf 30239724199943) (lf 12885450816) (lf 1062946276330930224) (lf 30239724199943)) (node (lf 34638576148511) (lf 9150449851752004452406) (lf 34638576148511) (lf 34638576148511)) (node (lf 1728715) (lf 950373882530496562) (lf 1728715) (lf 1728715))) (node (node (lf 756688309476966532) (lf 3473695) (lf 765703206855852070) (lf 756688309476966532)) (node (lf 128655344099490) (lf 8264979098121896673304) (lf 8707908142365311565886) (lf 128655344099490)) (node (lf 1026937276495052932) (lf 9150666030031676768320) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6778560549) (lf 639585917903945736) (lf 6778560549) (lf 6778560549))) (node (node (lf 46730922074117) (lf 3391829) (lf 1062977066146562152) (lf 46730922074117)) (node (lf 12886352040) (lf 7822284265248361283614) (lf 12886352040) (lf 12886352040)) (node (lf 12322920481182758518798) (lf 950349690724188172) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7449960491) (lf 8560226073697495678984) (lf 7449960491) (lf 7449960491))) (node (node (lf 1302683) (lf 878307490654584856) (lf 1044926379994873894) (lf 1302683)) (node (lf 35737953443865) (lf 8855364989270316662824) (lf 35737953443865) (lf 35737953443865)) (node (lf 729159) (lf 1004393987374891044) (lf 729159) (lf 729159)) (node (lf 141303419314385) (lf 6567833600744187363340) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 4630585349) (lf 141303956250817) (lf 8781451897892126474254) (lf 4630585349)) (node (lf 31338833174565) (lf 1117015865977405536) (lf 1153049059767681072) (lf 31338833174565)) (node (lf 105565935583390) (lf 131953610063926) (lf 105565935583390) (lf 105565935583390)) (node (lf 1826975) (lf 127558314950716) (lf 1826975) (lf 1826975))) (node (node (lf 13624500363) (lf 3391789) (lf 1098971778305130538) (lf 13624500363)) (node (lf 7315267621) (lf 1080947480969445400) (lf 1153052362060709992) (lf 7315267621)) (node (lf 57730333745221) (lf 9150666034429723279432) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927719) (lf 6272631650169745866760) (lf 7449927719) (lf 7449927719))) (node (node (lf 1745045) (lf 3162467) (lf 7674611236765148987428) (lf 1745045)) (node (lf 133603213631667) (lf 113260301500446) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750412365) (lf 1062965519932293132) (lf 53331750412365) (lf 53331750412365)) (node (lf 131957302051044) (lf 7674485122781442850828) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 87971266199692) (lf 1008913529518686238) (lf 8781442906086034505770) (lf 87971266199692)) (node (lf 136901614297257) (lf 1008906378532012078) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827015) (lf 950356289538883622) (lf 1827015) (lf 1827015)) (node (lf 16846332147) (lf 1153022669072302092) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 13221798021) (lf 3285391) (lf 8707800029585975410702) (lf 13221798021)) (node (lf 57727649128457) (lf 8264852997332330070040) (lf 7674701319752812838968) (lf 57727649128457)) (node (lf 106115691323553) (lf 9150512904345811009594) (lf 106115691323553) (lf 106115691323553)) (node (lf 9445746397716005126304) (lf 1062965523690389572) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 81605370723245044522893318) (lf 3506491) (lf 1062947379332612146) (lf 81605370723245044522893318)) (node (lf 34637904994319) (lf 7084306415907579953182) (lf 34637904994319) (lf 34637904994319)) (node (lf 119310502109321) (lf 9150593980134220103758) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129453998121) (lf 765686707470549000) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 12282224791) (lf 3342703) (lf 1153022670682914852) (lf 12282224791)) (node (lf 1499191) (lf 11274666024) (lf 1499191) (lf 1499191)) (node (lf 6510223433) (lf 122605076447246) (lf 6510223433) (lf 6510223433)) (node (lf 1080995317913796814) (lf 1062937482385784844) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 105014031999119) (lf 123158389325870) (lf 1062942977796046890) (lf 105014031999119)) (node (lf 34638576115755) (lf 12885426222) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973286937) (lf 1004407181917274154) (lf 5973286937) (lf 5973286937)) (node (lf 16712114405) (lf 1153029266142167052) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 13356032135) (lf 3522833) (lf 8707655917696434176020) (lf 13356032135)) (node (lf 128105521160357) (lf 900803493190025240) (lf 1062963868517138492) (lf 128105521160357)) (node (lf 1663171) (lf 109964048269376) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 140753864646772) (lf 1990891) (lf 1990891))) (node (node (lf 5435924489) (lf 3211591) (lf 17181179964) (lf 5435924489)) (node (lf 35737416622121) (lf 10603577374) (lf 35737416622121) (lf 35737416622121)) (node (lf 1053955576127045770) (lf 1004396184519131144) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132506789388457) (lf 7674674271766769500168) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 101715631349909) (lf 3449251) (lf 8781713118765142343716) (lf 101715631349909)) (node (lf 135802102669479) (lf 7822284270745919422504) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990867) (lf 116009886548010) (lf 1990867) (lf 1990867)) (node (lf 13577312605488242360368) (lf 747674507984289804) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1008911880453079192) (lf 864793387533336634) (lf 8781713122063677227050) (lf 1008911880453079192)) (node (lf 1126002723126591642) (lf 14227767342) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 680011) (lf 116010288382000) (lf 680011) (lf 680011)) (node (lf 2039929) (lf 792721504877281294) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 1204359) (lf 1007731) (lf 7231889366900686536718) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 1008916274136809539) (lf 8560145030894435418160) (lf 88859811120685952352403462)) (node (lf 4228341791) (lf 109963377180726) (lf 4228341791) (lf 4228341791)) (node (lf 1663131) (lf 122607895019576) (lf 1663131) (lf 1663131))) (node (node (lf 900812294652502148) (lf 3195173) (lf 1044926383753330726) (lf 900812294652502148)) (node (lf 3288686629) (lf 864774696439644184) (lf 1153052359242137662) (lf 3288686629)) (node (lf 13893181639) (lf 954873077803089992) (lf 13893181639) (lf 13893181639)) (node (lf 15638241445) (lf 7674512142180183867400) (lf 15638241445) (lf 15638241445))) (node (node (lf 1243039678253408260) (lf 3408215) (lf 140753461575790) (lf 1243039678253408260)) (node (lf 131954281685160) (lf 105563719991326) (lf 131954281685160) (lf 131954281685160)) (node (lf 114912858267791) (lf 950352989259120652) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906726091) (lf 1153035862943596552) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671579283) (lf 1008913529116033048) (lf 8707718977986822127654) (lf 10671579283)) (node (lf 11511056563710617518104) (lf 9150539916047970631720) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 974919) (lf 1004399484933111844) (lf 974919) (lf 974919)) (node (lf 9445818464107210014928) (lf 7231916387398939181068) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 2483200005) (lf 141303889133760) (lf 855761998687207438) (lf 2483200005)) (node (lf 26940786663433) (lf 15033983072) (lf 1153052358302613552) (lf 26940786663433)) (node (lf 35738356260921) (lf 7600923351756606799930) (lf 35738356260921) (lf 35738356260921)) (node (lf 193520556802136) (lf 130856044576828) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 5167489029) (lf 3277107) (lf 96767761154096) (lf 5167489029)) (node (lf 4093943821) (lf 113259898847256) (lf 4093943821) (lf 4093943821)) (node (lf 99135164195684672269221896) (lf 1080977167783411788) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257863) (lf 7231862342004387381256) (lf 15638257863) (lf 15638257863))) (node (node (lf 2080563219) (lf 3342691) (lf 1153014974101405732) (lf 2080563219)) (node (lf 12013838485) (lf 9150593953745941037086) (lf 12013838485) (lf 12013838485)) (node (lf 62127843434569) (lf 140751649472524) (lf 62127843434569) (lf 62127843434569)) (node (lf 15906717924) (lf 6272559594774731063308) (lf 15906717924) (lf 15906717924))) (node (node (lf 120956615032972) (lf 878301994170105896) (lf 7010564482205951082538) (lf 120956615032972)) (node (lf 16711688377) (lf 927843783054671918) (lf 16711688377) (lf 16711688377)) (node (lf 1630359) (lf 1044957720237375526) (lf 1630359) (lf 1630359)) (node (lf 9224480056519836713138) (lf 1044912086343712780) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 1153052356020912142) (lf 2617319431)) (node (lf 92919941079177) (lf 756688303369289752) (lf 1153051259327840312) (lf 92919941079177)) (node (lf 141300197695665) (lf 116560715481146) (lf 141300197695665) (lf 141300197695665)) (node (lf 942183) (lf 1071979320820219984) (lf 942183) (lf 942183))) (node (node (lf 927828394254614662) (lf 3375425) (lf 882806692772347960) (lf 927828394254614662)) (node (lf 61026049810471) (lf 8855193846986918133790) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560262142083443769540) (lf 9150593983432754987092) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807456308923179341512744) (lf 8560054936911655288840) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 31337759301653) (lf 3506545) (lf 1062939679261163556) (lf 31337759301653)) (node (lf 31339772698647) (lf 9150404808059149271080) (lf 31339772698647) (lf 31339772698647)) (node (lf 132505178595529) (lf 1062965520066510862) (lf 132505178595529) (lf 132505178595529)) (node (lf 131407344877774) (lf 6493992581253686394892) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 8191210140627843072142) (lf 1335342) (lf 7231979454286396899370) (lf 8191210140627843072142)) (node (lf 94905178124558541550665754) (lf 1117002666804314158) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885013) (lf 1044951123436044330) (lf 16711885013) (lf 16711885013)) (node (lf 2023543) (lf 1153035863212032012) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2751537159) (lf 3293461) (lf 1153029266679037972) (lf 2751537159)) (node (lf 128104984289417) (lf 1008889885857529880) (lf 1071984262045827132) (lf 128104984289417)) (node (lf 46734412128261) (lf 1116998268757835840) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990819) (lf 6272523563778688778248) (lf 1990819) (lf 1990819))) (node (node (lf 1225023080049508360) (lf 3424585) (lf 1062953976402378814) (lf 1225023080049508360)) (node (lf 7583703087) (lf 8264961087021922041886) (lf 7583703087) (lf 7583703087)) (node (lf 59928551661581) (lf 122604673794056) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803273) (lf 882780298319200264) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 119307817394313) (lf 3219847) (lf 7010528451209908797478) (lf 119307817394313)) (node (lf 7010591510958326464662) (lf 105564391079976) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400632900) (lf 116010826072120) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107185) (lf 6494019602851450667020) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 417827) (lf 12483584058) (lf 801737494722134064) (lf 417827)) (node (lf 1564735) (lf 1117024657037197358) (lf 1564735) (lf 1564735)) (node (lf 614427) (lf 950367285326413872) (lf 614427) (lf 614427)) (node (lf 13872496543863466164312) (lf 882793497424855054) (lf 13872496543863466164312) (lf 13872496543863466164312))))) (node (node (node (node (lf 1335435) (lf 16846250171) (lf 6789194530728616263694) (lf 1335435)) (node (lf 127005875298439) (lf 13423370312) (lf 7674728336952530599984) (lf 127005875298439)) (node (lf 4228243487) (lf 8265069186607118663734) (lf 4228243487) (lf 4228243487)) (node (lf 6510321749) (lf 140751649833016) (lf 6510321749) (lf 6510321749))) (node (node (lf 9597722763) (lf 3162407) (lf 801734202898137130) (lf 9597722763)) (node (lf 4093992997) (lf 105563317338136) (lf 1153049061109858372) (lf 4093992997)) (node (lf 13893165191) (lf 8855365006862502707272) (lf 13893165191) (lf 13893165191)) (node (lf 16443547845) (lf 792721504474628104) (lf 16443547845) (lf 16443547845))) (node (node (lf 10268876933) (lf 3318163) (lf 747687702123823140) (lf 10268876933)) (node (lf 11289920815357227327522) (lf 8265042151815214858270) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 131405532684431) (lf 950357387305697292) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943787) (lf 1153052355618258952) (lf 16040943787) (lf 16040943787))) (node (node (lf 12550627467) (lf 10201096216) (lf 6567833617236861780010) (lf 12550627467)) (node (lf 12953526455) (lf 9150666016837537234984) (lf 12953526455) (lf 12953526455)) (node (lf 1777875) (lf 1004407181514620964) (lf 1777875) (lf 1777875)) (node (lf 9445818464106941382832) (lf 8781442889593360089100) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 10000343173) (lf 1157561459784024256) (lf 1062927584633257998) (lf 10000343173)) (node (lf 57727112241161) (lf 6198817661073102192664) (lf 1153025970157371442) (lf 57727112241161)) (node (lf 11806208975238779568176) (lf 900822185156345914) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 141302345474209) (lf 17181597756) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 2080497675) (lf 3424567) (lf 1044931881311469616) (lf 2080497675)) (node (lf 11068316686594471133196) (lf 116558433779736) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 114912455614661) (lf 1117015860944044108) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781927) (lf 6494001586253917896712) (lf 16577781927) (lf 16577781927))) (node (node (lf 84022336846697872777953286) (lf 3260777) (lf 7674638258362913259556) (lf 84022336846697872777953286)) (node (lf 16443187365) (lf 819747494782418984) (lf 16443187365) (lf 16443187365)) (node (lf 7583965263) (lf 1004392886386851854) (lf 7583965263) (lf 7583965263)) (node (lf 7584211023) (lf 1153002877862707212) (lf 7584211023) (lf 7584211023))) (node (node (lf 1288063580369010710) (lf 11274838056) (lf 828755793951522858) (lf 1288063580369010710)) (node (lf 136902151184553) (lf 12482723886) (lf 136902151184553) (lf 136902151184553)) (node (lf 6510288981) (lf 950356289807319082) (lf 6510288981) (lf 6510288981)) (node (lf 1675405039932162148) (lf 140746884087820) (lf 1675405039932162148) (lf 1675405039932162148)))) (node (node (node (lf 9597689991) (lf 3211529) (lf 855771900063236116) (lf 9597689991)) (node (lf 128104984289447) (lf 7600815246673852039192) (lf 1098982770468175932) (lf 128104984289447)) (node (lf 1153027620231119024) (lf 9150666026733141884986) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1892581) (lf 1062977069569114216) (lf 1892581) (lf 1892581))) (node (node (lf 927828394254614662) (lf 3506497) (lf 140749837697080) (lf 927828394254614662)) (node (lf 34637770711055) (lf 837756396002197534) (lf 34637770711055) (lf 34637770711055)) (node (lf 8560262142083443769480) (lf 136353669906516) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803303) (lf 792708305234821128) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10330573028832560988180) (lf 3195253) (lf 8707718976887310499876) (lf 10330573028832560988180)) (node (lf 93696104703966975552176150) (lf 7600896320263237877800) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 131955422773448) (lf 950352989795991572) (lf 131955422773448) (lf 131955422773448)) (node (lf 62129856946225) (lf 7674584201973245181964) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 15100813471) (lf 878307492667850806) (lf 7674728333653995716650) (lf 15100813471)) (node (lf 105015911211163) (lf 136347495530542) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272217) (lf 1071972721200316458) (lf 15101272217) (lf 15101272217)) (node (lf 974951) (lf 1153051256375050252) (lf 974951) (lf 974951)))) (node (node (node (lf 40134926082057) (lf 3408153) (lf 792723705108496420) (lf 40134926082057)) (node (lf 8560118005452542083208) (lf 6863008534118911098904) (lf 140753326932028) (lf 8560118005452542083208)) (node (lf 97926681115943859833552900) (lf 9150512907644345892928) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852597349) (lf 7010393326728413020168) (lf 7852597349) (lf 7852597349))) (node (node (lf 1204243) (lf 3457357) (lf 936856485370658884) (lf 1204243)) (node (lf 532529) (lf 837756397210255390) (lf 532529) (lf 532529)) (node (lf 100344827939109294114947084) (lf 1004417075240370184) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150666052579048063176) (lf 1071931485487333384) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7969714099905612644488) (lf 3408255) (lf 8560081975002093977638) (lf 7969714099905612644488)) (node (lf 9076653869361651826838) (lf 8265042157312772997160) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134705007206597) (lf 116011228725310) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419363505) (lf 7010528436916257636364) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1466531) (lf 105564055633984) (lf 8560118009296671146032) (lf 1466531)) (node (lf 4362592315) (lf 837769591349788726) (lf 4362592315) (lf 4362592315)) (node (lf 1810643) (lf 1044957720908464176) (lf 1810643) (lf 1810643)) (node (lf 141303956300009) (lf 1098966279539032078) (lf 141303956300009) (lf 141303956300009)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 141303956054201) (lf 747675607495917582) (lf 77978150488493595035746308)) (node (lf 1026913085091496068) (lf 1116999922857476160) (lf 882802288551755824) (lf 1026913085091496068)) (node (lf 4362592303) (lf 864791189114060854) (lf 4362592303) (lf 4362592303)) (node (lf 1827019) (lf 140751649767472) (lf 1827019) (lf 1827019))) (node (node (lf 92919001325701) (lf 3359007) (lf 1044925284241702948) (lf 92919001325701)) (node (lf 90068884532267569981440010) (lf 100065759117336) (lf 8560226103384309628990) (lf 90068884532267569981440010)) (node (lf 954873085387358340) (lf 8855446067257749012544) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7315693605) (lf 720654014831771656) (lf 7315693605) (lf 7315693605))) (node (node (lf 7748434236364146507923) (lf 3457359) (lf 1062963872007028816) (lf 7748434236364146507923)) (node (lf 7583703081) (lf 7379562407478526738462) (lf 7583703081) (lf 7583703081)) (node (lf 12322920481182758551622) (lf 950337596096102412) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1925227) (lf 7674728314962298044424) (lf 1925227) (lf 1925227))) (node (node (lf 2080595987) (lf 878288798956634136) (lf 855775192826740774) (lf 2080595987)) (node (lf 31339772715033) (lf 1080956277062467624) (lf 31339772715033) (lf 31339772715033)) (node (lf 9002984002601856041108) (lf 130856044986478) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419347153) (lf 8781415867995595816972) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 872488965) (lf 210014640652350) (lf 8707655914397899292686) (lf 872488965)) (node (lf 1035927981061849222) (lf 13826023502) (lf 8707800048277673082928) (lf 1035927981061849222)) (node (lf 864796144299327646) (lf 8855446061760190873654) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1810645) (lf 116012436029500) (lf 1810645) (lf 1810645))) (node (node (lf 11476787339) (lf 3195179) (lf 936842191719497770) (lf 11476787339)) (node (lf 7315218445) (lf 109961363914776) (lf 1153051260938453072) (lf 7315218445)) (node (lf 57729259986953) (lf 8855446071655795523656) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 936836692550746120) (lf 7047274567) (lf 7047274567))) (node (node (lf 14295441557) (lf 3490145) (lf 765702100633337892) (lf 14295441557)) (node (lf 16308953267) (lf 1008893184392658974) (lf 16308953267) (lf 16308953267)) (node (lf 8781650092016033906830) (lf 950367282910494732) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722662989) (lf 6272532573176966791180) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 14832378005) (lf 878307491057238046) (lf 7674638261661448142890) (lf 14832378005)) (node (lf 106115288719513) (lf 900819985864507438) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728711) (lf 140751649669156) (lf 1728711) (lf 1728711)) (node (lf 8255332403) (lf 828739301277106188) (lf 8255332403) (lf 8255332403)))) (node (node (node (lf 13221601413) (lf 3227907) (lf 8781505941087655018510) (lf 13221601413)) (node (lf 57727112224777) (lf 711652309108768792) (lf 1044936275599523896) (lf 57727112224777)) (node (lf 106115691389105) (lf 1116994970222952506) (lf 106115691389105) (lf 106115691389105)) (node (lf 9445746397716005191888) (lf 140751649882174) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 25840603750411) (lf 3309881) (lf 97867272781874) (lf 25840603750411)) (node (lf 34637904994343) (lf 756691601904173086) (lf 34637904994343) (lf 34637904994343)) (node (lf 119311039013061) (lf 8265096221399022469198) (lf 119311039013061) (lf 119311039013061)) (node (lf 66527500754985) (lf 8707610875103090622472) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10671546515) (lf 3162479) (lf 828752495416639524) (lf 10671546515)) (node (lf 134152768077972) (lf 954855485616799784) (lf 134152768077972) (lf 134152768077972)) (node (lf 6510223437) (lf 1004399483456716814) (lf 6510223437) (lf 6510223437)) (node (lf 110620845065368920025317422) (lf 87970325954572) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 105014166282391) (lf 107215269134382) (lf 882798990016872490) (lf 105014166282391)) (node (lf 34638710399027) (lf 1008911876090232878) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120967257) (lf 116009885728810) (lf 8120967257) (lf 8120967257)) (node (lf 16712114419) (lf 7674728317161321299980) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 11208351879) (lf 3408145) (lf 8707628896098669903892) (lf 11208351879)) (node (lf 97318121808009) (lf 819738698689396760) (lf 1071964470836232252) (lf 97318121808009)) (node (lf 581699) (lf 8265042170506912530496) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 1099008065611399276) (lf 1925351) (lf 1925351))) (node (node (lf 5435940873) (lf 3260741) (lf 129753110380604) (lf 5435940873)) (node (lf 1450033) (lf 1008893184392413214) (lf 1450033) (lf 1450033)) (node (lf 15772278987) (lf 1004380791356112904) (lf 15772278987) (lf 15772278987)) (node (lf 128108608430249) (lf 1153018270757289992) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 101715631349911) (lf 3375481) (lf 1153035864822644772) (lf 101715631349911)) (node (lf 105015777091735) (lf 7379562412976084877352) (lf 105015777091735) (lf 105015777091735)) (node (lf 942163) (lf 1062965520469164052) (lf 942163) (lf 942163)) (node (lf 62129722695729) (lf 1153011673955860492) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 15100813465) (lf 1080971125167358006) (lf 1153035865225297962) (lf 15100813465)) (node (lf 1126004372998078634) (lf 1008922871206674478) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 761931) (lf 950357389721616432) (lf 761931) (lf 761931)) (node (lf 16577880247) (lf 738678309348737038) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1335429) (lf 9445854497302006923448) (lf 6494019603950962294798) (lf 1335429)) (node (lf 88859811120685952419553314) (lf 13087801408) (lf 1071953475719888944) (lf 88859811120685952419553314)) (node (lf 4228341815) (lf 105565330604086) (lf 4228341815) (lf 4228341815)) (node (lf 2056403) (lf 1062965522482430002) (lf 2056403) (lf 2056403))) (node (node (lf 900803497552822404) (lf 3490079) (lf 792724804620124198) (lf 900803497552822404)) (node (lf 128654337392778) (lf 9150422813661565763608) (lf 8781695118660283990078) (lf 128654337392778)) (node (lf 1630279) (lf 131954281152576) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 7674485120582419595272) (lf 15906709733) (lf 15906709733))) (node (node (lf 1243006692703223812) (lf 3473749) (lf 140753058922600) (lf 1243006692703223812)) (node (lf 131954281685160) (lf 8265006123018195828766) (lf 131954281685160) (lf 131954281685160)) (node (lf 12322920480632667160590) (lf 1004392886252634124) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 109412288176133265261412394) (lf 8707800026287440527368) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1269907) (lf 900827138058944536) (lf 1062940778772791334) (lf 1269907)) (node (lf 66524816023593) (lf 9150512894450206359592) (lf 66524816023593) (lf 66524816023593)) (node (lf 974937) (lf 950352990869733412) (lf 974937) (lf 974937)) (node (lf 141303419314353) (lf 6789194529629104635916) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 1409392645) (lf 141303956119745) (lf 7010591488410552565774) (lf 1409392645)) (node (lf 22542605918217) (lf 15033172003) (lf 8781713125362212110384) (lf 22542605918217)) (node (lf 105565935550622) (lf 136351656640566) (lf 105565935550622) (lf 105565935550622)) (node (lf 1843297) (lf 129749620514876) (lf 1843297) (lf 1843297))) (node (node (lf 7453250302387237781643) (lf 3457327) (lf 140748898172970) (lf 7453250302387237781643)) (node (lf 4094042125) (lf 1116976278525280280) (lf 1153052362329145452) (lf 4094042125)) (node (lf 57729259970569) (lf 131954818023496) (lf 57729259970569) (lf 57729259970569)) (node (lf 6912794663) (lf 6493992579054663139336) (lf 6912794663) (lf 6912794663))) (node (node (lf 1237015) (lf 3195235) (lf 8560054952304818077732) (lf 1237015)) (node (lf 8929061901273685835922) (lf 8265096195010743402526) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62127843434573) (lf 1062972117002059788) (lf 62127843434573) (lf 62127843434573)) (node (lf 131957302051044) (lf 8707502790911056789516) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 990879889287708812) (lf 1080971123556745246) (lf 9002803834970951778346) (lf 990879889287708812)) (node (lf 136901614297241) (lf 12214255662) (lf 136901614297241) (lf 136901614297241)) (node (lf 2023647) (lf 1004399485067329574) (lf 2023647) (lf 2023647)) (node (lf 16443662515) (lf 855760899175579660) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 7231862348606289805445) (lf 3293443) (lf 8781587005880947834894) (lf 7231862348606289805445)) (node (lf 57728185999369) (lf 8855148807692109463576) (lf 8707718987882426777656) (lf 57728185999369)) (node (lf 141300197744817) (lf 113262180548666) (lf 141300197744817) (lf 141300197744817)) (node (lf 9445746397715736690848) (lf 140751649931332) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 113810124955787) (lf 3195197) (lf 140749435043890) (lf 113810124955787)) (node (lf 61026184060943) (lf 7379454321087469649950) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595131529) (lf 123159127523406) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500509225) (lf 7010528434717234380808) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 12282159239) (lf 3375473) (lf 855774093315112996) (lf 12282159239)) (node (lf 34638441930803) (lf 7084369471799921393704) (lf 34638441930803) (lf 34638441930803)) (node (lf 7583965257) (lf 1004407180038225934) (lf 7583965257) (lf 7583965257)) (node (lf 131957436268774) (lf 140748226920460) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 8191075032088930599054) (lf 131954482479150) (lf 1071950177185005610) (lf 8191075032088930599054)) (node (lf 32439015923739) (lf 109956263641134) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120901657) (lf 950367284923760682) (lf 8120901657) (lf 8120901657)) (node (lf 16712114389) (lf 8560226075896518934540) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 7305658333200028598407) (lf 3178773) (lf 1153022669609173012) (lf 7305658333200028598407)) (node (lf 128104447385737) (lf 83567984361496) (lf 1071971067906097212) (lf 128104447385737)) (node (lf 1613893) (lf 927847081589702720) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 5239505895649074839560) (lf 1925315) (lf 1925315))) (node (node (lf 5436219405) (lf 3293511) (lf 882809991307231294) (lf 5436219405)) (node (lf 3288719401) (lf 6863008537417445982238) (lf 3288719401) (lf 3288719401)) (node (lf 59928820162629) (lf 950356287525617672) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835899593) (lf 8560117987306438590472) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 119307817394325) (lf 3506553) (lf 1153051257985663012) (lf 119307817394325)) (node (lf 105015642841255) (lf 8265006128515753967656) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728659) (lf 122606956314666) (lf 1728659) (lf 1728659)) (node (lf 13577312604388730732592) (lf 7010510422517748121612) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 303139) (lf 878307492936286266) (lf 9003074050948594499626) (lf 303139)) (node (lf 9224227823600260169882) (lf 1080987063388209198) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007699) (lf 122607358148656) (lf 1007699) (lf 1007699)) (node (lf 66528440295481) (lf 828750301896310798) (lf 66528440295481) (lf 66528440295481))))) (node (node (node (node (lf 1335431) (lf 1007723) (lf 7674611224670521081870) (lf 1335431)) (node (lf 100616656707719) (lf 1008916280780783688) (lf 8707718983484380266544) (lf 100616656707719)) (node (lf 34638307647519) (lf 1008906378532192310) (lf 34638307647519) (lf 34638307647519)) (node (lf 2056347) (lf 1004407182856798264) (lf 2056347) (lf 2056347))) (node (node (lf 1138699) (lf 3260709) (lf 1062940782262845478) (lf 1138699)) (node (lf 4094042155) (lf 7822284261949826400280) (lf 8707800059272789360708) (lf 4094042155)) (node (lf 15503794375) (lf 1008916274136842312) (lf 15503794375) (lf 15503794375)) (node (lf 16443613413) (lf 1153002877594271752) (lf 16443613413) (lf 16443613413))) (node (node (lf 10268876947) (lf 3424599) (lf 140753864228980) (lf 10268876947)) (node (lf 131954281685160) (lf 900806791993557022) (lf 131954281685160) (lf 131954281685160)) (node (lf 131405666967695) (lf 1004396184787566604) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906726059) (lf 8707908112678497615880) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671579275) (lf 1080971123154092056) (lf 1153035864956862502) (lf 10671579275)) (node (lf 11511308769138242404392) (lf 116559507521576) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 581655) (lf 1004403882979688484) (lf 581655) (lf 581655)) (node (lf 9445818464107210014896) (lf 7674638245168773726220) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 4630683653) (lf 141303889002688) (lf 882783596854083598) (lf 4630683653)) (node (lf 57727649128487) (lf 16107462768) (lf 1062947375842558002) (lf 57727649128487)) (node (lf 35738356260913) (lf 8265006138411358617658) (lf 35738356260913) (lf 35738356260913)) (node (lf 193520556802128) (lf 130856849883196) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 630797) (lf 3309875) (lf 855780696961564720) (lf 630797)) (node (lf 7315365925) (lf 8265096191712208519192) (lf 7315365925) (lf 7315365925)) (node (lf 99135754491495030974873608) (lf 13825065036) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15638257831) (lf 7674584199774221926408) (lf 15638257831) (lf 15638257831))) (node (node (lf 2080563207) (lf 3178857) (lf 6789194542823244169252) (lf 2080563207)) (node (lf 16443138213) (lf 123155906297886) (lf 16443138213) (lf 16443138213)) (node (lf 5436465225) (lf 140752454778892) (lf 5436465225) (lf 5436465225)) (node (lf 16108069092) (lf 6493920523659648335884) (lf 16108069092) (lf 16108069092))) (node (node (lf 120957017686156) (lf 864783498371137576) (lf 8560090984400371990570) (lf 120957017686156)) (node (lf 12416524441) (lf 1008908577555300398) (lf 12416524441) (lf 12416524441)) (node (lf 2023575) (lf 1062965521677123622) (lf 2023575) (lf 2023575)) (node (lf 2007157) (lf 1062926485121630220) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2617368583) (lf 3449251) (lf 765699907515662356) (lf 2617368583)) (node (lf 128104447402149) (lf 6715371531134182948888) (lf 1153055657374416952) (lf 128104447402149)) (node (lf 141300197695649) (lf 8855446063959214129210) (lf 141300197695649) (lf 141300197695649)) (node (lf 942187) (lf 1098994321514725456) (lf 942187) (lf 942187))) (node (node (lf 113259295359110) (lf 3408193) (lf 936849888300892216) (lf 113259295359110)) (node (lf 34637770743823) (lf 9150341752166807830558) (lf 34637770743823) (lf 34637770743823)) (node (lf 7969930299079227113608) (lf 123159530176596) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807751456828358694338600) (lf 8707628889501600137224) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 31337759285257) (lf 3539313) (lf 1071946878650122276) (lf 31337759285257)) (node (lf 65424767508519) (lf 100066832859176) (lf 65424767508519) (lf 65424767508519)) (node (lf 132506252353743) (lf 1062972117136277518) (lf 132506252353743) (lf 132506252353743)) (node (lf 1974385) (lf 6789140486433576091660) (lf 1974385) (lf 1974385))) (node (node (lf 8191210140077751713934) (lf 548910) (lf 8560145027595900534826) (lf 8191210140077751713934)) (node (lf 94905178124558541550600218) (lf 13422362670) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564368537) (lf 1044957720505810986) (lf 14564368537) (lf 14564368537)) (node (lf 991351) (lf 8707908114877520871436) (lf 991351) (lf 991351)))) (node (node (node (lf 2751668233) (lf 3326229) (lf 1153051256911921172) (lf 2751668233)) (node (lf 128105521160329) (lf 1080947480969199640) (lf 140753058463804) (lf 128105521160329)) (node (lf 55531042021381) (lf 12885524544) (lf 55531042021381) (lf 55531042021381)) (node (lf 8929278100447367282850) (lf 6493884492663606050824) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1225023082331226124) (lf 3457353) (lf 1071961175657136190) (lf 1225023082331226124)) (node (lf 4362477609) (lf 100066161770526) (lf 4362477609) (lf 4362477609)) (node (lf 100344827939109294114947140) (lf 950363984107126792) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905372803241) (lf 936823494652952584) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 119309428072601) (lf 3416479) (lf 1153014974235623462) (lf 119309428072601)) (node (lf 9076653869361651925158) (lf 900812289551695912) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762089264516544363790356) (lf 122607895838776) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363561) (lf 6567806579146423091212) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1351843) (lf 12482797626) (lf 8707664940288851722288) (lf 1351843)) (node (lf 35738356244535) (lf 16107044910) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007643) (lf 950373882396278832) (lf 1007643) (lf 1007643)) (node (lf 13872496543863466033208) (lf 936836692953399310) (lf 13872496543863466033208) (lf 13872496543863466033208))))) (node (node (node (node (lf 1597579) (lf 138004951548090) (lf 792711603769704462) (lf 1597579)) (node (lf 819747502366670982) (lf 123158389325900) (lf 8560172052492199690288) (lf 819747502366670982)) (node (lf 106115691405495) (lf 113261912113206) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510321741) (lf 140752455139384) (lf 6510321741) (lf 6510321741))) (node (node (lf 10403029131) (lf 3211559) (lf 828755800662409258) (lf 10403029131)) (node (lf 2885984269) (lf 7822320290746845429784) (lf 9003074065242245660740) (lf 2885984269)) (node (lf 8486430125394151096454) (lf 113263120072776) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547813) (lf 828750301493657608) (lf 16443547813) (lf 16443547813))) (node (node (lf 1253525) (lf 3375457) (lf 8560036937906308562980) (lf 1253525)) (node (lf 11289920813158002606098) (lf 8855337962174994251806) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8781650092566125297862) (lf 950360685840629772) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846250155) (lf 1153055654153191432) (lf 16846250155) (lf 16846250155))) (node (node (lf 10805797013) (lf 13087473688) (lf 6789194546121779052586) (lf 10805797013)) (node (lf 12416639145) (lf 131952670539816) (lf 12416639145) (lf 12416639145)) (node (lf 1827033) (lf 1044957720103157796) (lf 1827033) (lf 1827033)) (node (lf 9445818463007429755056) (lf 9002803818478277361676) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 11074084997) (lf 3162371) (lf 1071934784022216718) (lf 11074084997)) (node (lf 31339370061861) (lf 711652307095502872) (lf 1153051258925187122) (lf 31339370061861)) (node (lf 1441187619047702584) (lf 7600959380553625829434) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 141302345441489) (lf 17181696060) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 2080497671) (lf 3506487) (lf 1062946279820984368) (lf 2080497671)) (node (lf 11068532865973654683660) (lf 9150593950447406153752) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 110514274869385) (lf 15033172044) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503777959) (lf 6789149491433807593480) (lf 15503777959) (lf 15503777959))) (node (node (lf 10268893331) (lf 3309929) (lf 8560081973902582349860) (lf 10268893331)) (node (lf 16443187349) (lf 837761893560336424) (lf 16443187349) (lf 16443187349)) (node (lf 53331750395977) (lf 1004393985898496014) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584210991) (lf 738678309214519308) (lf 7584210991) (lf 7584210991))) (node (node (lf 1288063580369010702) (lf 13087604776) (lf 7010591503803715354666) (lf 1288063580369010702)) (node (lf 136902151184537) (lf 900825483422728238) (lf 136902151184537) (lf 136902151184537)) (node (lf 5973385289) (lf 1004399485335765034) (lf 5973385289) (lf 5973385289)) (node (lf 13724918087124272316500) (lf 7674701295563557027852) (lf 13724918087124272316500) (lf 13724918087124272316500)))) (node (node (node (lf 10134560903) (lf 3293449) (lf 1062937482922655764) (lf 10134560903)) (node (lf 101716168335497) (lf 7822176175558769311768) (lf 140750239547452) (lf 101716168335497)) (node (lf 1153027620231119008) (lf 131953878499386) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925349) (lf 140753059340392) (lf 1925349) (lf 1925349))) (node (node (lf 1006739465) (lf 3522881) (lf 104464342564924) (lf 1006739465)) (node (lf 61027123585063) (lf 864777994169073694) (lf 61027123585063) (lf 61027123585063)) (node (lf 8560262142083443753096) (lf 9150666047623862812768) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789404873) (lf 7231916385199915925512) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10330573028832560988168) (lf 3228021) (lf 7674728330355460833316) (lf 10330573028832560988168)) (node (lf 93696104730989123407757334) (lf 7822257249148155150376) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 131956429430990) (lf 950356288330924052) (lf 131956429430990) (lf 131956429430990)) (node (lf 62129856913489) (lf 8560027917512914272268) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 106113677910169) (lf 900827140072210486) (lf 8560172049193664806954) (lf 106113677910169)) (node (lf 138001528610987) (lf 622638) (lf 138001528610987) (lf 138001528610987)) (node (lf 16711885001) (lf 1071979318270083114) (lf 16711885001) (lf 16711885001)) (node (lf 974903) (lf 1153055654421626892) (lf 974903) (lf 974903)))) (node (node (node (lf 79791760605869319544422404) (lf 3424537) (lf 828752502127525924) (lf 79791760605869319544422404)) (node (lf 8560118009301034123400) (lf 7084369463003828371480) (lf 140753461166140) (lf 8560118009301034123400)) (node (lf 125908377215173) (lf 113262583201856) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258181) (lf 7231754255613330292744) (lf 7047258181) (lf 7047258181))) (node (node (lf 3422724115) (lf 3490125) (lf 1044942876427747396) (lf 3422724115)) (node (lf 7583834161) (lf 7822257243650597011486) (lf 7583834161) (lf 7583834161)) (node (lf 100344827939109294114897932) (lf 1044957718224109576) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8855486620552901755048) (lf 140746615652360) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7969822190145161576596) (lf 3441023) (lf 8707655927592038826022) (lf 7969822190145161576596)) (node (lf 1515577) (lf 9150485872852442087464) (lf 1515577) (lf 1515577)) (node (lf 134704470204565) (lf 122608298491966) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507191877809) (lf 7231889365801174908940) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1351717) (lf 107215269232704) (lf 8707691961886615994416) (lf 1351717)) (node (lf 35738356211759) (lf 7822257256844736544822) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810635) (lf 1062965522348212272) (lf 1810635) (lf 1810635)) (node (lf 141303956299961) (lf 140748226936846) (lf 141303956299961) (lf 141303956299961)))))))
set_option maxRecDepth 524288 in
private def p38283 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9440fb8841040e197432f934690af09440fb81f303ea3b4c7748841040e197432f822106460a32420c0090016088c333828e8f430f2477b44dfa6960d5412893391e0e137c789933b1dda07dc3d08045040e1a5478687f110823bda424cee90f460d5c3df88b1108b25cc4ad48419d2a15cc3448eed086a1f0c4af884911a20fca3d0cef726ae4d4232cc8b1108221bc08944df86aa09440fb869f040e002c0228e811dee0aec1518f0f1da612b638b828e86ab0d5477b435781fe0c6a1aac3571e060d5478984df078e12b226fc3570f423b4c1aa8f13108a3b0c99d8eed06ae3c0c1a983551e261a7c0f8934b1d2a07dc00580a7040e3a3c1148269066e015c7868ee909be03fc32c484d909a22d2422c1f705164c2419b884383260fa23d0d33b1dda0d5c7818ec306a60d54789869f03e24d2c74a81f705a20f241518e81008a081c1148269066e3c3477486a901fe083c32cd34f06350d5e1ab8f0f1dee19641528ed28cb30d5478983571dee1a7c76181f126963a5499d8eed03ee1e84103822904d20cdc7868ee901fe0d4442b8097014e02847478e8100ae00bc26f889f108a210c45980070cb20c7a42bce951dd203fc35481f119f633f4147828b0cde1c8438e83c507ba3c4418d88b3108a227c10784df05c201447478023020e16d40e6851f01b91e86787804505763a02256c3371dd10d56761933b1dda07dc9a983531e063bdc1aa8f0d04d21a54103804526a21e1478a847d889e0c3a1abcf15089e4d7a1aad33b1dda08ec35487f10cfa4d2c74a935d0dae12849b187c312b6210499d8eed0fe219f49a58e9504761aa49ae86d709424d8c3e18961109a239c369835706aa0d4c251847d1e0d128e234804d0d42122223ed34b1d2a12849b1867d19f2119401b84ad094611f42cd891710ae25fc3d087291e1d1e8649687570d5219f40f8869b0e621c1c32d87a110454d8e2b885731e0e4d86234804d0d42122a9aed33b1dda1fc433e934b1d2a24e4422895d26ba1f0a9afc78906254d4e9a58e9526a64d762b885731e0e4d6e234804d0d4212329a9cec326a609a478686a926763bb43f8867d04524d2c74a935b1e0e11a402686a126ba1b5c2508488a6bb07c449b89391082211444e887109be00049ae535ba6a609a478686a926763bb43f8867d045207c49a58e95006e4d6c3ab86d3126e24e44208845113a21c426f935d800a044a9add35304d23c3499d8eed0fe219f4114935b118621144ae87c2a6b73bb41cb843306254d662ea8586a6a74cec77693391e0e1a249a98f0d0fe23bb411d86a906221d5c369893d109a23141cb887588660c32428c85110e94d5e740869b1e2a1e249ab535383ee1a5410380451dee4d4c9a8d3511d014d4e34a81f7040e01147408ef726a64d5e9aa82a31da54d5638b872ea6a73bdc740878526a30aec787534ba6763bb40fb804926963c3c34d820704520944134833506823b0c7868ef71dd23c4c0f886a906a21e8c78a87890e5e1c4438b8f111da60b541e5820f063a4d3e44f934d92ea22ca9a4c1f504760d449a4534ba6963a040d28ea6a6970aec77b534989be001418f534784464d16009828ea68716941be5341a5e606d299fc5d3267b189c2c2533b84ca07dc99c8f072676002c01280491d2a0cc419e8ee91e263bdc0fa80ff0f4615cc089886f108222c419083c507960a2c769533b84ca4ce478381f7040e0cec198833d0cbe19e474a8ee91e263bdc07f857303ea1e8c3e0895b108222c419083c507960a34769533983ee01343508206a66f1c840568290a66b1c7414747378c46174432447338e66197c39b533383e6015c1698210a6632194997c97b110d036e2cd888b12da245a06cc0d90026036a64ed32f266232642988c9ca663152429e8c9294af0e3c1c2839114ad29fe1c4839314fd4cbe2a785430a6e32d2996c0550d520842995c59f0b3a4ca60c880ad0c314c9e3d786910fa54c9677987f11e3d4c8e0f493218762118a98fc59f0b3a02940548618a63b029c98dc71705254c663eb93178ff223de221896b12da2362382c95311ed1c0e382865d0e054c563c98314a6270c241788a76a62318a42b485d10b714c3e31485db1056192a986c18d039d4b8e31592e2a6170f64197866d05254c2638f828ea60f0fb4982c81d103619da981d2cf03ae4c060cb802289bf1aa410944d989be168426c52ff88d215fc34e848ca5fb11a4350812d09194bee06092f48e371c6c38c8618a5f3139c30c87190a4d4bde2f08180a5eb28fc0628a48a5e7063c0c88022a5e317840c152ef92421b6e4bb890c8db31b6c32886d8815f065c05752ed89c613e2975c4e90a4d4ba60fb81f904f94b9e2cc8822a5cb18a42a992e3892a1492970c4950c52154c2904ebd9d7a3b6c11d8ee28ea71c7414947518ea6199c3a852df8b9e04c41c881c125bb057c96dc88712f621ea96cc5e303054b5e0c58819037e4b5641192d3911e24a44c143e785160a3c0c9871f030b1c8430c417b830a16940bd43e587ce185c1f252d18d4a1c343a352cf828e06540eb52cd83320742965c08b09b54b262e7838b0fed4b1e3af875b24e54b161db8180a58716f430e8634a58306340e852bf8c3e151c31b52bd827206f295dc61f0a8e13e295cc551256f172431c52b58c3e151c318c5c90c614ace04f80a30c31) (ReplayFast.packedGroup 6 0x52169c58442a90704249f348878b22221a47ac96d11e952069f98158a8ff1fe44b3897992f625e4411547d9032103c3ef8822a7934f24a3dc5910b1e50faa3cc7e5075e203aa3bc5c7103210549e45475871251ce3ec87f8a8e31b3c03d8471097551be48088f08aef15942bb546d80f63b9a443c44311aa23644bd896d110e25ac0de85990ff151ae1c78442a53b11c494e546992022192a33c1f70689500e1a29403068d213e003891d109d4cd60fd9334a8cb04c40ae546380ee057aa30c41b2579517e2b281090af15176382888091c303ec436c8e110d9516e0ac945990fe21a2480c97b120112b63eb945882c307ec256415982c216440ac4885910a142c4708908a8971064a2554598e7e1db441393bf129d515e43f88d892a3254c4a854558b4a16dc405545385da51462038442a89f23542214ebda2fa093c75e544d80e21372a25c20b06bd51262aa92e2915f254c4575443882a50faa16d42d0fed223e20e80c1288607044bd888f123e24a431a89830bd2208aa23c62d029a06640eb54458b6a16cc1bc541f8ad2189ca0f5443910e25e40de94418bee208a9c0d381068e1a7c1a14377a56602e21bac3750b6e0ddaa1fd2d5037950f609081452877175c0bf54398c02180c1f453ad8c5a4eb2a1bc391283550d62ee9401828a0e84a005433837a4e369c68442a8634e2c220542f86460e841a3542d8db625a299fc569267d232e4bb88caa85715942388574a85300ec05c48bb92f622ea08bc625031a18b40a085dd25824c34325844b0366045c0d853b18c4e4ec2a13d3bf12cd5096248891392f6244c2cd5423a78a110a99ec569267950862fb93aea83f04842eb8584a83b18a42ac85d90c8d237e47088dea77321ec9dc815ca8370bc422154199302241e4a98906a82f01e40af5415876605eaa09c7d91032103c4119411a78218d2a07c5cb0d921fe2a06c41d279d502e20f845aa79706349e554098ada1862a03c6b70dfd50169598022a80704a41035401823e05fa9ffc7e510154ff603c815aa7f718b49fd53eda7da4af29fdc42125994fe621f813127ef24ac0de889191c2224245ec96d11794fd60ae93f3924621fe4b6887ea7e31f8c3f08676a7df18949f353eda5a64eba9c7d38f0379249e46a88dd12f624a44438927037a4fae2f58634a7174e2c4bc53cda79a221a9acc56926b14fa616d920ea7cf15a42c253e5a1a610ec85b45818ad216029f1c929124d4f8696d815ca7bf04c49d44095893216e2049c093001202529eec38308854f6e361837f101d4f663e387cd0ced4f5e1798442a7ab0c8c1f253d386460fa29e8c5e302fd4f3e39f8824822f060c04e805d022d4f364bd891ea79718b4211814d03a14f2631a891f12f6221c4bc939ea737178c9cd53c783ce18940d85381836a4e041a153c5924e24a446e53c38bbe1bd440753a78c52176c9d353c1923e4efe4bd8978a77b1f940a6832307460de29ddc7df0806208a9dcc10903614ede48f92c2a76b047c0d853b388c2200c22d53b1824206c29d7c7df0836208a9d6c425029a4b329d3c1e9274d10fe2e48634823b208c4bc897b11aa10fa08bc11d022e008a9d5c49509b94ea61fd818b03794e9e312882f0c95243625d890d11e725dc47953a58aca16f42bc93a3a5de4b0a9d0c90d12ee21f29cfd2e703794e760a0817ea73705140bf539986460de29cbc0c301f14e562b487cb0e3619da9c9c929111d4e46493892912dd4e3e21f938d910e4e2e4bd88d4a71310041c290d28e6f18a439b53878ba6189c2c153858722173c0af538381424cd29c0c045040d1af635f86bd0b714dfe338866700c2088a9bec96f110724a4441537b8d1e1cc29bcc1fb01420a429b2c3530d5a4d929bbc0ab0c314d7e00480b89dd3014475b8ef7053a3b4c9af8e8103fa014475b80a11dee0adc77453458d761c749a28226a6eb1c5c14653738b6e06029b8c6b704ba21529b7c0d326db01942dc447d8efa11f29b5c8731296225a9b4c7e526cf177c37d880ca6cb07bc11682df041d4d8e053828e91d32474474535f80a23adc15a8ef6a6bb21244495357892e13729a9c6a90dad4c6e050931aa6a3111c18a534b8932008a9a3c4650ae611ea99dc5e10e014bfe0fe86670cda089c00a832e9e2707f4009801b044e19a4197481180964bfa404c8090b46204249dc96512753c46388872e833706740cd8022907f20fc0034ee9895a3c3a761c067051e199c1134e959d1e03847404cfd83e20d4418e4cf98d361cba028c0511dc207dc77b82af052e0ac47408ed31e1e028425649618ec21b4a4afc71f0c3124d64ae8975127122c64b988b091a3057c42cc859110922d63e08113116721444b148a780d216e2246c4690919227647388579296258242ac06704450a4e10f82210026199c149484992e62272422c65b10aa24d23dfc72d0f431c4c38a8618843b19dc011821d0cee008c3f484df829e0df21aac975114d01461aa88411da609440fb8051040e011474082a31ded01469a58e950d3e3c4c1aa825126721a5426c936326763bb478687f10cf219744208ed310ae3c1c01b846503ee0884111805100ce3a3c04d84df0f423c0c1b78ee901fe1e8c00387bf108a20fa26fc34d26963a5434f8f1306aa094499c869509b24d8c99d8eed1e1a1fc433c885709be3c0c1b788489083)) (q (ReplayFast.packedGroup 6 0x6eaab6c69d090955ae060902aaad322444b8556792de55969f18634aac70edc0bd5561923a1fdaaafd523036955762d984dcaab7125428f55598102050c0be55578be613f2aaad3e30c6d54f604081432a79554e0238486aaa316dc0bf554f8d3a122aaa6c0c3037d552e2489394aa93178c37b83c1101d551e30e85bd0a7e11c4a66554580ce089aaa1c7f121b54f369e68632aa8301c41bf817aaa7f1bc433b553d8bc60f040c0553b8d421232a9cc343264e0d2aa9bc907124954d60a08182aa67165c284552d823e54b2a98c50d0a16165c2fa81baaa5f12542af552d877605eaa95c9071302209a442c131018622140ae490d88e218844868576aa5350b42ba5527a7ea18caa92c415290d548e0238488a9f353e44c055218262030c0ad951f90fe53c2a8ec09d0171546e31281b2aa331554a7355178ab218942ec8648aa2b1244061951529e151c6a388574aa2b23d425c5513867e06c2a77c5cd0f6e162423784bb29de12d2a88c59702bd543e3f2880eaa1b010404747cb8ba61f2c23f8580a97f062ca5f550b80ba023aa54c131018652a2a84c907111902560328094a8bf1edca2f55078b66203aa82c5f31041524e2379492aa074cbc9df9421a84251824bac5d112e9540633b94ff89ce1d2428f54fd81420f92a7dc3e907ca20749b154f9920e142aa7bc7d710414b56060841d25aa0702a7ad3af284e4b2243cc56509ba1364247846f10f21b6c100537da9c64df4a394325807a023a0a4c149064953ce0539334a9e3222c48294a8a9df165c3f8815ea9db00ec05c8013011d53ae40c94e98fae208aa41c7b72905146e38d851b09d951ce1c59472a9cf125429054e5818a413aa71c1330716057aa70c4910a11537e36994dd91de24e2a6dc041090d536634b872ea9af176c415864e92e7053c4b954d58bb620ac32354d3a65e247c31a52efa5de0802a68c8fd121d533e2869419104953362bb86db124218caa65c12d0fa553260a38022a98f16949864325864a041aa62c69d0911530e2ed94c18c4a1922a5fc819081a50faa5ec4e30a1152ee31992ef0ae952e60a38106a96f1624251834aa96b213c48a4ee99dd201441a254a58dda0a02a3bc693091151c69d0815a89bf085c26f544b82be21fc4918638a8274cbc9d2c91f0c714e562718506a6eb0cd412b837aa68b0c8c1ba532d8b662032985c04b09114c0e39f8419104d4bf6102820309194be63f2880ca5af125426a4ec3870e529253fc03d0082160a4bdc14f12ef018c2dc49758c46191a4b9c14900451f163e2939492db18b498143e783f60f9a4b5c18b28ed25962df947092bb1f7ca2549598c3a4e924a9c5c72825045e0f28116929b18ac97c494b808a4bf24a3c1fd2615250e20a92d6928307e49ba429383f60a4a499c1fb1d8524c60fd9374925f07ec9a24929871e29fa1abc1f506ad15e611e932c863f07d418f431d83ea0c72190c1f506410c6e0fa831a842307c4108421583e20852107c1f1041d0a1e0f9828688f3119423c447b88ca11ea2bac5650af108062b2857483df07bc10048ed925223b2423c965108d23be4ba88ee925b25d44ae48e592ea2392467c975119d21c64ba8870912b25d444a470f92a61c3a47ec95311f921ae4a9886a8f5325b43d4459b92da166a48ec96d12d517e64bb85f891f725dc47d48ad92ee22b2464c97b1191234e469894c9237234c4a048eb91a623aa249c91d0925218e48e886290bf247442f413d929604f2462c94b118921ce4a58872922f25cc48b483f92e620fa48cc973128d1ea64ac87a88e1f250c387465b9262196a48bc92d0cb52456499865a91df24bc32d45f9923617e22cdc9170b3523b648c859a90f324542cd449391de124a429c8ed092504f643c813c800f214c003484b9096001a423c847000d52ce3eb94439032062ca2154b18d52084e0f8821283a306340ec814103a14b263ec92c8a8f3178ca3c543583ce50d29cdc3af27354e1e2b49386a6c707ec9b15369875a4da242ac1f910a94e0e0fd9382a61b18b4986531d83f64c72984c1fb26114bae31592ea8ea707ec3a9448588d21212245c46909151ed62b687b4820f15bc083420783ee081a112c1f90449089e0fc8226851707ec145464d8c521932325c6290c95192631486488c8f18a4323422383f2088a110c1f90441087e0fc821e8b1315a42c445838ad2160a2c3c5690b0d13b623684ec890f11a4243448988d21222290c62b0a41193e314864e893f11ac24f428d83f60a32148c1fb05210a3e0fd828e8a4718ac291451f8c56147a292c62b0a49149e31585269d6f014475b432f83fa0cba0eac62d03a94b0631692c0839f18b40e752cd8c5a4b320e8c62d03a1074e31681d2a88f1094a2353cb83b64f2a98dc1fb26354dc60fc9370a66f07ec99b52cf8c5a4b3aa38c54328e152be2ef86f51019075e31681d68b0b17543138569025a1612a56c4970b7152ae23884b4a95306eca53c5f50a1116163e78584a94b04cca51c5c902be4fcc31854a18b924b0c468c8d11255527ea1387f6a93b00ec046549b8c5612542dc549980e211bc26b5497884a05341bc54958ae63812a49c6c309a95246183876c91ff24a447f48f389224bb425a88f311f5523e0a281808417082c8c9548d87121f643fb548b82be4df43fc5489874250f2a43c1310379) (q (ReplayFast.packedGroup 6 0x5b2635d8754ad8f18ac31680d8ad8b1b54b61c91b11495b0602e80d4ad7f1d5c3a856bd8d762152b5dc5dd0c955ae62f1880ead6f0d142bf8342ad6b1a6c39a56b38e2e4d8ab58c4cb09455abe0f281aca827030c29d9413037d5ab63a28824ad5717740f5817e8a97152c65f96a98a8a1504655454b8a8a152c64d56a78e96126c28f56a5819e02bab51c4cf0d26010424556a183ce545aac2c5312b0954de2e28638a79f20649e753f78b1a165c9fb86328a0f14e439e969f1042163c2ca86332a6e141ab4fc9811306241c9f185070b1a18cab4ecf9122720ae490646f18de2203267ec7a319f95a6e0208693099e1222b4cc1210b055a5e4a88924ad2b4e0cb48d6912426451415a8fa0ad27450c15a8f9ead235a448ad82ab1f795a4615482af1ecd5a3eb4791cb22a60a54905568fad1e0a5c154912ead1f44fc14e91a8ad1b5a348a98fb50556482ab46d68d1f320aa47af568d856a0abc89f568bad1644d47c582b523a55a2eb3882a3053a3d9ab38d67122b55a26b449151053e3ecab44c2a3053a3d72b43d1c91f020ad4896568586965a0e082832ead033d3c15a908aacd75a04b358f7b05423d62b35c2a72cd55a067db9155053e4732b3fd67f05460ad4898567f9f0a0a747b0567d854e49b2b3dd67b2cfa47641518fc0acfb0a9415d8f7cacf7496c8e282a71f5d59e60b5808ca27744ecb3c915d0562453ab3cc2a9055a496a89dd13b242e0adc9024a258d36081a50bc3cb23b514d65158a170a6a2892a5dc5bd297559de18583b108b959d607d967390da24aab38cfbd053e474ab37cf41053a3cfab36d1511f660aac904566b8572449ab34c71d0519599e0408022aa8b1aecaa256658c4617443254aad8a8e154455654fb833253ea980c1db2601598e2e38634acc3142cb2fc5e70c65597637c95e2acb7187c319565981a2033c011565781ca3ffaa71c5c90a9a01e431c93f329c5595623386a7092624fc36a479f8f3e145c3cb54dda9ba1b52b29c1f903ee09eab28c049009a160aaf4c1390fb2171c20d95e92b7f56fc31a5483923a21fca4144fd89fa2482b27c5d32bc5593631393e0ac970f941f4819d051d592643981128bdb223448385ed111551762e786c900f2057ca2e84ba8bdb030c248859b0bda1422b23c5cf02b959160c981b2a907173ca4192c8ac8717cc2835483a9060572a7dd4fb03a55906300860307d54b3e967964103ae25b430a849d0a4159062da814b0a4258fe2748022ac7b174c26e563b851e1c7438b879aa1330b2484c56398086011c2c15301831a06ca0dbd62d03aa074c0a59300835b06b430181b6ac6f027406b563583de1b5448d889aac672064aed56318332074aa93c61d0b7a549aa5cc195297158be21081d2ac5b051c960562b831a06c2b14c85f127d589e28b855eaa4f151ca93562589c6142ab11c2eb1f2153260a594c8ac4317042e58a9eac3f17642ac864eac3b11c4881542d88e250b410053e1832606c295ec13927c24af2a90c4912a41586e1459615ac2a5874b0d91a1056a3dd2b0ec29505560aa47bd561b853a0a7c7c85615ac2a44e47aa82a322455856b0a8f53055e449ab0cc295055a0aa48e65617853a0a84906561585320a5c7ac561382060542b08d2111f3e0a8c8d7560fac1e584420e841315dd584656d84151745583e20c840f08362b72b03c5c72c0d5836025848caa4301e4a90560b8bd218d2b04c827278218cab03c5c10b9e2adab02c6210ae91ace35a86b30b71580e55d85c919a913f647d84fcac030a7415491b0abff18742a895daabfb1f7caedd5db0c654fd69fa92b4abf704cc0ae55f9984a106c59955f788362ceaafac4710aed57ce3fb93910c6557c61f4930907c957be005828eabdb155c32655eb8142565aaf4c5eb0bd250faaf3c5d90c9557969649427a84e51f2743cf211d0e03ac7f655e3892a155426e55e181160eac0a292f0825712040959386abbf168432355ddab761352ad9c3a90fca56caaedc979123d57662ef86f509a9575e17a841124355756005808ea7ff0ea49ff400791d6001aae9c73f104d1db617a873f0ed9574605380229267029c49955cf864653eaae5c41f2b95573638b8cf8ab971f941d4959d064620341ba8347068a012434a8257040d57263c58646ab8f17fc32355c59032104c41154638726518aae1c0a1051d570696195bfaa06247aadec061293956ee020848cab7311b430c55b78d3e1f4aadac92b10da03e2ad9c82d278556c620e95a2ab5f1f3440455ad8c3a18caad5d2d3104d56a63788808ab4f0bd406080f8a6fb01e4364937ca79f104c9e755a5882e568e06081c0ab431c84056828eab3f448c22c9134ab3b16942d1841f273153d620881bea8c34b24a7a89670bee4cbca30559b917e22f49c9959992fe50829e4c18b082a20649e455978cbe0a3a379c6e70de619daacad2fd0695564e3888676ab234e4496454a380ee0e4ca51558f86ea0d14ac6c84107c9562e05881b4ab131bec40755878bea13f2ac2c0c301e9560e06181ba86bb248c43f891f117604cc0ae815f021201c41a3827f063208241ae552583165492ac0c2070012088a761c0771d8555fe37b8808aafb1a64244557b832e033c0e7557981161222a5fc139297d55de01d951caaeb030ca70557391da25baab8c7df2adf166c4bf5533aa66) (ReplayFast.packedGroup 6 0xc8cb9a821701420a3c1a1866f0086046c0114d4f9a9e35ea9b5cd8d10ea362cb8084331bfa385c6c688752e0209445668433066e5bfa70bc4331b1a21d418697009ad735ec6c282b71ad521d6566976b1b1a10cc31688751c2e599c678936aaccf5db4b33866f159a182c304976f051e0fb2bb7cd8d10ea385c56684330c5a33c2bb6cd8d10ea385cb8784330142061ab33cacd2ed6363421997051b76599abb5c60b0c125da60fe81fb07d957ae050816090eb2b346c684332e1e5c142cf85b10c5218b40f6818110ea099c1a1832303fa36ec3058609085e0fac050828f0cde599a6edcddb1b920a847194ddb853a0adc6ed457983e215e245ac7a3116936ee30585b10652041a6c6cacd1b1a0edc1cf84330c161824314862d0bf610bc1f4833303da06c26c6c8751b760eec6c68acd08665d4c19984330c5218b40f6860b0bf606c26ddd5eb1b755d96333828eaea7182c304862d2ea60fa2af5cacd2e1e182c30480450662081caf583ec9b7710cc31488371c1236a41548e3e9b1b36ecbb28d051b765d941d18acd0866182c304862d100a36341989750aecb0e8c1dd9764aecf110c9c58826aecb18a43168ad9173629945ab85850b922e5c30e95be9b7736ecbb28e0905d22d32bb2c4331cc318a441b4dbb886618a441b8d059b7638241158235046e36a468297411cc12b36219862d085a2b32bb1c1fb05225d863378022aeb30a546cd5667ae1e10cc31485b10c5a167cb8281ed030200ecb3353819c6637bc1568d9aa6d7182c2fd9705270135de30f93c896bb38fc6f282a51cd52b365ae8acd04525c3c6bb8d9da6d6390c98d8dcd053a3674b73c04514494dae15282b71b9a3674720c0a1052201146dac65f040d35de2198d9e96bb2b3421986290c5a388cb7c82f71bde2d741d081ed1af52d7611484330b5e16c46da8e1506f20c5c3c78e2d2de6091419b8d9a959b10cc5668d9f1c452b365ae8acd1a9f35dc6bf4acd96ba10cc5668d7e96bb10cc314862d16ba2b3471196d31a9d358e15882972eb1353e1f88b64959b5be41cf8acc96bb10cc2d786290b6218b42cf8e1703da5c140a981812d8e2d74b7c8acd04b60df25aece170b5e16c47118d4f16ba096c13a837d1c82099c6b18d9d06960d0c01a87af065e1a0407e81ef26d6043a5aec3f116b9385eb738e16ae7f5cfc0f7575f81420a2abaec6952eb7011410357599c864c6c6e65757ad8e34e270bce231be610ec70b57559a1635ac15a8d7aaea70d942175751885e0fa2ba6d74d1a36348c1548d0eae9b5d346ca82af1b355d3e009828eae9b0aac15a8deeadd318b4b74574b8d6e0d941105749856a36a2ba3c6b70d1e5bf26d8cdb11c115d160c59486ae8718a441b86f710715d0634a9742ae1f5d04b87574384de387ab79c5af0c52167cb794e1f807e081a6cbce1f05720ad47194cf1864610ba674cce919e2365a57ec3fd15f95d0621997069c3321c442e4db59b6a3922678ccf1048e3862b9fc85f1131387e6cd82bb1b4537f62d786290b3e20dc41c878f101937ae13a8791062d36d670f84351c7d36c670f824b1cc136be6d88deb1b5e08ec6fe4db19b6a36c411b8e189b6b08cc1258db4ae171adc11249ef8c5a27bc20a89a6adf318b4b8596f92e1618b4578973d882a2feab9dc653063d5ce60308224ae6f018404657358b5e16c41be837b2e22061aa45c13129155cce5e6874518fd5cc639e8be4ae471d146684d9f9b3e5c8c20996f6ae5f1aec110572d8c5a2bb420d8bae9aa738fc22c8d7a9a9311346b74ce78452352469e82450486354cb8c8ce6ada316bc2d896d0ae57019c10f5723ae46367e2038d9eae4718b4b7b841d15f15bde31696f719fe5c8ab94c73d15c95c9e22c8d7e97c318ac3168ae901862f82b92c0c317855c8eb908adf08062b6ab90c40908362e926cfc62d07fa102456e42cd9b3e0b341618dcc9b3f37cc16b8dbe99ff182c30493d299d333a412782431b3d33a667f824519d15c7e0308222ae3b018410f571b889a362ab8cc0612e2f1adc1114d8dae2e5c646c682411b695c6611b822b1b3d5c5e6ca8dfd046236bab8ac73f0e7a2d125a5cb4b0e8a2e32564c41d08322b22b70d6e1083a18b42098acaae275c4c6a182e31bbd5c4e16c82d71ab152fe3ef94bea6bb4d74b6c56e7adce37bc21a8deaae2318b41ec842c9aef10d46bb570f8c1617ec0d9570d8f461ef2b85c62d2e13102420183fd15dd5c1e30585fb036a5c16314862d2e07047c0f657019af635cc21d8d76adff182c30485af0b6218b41f4837b085d5bf611180190ced5bee19b837a96b318749e44acd8c5a2d6431683fd082a2b32b7cc41b081e2be2b7bc62d1762105456f56f580aa5b6ab79c80d106d5bc612d80610d76088ab77c3cd069e0c72b76c353041d5bae316842cad9301541094d13ad92344ab74c39f085d5b9e21b84391c295b963b096e38d4a1b52b6cc05705c25b6a3d3c0d91a9d061e31696d9085d04063d38101030e50fab70c62d2dbf2cfc20a8ac696b32d642048acaadbb18ac3ba8750adb71ab410856d9ad9610b2b6bc62d2c1d5b56315862d15ba030c5da56c98c565b22b69c3b703d95b2638e96c8ada30e741be56cf8ef61d423a9c0a70ea55b3630585fb03695b2e30586092d9556b62de95acad970c8c1f64b5d8c5618b456580c316b9)))) (q (q (ReplayFast.packedGroup 6 0x34c61918205040634c29cfc1df27f5146e054851aa73b07649ce538186960d0c3d787d29b0b151c27f8d852b594dfe0cc81cea6d711a496bc627259704b42c145079032141a732d3e5086a10dc8594e61881a270620889c09ca74794913829724d93926a5f89e29c8b168c1bd4e4394461ca451c4d898c4e362271bc5d10c46160270bc4691b11385640f86189c03047c0d64dfd8fae58ca6f9c74f0a4d377e13382069bb7185c0d84dd78e7a1d144e74dcd8c3a576a6e2c46908d6178426d4dbbad125a1a6dcc18b1b6310549cf4da98b3206f26d2c3b11b470c2c2314d9f81823ca26cec1ff2cd60adcb3f4d9587ba18626c8c5e108d211ac37c92ca9b171054aa64d898bae5a6227ec61f0a5a138c27e95ac9b0b23f44924d7f88d211acaec4d6f84d2500a6b1c2692eb9354e31385829a9f17542c14d498bc615ac23587e5028a16e26a1c1411a7f0efc9e84d3d93fe11c45004d378722591a698c375042e08640cd8d25a60a0fa2689c55525ad15fe311858287a715fc24543d187a617dc1e84d0b8dca54fa38cc6b10e3219da682c6252d7533fe2e3941299db17a42fb93f899d3173ca13947299cf0b5c5dc974d014205841874bb99772339c6e482a91b21339e14b9758977337bc6ca829d1b7d2ed600487a7802602e2187d381061e0aa415b8e00861f36541588da285bf011c0c3c6990919020616b80812e9a061c6f78d95053a0adc6df95eb1c01061e16b80812e9a061c6cd829705623644af58da2830f0b5c040974d05520a549c095eb1b910206314862d061e1e9cb69860b0c1218b404081872d9610bc1f54187861e02043d3818705ae5bac16f96f91c46373414b8df285bf16bc31485b10c5a167c1be825505bd020604081872ebe5b3216fc18103d9020618787a7030e5b3410181f71b76028404080230cde0a3a040c6290b6218b42cf81ed010206020c3c335176a182c30485af0b620fb40c396eb06f25be471182df1b992ed61a087a7061e2ed467382910e2e06945dc4ce7814224c45dc4bb58b5e182419a83410f6a0c3c10281f70c1618b41f48bb517721c5c0b0801f0cee5bfc10c842e9773353cba196f2976b06943d3c2d71ae635ec5da8297056235bcaf58d84830f0b5c305860907da061c2d785b106f21e9a5aecd631be51e9eb7c8df31ac6388a187c30f0f4e0cec5ae82070cbe0a3c05096cc96bb17ec3d3833b0c1601140da47a790ea0b5c5ae87a7040d2ed66b98d7b055e342a5aec69f0d2a5bcc6d88b74861f0c3c3d382070d3e1a54b79869b16b91e9e02280492d990c3e305860906620fb43d38d9f061d1e9e30483310c160fb4314862d08560d941d1883705ae21d46828b74861f388c30586091b9a0fac6ce82df8546349216bc62b0c16182416f830f07ea0fac6cf96d72da25b1c16b830b04a21d44b8987a7176a353414e8d3c976b18ac3a8862d17c25b541e484152e5238da3d3c62b0ea25c4c3168d431bbe2f84b6a873d082a2b9216bc30f0c16182416f83f507d6367cb6b839d2da25b1c0fc85af0b620de419396e10f4e339c16b8dc51b22090c6ed824519da375c9bf974685af182c30483f507d65b8416b8d3f176a018411186b717720f24b6a4bb99c2a38b41228d9a976b33a45da829d19ea090c70a4bb58c56366c6d282a50792368c5da87850e7a2ee23d3c30f0c16182416f83f507d6367cb6b96d12d8e344cb898cfe861f0c3c16f87a7030e1134bab47a78c5618b43d3430f85be34dc1878d3105b637346a48186861f34dc18782df2dba2d72698cddf1c6e0b4c151829d054a36e46988da51cca0944b73430f85be354c6e6830f0c5635663be87509aa70b7c22781869a6f0b7c69f8d371aa63564281873d17c21e243c98e531ba60a947144d5990ea18ac5e1844f2e4d354e16f8e492e36061a4eac9d513b219da69fc62b0ea25b743be8b5c9a6f0b7c7228187089a3622697c6b704a21a54ac04d138c561aec1118755001236d2187c2db1c890b7e18782df1aa634bcb6e8717051a1824b25832b051e002c00f8d13014234dc22c97549a6f5d2469b4d138d3637f4684c269040d0b7e6bf8e3f1afe39acb638d2f1b160aec15b8cff1a2634f46848841270634fc16f8d589a270b8c16e8da92706344a6d4cda5108236e267fc62d2e5a2bb467f84151779362e6bf8d2f1c9135fe697830f08b217ec30581b10c1206cc050828b07d20cd46b54d39866a0fa2187cd2f1b520c3c9c196c710ea35fc6c48d3905c65bda187cda91a5e182c3048e1707d20cac6c58717051e007cb6e830f0f0a5d546fec71703f616b42d788410d361b0433b430f9b5234bc304860b1c2e0fa46c596dd0e2e0a3c00f832b03f616b42d7830f2eaa1a6c134867710821b026c5cd0f06620cdc6fe8d8a9c2f367c1468d251c461c5c15d8e429b5307ec31485b10c5a167cb8381ed2e0a0c3405083b703020a2c147803b010236ecbb04d9785160a340058db49a5f18b4697844d085a5c446cb96ff2dd20c326cbcd2f089a5c44316842d10825d4cb8283429a5f365c69788410e2e0a3c05097549b2f34bc4208d6a9b1b03145964d4f9a6e38fc15d8e6a9a5f353c6c54d0f9b2e348c68782b71a5d353e316844f085a5c44730862d085e0e8cb7f4acd9cd638fc15b8da890eb18b4219970f159a3634bb588751c2e4dac6a7842f030e) (ReplayFast.packedGroup 6 0x316aa51c86b01e52cfe10b80228d5f189c2c4435d967e279cbce8a530b8e5e143d492c90d861edc099838b0fb2171c30f8547256a528c1ae8ad888cf1594b028201122603fc23a805b0d5e043c4388466af3b171c30f95be86bb0c2c1d8835caf3301e4652579380f2305286bc41521ad5c862098a3e967f2cfc4f353438b464d0aa7ed4fd0171568e19b83748293063c0a44b3f967e568a878d72123d1435e3eb94e92ee620645484b3f873a5e6c59f81ad0162151c87885c70c3e18cc495886d123e4efc86b83f52f39435e3eb845b08be0b9c185878f0f265e6486b9105049e03ea878c7d70b8e187c319891f277e4cbc9e490f107ea5dccbc950f188b6117c3c9979521e12cfe2a38b3eaf370e7420f9790967f2cfc30f85c70c6a247c9df979b07ea107cbced4e910322c12bcdc61f0b8e18d448f93bf073a5e443eb9796af332b2cae28ac6af2f2c14ae28aec967f2cfc30f85c70c6a247c997839d2f325e44bcb57998c3e171c31a891f265e107cbcbc7d727925e4ebb78a68967f187c2e38635124621fc48f93bf073a04c4bc9844d06165e443eb93c92ee61074a318b3eab0f561ca435795883a2ef2bc9c61f0b8e18d448f93bf073a5e4c22e83f519da53a2bc9c61f0b8e18d448f93bf073a11443eb9773279210745de979183260c8ca1c83e506865e3e0da978d8142549abc5d27123ce0a9495355a38fae151c30f85c70c6a247c9978af72ede2ebaa1ec1312b45279ea1e89e7191e565608f81d902824c34a0a95772d5d279ea1e89e7191d549e02280b893cf279c67093cb185a32bca718ac293cf279c6704c23825a189c0ed962a9573547498649e7aa4e279c61181090b8e04b455c838b02664fd2611d3cb025a308a4f3d52713ce1edc9e5933f1572308c1c581db0c3e1fb42a38ec3173e0ec441990dcaa4f5654084978915860e2c0999526af134f2c6165621831a5884960559593ce4f2c0ed8c2d15860e2c09985710f6e187c2a38ec32a4e2e7c2b983b12b2a4352b10c1d3013a58824f3d3cb158630b4964896f27c64ad24f2c9e513ce008aa1ed43d191d54be26d952f09b15e1e2f09400af0b25bc9f19778a82b079408f9414af031784bc0578388e24a62bc0c03b08b60df412d977f80c20242470c92b0a8e2382977c11f2efd14fe29f847125de18cabbfc5d72dee4ec4b6392f2a9df148c29384950ac54f9e03c94eea70f4e1c9f3558d873a107c191845d06ea56341a144e189c24aeaa5bc38b28c94e1e2e994b6929b189c2b485d3270e04ac24a93e70d3a4bcc3e4894d0ced5df60308226a87b338459c977d15865dfc0f283a7287a336c67094010bc232bcb93853f08e2158c87e577fabd230b2bbecce1256a247c9df8ce10fae5dcc20e8bf6aef7128c2c457798a8e596abbbc1f706855dd62fb80c1037d5dce6768822aee34fcc21f576f883a0304aed85f7037d5db60989442ae4f554cb938486aed702dc07b576185e61f5c39f84072ecd5d662a985d90c524b94aad860d09d2025406957578012002c069538d8bb2154c9d5524d818210149c681c0a1a7434c322924ca6331024ba985912631221e0c583fb110e5d5aba6c4e3018606eca848508a75f5d5491951fba3f642ca4aac95521a14e3e99793bf2e994af6204938f0bee04720aec13302ba4af443d85f7277e4ebababc18b07f650cabaad0bf0c8a489aaabc5e92aad4c463f4849b26215d4e3eb8409088650cc46a85f712f15d362048727a9d217dca4347258e4e1c94477520387fa52146dc51fba3f61914901574981ee2194ba3d32f277e06fc2fb94e8ae6b1ca462f52cb8c4a1744965572d8b9e0e443fc548b8b9e522a4aad2450c8a492a47fc549016e1ca427f876f11fe2552b94d1412b4a46aaab1c11f2ac55c9e09481aca03340f4802829d203146e68dc91d924760f2c92d51b9ae4e47341e391b8ae4f0f341e49236ae4347043f891eeae3711ac2b585b8ae271ca43b55711a5fa0a02b4ccd890bae5314b4c570f9f3e15cc79b57078cbe199c38057058b3a16ac0bf55518b465542b80c1fd03f20dea92bc6170365494690392110ae641aa837d25720de15cc92856ff89ba135cb7ec69309195be602e803b01215bde08f8d890c4e175cb4c869d091258e40d656f38322047c1db942902f55bae1818b52add3063c0fe832f0ce64bcab70c64b0c92156441a56dd8aca18842fc56d38f761ee4190884d0cb524362a086c912195b463eb96cd8e7a5b2e41394192c4926961a583430f5e0cba4d1c9a3134a008a4d8c9b11366008ab63c143010605f2b52c1932769558e0459562ad33048499e5689823e0edc0bf56878c4e064cb3cc12d0361599e2ec85530c91592e31285d1025a4f9ab21d3bf122617bca74563f8c4257d2b10c14b0206008ab0bc1f92df9518e2e794628a3717fc28d490d8b7e2432b01c41d2e41576601e9678a6071f7c98154bb8c3a52eaadec7172d69569614a9616a8e7581cb014853827256923d4c5cf28e5159e2b387a888cf119c429449388ce124a1e9c69d07a5567612d95bcab0313a4b52554d8b9e5882a9fc0a7051553361ce959ca84f16f430e94cca73f05049cf457f8ba215fa682c1e71a0936e640c83fd29d1233639e964310490f561ea88cd11964e4c4be8db8a8271494291849d2c7d4fe60c681d903614f9638185632209)) (q (ReplayFast.packedGroup 6 0x1d5c31281e903721ccc9be966701b23fcc5f280c30e523fe27f9c0c1083a3fca9bec7570e660b9c2a4972726fa502c5eb8729083a43d2a05d39708e201e413a8ea4a6fb32945f686c92fe947eebcc8ca50d92522a0aec1310b9e01f431281e9281605741bf91fb0bb2599c32485290fae52cc442d79f17222d94271873d27c2042444251fb86fe1d5c3f680930e065c9c3eb91fb272e2e0418380771d3947ee5cb97990d96522a0aed40b00fa18940f491fb0bb2599c324852908b60fd40ae83932ffe2e428fdd40b00fa07a4b93937d17021524183839323f5502e03e862503d20ec4af385d92cce1924294845b07ea05741c5979b28162ebc60f80c12da105761fa85cf0c4a07a4bcd940b27c204248fd815d2c395e6e09894b32ffe313ab88c4cb09925c42af3c3b10262173c78c845b07ea4df4a598c4328164f8460a81092fd14df6098937d08e243541c590b92966579ca05961d85ea2ebaaf3c2f517794df62e787d726fa5fbca058c24a53b1b2494e53978d9211c487f4f19890e121425180410d260a0203ec07d272e18940f48ac31062545c185864d154e299404987910d9e01ec78c5397826201f4173862503d2579cb0e8cdb173e01dca3188810e0a21ac4b28caf0bb2599c3248cd10a524e5ab0ec1e91062545c049979b2fcd579e03e862503d20c2c66d97af2bce32bcb93961caf5f2fdc31281e90c52113cbfb819327c21f5cc02841d0366010c4098d7d06ed01f603e862503d22b0c55e88312a2e57b43268aa7156a14a427180c30922142448288f512ca4c8c532579b80ee3aaa03ed79b07620dfc098807d173e518c43f839d2b3230b203ec1310b9e18940f488312a2e024cbf3980903264f8423081b302120fd420f95532fba01f45eb97af182960263eb81312fde5c9c03e944318855fbe098944318a95f9e5c080791d5501f6238807d1e155e6e2e7862503d25e6ca0593e108b6118c08483f510625fa4616579b83d25fdc4188462a8b32b041d2979b07620dfc21981b90432581c0988b9b17e60c1c03b85490182057ca2c80f8af8b010ca52559bab36106c1ad54418fee259c99793bf2882521abddd5a10c315e7e365807729155a16b428344af3710cc0dc82190a925e6c1738bf30e5202dc06080f710ca219c9df88fb2aae5032bcdcac1086606e410c979f0eae1fb4bf387570e661ca4bf780b706020e2c7cd8c2b034a5e6aa30c09d01a50e96a3087b72c960e92aebc65f0cc2207a1d2c3a5086606e410c94610f6e2b042e7812d2f364cfc615937d1955557e02381b4874b0e94a3087b72abe114cbe2555f886606e410c83a528c2316cc0484570892575c5f953e58c4e162499f97bb2abd222e0608bb6874b10cc0dc82190eae51843db83a5301211542a4910b301a158a1d2cac10262173c21981b90432189cc05837f0a924f941d28c2b26fa32ac2e994831116603e4298bf2a7cb1d5c3f68b9b0d960c1c03b93e5217a42ec2698e9cb01b04b499f580ba8c260263db97c58c4e04b49c35461af8a5182c03c6c92fd560165618bf702624b52035c21f044201ac35e58038ba24fbca62857eb00304b40d657ff81865b42bfec4cb14fe1222be2c12d2f895fee0d18618aff31ca418080b71f355fde561979d18bd51860969460afeb10742565461af3e5e6c560946118555fce20e841b175913ee27d85e709fd5fc620a841b18015fbe394830124aa436c22c91feaf3f5e7c56057ed8b4616941bd57eb85ea12b2bf4c38b02b95f9e4198462a8ef1324a3b57e58eae1ccabf1c75710655f8614e90aaafbf030417a80f6acaf3aacb2b90c4afbb3aac0ae807918215f6e03c807716f5563e20f940b0646563a59fc5a50b460decb808b3eafb31eb440f57d78932021426d57d581861422be9c05d0119417e82f90daafa3197c33687d2a0bf417c0ab8ea8af9f1a7cbad577d84f25df414057cdac824f82be5c03b29495f2634e804709195f1e0989582af8b17440f48627035a06c4b1c8191017155a62e781310fee55a40e157c3855245babe0c627067a5deabdfc59f0c315ef619b91b8af771a5c34c8588af7317042e58ca0af6f138c29687452d3e209abdac745018a5892bd9c49909b90d762e9965c84330864af4835caf631edca5d576f8a5a596a1aecac106ba086408485cf0716106c0ae421993ce0d74bd882190b8e1f5c30f8635123e4cbc53d85472edd529605080b884334ad448f93bf2f6608642bac7d72ee610745d74219832604c42e38109256a248c43f815b00e251941c9837f12421b6c48f93bf0c3e107c096832307d2204c3eb8823083a2d34185832307ca07ec10c89d91a6215d43db834484330c8c1f281fb06ea08644e593051a625292bd9c131256a247c9df87d72ee652ccbca57b195825e7c615819302620c8c20f83e910261f5c96a8bf2af0b105420e8bb686bb0d74bc28b36af4f102c5735785af0a0d74560838b0b9e04e43ec841b2b3656641af891d10fe5e9c3d4815f076208f45cd57afab362572bd6c6272ef74cfcbbd57aba65e214abd4c6970fa556664459598af4f0e2c3ec891d117a4b241ad87b706320d1abd2d1d323620aa489a57a3889243b2bc2c35d2f0a2cdabd0c6270c315e161ae978515065e6c54687d71286030453a578586ba5e14615579faf3a316abc2d7852f3b04c4a595785af36) (q (ReplayFast.packedGroup 6 0x4154441d04f0c8a3fea43ec54901865e0a43cc4ff270a21f41c58c0f0fda176431296e107260dfc4a68c8506461f5c6478b750ab21be443c87b70fe20d1c1a281a5040a577405b8c7f0a623f3a43cc6210bb204c42e7888310f20424038947091070c8c2ec8625032606d41a397c909aa169c441494d826215a4441c1b90fae2f3496a88132fd121f627f9385129a32142b285d90262173c43e87d7191e303c2ac9599123a21fc83a859a90fb1764642862110fa1564647487d8fae159409885cf11061edc94e81092c8e21ec43e885912261b6c4b8848f0aee524c3fc529d864604c41a3839f16ea5e7ca3148838aca173c44187f7091e55ca83ac48f0ff2057c361944c929b592c3db8131179a107406087d725aa17dcab448f3825a04ac2b485d929365d640a789730e9602744a644ffa70a064cbee862511e613fa488c0c105ea243643280f691e723cc0848c8518da01e448648f38fda1d5c41a8193036a554c4798c8518da0dfc3f6929d08e254e483a974102ae3c2a479c1312916517463644ff98da4e140c986252fba13fc1bf838b122204240da80b102ae321431085cf08e2303c2a1832311e60d0c63f81ff29da323c2ab8eb6922304c42e78c6d190a1884afa891110b24ff227fd38503265f7409885cf09fe0424636964710fa1b6cbf544ff83265f7409885cf0c4a06d4058955318da323c64284710a8601e4310815f11e621f44408c7f11f621ac2ab84ff01f60ac493057dd825a5f72bf5d63f1909137e1cf84deafd3064c31286292fcf5eec678548ba9163192beec6252fb9522e36480790fae522abeec1b52f5f1744b1c9802af3f21ec393841d17995e6e05b8fdcaf0f0bf4ba952bd8fae4af2bc1c73d2c4a24244838891130206ec2fb94f6abbb154c24a85d92bba4e32a4cc6990d1e1352441c5cf0fee25a44b786db11060804a4c815ea8bb1524238945cadd30e4409896e8ade70c245fb56b7861232ba9c2d6b7072204c42e7979d0fae1024ba987272882259c43d88f90f6e1fe49c296472c961b0c0388c550c4215cc075807901e24bb4621938d189d5ba63ec840106425b4646c8442a8830e442e787d708125102b5bc131296630eab44c0bb0e724b922c9c4e3018614c4ba681bb0b2617e444455e7852a456a443d5e71581212e4258873021d0c1618286cb110d34de27196dc86430e4448e887f117a1ea49648d37270a0d6c1af87a301fe0c825f7c2ff05d22fba190c321269e15e2b26c12d20652cfe3008b3eabcf48041c881312bcd58761c881311c29579e70a8bf2aaa30d2c34b9380a8b35424b124cf187da33c41f5540b8c2a06d2900c059191540ce3e8933c9fe710142008bac9c2f213c4514e1585e24932393d32f277e1c9a6f9c41d178d2cfe30b81b493cf279c20283fb176d279e61b8411178d01f6a628b3f0b0501663f6807d03ca016431285dd0c9250d408f83b3282a5a940bf93c72d5e00ec0a196f301225ba42658347068636240fb869f25e619cc3e94915844e126c35d852691db1af411248bf8cd619cc3f5971a910b19cc337846d1c291bf6331866b0df90e96335846b0cde11b46f9405980fa079421983a500b2047c1d996af08c6335c44289e70a9222fcb938cab0ac65e0a45fc1e52ac60c42442d41500760ecc0f2830b173602e45f98013013a030404890330bc20e24a008c2a8d8f02749af80d280b301f408f96af282a00ec03883b3074a335c2e08565145e28cc0f287ed10661f5c70b834706960c64a058b9b110a0fd42278ff30f761ee49008c2b02720e241ad88bf117622f49c988ed12ce25fc3fc94e9104e1b3c36385f7102e24540e180590a0a124a900cb9b023e5abca0a8cd703ca50042f08bf32e4e32acb7c80c105de11c48114ff387ea0ecc0f2945929d2206462d958f18562fcc1c482ef2401221608f96af282a00ec0f283b32aa222147f9540b81621884ab18cab017211c42a1809d014623cc667901d0b4216d4b44501d8a4e1dec2904e178fda20cc03e811f2d5e50541d983a519ae07940dc87b728162e6c70b83f5089e5164a74881918b6107c5f98c2b01820bbc1c4901d291b027447f54598c4217044be897f0db62474100948d08e230acbc38caa9c2f0ecc08f81e5110a385c22d540b823e5abc05883b30c4217040f2830b2ac6116c655854307ea11c410093979216243c9df88fd29d24df62f984f8a5df006c05c51fb84ce5f3a87fc47118813fce22d830b0172081c009801b0cba1984111832f028a0df270bd415023e5abc01d81e506165f3c05c93810686004c00d866101225e1c19748ff80ba034a442c1e502f65abcbe597cc874b01f40f281212c9a189c70b85d71b1222141d2807c910b04acb6393b10766522497796e903ee5ada1d2c1e52ded057603d8a5e80fb0e94a2c815d00fa18940f488852cce2ad42a480c32da2107453d4885874a51640ae8abd00fa1d5c0f487ed154e1b242389727110a1c0c87f4885874a51640ae807d154e1b2455e81e908e218841d8888505ce23fa442caa70d92150422d83f52fd629ea0aec07d03d205743ab87330e52444a0aec15d00fa18940f484551fe647ec2ec96670c9214a444283931722030cb68841d1699221609894b30fae173c44251fb8eae1fb4b9387030fae47ec9cb8b810d960e4c86c51fb972e0e4c8fd4ff3889e) (ReplayFast.packedGroup 6 0x47c05f8d8927de5bdc09584cb02f6544c0c880b9035902fe44380bd286a02cc2598059110e02f40f38d050bba189432480b3286a5a9405f8305110e02f4a1a80b3061205fa259c38518490c1666d81b90f2610ac6128401271242dc1db8303297e2d7a05fc887017a50d40598c25070a02f444381e72a2e558c44380bd03ce1894b5280b3017d05fe6528c250b961b243ec84b2817f2e5c62a830519b502ce44380bd0bba18940f386491a0a054c02c87ed017e50d4b52888b106a1f5c2ab817f121e27b46188c3513d602ca487c18b1032208c4be96dd09c631fa0bfc41b2e7902fe05e8887286a079c31296a5023e177405f837f02fe04bc1c287d72886301205fc0bd110e50d402c81b903ce1894b52842b023e17743248d050fda20d429481530f1a1e4c3bd8787121e04e420487d7017e52fc82e90f321ee43d4acd89f713e61a9438480ff2da5243e20490d3216e0edc1818b569117221c05e81e70c4a177402c87ed2dc1212e20496ea88eb138ca4544678c4a079cb5240bf88020e143ec85c10c4250b409c87d90b8218843fb896712d24cbc45d86db08ce070205ecb6116a648044438475017a1edca0f97b9017e150c61383850fe23004610847112851c162388c20817f3104a5f8c12817b11d43eb805916c2279c5a99201110e054c05e8c2706fe0e144258c01025e510a05ed7b90e0a52fc05e80bf18411c16bdc8c41017e314223ac7d716c22d4c4438145184e0dfc4258475121e150c613888716a605141bf884b0e0a1fc4bdc920100b22d844f38471128602dc17e888b2e91250e3eb8db9288625fc2cb9572921f221c5a98145184e0dfc42587050f6e480402c8b6113ce31040c58819023e0d1c18c952890970484b444705a4021f5c02c8b6113ce2d4c44381532f7202f405f847598a2250c0608be6817f150c3eb862108e20804485890f11fa4cbc9df97470e0a037c41184b50bee165c0de40bdaf721f5c5098c41142a32846dc8943288618844be80bf017a04d436d82012c0a11d44254c27a4022d84ac582fd24062eda47ec90b121e4efc47e937d10452d865b08c272401315e6c496990c4e0484aaf4b61a4022d841c7837f110e05140c98b5300b21fb408f8323285e5a241a181f70d3e2e6c10188372fa21f4c33486730fce4c1c1bd94a504aa4d8c12882fd183b3e8477380df20552d8644397e92402102417e96ea96a748044438ff316c22d4c90082fd24065d4c09c8c0096c3221c60e87b700b23fcc4f3920118ae0dfc1c7811f28c60d1c5b0831903162064a94c3f107a9315e7f992012f3e0c0c9018c5a983b01647f989e72402221ca948c1d16a70dfc1c7838516a6300404594b3023e04bc97b4c1d8bc23074ab096eb0b22163418483032622315c5b08c4b01165972b75c7d72ea6164447b4ff3a4025fbc613cc272fd630aa613c385185530767f987d70bc25bac61387f70116597460e57ef910e54a4bf4c7b7285f047ca175529a40254a41c7979f910e047cbf75529a402221c3eb84092b1654a45f3812128c65e7c2c897e8af3f5e7c47b55298fae1704310952911ee042418197efa8c62e6abf5c2fd02725d4a988c0c309c64c42bf4d79f2ea5309e7f987d70fee23dc48e83092b32309a60ec91d12ce5664ba380c318395baeb75838f070a2d4ab75cff30fae1fdc47b891d2b325baabeec2f12f3f0c0c5a4446786be0d6c0618466ad9b030420e9746ad13189c2eb96992beb29fc0c054938d321212a31c14501160eac97b5317832606d297ec12114e305141d08180910f01642568886816b030405a44b388024c5a09bc5cb0c4211c410087f1096502d60618a70816718842e085650a62138c248847128e2240c48288fb0db6166c27c95f5026a04dc05a80b3109523ce3eb93bf2e8e5a244134879950e04e470a8a7a895b524c27f887915860c2431287ed106a1f5c20488f3156a12b4819c5d90aa6191a256c549154e1b242568a7a91e7152406196cc90f3524c27f979f06fe0e141c78a8714ca06e431287d7081223cc55e92fd156a030c29889431522064c43c8aa7283a156455a8a7b01b20bc43a290250efa413a43cc0c32e8e23e447885310c421704248847110f212d40759032a5fb2af431294631522064c19192fd154e29ec20482f1018221e297ec5d925f921e6ba3890b0c4217042a195f510f25d22a31c7d72fb923ce20487d70c4a04b44798ab5018614c44a18a91032606d40588a7b05e25d22479c99f03725f7454888f328c55f764a180c114f55e7ea4984ff2eb15e1e2f585e9037e5e0e96994e8aac31f5c6dc944312fe1644ab0575994f6562e20482f10182110cba388d4a6230704a84948a91ef23dc3fb52fd8df2344caee92fd0d3a0d12976c72109d940ce29892ec91e704b41919777025a18940c981b52c961f242ec90330ad218a447985b70fd24c44abad3050c314936178838502724932ab9c8f5096555a617e8440aa7311bc965549389fe2a72a45c5310a1151c62a184e32ae9518e0c997dca8bb1f5c4a1544d8ba24fba9c2c59527294d2e2ec84950aa6135a988c4e7262219da27fc4ff25ab0e440989786a53b11ac9a5494d8a8603ea43ec2fd01f521e6084958a89ff13fc43c87570bb204c431287ed106a191c294855310fa253283ac86501f125363ab81b917861d4406c873f0182))))) (q (q (q (ReplayFast.packedGroup 6 0x14b49c241358b8e04d2926c59d0b3e5eea5fdc6b90fd5221e375947e8e074cbc47d9586826f086409b862f03725c0a176c41117f504de10c862f037204dc0f6417f871e0bb209bd4750e0604dc06082f10b8e05fc270c61f0a8e18d4495886d2ed505fe17884050b8e213cb66946b123e2e2c31c94630a9a326a09bcbdf0c3e04dc9e48bbc826f171c5ef861f0c6a24ac46f892311ea248436d88fb123e4efc2a38703074221d4a1797910f6e0fd43eb882302fe221c2fb8813169a4fdc270946317da04dc5eb4c318c3e534c61847038b8e1c0c9268c1b0c3e18d4b66891e8e071c0c2e38baf027215161c28544a8eb171ca3a891f2d9a2f32613c2ef01f1159e18c856689c3064c2b486271b12309c30c846f01621382a3fc6df0ced51d631a861f18ed512e9618c5485d30fc4174542d8ad656e2a04c2a323610ba61748440a80b0bf407b53ef82d609fa9f5d5b706854f9e1d08342977f03045df538fa4f6474414d9210a71307f4bbb537d85fe110a9b6c5510c7129f61c88a7ca1af21cc47342018c3a080261ac56f0ada0cba447c3f12ad115164938c34843318bc0dc843303ca15143ab8219156215140f2875702621f5c2e3888f0c5e10cc0dc821917bd2ab637c84d494ef14ec0618901265e17dc2f995328e4f492c92a82a5238515160f285c70a8a1c9c53b80c1083a5b3448f97870c691c9e2a281310fae171c4478bf68aeb153403c944a85cb0bd4060841d0e7e0b922a2c5450e4e07943f685752bd22a1a2bac62f083e0c8c1ce883307ca0dd4ac6845d0aa22104084812d068a5ec455e45458aa2171c31c891f277e1514af485748a8b1c9c0c981e50b8e1fb4317841f064653341ce883307d20f941ba94452b1a117440d8841021204b41a287b70fa61a7434881310c5e1514491887f02b601c426d854b29765e62393c5c703ca1c9c5568639123e4efc86b4727a5721c9c48f5331816e03ea393d32f2a4a5e5439350d7a1ae2a4298cc6d508f24b864728938a403030ca9850fb8c4e309a879c3012e25052608d81488edf0c043b750d5825a4f9a618c18b1861434e446932f120e247cb2f8508a19f18acb538ff2a1975eac48f4ca18a76187c319891f265e24046504ff38cee4c14a044db58bd618ca650c4e31883030ca994c33911a4cbc483891f2cc130c606094f4984f04b498b45458c7215145588cb90c3a10fa4dec9bd12f9050e2d5814328092e5e39e952b27292a0e02584d694ff187cbdb4a158742047c0bd49f38d9651d24dec8cb07ad26ee0c99768933b0a84850496792ce43724ccc38507222a0a1e9c04b07a5259e862843b21d904d64b3813512dd25ae46988a4921f01645c248f3aaca237245bc7d7116e1fe42f49566916f1f5ca3f484f8b8e213a43cc13908020702427c8d511ba04d69df93e302690bb6176844290971f5ca4f8db8902f08d4b7a4815886a10e485a47439cca437a32dc1fd03f60f922c0c4910a5612d2256c6990d2e160223bc909112206ea182c7d7083a5dca17bc11f2d5d040609892dd03750326034936c818f52cc61940bf80ba008a043c0c9017e27cc0438305017e21e406440bf819218bc04380c7086606e42158101076e4e2405f4101810e0c1461894bf2f3a2a1a064c0c9010f021ca1a80c7010e0e7c21987ed106e040417e90c50646047ca17834302f647ec0d641bd85b60a1a080c4090fda10cc41b8a1521f5021e0438391020210cc2568ab08203021c1c8840908661fb441b8ac121f629fc53d8101123e0304ba34101a5865a1c55e4087810e0bf4ba981312eb1021e063839f2912021caf0848721aa562c4878bd708e22fb2063c0c71882040406381bd16ae52fc5b289f3018e2d5c21987ed03720f0c2179388837b040406384090fae0c0c22197532632235409c86cf277e305441388f3183e1d145d740bf817e306a09ad60b29d1040606380c9886606e420487ed106e309a063c2f7071e0e44532943505ee0e3c1c88a6529122e5c2e089bd13760d3420487d708661fb441b8b9b2586187448f892112d64cbc9df97470db62d94a748827064617dc40b8815219e2d340de8101018e03243a18135116e22e442796d3108a11dc10042f785ee10243eb84330fda110c901975310964c6446a88dd0b2204c409a867d277e5d1c9f194e9104e17a440b88150c6a196c1d090dd286a20da32dc6a50e7202ec1a68ac114ca2a444cc899d0d961b3c191865b15862a9c426855925ca0c6c86585031569040618d810106390bde17482f7169931061c7838516ad048e17896f2810f021c091817a93d717fc97048798e0627ac08488790b9e519443f88d9186b0bf42214c31980a2a4409c8e1505fa5ba2613c42f21f5308602280a11b6a0a3a5b0c8d528352d7e99880f896a7030c5f24a7f886628560dc842c9427153407d49f78c4e59e24f9c6252d4927b60c58d8a93d718949f049e780ce034a027c48114fe58e4b28804e92d314acaa549438b8e10243eb8131271e33b448f93eb287d243eac58bde91171534a9b48878b8e57ca381c40508022eba259c2730e050c161c28391150d05fe1c780bd8606110a059c52d2979016644380bd0166079c05f80592dee177409081e71b12189432493ef0d3a5ff40be814302f611a4095951314164bca059c0590166321405fc887017a177431281e70c92) (ReplayFast.packedGroup 6 0x5bde0f396f6991b323417a8bca97eb0bc45fa582398e62c44c10c05919192dc617e82f906022dc290ccf4301be3a7290ac66d065d2ec690a92190eb2485a288c2a7224510365d88adf081a2e921acc3cd05a20d645d14143827e050a276c71b0a2213b2c0fc793062560760c983df2f754ef621293bcab4b189498752c79056341289cd139258e49ac3ac926ca27349bc93a876524f1449e89396192b4a4682893d13922aa0a6c8935781828a0ecca00941505ee168cbc0581bacfe50a296ec0770b864b74ba25819823e0bdca0a91fb0685605e0cb81ceb02b00341975813a5021fc493b5811848608e488e580d8e92556ac05c1c901b160263b0843b0da60e6cc02c8c5127905de014867d095e15cc23d92e10dad059e0bb81670b7105c60b8803d04e25f4abfbc2cb0e8d58be0f1962ea9f31d1406294f910414e5648093bf272a165441054cd83c61894bfb4d25883e0ed49a287e5064653349ff880f0f9a064c35b8d24b00710840ed845eafff0974b8b561f9062587abfec38b281d5fde0d893012c4304a4b1043d59032062c20a83d4afeb1d14271969f2d595fbe4798440810f079c04357eb83ba4eb2036c06d04455fa62ed97e18c4a077432557db8ada16e2becc5dd29815f560a093d1823e0eec9e857b9826e021aa08c5c7282236e2bdbc42503a15ec621481d0823b1f5c1c8811caf5749f48ad947b8542474a962d47b1b62247a732c5ab0b3a4b1240ac7cd0d1e20223a1c7431cca2054868579f8d6e215244ec68911390576bed815d153d5e66349848aaf2b13bc2558478913b15cc9a3889d0f855e4685190df078e0f348505787afc2439a851c3c70796428a9aec009040d42669ae81ee9fd33fa486090991ff53fa67f482cf05c2423a7f4cfed05963fa2bbbc01300160242bbac0e31e855dae8628fff01c23d3ab3fc01300160232b35d66b2cfe0aec1528f52aed31e8c18f468b8d1600d40f753918d0207ba94ac35127214a2611681eea1ef4a2487b8645252957ee1c195faaecf176432354178b9a505aaf6c8312bd95d6648f93bf279d06560ca81cead7706340eb52018ae211c4b938ea4921b030c900890c83d707acb5d4b61881254c45b048b381fe15cc3d1811111661f02087c0ff021d54beb81952f0ac55d2677f84af24d15d1e00f801101715cf600e800f01715c4e34e9522ae07177c2ed8562a55f005400d80d6972f1d843b392ae8a5f14bc5cb5673ace603da9c8c84911625b2432a831e8feb4e443fa56f39cbe38743f88e6c8ec71d8c916875f24511d8e3b18761254958860d29620addb19fc2bc847911ca227ab75c27102e60232b74c68d112a07baab9d081052a4282a95c00b01ad1646ab9952a897316442cb84b8adc301ec2a18050809f174c0274d31883e34c2b69c2332dd95b3638f8290ad8f18b40c6942cad4b5a249e08db8ad3b16644bc56898b8e18e2b3cc901277e142a3fbc5cf07221fdab3ac18d260254740e75385a77e24043a29385104159862ed965f8c4a191ab2ec7170e260faab28c51f0a461274069563fa66a004c111560580ae0b241085149a26e452411b911aaba706340e95573aae6574c15482ab1f6d574eab98f9b056a5a72ab9c2b705720ab47c8552baae654ac7aa82bb2d3954ae158952aaae745047b082af22a9545e3ef835eaa0b1c7c1465419880e574a9ebc3ff27ad4f362a393cd10a5142e286850b0b2a54120e1d419104625fc4c1859b272617c40e154198bee17bc06d81c290530774a8b45f58e8a101c17897668643247c9df8db91256237c45d892307221f5c099840306be209c22182cb064111de29d9201123e55cc23b41c1838206fc2cb85990bea17dc2879419105130ceaa58c331b6b247c6da55f38c4a07a432555e183ba4b02129c36504a556e6013867b09ea566e257847884a7094c10f4da3877a368a9f5d3eb068d55862049560ab1b237c447547b83162064a3d8638aac34efc99795609b6b07040df85911b694806480932f240130ce4468c33120e163428644778c6e18e42f38476aa13522448f9508a907005c00e80d28a37185428d42018b7a08029fbc5bf2c7d4bfe2f096c69e270dbc1ec8f1325fe0a429bac38b290534c60fb8d308bdb14dc2f650d384da4dd26c5c4150316030c29d8d8b27ee434aab2c5c50a9a030cab25531883a54c2a21c5910b1e510aa83c5a12a0d36c60c593bf265e20646d8558bafb2207cac3c7b3068d557e06180c117c554c699797752a615426061853b2abe18e42f585e70b1a06fca8497d488ef164423b55738bd618da23bc0c308ee142aab5c11f262d55a6184956aaacf540ca8955658922434aab0c1bf038217dc973555f8a7618dca44891eaaab4b0c48f954b8a765222196c32d1a1554ce37b880e92f325e446a4da9a65e4efc41288270bee36a2a98d3bf265e107497395b0aa570acc7ac55298fc6203aa89c91f0c6d53d62a883012cea4ae2140c6f705013cb679680eb2049534e6768c2ea97b01e45bf54bb8702110a466c8270b2a2332865d0cb2b5925761c3895ca94f187466e548780ee529aa1fc5eb290d33b62e4813108361f7cadf8ced0bd650faa59d5551305529e1c3815ea93f1074b56548b8032007c23580d30a415226480932f018651fe0e081bf0b2e529aa3ac41d287951ae09881c0a8c720b41da845ca70b)) (q (ReplayFast.packedGroup 6 0x2272341d0eb0fe20244049805f00c24f44a0f909304762e5223ec2a52f9e43ac02282070cba5d74872833b066a4344863847d094212bc750811f012511f63d187f1054a0a6c85a86850d063a8423e87c10eae0c5c3de90ed089e256c86f88b12ddd1f0636c823b2e3e424a23ec7a30d0a119438581f3126e22c448b96ef0d4a437c874847d21d91a0e3f88685005a093c34184790e521ef449a86d88d07239c42b87bc80072674391907b3102128434190a50006427c7a090a10562426c13287c10676415a001c723133a41ecc4084a10d064294342892d26a642b47a080452eba081c854865d0fe21f0482b8335213a1e8c3de895b12c6212445888e926924234aa18479000600b4bb48e9b069a5ce2aa1c723133a41ecc4084a10d064294342892d26a642b47a0975d21521fc402287c120ae0cd484e87a30f7a215c49e87290db2093c05c8e9b023e59fa3e0d75d215200dc3e053538d3e081c0228f40925b1a0c85298810942267483d822921420ac484d826704a23a6c846802d00aa621c4ce907b21420ac484d82692152094484686a90d0642941338e9b045224b48565347806e4d1a341c99d20f61a843418e9b1bbe620a341d353213e267483d9339045262042508683215a0d0419b9057214242740148157056203fc84d8251211a0154b865353933a41ec99c826531051a0e4ce907b26721a0c846825131051a0e341899d20f64ce4114988109420154aa190570052055c03f886112364284158909b04d242a43f89352a52b03fc94a55438d06267483d9339045262042508335214242741588351213609a485487f10d52550ca585881933a41ecc4084a321496216424895ab103620c4ce907b310a09a48548251211a1aa4c408e9b00aa099484f8229005a12bc49690ad310f0d0419b9057213a055c07f970d80fe4a5442d492d895e19ec3f881770dae415c49c8335125a5c3484e5885933a41ec391988521525d747a05885b1023a6c4ce907b2672429425798850676427c1278b80b10b620474d899d20f64ce485284af005a1c8c82b8f410f834ce485286852f9e42b42b9934711ce215c3e187c10fe21e8c84f833121396206c409883a1360ac48505881933a41ec01f872304ce3d04c3fd777017161f6138830c82d3017c0b4808cad33132cb4c808ea80f0974a0350d780fe217443088e5123611e439486d49e83435c7a38f41054a3d32c3dd07b21120a94840533f808e122499f848caf0f5e1c4cec2b7133961e63c2937aadd35ba449c4ddf807e377ac3bc0412af960b6c16907b056a4282c16c2a3053e4202b14c6d72c5201faab9c33b0359550eb6186d6a22f09944045111825a5eb2887d1112a86443286bd0d721560a8c87350d785760a9c85050c3a22e443c3f890dc9ae735cc860d0c121860abc14c90a0a1873d1c14b8f40a18335cc84d8f43054642d26bdc66d0e6935ce6b98d7b305a0a5cab95059a1ae04527f5c4a1011d35ee6b9909b20f60aa48504d73b0ea1ccc6b98045017202747f5909b30ea03a48538787215d35ce02280b930ea1a6c82c81ab1af60a5c6b98d71218135ee34d8d791af6430695990b98e261cd282cc1f3008a02e404e8191012e61d4b7382290d361ccc39a87570e0e1c4482c83370362189cbe497d10fda1bdc85c84652182416c7f890e9218e439401b80ff0cfe1a943698937109220fcb6c80532126095475050c1852e3fb486090b1217a0b6c1e5867f0d4a0a1c369893b11514166c3a869b008a02e439a87110e665eb4a9d9059217342e414b90e0a0b30274c3b9059052e416c7f890c706624344875857305fa03940748ea121c65d043c3981308c6202464150599fda416486090c305b615cc5f65877b0ee416445a90c2b0ef0a5c82d90eb116b1a2445a5875b0ea61dc855829721cd61de158829b214161d684d90bf054a42d245ac573006e03fc45a54bb860652eac39c3e719e161c61388092b0df01e41c8854f0d92110c46c88f510fe12e625c9416b0db4ce42c3586b881236a2b4cd699090d5f660f397d88a1722444c2888d120e030c39e850ab0d3611c969940ca75325f4444881925ce4ea2a3fc903111251faac4c5df0fca0eb4ac45867a11e41f41178e9cb0cb163c0af58638ba6024ac30c39124050c96192808f007606bac2fd4c90b716176a9888652b4d0f062f183c0a99f1d14a67585b90322092c2cc53b0e8a53e441385e92d3d0f061e08182abb7171c3eb85f30bce576a9fcc62702424fe2c2bc2f1070a213c2215855a61a614e00c801f01ad61466f48de706a236b2c27c7d728315646ac89662b09b515c0ac584b860603e2c24c5e307760602c23c0c1037f10740df5845ace618da53fc40714fd284e03c8a12b0870764bea584187fa223aac6c3fd1b7256344c2575382620e44ba9583f825a4cf2b68c87f2da160f61c692dcb07736c446a888eb07320d468258378bbe526abfac61f0a5a5fd2a66c18d084253323a8c5170ea12b2e209841d159560d6b209644b06707f40fc8374ab3719fcacd46558caa084ac18c1d9261960be10896c30da54776204813126213b4e8ee84af1da5457e257915eb05b426c85a829d20f960ae09b8058b05349fc8e982d523254bc604592f0b013092cc0442e987f20ba2a40d4810c6952463659490b04f0ee4abf578183ca5e02c12c01d01ad) (q (ReplayFast.packedGroup 6 0xefc33786730cd6198c0a287e52c2e0df24e9c3bf0bc6289c335801907ea274c0ef845113e605146a487e527fe088c1bd833719cd27ce0088021003e006461689a30a7a54224e9c3f5144e00443378021003e19ac00c89d3185a14f4a8489a306b61d3406b873d018a3fea4e9c3bf0cd600640a28d490fca4e6c111837b066a339a4c9c3fb0e75254e271818b13265b7444489ec8e774e9c50745938262164a1fdc953133e1cec1fd86291a9227a239dc9f3297e274a1fdc3fb12a626544f989d30e7639224f9c3fb12a60f144f98995175718b4539c56b0c4a22160c6888493a7289c1fd89ad12a6261c96389af0032007c00880210c5235244d183f708660f14337866b2fb214a43a6842b0e7a43da1fdca7313660fec51392c50a72274c51c4a738c5a254c1e2866f0ce6267c40f8d4913d251f44c193e314e6186cb634a73944e14ec31b49f38c5a10cc1e28d492f61275e0a6985493a7289c29985291afe28724e5c5591afd27263ea976c92a7289c1e2866f0ce6254c40c83fd1366207cb638625146a288cbfa89d892ff04ccab8947c92fb1584a724953a7be4cbc48f858512a628d49618a2892a7289c2ed86290b0a4f7c448898507f606e40a98819104a254c39e935314520fec0988a392a6660f44df49538faa0ff441148ef81be3bfa45ec6290c4a064ca16487581ae4c323ddc983272656c23dcc14130a91cee43a8d488e4b07a4980963726191c3e06b98308d8b5e1cc3d45c18fca18b40a6971a8a5f183c30485b889cb59cc319449382625452211c67d095e4d1a1e7c1c911fd0d6e0ed805a824f0124103405b9846254c5fb842108460fd402d8bbd175e2fb440c87df0b7a57fa02dc05b17e5045e9e092b880b7254c21183f521d2045c4e489cb0fae2f7c4eb89d317ee2ebca75897f123a049c5f685c113e62d341d8805b14f60504978405ba9d625fc48e85c113e6159445e898112fa2064099838b25921ea4a8b835b0b361eec3dc86c500b6084444f88a311de1c9424984e50e761c3c1e796dc824f0fd487489c912a6272c2ec8bf729d625fc2118baf17be1f5c39b96650c46154c2258be5024e14bc53d859726e9049e0a0812693972f5c08bc423175e254c5fb90e928fa25fc48e87df022e5ff44e4d3a717f1045e874947d12fe24744be86db0fbe045c4e5940f06fe29ec0a089c92d55272e53d814117f234fc4e4c10927ee2f7a08bcc2321d2254c2118be91756272c4e4943b022e29caa1dc7df28fa25fc48e97fd274e2faa738c0e11ce14d7e312864c96870024a95495392a6078e0f188310c4a5f842d28730835f02749af96368097554c02581ae8a13124423884e30b0251bc2844a6d94da295403c8b4294db01dc03d8a6c92a7076c4a990e8a7e704cc1c5964727e6598a093c1272875427e40c94e92782598a4a9d09f17e6108c5fc8baf12a618746118beca13f2fcc84f90e988422ef284fd7d50842108c1fa882d1b460ed45d78b4d14f61f7c09990e900ee0e1c43d8e9f21a222ecb3f835b05160f2c84f5403a8ce500a0f8c1f10d5a2112b97d1932e5e49fa179c2f3286125a64c0890712d1620e0999882b10f072481554578886515ca0b588380f217341c196d1ada2057aa27c30908062334a2756c38262540c1c196c2b10308b48fe586b88e2488aa99c7e5075a54cabb4c7e50dee0eb44075761829a0774986570d87225d82b77c40329755bb63ef8a7ea76f61ac9db56c58bba20c4af956c390f6505ab41c4032a060e0ca2755338bb620aca9956758a7a59d2466d3bf12021cf429e88ccaceb10242855649828260c2285c73d0a16030c0e0558f86264312a18d431104953763dd87b929b9560e1ce958e8bdb17b42cd85f12b054ff62e693fcab771734a90559b89224772a8fc0c30a6e1244098951f282d559602594db02f554562e680792a2921e63ec8879027217b21f7c69d2b7506160c283eeaa87051419c837aa12b425412290789b6b030cab2954b1b6954ee18595492afe1bdc3f183412ef92576099895ca90f3b6c75f822b1d613426b41832f069600346844d6f9ade0d129e6c61f279951a6016959aa6a7006401081512e35143603c8491018a14dc07c94690a194d268c1824122f14c56c088ec0a5c3047c9c450eba2f6407c16991a08097012c24350e98b9242b60999486a127076c230508d8aaa556a82dc6910fa619a43804731831a4c04b3a80430361040603b818b02011b4633f84a90ebe11e497086d083971c443ba8730814b072c0529057aca203624cec5210ea91a4e349952280072674001872330f511f6354823b00ae0b4cc17400388fa000c15287231e82027c870496382ae00a403f409f808a54ec05c894b0c4e027c0d8495b8b720db447649198d52246249ac6a50daa24dc42482d50af124b6354823d12331b54b619332922f011c1bb48b383e6026c029883e913b1a14459485792321d1a3e0c79310791a0e11e868288fb000c14d82a5133a1c8cc3d8f41216a011423e822904ce09a41288ea121ca424c34182d32a3a3fc2341c6a9095e00b434296ed0af21ca4b62447d8e462674c3d8f41008a000c152829b216a5d74be790e521d611f482d868321a20cc486380ff21a200dc2b9868521da11543e093472c92239a3e0c4a9262a438a341d0eb0ae61fc43de84a1095e1a0c75047bd806e) (ReplayFast.packedGroup 6 0x164e495886d01e914ce2998593131114ce5078989144e19bc339866b0cc6288c29989e92dda27524c4c05b13f11bf600f80190df9261e0a0870f803e006438748bf85e222161ff93dc8b27007c00c842103b6164a43ac0cb0e8a10746194725803e00640a081d90e1f035c9bf46fd8842164e06b96308b171cf43ef8820837f032c0df45618f12442a29cc077309514ce00f8019071f035ca23405b80b627ba08bc13125b9016e02d81170fae5db44cf4117822e016c0dc838f144e19bc00f866b003203543a680c303ca375c7fd41d581863ff208bc38f00b6062c513841519fe5b1451a405b9366045c1c78a27003e00649e581db03aa035cae9805b103227a451a8a23081e5fd21dfd1c9234e0aa489641d5871e0064312883103aa5f8208bc3c50ad6045c3148625110a26ca0eac5a50e49045e51383bf135a26bc29c8117134207544c3968907261b2c2e38923123a1f5c3fc41d58a7211a46c489ab2b5a24944a8873d2921045e1df81d5022e261a0eaca27077e26b44d78539071e07540f2956313521bf42b086c92209045e51383bf135a26bc40c873d022e53da1dfc38f03b6007c00c870f0cde18b41c781db2796162c0ea85330cd6006411283bf117e1d3402d81cd088e3fa2299c533071d162e1c783b10a674f2c1e280210ce60cbc00f801901ae076c9e58a272ba60fd402d858b0a7614ca2c5c58b13c514ce3eb95db30b10efe1c781db003e006443a438f93de262451389b5077e0e3c4f785331312164c2ec899313ae26bc1849203072250044c349938b260e3c4f7898903ba079c4d78997130d164e1df8593071e27bc4c48a2b135a0c244eb81d930c226521dfc9ef1312289c4da838f13de26240088021003e00644c98c2d13460efc4c58997861261824c9c593071e27bc4c48385139a26bc515818d0c4a07741df89970b9e04cc4c993b8939b26244f78385289e289a4dcc38508850e3e1c78593931227bc513853b2d490e3e4f78989071e14cc2c989950722289c3eb898f8bea27321c7c9ef0a662624b508d9113720e3c18192028b2711a4008846b003217642c98559131d27be0ea8a3a93db26b44e9c059143d27461c19416936b36e44c1939313d914ce4da85328a0f14ac2488506936b075451d86250ce60f14337881f2d8e18bc0088021003e00645118059136121d62d288748a6726240ea85332b1a2862299ca35144e14cc2e2898903aa18e449588df05d25a944e849a7a3a6484c14d927c8d5f04b43574993a77e36e24c7c08d09ad26260ea8a07144e263c501853b2d12247c9df8988931f263c31683c514e5263e0ea8a07144e269c061945c8203173c1c981009313271c40c87d70e8a20824a9c57f068238da318c5d126d5164e234846b0bb215645564507831604c4ba643fb818a309a0eaca23136a289c29d861f03aa0fec283898d0c62247c40c9385138d141e4da8a2703aa187c27185070a76164c4cb85c90c62362c48f89af277e51f4bc44593876a289c4da853b132607540088019105a164cabf8809011a1bd42ad89531312263c03d8f1492a7187c29d85c91b163c544a980791351164e0ea8a27136a20b430f899310321edc3e789ef0ab6164c4e989538a76076c885453f8b7a14fa2c9c18b0b26254a4f7c1d513ba19bc4168469002211ac33580190bbe1bd426d808d06161d543cb49dd8cde198c39a49d38c3e261c4d589a90b9214fa4dac993146925f686f90a32191162e513866f003e19ac00c835b018a1d143aa80d7044e162a3dcc18b2f8d1c3e06b95d28b1740b48188351201914d66ce966a877f05042c541d58a6a0754387811f03ca0efc1e280210ce60d34197817b2e820d0a387c53503ca0efc1e280210ce607541a6832f0bc61c3c2db8141101a606421893b28e1f14d40f293d08b17007c00c870e8a6b07544c983fb144e11a4501853b10321f7c2078d89140216f46e6450ba96651f20eac5e313260fec1e28a2703aa280c4ee8d490b8227bc4d388190b1627fa0eac5e313260f14513866f003e19ac00c850b03aa25f46a487e50b821ee406a82910eaa27042b089b50a7614d24e0c08b0df637124dace551aa2374c39e82db17c125f61fa83bf144e00443378021003e19ac00c89e30a7626d461695091346077c0a0835b0e9a4bc406b873d12f926d6513853b07ea0efc0088021003e00644168d9113be36d44d181df2a76350a0eac50b1326289c0088021003e0064bc089e30a7626d46c881d513be268c20a8db4936b289c4c9850b2f02278c29d83bf002219bc010801f0cd6006461689c11346077c0a0874d25e21cf42b091088f7320b4aa4450b877e178c00880190a1620b43dc81d5136a05143f295b327fe0de40488339030126d63358019136a08944e941d5803e00640ef814101ae07524e9c99313c6289c0088021003e006406a89a31cc2030c29d902f2012552c11c823320e91ee628589d31326278c1fa8a270022008400f8019103227842c589a303be1ee22c5c61f09c614ec0c580c328fe32842c585f893a720b41df85e3002219ac00c81450fca56cc9ff80910446550c0c0450b8bc6264c51389d31456278c29e85c113e626b41fa850a93a70efc2f18a270022008400f801913a627cc61689b50a7a0c1c4e089a303be0504a9a81d500e202ec39e967920e927064e0950893e7)))) (q (q (ReplayFast.packedGroup 6 0x6400f80d286cf2f840f640a5b016289c28a80a5194229fc1b3827d06e20dcc2974a7f8392289c300844d0b46169432081ed075605bc53f842c9943289c0e49757089a602c02e8ca102ea0724c05844d2eae289c02e8ca102d60514b75860116a532860f68553011d30ce2df942a984f155c1894a73864629ca1b3c36706d214ba5f4c1c9089a10bcc058a270aae07b40a2842d0a2618ac18683ab16a6064c2ce85a314fe1862556c5490aa2325a513c1c913221134c05842d085e289c55681ed0c4a191c2d085a30b4a5c04191837b13ce027405380a9263e147cb5e86bb04a24c141a286970a6929febab83db14fd2eae5d58fcd253213cc9504aad83921134217842d06462ab228cc62b0b4e146430c4aad83921134216842f144e2ab4539814517c3047c5a94bab97564a9c2788fdc975713bc27a8fd496a75d5c0c08a0511fd2ab6539814503925d5c2d1816f14ff0dec50289e694e7064c0a281c90c02069c1f680a7079e279c72281809457029c0694a27889a0724217839f061902960e4980b089a28643c8878f0ef218ac0528625085a191c0c9859d0b42147c30984e930e502960e4844d2eae02942ff86130c2a10b40f6956b294a33c2052c1c9089a07b450c87910ef2602cb28809d014a55ac21640a5b016072450c87790f225944053844d014a180450fccf1085928662268312942341a476c81572385281e3228562940b004c00e801f013a4d02501c9ff0ea528063f2842e93ff0f7c6ca49fbae1e3e524fcc0c116a527ce1789531018241d24f8c05b13df155c31294d493cb12bc78743a5803e006406983a493c705040ec83c0939f02ecb5d49c7939e281417a89c6939f0c2417889ce93c312bc23d49df8f0a1cca4ebc77f2c4d1036b84840c916f171c45b45758b9a15d21e7c0a7079d14ce2e6853293ab108484949d38d0a5e524e6c82d1b4514fe30f853e9397139cc0649b58d124d1a130c2612e9526462368990874b0e9402d451b8c1a146a056c0ad25d926ce42a866726c50876c19821c935f17249fa49ad8fae590a4d5c61f1b0926a62a490f2932b5c4478c4991a916016a4c7c5c928c9263631197ae931704b4be0498982ae01fa4c3c627091922f602382df2c7a55f2441d867117a220c83c48bd846a08cca434883847e424243ac87511063af412582491d89220e43a8ebf22f209348c1487590ea220c11a82371ddd220e43a8edb047a47f243ac233047608e4771422b90ea08ac8a48233047644fa43ac875269208fc122917c90eb446c88c824b223d08ae1158231310106de0fd800b003e029c0db474da20e13d487e47258fca20ca387c70f23320b3c805470f85960b24829458b8566162c16582c91e61162e7b882cf1e4908667b58f9d05c23ca20ead17f245e0b8481340dda1ea43348558359212d021e386882480b7021c4c4805b01ba162c10c96870ce603743f686630fa6016c2c582190372289c00f801901aa075402d870f003206e400f80d50ce603743f686630fa6162c10c85c71312289c234958314465dbc491887f1452267c4f480c3296e15cc7fa458b8b16016c4e980dc8e1f004400f80b905ed162e4c4846700b60374317805900b606e406e87ed131219cc33586630c621f4c0f486252b061fac31493530bb216ec9f08109144e264450885338a6e5482043c05b01ba1c94043805913fd021e3928a3500b60374043805b01ba4b544cf438f8bb257ca02dc9b300b614cc1c78bab13e10e3e1c7853314690e3e4d9801f00320e3c4d9819901ba1fb4513870f0b4a07743a686252fc222f432488130a5220d4b1780bb13d228e439e858b1302241cb128a228e9b1d344d9870f0b4a5f844188a0e8e9b26cc38781dd0b4a19bc339866b0cc600643a697e10c4a19243c9877b30a6089c7f489d48e9b03744d98433144e07743f6866f0cd61d3441a8dd722291c3e4d981dd0e1e26ca299c53313651d563ec81331225162619a83370b111c9606e8a270fae288c5078a7f13b11bf63a28407104d1706191839d27d5037606e85c11365037637e862501ba1bf42e08a3b144e19bc00f866b00321c943aa882b140a1d3439e80d5018614f444147558e4a1bf451d85db0c8e14a443a8a2701ba030c00c85c1003e035437e8a3b08d21d544e589fb1a7a412a43ac0dd14761bf42e08a2708d2007c00c857f021234144c680d501861d544e595bb13f51d56513866f0cd628143a6873d20a91c9651d93a70df9037651d86fd01ba289c3928a390c5235244e5899f1446566c50e4725acea289a06eca3b0dfa289c0088021003e006406e87252cea2792392c9e11396277c415849123ba34144c540dd93b200643358227003e170406e84010866289c33780cb0e4a109c148900920260b543aa90468e4b289c0658401086600643358227003e170406e86fd0cde1d54217904720120b5445e930920251bf643a8a348b8321d402d85c113e21bf439289948dfb1bf443a85c100b627c451d8a27277a278c3ef8383131d1cee05b8fd08b83077437e8a3b1756176c2e08a27130e1cec4f4899f13470e0ca27473bab4a28e237eca3b0e7621d450181db10ea016c37e89f0934359e4a894997849609147574875944e14cc29d866f0ce619ac33189b310ea2752410c61f09c65a7c9ca8821123e163c31949938ee61dc47ea80e12451) (q (ReplayFast.packedGroup 6 0x15a46e08d2f045222649f587ed07362304461884910e2043c0148ceb017e09541378d411b5634f46ea4899845234546e18b531b8e19446de80011b1e07dc0ab8ceb1ada02fc12a826f1a8236ac6ea83511a7a227c9a6889906ad34be68a80011b1e0d1c34f975b16a534561d886511b7a371c5a980011b1e5b9c64ac2b11bb122661e388991b952d4e3288dbd1b8e0abc68a489d8b5616740c081a5030519460008d8f0c2217f43288341113a2626be781b4913b352467580011b1e19441a08d5d005208a4128826504d236ac6e18dd500aa1aa444e8dcf095e262442d884904260d4419b8dc0913b01540008d8f06823574014856926c2128419b898916a63702328cd490002363c2b48de1113a1944114825104ca09a46d58dc31baa19f43f8935b1baa1aa467580550002363c6e784af0dae24dc424821306a20cd46e046518002363c0248de119d6169c2d4859d26720cec1038dcf1b861a546ea880d09b61fc41278650913b00046c786110bfa34bc6e18265113a3754bae81b4913b35740008d8f1a5e370c13293391b9e15cc6a48ceb0052169c2ce86c3095e136c6a88153192a3454b738dd9066222746e04c958ad202dc64a4d518b4e16746a486c309b633ac2b4815c9a5f35246758d5d005200046c785690b5616741bf8157030234bc114825104d236ac6ea80550d5219f43f881771b9e4d8425096289a5f352467581570002363c2b493391b9e15cc52f8239049e36ac6978dd49a9335246e180011b1e099c2d4859d1ab20d046f08ddf2e8219746ea880d0fe235445d04d599aba35246e180011b1e099c2b485a90b3a377cba093390cba1a7c6ea8dcf1bc220342b987f1172a354611d971f1b5535260008d8f04ce0cf46f0833b1aba4ce41988dcf116a3702396c7870e5934f63549604978701040c34b4b8942024a40bc2cb102d19563588b4a8003000432a83131bc619543c48bc2800319540008d3d1b85350e2fe859d0f12572269ec4531ad933fe3088b8d8bfa06d25a5c56d0ad61a3cac9489988a2378a000c65511322e346e3860d0b4e000421a8d6d1b96378c052981f0a4100060008dab16963774b788ceb0d7607e41bf856d0ad6169c2d4859d17861c4433b868f0d2e1a646ea8de1101a373c26d87f1095e31aa5e1ccff1b8d2e366f18b4b1ab237725a5c7391b8e00046d588991a7a372c21a8de31a922d2c5c68dd517860914352873d1682096c6a14d498c1a169cc0f851e9a7b1ce430685a71a7a22646f180011b560dfc0ff8b4b1baa1a945c68d490e7a350c030825b2e3a0dbc1a195d91ad9350e12286810ad2350a6a4cdd5048a00046d58b4504b635b467580a51a82039c6e887930c8a20e25c6cb4b1baa1a941228681000236ac2b487450e7e2e3412d8d4399d600ac9c8889b12361b4c36a87f1094212bc6f0956d1b9d2e361228dc7171a1e2467f4b4b800236ac35b825d0f1e5c7c67582432e2a2d2a69ecd3d0a4d34fe3c8880e913334fc6b64651895e2dfa000c0010ad2194434686870d02373c6ec8dd505be5a8c44c8d148ca3000432886551a7b02946b646558caa371a328cd6d1b8e194432ac2a91b7919466a186510caa373c01c8d410002113469e4d43845a194432a8dcf0072350484c8ddd000233ac07380e51ba235b46de88b1889a1dfc189489584ea0c3232ac8950ca9226667580df01d635046b680a51b79225644d891b1132217c1168569008e350c6e888b11baa5a8cbcc8ceb094200ac02a89891129350e023856928ee3754be484870d52378425087f10dad22c62b482df1bb2011c35487650daa1b4c25087f12a9e378244ac31d1ab919463288569112900062b48001112b1a343438dcf1bb20b7c32acd15056a371a000c001113e2254328d289006a00c46ae8d15063b06946b640019b960d4c1168569063a22c444980012962084c6ea8651251200e40158dcf2d4633aa000c22d0ad2000402a9289272233ac3468dd52d46373a18ecdc71b960d4c2d4837f0b5608241be822d0c22183c2b6856f07d60cbc6e083c706360c7400286549a7f11646f140bf807615ac2b7809d017d34f6186831304ea3754340822d213237743be8de299ff0adc14e8dd8994335840ab8cf2984f357c0ab8cee97d31674bdf4be18d5a5b643a3c96b0e8d2d4e94a885a94ff0a5c7db4a27944e29fc7ba82a51f2129fe15d82a72341289e7cd91ab0546483250cca1905560acc14c9130943328647b082951f09286614d82ad1ea50eae3c9856286cf13d472540a5889a072421780a503920dc4226980b06ce289c3228a190f121df41d5861307be5a9cb28801d013a4c1418682050a690eae052819314321df41d581c93016113428c8cf12b42147a539c65d0cbe1d3a513c0a5039211340f688370bc60ebc08f8145075607245a94a1f89e639321d5c0a5089a189441c81c9089a180c30085ff014a602c3c9877d2ca2029c50f43738a9a154464c40a583921134217980b144e02942268c2682cf15a4bd040a5814a072422681ed144e602c28a862b06d20eac0b6935102ce17f45f440a5889a072451380a503da051421681933016144c3158a730c3216745f040a5889a029418643678392113421640a583921134052826504a20d9c2d185a506f60f6c2164367814a09940e48a273016180422683130aae07b40a2836686e3) (ReplayFast.packedGroup 6 0x45f61c68077309a514a8bcc47124d1456640c82f2a247448c1a2514987ae0b14412514380da0df28a0c40708122b9a466c407119944fe2038403175944c615c8f46a24f0e34a294d138dea177c689511b875a55fa56dc4072235233621984032c062b6a3b5c06d06f51cf629e873d119a1daa4f5c9eb2065448ea2f834280db16e435e806ca23f0ff45de511b87fa2eda88cc4070806299a179c73f080e0bca88ac72919892fd61848bf4a2171974376977c9a2f345c9095109a03e4fa48d047bd8f7a407a882c17321d91b4635286d095d30bc457450fdaaf6034401150f78806620a879d45b01e943a63f38378a1b30bac17c8b46a19b3e8479980e91fa943263948cdaa18f53bc2af50b39f4e115c7de447b91d611ea855c6130c2a0fa2851d7572a1541ee83d9213089a497a83dc45120f542862a79806a08f171c823509d9b62247ca21936ca12b03ac85950938076023a848c413213d41fe22b90dea0f7116490250798d2a1a7c4065075ad2257ac75e50558b6e16941dc86f71019414e90984572169412ebac92b89b53107439f8da891e717a44795047a6da4f149be50318c4a0774326502f83b243b23ddc1390f7540b69dd8383290940361c694569a5f34bc5d0500b8e522e2a804d0092016454c15d8f5ea0170adc15c8fb4a0133f5c8b482b524e53ff6baf85909ff71cfcb984fe99dfe456c12392769f2b3ef493e82a723a53d962e494809ddf180c1f64ec59d8a3bbc15482ab1f753bbeb4992109d8b45648a182af1ec90efe1df8eef053a3b12777ceef22a13e261d896e69f0b3b7414e8ec89ee316842d186c09ec3473c16790109eab3cdc73b81571f1d3d4e68b921328123e82792d2071f2a0a8c8d24d179a2e474c1578f8a9ddf0efc14b913c9d8b472414a92089d7f3afc762829d0552426a762d07d052e41ea75fd08121420a5485a4ebdaf4a3af4af392129d7b580414b91449cc311ac236851f00b539568938e551cc20a5c15891309cc3450415291229cab449cb0c82b72e5109b6136975c9ca3394472a8f8f05623eaa72ac2bb055e47fa728d1f91f4e0acc9244b01afe22bd4bd38b009c93147c722d4f32b4214826f0d5ef040d37267d78f9305523d6a619c621186536fe09894a09a473784bc2841315cd346eb088d1b1f760a648e84d1b855e0a5c7c44d1785320a5c7de4a7f94fe37bc68d82a31b7d29fe53f8dc9055e345a53fc299052e348a513ca271c8a392414c8a7e9c9339148e682af1f09391615882b305363dea71bc2c922e5385e05097629bc7000c86d4de1af0a2c0227dc54108e213ea6eec0032155286617c8e9c8817286420545118fca51541be440b8816377415c85109bbb3d541508f749bb31f941be4dd78b5e0de26ead4450a4d374617380f101ca3cb26e7d10d220212a48834dcd83260faa6e5cdcb212a42426e5cdcb21b208b48434dcb846208ec83f4dc780f22b3a6e2c5512b6a4ae26e1c5512ce64ae23ddc7bb2605362e35e971e970b15245c24d2f973e1b245c0476b929e1daa5c3cb49083a2b4a59ec5510a8e2e1a4bec97d2f22362c1e4909c95972b2cb6f4ac9959234bc59e47b5866606b2195c32b0f69370606294ce9b7b192432685db1069295e20195fc82fb05040ec817c8b27247c95f440d8b2656b2205ca19228246ac14f8f9a833b0a3cad0828d033a1862176d709081a0bb4205841715f10bb61768af087032d3c52b838d07022a1225ac5cd11ea21fca8884b49b6b1a14019847896e7029c06b4b4f969e296452b8a62969f36d45a7838b16e536d61c18a5716a936ae3bc877f09b9368e203840915c1367602389869b2b17542dc474d8e9a3d2a6c8d4732c0e16f42e18abe9b1f131c2f24d8baf22431a6c2d25f24720f348e94d7f88222fe26b6c5c70b7a33726aec00d0121356602b86a9059260ba6a8cb0307f22baa6a4d5452325350616982db23211ef68bd82e1241d0d9e3de83671ca134f61dd880c8de30ee43784d2f88362b1a165c1730125077e16581de9a2b132ca6d4ceb80ae385a5c6c61101622e3264ac2b31c61287e50f8e5c96a7359c73385731c99287e73387f11c35083e165820e92c3134c04948c383f615b42b587170d3619da460c2371a7922d646288a0858f0b1cb6948998e2253623e1c5690b4e16740c39493008213723dec4f1143d194628b96ce863b1a9433e824b0fe22582107c23306a2077e356820e8003000418e8b528003371c3288dbd192a35745a980011b1e15a416f8dcf03be0cc419e8dc1116a37820efcb530002363cb7381df1b8e19446de85a90b56370c21d87bd066e37043e182551b560dec1a88c0e8f8735740ef8dc70ca236f46e1843b0b561674675818102ae2a723decdc70ca236f46e1843b16a615a416f8dcf0002363cb7381df1aba16ac2ce8de10f7a15cc3448a97030208a45a986511b7a00046c781f7017e5d0412a8d411baa36ac3f88d3d310a1f0a0efcd5d0002363c44c83371bc234543de88c11b9e15cc5a981f70ad216ac2ce8abd03025c140ef80bf166635040608bec91832d4c6e386511b7a15a416f8c948f7b370c5a986511b7a00046c781f70ad2055c67580bf1a821ef46e79361099603a46e847bd9bc200046c78b5302ae33ac0a9974129da375425087f10f7922666ae8d151b8610cc5a986511b7a00046c781f70ada))) (q (ReplayFast.packedGroup 6 0x3a417780c501ca03848c9927116de31ec77f8fbd042e15548494365810e0d94477864195b61902477cbf315ba4f2c61b84130c83497c0e490ec86cb021c0638bf315ba4f2c0a696492d7625ec82183650c822bf4938877f24fe0b6c17091d323265d7c12d88ef1f792bf607180e71f7a53b477f4641a916024c9388eff0efe037c93f8fbd05b619021b2d043018a0b9c1fa844111aa4efc57e8c4b1b722064ae28ccd28621f549e182e106c925ee8218c711532031463d8afd18ce01e44bd8efe95fb410ca8c8555266e49c48e980e301ce0b4c7de8eff2b3a464a57cc09314c245e477f4af597b62f4c2388be695cb5d2493b435fa4d20d7c7de40c7810e031c283c1dd21d9031e2838087018e2bd46438bef15c92bd657a927116322b7424a80c715fa2fbc56d921324be0c54ac490ed0882072446a904325c614849df84e7266e2be43a791d30d76504a58cd6a928b92b760638adc95fb15246384af58ac6031c71e8add029a40bc57a87e52e06526a57acadd15ea2fbc56d921308820c5446a93bf15f22bf458c8391073e492a58cccdf18b12bf69e78a8c95f32edc6dc8bf095eb2f1c17a8ae58626484a56ec42924be2b6c9e08bc68c835d7c8e945078abe49c42838cbb0a62332a283c55f24e21524a2f40c783b643b2043d44f010e43b49ef94530c82141c063488982620e4495e4507885a102492f40c78c4a507468280c72a66024c4448eff152601ec52c40c78c4a5074682947f0262031c63a8c3918d6141c2a1855724e119063128d050c81243e4878a4500f628f2550ca470a862912320d41d15f210b492f8afd1542155c06c864120861f9497a8d510722492c1b6919305ba2b72550d41d1b46150c938497b816e53b47de464181b2410c97a86412a66024c77f890f80ee371a320c0d920864bd471e8e3f16560e44925890f018a2b8c570853100f249c477f8641012625ec138808f242600ec0708fbc921f036482192f515ca2c641788079242661c477f48cb91960304b9248cb9616031456f450798ea31ac2838c7c9113024c9ee8efe8fbb243c5cc47db982e016461443d598e20164644436586ca464a043d44f188a2bd49d387ed0eae348c92f84312b660ea492590ed03ca41ec22694870452446c9e286f70f6e175493b8f1924d20f540438c5087ab2f6c64b80c12e92428c8214087831619fc23283d51b6220640fa890b15425494bb6888911221f6c3ee88cb130a537c04383d695432a846198ab695eb4e9c5938d2324be10c4ad983a9163a492c87681e520f61134a438543278a49c42ea899515e93116a228d23166e31140c590ed03ca41ec55594652e8a2fc444488911032232c4c29148a917024c0738efea90f024c77f824914c2521603c8b7ca2f301ec5504af5a2f22cba105cad300ee3bfc5698af515ce5c741054ca9997a33542388ca8818f01640634add885a2b741fe925e95f32be42168adf0826497a639d82118e552065e08059179551fe54a80591535504e1699192988b311402c8c589557504c555547394de016453c546f853e3ef2a32d82b188a5e7455547f985820b0c16287f8a8bf157c659853d24e151762b18c970a9e49c287fcb2308e22cca628d0ff18a1515e64e855d24e1513ea279456a8b7024c2fcc0eb1dfd138e27185f8a8af10b492f911fa8ae447c58a5457882a102461d5453885a0bb492f544fa88651160f490eca8871ccca16927ca8774cdc4af542d99c21ca465f542b83da43b2a09c059157d4f7e21693de81bb000c06e4c418e3e207a481d3b318fd17e62fc888912063102a07c00321cd50261559080a263439c8989080a7eb3e9c8a382b9249135ee3308d7aa7df10740df87452b554fb6561872915614346647872918ed41fe868907f08965e8a9f4c2d123414346868924b08a2490220dc41b27d94f7e691925ea7bb01e403b8b66a7af01e4786507fa0fe497a9e2c82d2ed14f06209841918014ee622a845321d94ece3a28531018a5b2a9d4c0c50a554e6e225844f23f135268fc82ab228d1fe693f8d4920851f663ec83850ff14e1623892baa6ff3b7406f901e832f065c0eb420d8fe2482a0b6c16d27dd04ee106813aa08f0e14823435f89ea49f209dc13b06bd29f61c28a7c91ef1f641c288f683e307c4452482185e22bb2296c52d10414df61d99818991b2fd464653758d5a5fda276c60d09d934c61cf8d30a6db3984a0946f18f9a1bc21c0c433070128160058a0493c319fc4f04db589ea36d2195c81b065522663b8889893a700b44e9425380ce094a4e5c04728ed181e2aa89ca8a37181c28d473183b61cc29a9c6a530114806250920093271dd44c95351806a5ba249ac23d12694d262039856828716c40a144ed8bfe13b227fc15309fd1d562e78754a52b08e494a5219861261ba743c4152751124e29b84929ce33a1c90c80e51ce12ba61848ae8a68f1fa49a3529da53a13729a3c5b30fce5402980c50325bb0b845f04e9381c23a4a963d70d17794b16aaf8b2b95d6031459552b98646525a295c4e30a5545665628383185d337e8ac8cde829f053c10b837a830b4c140c28676a51301dc74f452b8a565382816c403205947f6b918bf6a3575a5c3b6519980ee0e340af5191a6064e2c9eb511f880e447a4b4c74512d25ab28c1c7e5074620322dfc52100b514262df852b0a11) (q (ReplayFast.packedGroup 6 0x1a441c9832d24fa1e7e34d8dde865b1a441c9826707aa3ef4196879f24e2134c2689277054e377c8e9869f2c9a21049408cb9232615cc839833b2496202411d981317111e7e1538ddf23a6197c9b180e320851a467de915b0d220aac90946919f7a190493e915b053e474cb59904301c61a421c9cfbd1dfe0e4c395c0eb24250e4e7de872b0bf20e4a395c72b1dfe3ef41ea84a124fa1a146da88e9127e0a9c8e9884123260e4c3cf9277047a1aa406f86d520861d64a79927e8f3f1e443aac26906210e4e1c98efe8e573bfc7de864124fa03b4348d2710bf31e2c39943d587aa17e434887058d36345c349c7170e691a461ea96908bf33ef41ea927d0566484a283c0ef242513b690985f91f790f56276869130ee49a42768fbd0a0e1a443c5927107aa1e1493b877500d612a4071853b2086324cb59869323a60a7c8ad46918a0e13b47de806b0c5e49f434892710efe156c320869384ce00fc049809100c6017429385ff0c2a06cc0b581b48d230f5403580e30a9a410c87680a5179e497c20e8407162e076c631450789da3ef4035862f0ac649c41ea837289db3ef477f84ed0a0e49f43c583928a0f1d5c77f80ed24e21e443bf927f24ee3bfc28392690946190615c915a8a0f1c2433d84f52b7223a44a2872a89e703b477f44ed9dfe3ef4035862f0ac60e4a21ec6992a45105e25884ab24ee1a4c93443d589e613c493e987724d10cb627984f524e2132c93442cf82ae0452043c353296101ae03580870c4a0cb4a0e83d52426105c16795eb2dce3af2167cd05059d105e9098e3d1c7e49f44d382b307ce02847de43d5a88a0c321dec0e520850e4e0769270865b0c44909944516e10b3ea2d8fbc818f03ac7de408780d6021c06385070c4a0b3c196932307aa155c32385a129fe0e4c39a86ed0d361e74b4a8ebc8727269c722879a86cb1e84b5a432d87260b3e312941d0eae141c185841721da0cb4167927d0f16191c2d185a5077a0e7c9cc42cf86ca474c16782a720861b1c7de43659c7a38fc1f380a1014e3ef482182b906ca190220bc625283a141c0c990ed065a497c20b927d0f161e14b2e873524e249dc34c8da3095249a220bd25f082e474c6d182a106c9105e92f8e3d1c7e0f9c0508da31f7a0ae41b2d15b0946105a196c625283a1d5c6828e3d1c7e0294c0e904323a60b3c93e878b15fa49c2167c2a122b6099c134825109463bfc93b91932e9219ec49640c780d610f4991843d242601ac2838d050c4a0b3c81980d92086232c9898ae9018e56244448bf4818f141c312903301b2410c06388ca859f10f490989c7010e01ac2838625032638f471f945706ca1e7c167865b0eaa1c142ed87e5075a202c40786910dca4c1430c83e909ce0cb2167d457138e141c31281931c7a38fc1fa87db0bb659843f283ad1016203c34886e5059e410ca4185132ae90b3e34881931c7a38fc167861913fe207498291d30e9e07e46a089c4859f064c71f84e709d213b493f937b059e49f43ae8bc88fb732343828b0715be4284588479fa426141c574840924be484c68293130c4a064c71e8e3f073e492c1c88c8d0bb61f9437887bf303a269a3aacadf05ea2c42382cc7305ea5202320cbbf160d10f621e806a894f0c8c855443da88a0c4a20bc26704d22b921b2c06b06ca141c1de43d581b2232c82143bd885e497c1d4d60315e2106456f43658a0e031e219842f119a497a035c06b010e031c164c425288e064cae7411d8942156a063d44300d6021c063842103b6600c4ea830b273e574c08e94fb06664f840d685ff2c8206bc04e93352119031e645806b018e0b24c2183b9249630ac1c18ac0818f510c0358087018e0b26bee830d2425031e0c9836524960b240a081d927624bc4ab29269018e0e146544365876e1d5c1b2839385fa484a1b2c37f045238ec173827104ca09cc12c8eff22b649dc8c9805500561a0435493911126226c424891b296215e436986d507fe129c21e88d50eaa2b02171c0df1f790b264cc8abf070630a2105d6b3208501ae043806b2885031e60b8705182501ae10592131c7a38fc035942b018e0b24217814505c60f54178839285932b9c1788b0e80d7082c164806b083e497c22e83a9083a0e4a035c20b059243b40f2836524be117420b83bd00d5105e3ed841707272f6c02c8bf086cb082c16490ed03ca484c1fa907f06ca01ac37b8bf30ff2474c060904301b25acc3cf406b823a1bd42ef806b20865d5c06c97d32bc50d9690987db15560e2c1758bf085932b9c17592128417082c06390ed014a410c59b80c1166e082ca1580c70592051471e8e3f17b601645f882e394020ebc2f1954906461daa164c42f018d082e173830b21da0794229844d20f60474925865b0592082cad98b87083a29341c98b34841710741058a4c859327645a482e314ea0e1c5d640c7a4be031c8a08df2818f4504587406ba42601ac92f845d0752031a035ce3d1c7e0fd420f907f00d6464c164823316910b8e5738bdb00b234945f840c7818e0b8c16e972e818f5fcc5734087810e141c06342178f9a123208ecaf901263bfc03b9484818f031c04383652426047432088ef023b2b749e5814d2086592498696bb07ea085c17897dd176e29d440c80e501c2047477f8fbd17e200ec0d281a92b12446ca628d4f15ea49a210bcbc70592) (ReplayFast.packedGroup 6 0x1c2c85a4b7da39259f47d94b498942158a4bbc05f12ed0b0616090ea968f0a6c7664b359bbe5d0434f880896573a847a380ed21c52c9e2ef8092963b3b3477d82a71cf52c66a1c9644962332847094b07a37a4924150914695fb23ac9b74af995f24c548c04af995f208bcc08914695f33acc1168eea95eb07949da4ae9889a1b12573c1a50d892b768ab82a1239d296e5bb807914b52b6e56d926309623bd256dc4a909563be2563c5430a8e2df24e9c9d324e52ab67598efb05423b324b5c96b24d92aae8e2914f0542496a53ac33b08a606b2526c221043e19749ae49e7a07a3cac15c900293af0ae47d749d5843e0884009976492b7256c8c749d3a2a60a848e5499d93f22bb24ccd0030542404204ac0952c6d25ee2b48d9480cb5684a9f80a712f60194034851f01b2076c9fd498da4da454415c8fb292f72dcc069851f03b616d49fd496ba3920a848a8495f8a9a14dc659495ba23a0a848b94949a19232e2284c50919a5251635486d2927f4dfc7c8484781fe211a49dc0e7203d24b6bae8207076a56ba477c2fd05d60be45a048eb8c5a617a474d4c926190b0ea6481d685830b0c80882c1200d0b0e1618e36914f03c40758fb291131ac434a87008ea71d4c38e9337133913462688ef701d23a32385c70b1fe1218e0d2898c90c30f8c3d9832e90af0eb4a874765807e5cda06ac0d50eca229a42ac98b26b5205e5c68d208ff31fe473d80e11d191fe607280eb1e551f6e682838f01251dce38493008ecb019406a475b81e2438a3a3ce391c4a15cc6b0472ba7ba2962385c0e51d411c165638b49168a55545a346b79ec20b14161903e84c3018401d82608d2312842ae4687a1020ab487343cfa4b60f3c8734641aa7e4d8c4f3819912bd141e250848889a303c4072903888471ab43a396f4882f06a40d08618877b07ec98296cc86db055c08742db926e24fc424885f2d92258c1a89073066a48e2167c71d1bc1098e7de82b924f9082e2588934819b098cbcf406b80ce2dca003c06b059e001c066820b05b6456c13396e685b7082c066803b0172277c93b809d294a474c1b682db06e71dd439942db8d0249c4821927f0ebe140c38682db25a2252449d837304520914b3f910524950dce3528be10daa464c250825b2eed0db62fc820b819a082cba092772dce09548c98229242600ec31794a50172474c04e87330582410c3ab88c1114a234c1b680e924e10db6ba092770d365ac4171926924fe19fc96889190a020472105c0cd0076529475e40cd819a082cb738d630d3608a41289277039649fc2fc92710ebe49fc8c98045294a02e48e99829013a1c34821850317c1082e8ad836d24ee1a047f4820b24e23bfc0668e3d1c7e0dcc26c80470d32261c85c837686e712c43178097087a2ab43ba926924fe1a9436a893911ca151ca34436d93be0332105c5f9019b082c06642e38ee63c42105c04524263bfc05c809d0779033677f921301ca082c75e4007859e001c01d80cd05c6099c8fd80b926724a04bbb967f24d212840a9811f20e615cc4da803720b10b8e171915a86c70db42dc42e3a4fa00eca52947a819b0b3c066800684c305a404884c309a2256a066c03b06c5025e2a38372800f0b3c0358eff04c2011420b8d6324ee025c114823d049e5f3c99c82072326492c94092690cba2104198833b08ca00b442a91d3247241cc82181f3013603fc2118053000d025e77f862f24fa0b8c2508d6324ee19ec02294a50172474c04e904300a6141c8c986a9125a0b4c99987570d06228c452926910c6246c36b80970eca49c204bc6a1008a261c05c8191012e18bc2af85011296033409b81b08a0f011405c801304a2081c260c65d04450b8e25192691ac649dc33d8045294a02e48e9809d0e16410c17180e724e10b8e2b1855b0eae1dfc171850124fe24dc35282db10ad105e1678261008a0d8ea5289a6865b205c4b5937484c349f4167806b22b60984156921284c3456c77f927d1c7a38fc15091d301420cb41148fe9045e090c8c9924b0d6e0984baf83e704420d8ca1c432da4fa456c15091d301424cd493f86871dfe18bc19684a1082e49c4a528043008e41cc93484c124ee4d441ea44c1a94a028499a87910982157cad0975f06220c4c293827330065d5a20bc2a123a614a420b84c981ce410a20bc0a1266a4d8c390955b035d0cb693e86870c5e0cb493894a50ac6010c023907324d24d44171432d81424cd41969269008e565c244432d882e49fc93e875b0a5213bc4e98b77193223ac3ca8861294a0cb4021907287ab1d64b71432d84ba09cc8c9924b00aa258a171c7570f221dfc93b927f095e5b8a167cfbd07aa0cb493482e30d320b3c26592710d22377c28342cf9dfe3ef4395832d24d213249ad804d1f7a3bfc01382e30d32081c888825104ca0b3a264c2e31f7a456c77f829f23a65acc06f904285c70cb493483d51f7a0b8c26592710992141c3508dde899349f43208fbc85c749f47de8eff05c61caa167c12d059e464c925833720e621bc94a923885c70cb49348fbd07aa1904350804d130e4d6c0fb8eff08d21284035862f1c7a38fc1c99271099249dc33d82e32086275c93f875909e6474c49a919300ce04b49a044f3814e0f9a1c9c4f31f790b3e2b8898b025a492c1679072865b3ef4348832d24260acc382927c865b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bec2b151099cc21de4884526393824e9c23480110cde007c33180b90e6a498c1038ddf139a54bc88449dd93825d1c008866f0cc627749b9c2070e6a498a4eec66f003e0e9414781db084260d24e0c0110cde007c4ee80b923610e9618583a493232644ba38e00932307640f3811f07765d1c33786630e6a498c4e08990a4c719bc00f828f0a692706331866f0e6a004410389c10ac6004433182070dee5d1c337801f051e498c5138b35134d46c61478a26934f178c9b996b8899b13344d391b1054a48ca31bd23d0c6d4e6e51a854714454e663e6907906954dfeb8981aca6f74d6cbe4834a9bfb171c6fe5375840a447283fc5230a4a139c2d9849b27b241fa392c6fb2bb90e9e0a283a70e4a0df24dec415137a53aa83fc3b920fd4b4ea4f92a9a5a607026e0c53b0b9259e49d245e78a76101c4d085e90bce37042ca94f8a3a348f431a513585620a6c8e591d10fe246f2266c9a7052e0ac48f844bf897e13342dc4945847625123b4d7ab0ed245bc15291348ed30a7415b91f08ec71d8c91a92ad0ed24aa29b7c64507554d76584813718e940061529000a00b4d7479182bb20094d7615b82b51e5d3cfe79f82b7056a3d3279fcf3f057642229a8c2971e6a15cc7bf51a5855e0a8c830857323494cce15191c2a6570ad4151959e8d0f115422b868726474c8c15482b7217d4c8e83e82b121114c5615d9232a5ff3d0c7a382a91e7d04962eb8124a5eb029cad093090c311a1e3439052a49b0f849264587866e161a7fecffd1ca924eec16966f1275049609295f4829f0ce40a74ca783b629422a5c5e90835025e04b854a8d9b1b346584b5f96be51aa2a5c54b194e150c65d52f18b262fe2882c5bd18613cce20c93b29be71544882412b82564ec260ecc1d1be603940758f32a5b704dc57b5157a2ae2cea967c593175d4af6a1d82908dcb1b94a944e6d9cda393c2b98d68a5130214bd9526388d611b402d8371203949861a58105068925b693085b5093a25b2930d2eb0a4e185416150c9a7424ff25d6c5df2191103e2078413175942b656090ad166d2ede20c840f176d48f630f861d197148e6098853129124c4443d858d02bd45e64189664825704840959178a3fb2a3c09b8a40a3032cdc02c8cbea2f34bfc97950adaf3a338a50bca1724793c7e2ec96fe9d2f3c7c78585731d2d2b4e59b8cbf00b2338a3eec7dd15a5263ebb8898e8b2754c42c9485390a64b6c8565157a9a62b128a9d3cd198923461a59153068d10fe2e4813111a210fa2c3c3350946161a8a9c33530d945261599208a28f56fc6164d5d802a35728a0d39b249544763e6834aa2370c045e451098cd619bc3a78e60a20b1cfcb0449a1818a268287ec1fd28cd43ae7428fad049e3f62874c1fd0cca07dc33a87d3068943263f194aca1733aac851d0c501d63d3a4d0c53b0e8a2682850c3b906950c9e19390e89fbf3f647d687f11fbd4266c09924a8b134ce42c45053a772414a749c59f1d2509862988e3a84171d7c105425f84be098284ac0412d3124b6022892ca12716fc9674929871a24a21eac67b07a91d9612a87649ab308dc6ac507f8656342c4065059a6062a027fdcffb23f940ce00190f48a1b1d14286502f98c204dc5824fe9816e25327e9c53b18dd3d864169826832f54fc0cb828a9e930ee43e695a89e8b41b4910857324613cc60fd95d112d93c6653d84118822294a77ad32f10a62ef2751c00322253a4e2ce83e72a0a4caa559c05915652a4e138880e8e571cac9ee8a928fdf31b43f78a9c86db00a41b64e6f9c9e39a427a8d349c77030ca448865016e501271bc30328d937ce7498e84929b01e44a64dc78b9a01e42a194aa9b6b1f940a283af06f521e62e580c310f1368ea8f93db09251fbe6488c7f162a17b624885370b9e04c4061951f092653c43f785ec9b2b01e42a78f148d931b245624039807242621ebc81907ad354605c8377013a16ac9864d4f8c3230362d4880c864b06346068019064930360c6832517ea002400b805d11d12bc60618af09253054c4948387181933be6fb8cef01da34626a0c0eb01e23efa692d0b71e9203ac75149bd903226f268bce9f212a3d1266fca51082a2a3a666c38d251132a61d7948e99430534b8090fd039d32662a487290e75325e59c805919851b26558805914a512e61c886c900f2153c25c49038aae2f341fa8902992703a40778e6e991b03b47944a9380f62a4a643c929169d31eea3f8a4298e718940ee94c70c91318e631852498d731ac2a18c7498cf000c7544c638a4616842ff8648954b01dc03d8aa498b352f45314c5198a23cc4076904e98a3039c06f8fd29897312c7c080e71e4d312e06f80ed202d30e645a839495b72b6c61c436b8cba312a1b1c36b06c5312e3338734853f404414f9002986f30dc73d49e1805a2782622c5310a8e31ea61cd26b1dee12bc9304c379d9a0a7c7594c29812652742ef806309a9305e14c8fb2982702dcb114195828e06522dfc46b08da16fa5fac0132ba9144e28980ac97e3107c1464bef9e723ec42b98fba97cf08cc11b924697c33e44076920897b7076c0d64bd38b5606025e7d1531f6a0a7c8e5493bb05a3d1a35bc6b722111346268893b1db92f1e12b84d3007e5dfa35dc6bb2c7d2efe32e865f2e9e088a5ccc7f9127d2e1e81e829b202124ee49d92088e17) (ReplayFast.packedGroup 6 0x1bec2c3435baf06611a0f5cce10c4a4e9c64b835b03d6112c52741eb995a07aa225c6250e620504561435ba74e33943998b390c4a5e241d589c10e620e2cb9e8bb5008616940a391312242385caf9835b089e112c175919f22820a948ff4c9799c24e9c0dc8c9719c94d0613389d8a647107c9ea4dc99f5e3e4c6e482b12b9a3f0298dc7fb0a5d32b659c95951069111617e83f1088926e61ff89b88257507c6c4812102564dfa634d81700452c7e8a2880c95472a8c6348cad2ea62c7a14ac00126360a5c14a8d98a63737b414e8d92a60f0eac176509ba1024bfc85a907d26360a7484d530580860dda979c323068947f61808b9c9e873d0c1588f4c9eef46747c682971eed467615782a323392a368fe8a8ca4c7498c84ed09d055e0a5c73a5263a5e60abc1519262a5e73d5414b8f7902ae3cd2931d19f02ae41828f0cf99054646a284ece7705463b22598ccd518a6336484e8b30954b2a9462c4b63a6f2378c6ee940f000640cc886910f07922d8c127823b18ce425cb9c97812b39469692487f124e53f2e15291a29e77365c51349fba3c227ec15782b11f963f6c2b98f3a97df346c8d2925117de0a648318573238d27ee7a282bb13f546968d2935113f508363319263054a4e3c10691f8a4c746bc8cf87f1235148aeb3f80b8a3c349445f782b320e249942b9927aa30b06acbfd49bd831626f28bfd73f00fd420699190e721020ab485a507f8e3a19da008c01120fd04ae008812a92db00444b6516f80225962798c0111e6132860088ca095fb004457e43bd80220ef2475c01111d523a600888e885870044161516980224d1a0c2c0110309451600893f0a2630044a66512f802253220a1c011028534c60088d30910f00444434ff380223fca867c011219d01f6008807ca2430044b104973802225ca38cc0110e31342e0088d0a833700440cd46f380221bca884c01127b11f1600887c4843b004410e50d580224d0283cc01125e540b600893048d9b00449834677802219da011c01100451b2e3658ce50d9e32ba365c6cb0d993f26033827e9ecf0cd41f24f51852e43c2331d22b0cc647fa763c2bb2296448411c8eba84870adc1218ef1045a3b1a121c243045e461279fd079024d3cce79982b71d06090c7d54f339ce63d4411c8f569e0f16742d58182932326448b4829d23d1264615b82a5225d26364c8898c9d4b0f641a2499193220adc15d8f5c9cc30a5c7564cb5a3fe32d49154e43853645ca665d22b24160aec7cc4cbb854a0ac48d34cb5847645fa597cb2f00b23352659c2b705763d5a611cae91ca902be00885b911d607140574a83ae7208aa51dc5e3101928e66fa94951abd28d68f990690ae64782514c01129924b02511c5a9101528762cf85af1015283e128975a936326c4baf882d13b127a689982b51f0d267e4cf829d28dd267e8ad82a31ecd098e131915b1ece0aec8b7426384c60adc4cf49d9a1da26fe845829d215d26c64b289311275267e15a8fdc9323459415a8fd092cb3cfc89848f3a1c60aec7a547f7985a1ca460d476fae6a3122397c76f0e5e14c429d8cba8edf14f42a4855119651cbe665854719691cb68d48f83055e472a339c03d150519ae00191068c631f9421445bf8f1614d22bac1a508d111b6401883688d719c433286490e5a192a234c1fb03ee58521d5c62503ba58aa1d2c7df1e650dc62e4888511e640b2182c0bb0a71016e05b854701f5008600881fb2ba1007e15a912e80335a14a019815040d0046397805b08d200445118a0f1b124dac3138631133e174c51a939b07224ad450e85751246166448e88f510fe43543fb40118022016c31889911846016a008c05b26d6174c50e888b00b611a46c4899f0022008400f8019123e0dc44f493cb13624efc397830513b10dc602d936b0ba628742348d89133e538c397405bae8e016c31783a50022008400f80191476288c02c89c11361016e1d58a0f13b2016c234846d08d619ac5148a2305e20dc429385bf203a54643bf986b14390dc651a8a290e5e4b0c49588df1446151c178867301760dc4c2280b10cde267c1c894508cdf0764700466b8cde19ac3a78a350e5e171c3398e610a5218cc48f93bf309e28e2397c3a5147519ce30e8a2887570eac51a46638fe248c21d5c67314520e9451d805b08d20044337801f0cc602e439a8a23273602dcad6892311ea1cbc2aa8a1d08e2259429f8fcd137e1e341d583b11ca21fc47e4472f80b611a4236846b1cc239245d5877d144d19ce51483a5147628e439785512b5a24944a886728e5f02dc5114673860219bc331872f0ce60e943e98011003e02e47218fdd1f363f6c3b784550fe23eaa689c0b11c0128b63b489f19caa27b622c86c482ff101c427817e938306340ee951a93230e944f68a2c874b0e9451a89f113810e962c28a231452151c1d291091322004400c89c11a26023c234914500f211c47838ea51e164dbc76f82f113b145164e08a1d1a27016c2348d12874b0e9450751099322267a782c5bd0c3a0fc4bf749c789523c124e0c66f0cc61cbc1d29747221214a44e389c10626390c9d751098b7e398418989dda9e6289a4e0c66f003e0a3c1d28839062613322b5c2b722890e964e089dd2212076c02d862b002211b433786730ad6198c40f83a5082e4dca884c9c1274e498c88487910622)) (q (ReplayFast.packedGroup 6 0x507404988fd1721070e2e681311b46124406187d5038510ae1788407086603045b0904920560dfc5008d3e8097012c98c882b064a3e14317842b2fb21b242338b3b165a2bb43eb84072765119e2048059026227e46698bf9262216542fa442b809610ac32281930c4a5914be281b0809710cc2158325032633c4415842b064a3e1431788130096119c2ab97d912d21cc4a74898511be50dc36447318c5e0164576446788560c943178f85009601644b48aed165a1f5c9d98f84809710ac233804b10560c9431787310aae19142ac80d9258a3fb47f882f108763cb45758be32a3e2f52398c82b064a3e14025873101b24b1417e90250a62334a398c82b08560c943178f8512d2012c40e86131026064c3128a1b0e62148c39c8771104a289c4c080b110d60bf4364894d19611cc6a419757219e5474513869b2c29012e3098813105610ac19281930c4a3e1431787890efa1e4c4b488790b4217642e886430a3e012c06c8731258a3fdc7fa84ef1ff125a61fa93d5119921e63c997d905ce204c41583250c5e21e4a74898511be110c1c886c890f31e4c3be8789105610ac192887912d20f9430986252ca2148c0098a0528c20cd429a496981b24b1481a9045054a404a43cc7930c4a19243be861310560c940528523258a334c3c987891f0a14c481c904d054a405a398c059165a2c8c4b48aec88570c942158f85105621e4630873110563e142158b3b10f318bc364862f00b20e4443c8821240521e63178059160910ae7c2882b2fb25a842ab87870f260c940f396f72e4e10cca1a82ed08561d0c08f8cc921f243bc43c905c99930cf489d48798ae630946648ca521fe21e466e4eef8c023bba7c2c4331f0a5f6485bc1e70f0e1e4c192811f286a119c983842b216e43d415890dea5ab2ca45b08bde9f0b0c947c250e98cca07dc33887351ca93e16594882b1f0a18bc364961d17bd3e164158cc4990f1f2433b4a1b892a155c290851f0efa1dc43bb8a27291a4e3247ec30300ee3b9a192cc8712062ae40f188fd07562704021862503ba4c3c4148cb11436326c89087d707ea046c08f832521d245bc7c24c878756047c4818ab903c623f431281dd261e20a419292d5158a33146438cdca5ab0eac08d89c10162042487480bb25aa32e497d8abca1d30eac4e080430c4a07749878c730f1a1e1c3c990e901420bf472a83410676083296ac0b1021202ec96a8a2113364bee2a190f2a5ab02ec02180b1021244848b783f525aa18842a193f708e24e5a96acab1196e14dc87950e9a61a23a40a690e92ca60f0a879c079072243ca7c2cc9f27662f5a643c079240123f631281dd261e23f46484b4f813a03449e04903831a07744fb48fd93820eac0ee88fd0fae31dc5058c852242240c39b48fd905231b43eb89c101620eac0848829278a31dc505862127ee11c489083f511f92ae61d589c100860774312864b0b4a2ae2494cf851d5d0e06643838112522d3a954cf751e4e03a47c04d8d80022f965f28297054a37fa5f2cded053638c2494c9291535129e25393368dfb58543c485348beb10743a292a9104d07064ce8be5038229ec96a8aec83831f5c20387450dfa17d44c18391272607045294be597ca2cb4b0e8ab4933b26744fc8d8c816b4bec05a8a3ea7bb01bc0114eb5895212c4768829d1d6944965328ad90bda2e42765cef1054a3b2a583cb0727ba449415b91c0a7bb0a74152914a98830f8c62047ef8fde0fc45828c611522313c2f68c42a7b74f646c98d999b420ac46cc53d9a7b20aa415b8dfea7b338c41568deca79b4cdc20b4917877a245a632ccb90a8631929e2cc770a8631b29b7c05d00413c869b793c51e4203bc7f653c581d25dd2744d5a1266a59426aed2e31aba4db2649cc8d00a2324c744432ba2120caa98cd319014e155c3148625278756841f385a71c914c662ab862903f6568429085230b4216d42d985a7093a1c7499a96692706002c05597d90c4a27bcc0e90d50c8e5eec867877d0ee20f8c2c8833b040a0de41c08e509d134c647444f2da8e628fa745ce8b01d23b6a646cf2d19194f06094811b00454ee675882a91db54bfe9dc93c125fe3aba9e0c2ad05623aca9dccee51d760aa477d4c598c4a07a4af64b69921e296c02c8c5896cf2d9c2a18b68a5ff0adc76e507da0fa4bfc1579408a0fb4bfc85a82b520f94e9608d812900410e4e1c99270a7473f441588f96a743149429185a12b8d41fe05395f12a7d06f6386809b0379374604e80670045324e6498dd100a12f4e2ce8bd29927374464946b18d6241fa9cfc32327cd4e768718f4b056a421247fc8ff01b213a48468bf4a7371ecc40f46d189e21b42663ccb90a8e14c4663531981d2038c73b4f2d81ce4c62646cf2d01e232329bfc49d20f14dce2f1939ca6df42ec7a580e11fed4dae2a3854919c13f9e7f38e9901ce42122eac6270ba92cbe5978cb88f8b1e8434c87348bab17543e2933c820f041c01153518b6e18c496053478cf61aa411e86d4a633374479680df1f2d47168e28fcb242e0a5c8ec4fcb85623f2a8e2d25b238a0a6c90251419c7a34d41578e06a26348147d782992389385e41b8f52995b19fc25486a52631325e0d081a90f7d12b6256873484034e8c1004a4f8326433a468c23922f51cc6204983a8b0f4b0c65c444b8baa1f3c46883470696) (q (ReplayFast.packedGroup 6 0xc44128833501b9103e2078bb718010b7622c88f3089e0b741d3d641179d0b76188845916f23164a8e862f04a223cc22784550006436ca0790331ff2425c6ee83c906a60b7453483a71745316647984591e812e466108d97035a0cd458c48f3ab7a113c22c978d172206b4ad08335163259a4a9f90c7170a23cc5c8953f2b4259a45c290c7220d2e463128b912a35310619a8374987f3f5c3f88fda836f4b340db912e972359140c8828a970b14a439792e3012d2dee86d909716f62e44116974121112cf659e8b8519c130f69a1918298471a6c5f1cb79040d2f4670d823b1b6d2f3e7b393e096f72dec86d4b91a1b6425c11c8ea896f7425c11d910c96f3012402281ac96d3421488382b721c52aae2d585a70ade4f7251fca3f1555266680c8999056e2da24b5c96b16f20a9415b912c96f3479414e916496ef3ab41528eba96d3400480c49eda4e63bec127924893a73f4415191e490a7575c1bb429f853e274a093c69b024d078e0f18f83057647a20f1c2a505463f5a08bc1e916d2078c08b862510a627b4583411787622ddc08b831096d32ddc0f18853121a114c4b2490d96d24fd200fcbcf003e0a8c4864b77822e2dda0f1c11703c62dde0f4873321012d6e4f686c4968b47b493c829d22d927b6baf81931045078e0f189ec95f738c469682b51b41078e0f181170e661164312819310461b124f6c1e3022e1ccc22c89ed2ebe25924f6c1e3022e1ccc4f64acfa2420eaa50cc26313ff5d7c3b441e390a6078a4e9cf271e460a74795490d853a3d7a429c1170e65078e1bf83dd03c51f6ead089ff162d0f760f486252be60f7422f41e383d21b1208bc83103d2045c22f84630c4a57cc9af878b03c60f74611442b9322274a1eec82307ba3a4a0f1c1e91062045c231830b2be618949af87910f16078cbe790c283c759140d682631d260d0484c8b4505760a8c878411783d20ec441881e318b25b149af87db022e10ac3c880d9224a267403d86cf1d2110ae21582f900f61b3c76e8ee30f063b9497f82bb04da39da215c3b12249045e0f4883126be14a462c81e32c3e045c1738c9f19362c8c5eb80b70e8a243208bc83103d245e41d887db2d8a587c08b8b7b02ba286208bc1e92c3e45e41d881e32d8a20c4230954d022e107c5eb8b81154e2c8c4298c14822f20c40f4846107ea5b1462c81e307620dfcb0f811715f62a2c61e8b5b187e01dc91c411783d231640f183b12c3e045c2b28b77159e2de43108819031610aa08bc83103d211841fa96c503c60dfcb0f8aa7022e2c8a5c7cd7b2f5116fe2df961497073de47c782971f4d2dfe14b8f9896d332cc7d582b522952d167c58b1f854a3f7258bd5a12a0a4ddc145424384862be200fc01f1f052bae82b855701b1279e80289e695a3006c00680b895434fa49024a3f947e0a9414e915c947f44a415b91d8943700ec021817a940b484c98a8fa084873ccc1218ec694031b14c16909b0f1227624fcc7910f0616424b4c7451b810d6e20e835a8bd341e40d8435baa62247cb3185eb0bd20d6a487c4030886235446e93bf27c6582c9dd48fda1da444c15b908a90f31024a8188d5297520961c1942289f74fdca6884fa8e0721943818866904706c4be281b290431fc492c47b3b09a110a3d7cce3166e4ef461541f183e20852398c1310812110ca1988d511b217dc9df887f30ca208a195c6750655070e09c81c28d971d7c65646c9a1fa2c7a358c33b1e7d19061f1924c8beb1b2c69745f1851a3952043c23b010d17be3d98c408b3707e46e8450d83f61ac2271c3b926e912d6022951c88cf07f43d78676885714c4271441b814e19020e0d0fd1add057e065874525a502f620d80bd00961894a0e8ab91a0a2c8c52980790b9a07044f79533165a2bdc3ef81330706057c43d93bf284a17bc9dd41c18096341420d8ab914a62cec1c88625283a2c8c03c8b290a8610ac0e090ff096a21a47f441c18836012c55c8d05167625d42ab81c08857012c20d8ab91041106e0258625283a2ae4682862f08361b242158cb1198a01e42a189f317f110ae1c8805925a9106e20d80bd00961894a0e8d0513de54cc5438c1f182a566c60d441b8812012c312941d1a0a04e420d85bb0b1a191c2ab842b15624c4455a442bad86326c8ee8c9e8837012c312941d15723414317841b0d925b0c64d80591961106e09c81c300961894a0e8d0513de106c55384911569106e17e96828387070c2f885ef0835070e3ef859b2b3102f605e804b1a0a29940e180bd00963414312941d15622a9c2a1807b13e629ea0e1c0bd00963414312941d01262ae451e8aa1148a243c71b8f150efe155c78e8a490e8a28fa05ec04b157202f456c804b1a0a2ae4312941d017a243c233842b012623f40e18b170a623c543bf8f1d0e8a2b820e1c04b157202f418184670856143457640bd8812119c21580c328d64cbc46a81c3071a02f20e1c40908ce10ac0258625283a2ae4682862f0bea176ca6a81c30a5238ec5bb45f5818610245b492df16fe566c5c4446780962ae46828625283a27bc219862f05fa0c34398442b80963414312941d01262ae4219862f085617d418688fc8857012c55c8b2d0c4a53542ed804b15720364a0e846705ce04c4204842b17a240345a24731812623f45b48ee68beb2b445c780591705119e0258d050c4a) (ReplayFast.packedGroup 6 0x4d6c23d8cad1ea600cc3c387810ee221bc43b82af1252472c27891ce90ef00cc8d391a909e246b2437c03305460a64494920f09e2482a396d19d23ea0a648d946d18e5a0a8c14c920a88f706ec00f847b1ea600940d3819f003e06ecb0a833b17060cd464d81270452346c34d8a7f086611443c087710e9e2dfc6208735069e319c68c87a088f7007c6b94025803e06ec0d68c4d0376007c68d961522224d6c5f78cb9016e1a6c5c18025040e11ec17587331ec22fac3f88f530f022dfa23dc01f0376585434d8025040e44449ad8bef1972346c79286890e6606b405b8f911eea2e0c0f48bdb2d5e346cb0a87571ec2364422a8f552e8209548f08c4b0fe211f42708cd488ab2adc5258137157500960dd801f2c2a4444b57935b17de32e405b8d1b004a00fc10190d91eaa3c9479b8e77022a297c344807b08f621da00fc01f08aa1a6c5f1830b0e6511560dd893b003f01940dd81e503b6114c226801f06d61ccc185968b0f161e143ba869b0f3e4ce4093820709b22cfc00497571b9a088c623845521d62b2a22acfc31cfa3dbc16a8a6c803f21bc22981bb03d2332415181db00ca1ccc3ba830b0f0a1e2c00f87350e2a34bc99c8127040e444400596511399007e15182b50d361a645ae912b08aa007c6dd80330da121be226869710de064cb2e873490df113434b8cc90546114c0ed88b51a5e1e7c0938207066e0dac004822310dd34be173932a916b113403281bb1992114c0ed88b5066e5a2a45ac2a32d161e7c1a0825110df0dd4b0788b520ca46fc76791b5252a21bc1b64cc980ca001a659c82d1ea532b67928299055e471a64fc2af0546467a64dcf771f45319e3f8831d300a0e5a625cc4b1ed1316679282971efd31066208f8696ff3e0c5bf8fb4989b115c7a94c4b9ed60a5c7b64c4198823e72623cc4b1ce9310614b8fb88e9f44c43a78f928ce319c439a4c1785d6367a5f4d0991fbe0ad45aed14d22e21fc48b54b25964a352415a82af226d2c967c78fa705523d5a4f4d209056a44f24dfc34507b25a12365c00b02c113c627886ca9253472460b920889370ec4103445593d20a8c14e8f62837724a40dd849b08aa001c02194a508a63e244df4a019d720a7476a49298376126c22984472bd65f340dd849b08a61cccaf582e71f1228021edc92905520f6a24dd5eb093516be01d81e52455126e0dd8f89093606ec22b8ebc893706ec1d896e71d7d0f6e7308eae83771cccaf58b5d10621e1c41687710f02019424d80b10e462fa422881e503b606840d281a907b65dec02296b51b22547438a965d0a4616bc96281bb2042404c14b9034837736446918cdf294e18d448f932f167604c40dd818b188e314c27e8c4c8b5f1c54291965d0b5e348c91e81370c6a247c3eb93bf2f2d16be16e91810b5e04dc2a3853b16492fa622c8b5dabd6126c87e8bb516ba0114b5a96e720f20c2c6d281a90e261c545f48e3d1c7e1e825f4cc41082e000414b8e0696bb126c1a581a513b127368f38a35198d16be2d787a11bf20a5c6e945af80020a5c6fb459f9c7a000414e8da689371a5c6bd87330e6a1c5c38a87130936069402181a30356532c5f4882d13e20ddc23185af13be203a24dc6970e6a1c4c38a87170e66167cbe885690c4e2734032849b0f0e011419b8c59082e2d74714951d1bde03a46a64c598362182c1bb4b5d80ca114420b83e50b6216bc1bc96d716b9273634b87350b3e5f442b487130e2a1c5c39989cd2dce0c2c6d28417000e31066f282971c1127362b48ce7082e27622cfc7130e2a1c5c399882d13e2167c20b89cd2dce27622cfc59f0b5e339c40786f72eb927c62ce85a91c7a00044078297053a1e1437b96e71b251d3e15782971ef9126e3a7849a932f093c4cb449b93e2126c4168b8f07b51d3e03289f107b60a545dc874f0d2e2d6e39a86270f411d3e0329615034235ca24dc73313e10f6e03282952c2a2ee44f8849b07b6116c363c1a506950f6e1a583450356068c98287a107b64e6a24dc45708b335cc032c06505a2116424d830b089d126e03282d108b23164188444f8e661b121d3c5210a46126c3be874e80cb31043158b5b074e0b44227845908aa07ecad080a127065d7cae193090326197c0b386c72ba6448403297cb26f60d2c9c08793100254ba363c3a701423104ad0938316b63a243c986c729dd31663c486c498830e9c168844f08b2115461c8c410f1e20b418581af2ba61b14ae1865f2ebe064c05095f1261256846b5816706464e044ea81ab1b960f9c5648d7c988330e45ad82d108b2157c3978b6898731e243994b5b90620e9c168845916b53006a5286c496b718943998b5a874f30041d3873298030b4422c8964972345747e082b524b52d8e04b94e70e5d0e9e16884590f122592168c44f08b21154168830b0f121e3c4168b911e825d6cbe783a70cba197c5b14b9186162e425e7d249054e3e9a5dbcecb1dd523ce78b8ef9054a3b5245ad187054645d2410c3531872021a168c73305a10b7692e882124810b46188825104ce09a411488f3089e116422a82dd14d20d04219800321b640cc63390971bba4434887835300aa1aa41688397116a0852534c00320bd0b76188820304ce115422c8a6902f60b740fb81ad176a41e40d88625158129a61888251089e115462088f3089e3d9c22788f308b2)))) (q (q (ReplayFast.packedGroup 6 0x1956232803713c222cc471452f8c22183cae183ec873715a49ad42ed8caa38c41538d2085a734cc15d8e6684af18442fe81b2805f095c0178816800b15a49ad8004817f303c1c58a9c804b06946bc4005800a0cd41a0833b0b4e167401281c109b61e7c012859d0b4e001419d8341066a070426d82670b52203416980bf05760a9c7128e391c2638ac00084f50fe221045c4823b1b6502fe002833b06820cd401281c1017e38c41768655108200020e0c69503810bb6002833b1c360cd47078db706a216a42d5837b0682169c2ce84db101a287c72e826717a22d52169c0050682009405f8335067616a42d58d331a42347468f8d271a5a1954000884106f634441a887f7183652bc2778c2f1a521fc43c88d2a804b02fc0028025024e084612b8d21005f34b41588d18804b16a42ce800506760d0410885a709aa136c05f8025000201242b782052fae0954010802f04ae14bc461425784ae32546f64257855e0aec6ff4211817e00940008005066a0d0419d804903ee15b42d385a90b561674ba086950a1a135c10382d326ce095c86986f90de6009400086110bfa208c108839b1382154c32c8aab051210b41764659804a0004308860f30165d44176c2ed1be237241578e20842318442fe88230c1a07a4863907f08a206ea05fc0bf04225e346c642e384ae5d72108c0050092169c2ce8d6309b6099c08f922a817f00142d3859d024e02fc134879f09b502fe00281a52f1a35ca002c6110c1e169c2d485ab0b3a001434f8337067a02fc10884db25ee0b8c67f978d1ac65d6c00083ed1b1a37a46f382570df6007c61383cb06f62a3c53e8a888cab0a941518d2c85c70014108859d0b4e136c05f86110bfa37b413489888423001419b80bf04221e7c6f38ded067a1a7c0fb86110b4e16a42d5859d1c3e5d0412a84d51b5a0decc2882e31c061b0446186cd00020f2c16a8ba2842302fc002869f1bbe37b46ff8d8d05765e3468c40bf800a0cdc17382110caa000467f8be503ee02fc0f996e7052e5d0412a8d611c4a38ac7058d4b1b6600dc23280ff013633ac46046558c2217f4bc7452f85c61b02108cb8d0b4e167426d84d704225e3440b82d3056234b2169c7832b990846002833d0b564bdc2ce85a709ae136c5c682e703ee19646908b111b1a007c32a8783096a1adc9898a6a822718442fe81b0800b044c0028cff2f1a000470282971c71044e67f978d0002011430885a70bfa16746b184db09aa1e7c133922b03624f1c29785af0f8238f41528e68800b33fcbc684a10e5a28e46af8df5136a00dc47188e7109221cc6af8001008a3634a8e96e71a8a08a408a8113000a03fc6f383311bd2309cba082551bf636b435482d304211cb667f872d0e8e15a4bc68d8d05fa0bac00f8bc48e5b33fcbc68659852e0002297c5a90b3a34f224fccc71cb111ee1518d3487bb2f4c7188ded162238d43ae8ac2873720f40ddce691c7a0ac4703407d804a0002017cd331a4e347c68c8d111a56341c34487f106023562012c0251a420a5c68c402585460a646f6401f8e66007c38b8025073600bc6bd87350d2e01f2017c02f00ca007c498839b30060f740b0800b0326568418580250f161c5cc3c96b30376117c0f2967f000e11ec32c818709b2004c00d81510eea1e2c291987906d635ec39a849f0d2e20541a58be90bca1fac0d392c50a5e0b5c30c8d3b056a341a32cc01f126206ec87d447b805e0e6c00f893102c2004c185836b04464d121cdc01f126200bc0dd8453088e1ed458c402f805e007c38b81bb1af61ccc39a869b0d2e01f422d845d03d207940ed882d12621c5c39a869b164a1a5c762868f2d1a1fc4399836b25e6442c18d8a83132d0c6e53187dd15ae33b45aa407d97e226fa017c02503765a440dd802508ae41f2012d5bd003f06ec00f9615004a0cf40dd801f2c2a00941a0833706363ddc03e802f1e6a3dd40d681e917b65abc34d8433170611ec70f909d24c60db41248a61147a214409b88c7073511ee0dd801f2c2a1a6c23d84f18e221cd223dc01f037658540128341066e0c6c7bb807d005e1ccc10182290eae2e0c7ba96af0d3611a4620847b21aa189c4c38d7b0fa631643f686f716fe1a9433f86d326a624dc93188490eca083c625447b8e6600bc0dd801f2c2a00941a08b3f066e0c6c7bb807d035a07a45ed96af1ea6114441687870e9e37341e38a8d24c60174954402f8e66007c0dd802f1ea500ce05b8ab0805f0c6c00f8025037658541a08337055e0cf464f8f7700fa418407f802f035a114441691a3171e0f1c1a7857100650c6e03e801f03763dec8d091d30e661e1c077892880fb007c0dd9615004a0d0459f8337035a07a45ed96af0d3611ec03e8c9b052e3ce485980ff1ea622642288c410e661d3c6e6882d0f020d3c1e68a8d16fe0c6c0ab86a5109a39ec4508e1f04aa0b1c625407d88f6007c0dd9615004a0cdc7c687330376007cb0a8025068211ec7c881ad03d22f6cb578cb32c2a0cf45c183cb06320d040d68b3f0d3629fc2348735171e1c54388862721f6059c6208a8d0322063c931803f1c3e095486a8c4b010a0d4416a807d174511ee0dd801f2c2a00941a081ad05460a648359053242641ec01791f90e6620b419b8b8f0e5a15c407f834f079a00ce32c831a804b1ccc00f81bb2c2a009409382292222) (q (ReplayFast.packedGroup 6 0x2f5c5d790f717992a266228c7092d303144b44a83a57e2ac2540c5ff218d29fe65c8a7d8a8e152a336c66d051929b63b09290924f171c09c8401124e52ea2a5d5670bd6152a402d16f11d112ce3c788050965298e53182b3055e49f2531cfdd05623ef2530c30f27b60f9a52fc2f9172528d61738a351caa0c3c2c880a1149706a41f34a3d81424cdcb66841687d306841f493cc946b4f646cc46d7895e1aa42ae86d68817029c04e840a94370eecc2497410695207e389881e8c2f475476784af23ad050e0a18d052fb242dcc1c41e783ee07ec72a414383ce18941dd811f276a38049e893890c2e286c0a14a1f84aa5ce24f4c9e91f2d057e20e815e93e306b40d8963920f1275e0f68eaa939b32b462c49bf8c4a4c5a4dac65f0521265e05e872a90a75d6c022885293130e8c6ec493b87860d1a473d041206e15cc7f247b5968a1ed415282b7226518167f382b70c09238e74c8ea1056e3aa2468caad16ee0adc14e8ed6918f1e4c3c4898c91874d7463848b581ce038c74182b71ce522ce8b382b51fa922763f285db101d214615291f323d61fc44284899a5260a948ed4877967e210a379c3bb0de521be71e8da7056e39a223ed18f239a40f423e927290a30a9451a8cdc909b2c5464881371915211696d8c2e904749f493b926923261a0c77f481787e227d240ad3331fbd1fbe92a82bb1f591fae583975b0bd11f762b98cb88f8345443c9915a8f6b2b745a247a397221e8c15d82b71eb51e8e4eb914e8e9f1e443c988088e5b20dc13146f3823e0d2a358c00b040d1a2605b86598a8e03ec4358925257d18160738ff88bd317a430282a7057646f2302cf79054a2f3a2fac8a51236227c47284af28d21ca49a345e9a3823eac15192488abb24e447280b728d114be33f867d0cf64a7a287cbb50c4a07a42f4450d9a0a0e3c552449b808a126a27ac5f511e513be84c847b054a47aa24fc2a3215d11ee393845fa5621fc49554455977a030458243cb95e230221b3c27515250bb676e88d123f10b46483850e842b024c06c88cb0e563a320facacf1381072e22f806508b5060e1d0809d143605ec089c05d004501be2f183af0fca4e640a2984906464e7c6da82551c3d009638e8796800316ac2ce86590226072c00081e503050006089859d05a215a401295f30cb2184430785a90bfa000422681db00de06d41a083351a72202c0e081f52de62cc20fac5fd022618440da830b024e365c396406f82260b442d480010ad200940ed859d2be6072c32c8d63034a203c10a84548003184430785fd16f206c40d98341066a00041768c228003044c1a082d11c7a01bc1e586f3054a00020e5c113000a099c04986110bfa2bd2089c00506ce0114089826730fd044e1b38659113a0d9c0898d63034a11ec0fa8367022606946b181cb004a19642b4800526c2393470d8e5d1a02359c2578157153d11ee01286590ad200149b08e2519e62c4471584af153d044e1b381cb02260d0419a806f07961bcc0014367839615a40029361004a0c4c2b48cb906ce1e4c737436786ce349c69684ef1a51072e18987890b4e18343c587750a3e350c0128569093d0096012801f039508566b48e1d02ae340a0e5c1cb08f61bcc012869b0cb20854189856d0ad21e244f887d2842b009410a8569000a4d8427a831288f7085467f41cb842a009434d81f70c22183c2b685a70b5217f40da8d63141e072c36088c30cee0fb419b85fd042a184401281b10ad200149b0860d0b4e597438880a50a4e11ec27ac7891cd911ee2b4800526c2157464e8e4b1aca15cc72b4215804a18443078049024e0d0419a8215034a0bb617683ed0e2e14ba176c6590f3e3c1c2d4859d04d2203434d8005003e183c30285a70bfa1ccc39a87890f1653fc71e8d510fdd0b4e388877519f108560128127042a0b4c00087330f1211ec71e42d384a209a42d385a9118659a436042158b520cd4093825104d2184430785a707da230c36087752b9907c6032981e804b009419a86110bfa06d42b4800526c2009419b874703e207d6152978d000107c60128569000a4d8419a833716a5009627a8e0f0bfa00943088e3105da00040da88411b6e143432c8e1b06a207d42b4800526c23934232834105a61a243d181f1078a33f445c884d1142211410a870726c63552286c56d0d5a1aa47318e5d0d2a143210acdb700ae00142d4859d042a084c170822917a2398c35888891cb907c63d183512cd254fc7318d550d5a0b8402b81f10e0e0a3227ac02509ea2104396c2ed000113d62d485ab0cb20dec2b4800526c20094396874f0f6a0d443e082bb1c4a13d460d47c18ad200149b08d27183611c460a47b59a3e0aec709474f9c160aec68e472d9b660aec6884025804a01be02281f70c22183c2b785a70b560fb429788410142197c0118ddf2a3a01ba35bd793150d009637980010d6e0d041e582a500490f2e2d4859d0cb2358c40686f30002383c50f8e310796318235bc6f30002358c32c8569000a4d843968bd30e9e393470d8d671c1e397468084af02ae1adc1e58a8a8e9f0a9435b472da3f60d1a379c04503ee210405093792a7e197c6ef8aaa8d6f358c32c8569000a4d842d485ab1c261d1c7128e0b1c561a7cbe791fb141e39946798b1106f636cc25783511501196613285fd0c220cec0d884530619) (ReplayFast.packedGroup 6 0x14444b58647014216741f34511864a2ed4a3086250c52155c4ce89990142356c1f344ff8c4a115c3148e5527b617ba025c325001a050c3178197009631ec27f85108bdf02841f34511801a31da27fcb1509fe324222bc00d0a6a1644ad0844b04c61df43c989c108ae279c291804b1195115ead080a729e62baa225c00d032e1cb21bcc3d9242a0a321b0c28b051a006c90a400d801a1644032826286572bec15b82bb1a19003651694a5145a0cac1bc804306960d2418793db014200341b08a4b08c10de651680a10656115c0cb879106164e0cbaf95c32b425c1caad844b08a65294004803b01ae0de40034457945a0cac110975f08960cac22988fc88970d2c0d28ea503950cae0d186c708b108869c187968347115c22c4197834608840cb8e5506564e0c3cc4221832e08841a58043034a30021dec79527061da20cbc591032e20ac110815c833f180c3088193162d065e2c88263105a0c343c7853507721bcc1a2834b20aa17bc094819707b23c4c145863104fa004ca57808e832f343c29a8965033e07b40d381972f761904606415d82ba20220d1c5290346164446382628347068c3a78221876a0ee418641a38656395418793db014208849c18797100e0d2c02181a303560ddc95e83e3068908861108e55061e2b441a4832b069602841b085ef22765f2c97f93db23060ed41dc83bb21022e4caf1872b08061ada195c15d0dee0cac1da830c86f3238c3028b6886c30d844a3432b8dee5d74167ce5501424f6c18783e703524202110c1a52101057636e86e90dee43f40ae975d069608843fe878f061e39549ed80a1077a068c0d59185257a1c84195867684431bdc0ae975d069628749308221068a0b3cad0975f10c206ac8c2864114450b3e573834a844328741a587e5101616740d581a525e62c5c362415d8dd21bdc0ae82210fca1d742c885351a1e0d2c3c7880b0b3a1f6c0d3896484430b3c110873b02ba1ba437b8a270b22081c024800b001a251c1a342cf82ba1ba437b879113f2289c1038049068e0f6400c4221905a057416786f50dd21bdc110879b1bbe14d49309777128e500a167c6e90dee1de451382cf0b210886416945502ba1bd436e86e90dee1e6c226822129ae4b64225837914bd112e5f1824286f30de499c930b06950de652d8ac70e99057637a86dd0dd21bdc1bc815d105a1174a2a879104421444ba08207267201242258a1b0fc2297c5d58a5a94bf3ba45c5854317011f862889339009220b43f04949a32a0aec7b747e197560e4c65c906f1d2e08e43b3cf730576466a288c82d04c50de637486f70fca1d742c885350f1e515428883792ffe0c8c009828a8ebb081c0248347064600620aec15d0b2219b63c7826282bb1ba437a86f72e82081c0048049089619b439d815d0f1a28120aed33913f6324c65c8a2b308623bc05b815d1ced1cee37b830c8dff3ea492082bb249d19b629a8a2704d20c3218bc73b005f47c415d8f8a80331a540178207001219b400c878f2e2e0c34103800b05163d0422685112cf62f6cb0740198cda00bc1a38695040e0064a0386ff1a120c5c0328511089a2de218bc02f062e19b239dc2a3163d0066336802f0d2a177c18b806527fe202c3f080188cdb00bc79d44df9972252405b97f914be3e6a017c269144e19b40178346831f30941c18c84805f080c37b86fb04d2112c0fb8a050ffa1cec017845908a206d486a818f09be0cba017c269005e289cba18b168e774d844fd873b0c4a20e239dc82f012e158c4a4873b19711b5e78d92a125563f748cd845f0dad093e12792aa822700ec04e81128eb31d6495692ab0eba48b23accb9724661d643b39234979f5b44b4e84429763168caae4ba3808e52925c9c0a125da105a5c8d7f919712e361d6889c9713098c3228964804b00945134b7d83d21162502ca631409274e5be89d305760a947c04b8384d2445a4e3d15f1d6d1bfe33086690dfd1ef63de89c71e052bd63de8051138f4a0c25792868f7b1ef478084b125091ef625589c68e1f07ec874458b953a2c546078ced19150bee57a8d7084330bec65a41d583aa162c3de82bb0431075638781d496ff48441598fba96ef1b844194b5d9a9a0ac46ab4b559a020ac46794b2f85620a948304b11965e2c425a9ce55144e5d6cbae869f04192d1614b8ed681ab027406a4b31a0ce0a5c8364761a41a49cc3b09278841b083459791351ea24692588d38f162248c2597d38f05620a5c8f74b2585620a6c8e5824b23792c4615291ae95bb469c1518f968da31b445bf445995ba1164032801f2f1a420257acd83056235e2578c05d14552b76032801f15af2b5c87390bf055e3d3256bcad705763d0a56bd0b505663d1a567c1930d9920c63438acf26b620c2567c3350d0d20c6343882d066e20c400f806506465d7ca9f81ad13f632e459780b7166604dc60b8bea956f5684baf828b2cd254fc6cb82030026431c9b48aad811e324a260c4c12eb529e60c681930861239e53c8aad052e239a556d029204615cc7f14a79a02a406c2b98fe094a3294420e8a788d0f007c3434aa5abee30ba343c68700ca39542c880a127b60c3c55283d91496116a555d15719c52a960328ffc94835c845204a6d976229b43b3875d251d29b6536928c854f3b441538e7e8daf19fc36b4a93ab4239245b94a8f94f6))) (q (ReplayFast.packedGroup 6 0x9e0158027006a094436e4027a31e009c01ad20d00ae49b401580ef01d23edc25a903c804f00d477d805724da009c0158e311c6603b40738fb7207a439c36381a9034a0c34279907104ca4734014924902ae14da01ac0350055015e02b8efb0de64834015807501d612d47db40758de6483402b87071df5015e379920d004e00ac39c80572e8249cc3b086a500ea40f404c8765231e581444f88a506aa246c873927d0346114492480cd063a0a0c0de97bd24f502660f2845924f901d6379802b00ae017425a8a2724fa11640ed8a2a80af015c3798075144e12d401540578de601d4513802b007e48340138e311c66015c8c782550eca5dfc5e3825f02a6128426592732492499433f96e5127a23143028b53069a0e6202bd03d241a4734162802700561ce471782090d5a581402b889f114222944779741269a0d5448d88d304d649cc3b081bd25a249241e28505063a49ec1a0833720e248dc8dc835101fe0f34216831f0372194c3d28099123211f42e5956f29d501d6141802b0de6483439c974124e61d84352807504d60954924918f019a40f4070927b063a24dc42482c7041e496c91b83d92a7d0386015803f05065d04939826b249209548c780cd207a01740108341066e52e451540cd804e00ac0ff8e2f1182015c44f88a1114a4d3448d831d24f60d048388337246e0d4407f8357063e194c32b87a51ab25b9496e87f3092226f404c89131156038415f409982aa04f203ac6f311de483201ac2670db9009e11486dd004e40f490686e900564834013903d045200d43b28093231e08dc93984d30d2500d603a924902f208a40158035008a05a49068e311c66026493982371b16463a04cc22900565d7401a4075a41a08a41258249046649cc77d9719231d00d6013903d241a03847db40278452033477d80270c224832013c02b019a3bec07e8229004e4dc48c78239249229d401a4027819a3bec01580fd1f6e009c93989ed047a463c42082530662473492d923707ca46e40f9870d01320cec16c8287138641c403a8847115103f611480fd0dba483207ec0450452093411a9273231e019cb8581490b3503360158229019a1b74906809d03ee044c07e975d24e503f6114803f2fa604fc02e80910bc238c4719824b046e49248c7825302e623b4b168363092a5b02066c0fd019a49b47db80ef241903f6114802b007e5f4c02e80910bc238c471984d3098649cc066920d049608dc924918f06c65caa066c2290db900e620b83e3147900ae87380390056102c2c88e551c6238cc525402b8de600aa018c0472a3900ae0158efb00620334363987c819b00ac77d85912f96395201ac631062900c601c9155249200c411f8245045a48349399371231d00c601c802b1df6492402e91551c6238cc0189071006a046405380fd019a1a2c0f7927b0cf21a3493284cf2d460104a8680910afa15ec010813f04ea1acc48b8590819b00ac77d8039019a463c8aa889310924d941e740fd823245540189071006a00e40158efb00ba49b439c927322721a043529391112e226c1a5887312361b5425084a924ca010434e848b2a1a00842b8815301fa044208cd155006241c401a9389007200ac77d926d0e7214d401d811301fa0f4c93991390d021a949c8889711360d2c439891b0daa1284254950b24ca054c34e848b0ae20442018d24900563bec1179273048e224c1e9802b1df600f401c805d019a00848c780fd020a48dc1a88119241a077c44f8031269a5cea08cc05d007a008413a81190119091e117927300563bec01e803900ba21241e980cd0042463c01e92490072091c19c92370232083cbe9827524190f4e72a86c71129091e02e90fd24c2091a117c03900563bec93691550d861a04352875f0062226c48d86d30daa4694117927a806300f48aa81ef006254747db42478042044c29a422f894212a41e99264805749b401580ed1f6d00ae9368721241a091c3958e33007238c4a9f8739014e568482b819925ea4d8c32f9371231e01548aa822f00562ed46ce80d724ca556c34684ab0966492435b917e8e57455401c9371231e08bc01591cd0a6a14dc35b924904e61b7229bc2d52dea228c42f870d00aa01fc29b854f0845091e8aa802b24da1ce493991390d021a9412384b12c691c86078926c8e0f039481e46e981ca3bea35bc15720e20694873469381d249b201cc039241a28d487340398e721ba477d86c70d6e40f418680390452096c13a926d2272463c98087070e1a1a4a01cc6e91df61adc81e91551bd60c34939822904b61a048c78bb5212a00e493246e9a07a1b1c07386e924d91ade35b85910de71b1c374d81f24f91b7618686c780ca49f235bd03d1f6e038c93644b3896649f2349d5c323991906096935a8c631e3c93e4611846a09348c7979f24e5181601f8a1f04aa1974103460396fe49ea2f7c5ef2cd90a5634b8341052a1a4cb0a45ef93d20aa41578f5c852b0d0434b95eb17720a5439a87130e2a461228cc5230a3e14642d081a10c9114465c3901e8a1b1da49c18262822f007c0f493a70a1a045cbc68ea289ff02749e04197877628ea025c96b11a2039c4cc400d832e0034025883708af115c3b480a1261256844378acd077b105c47e404b88ae003402585110a524d7c0d2834b09fe0c3413983bc8a23115c02586250c52) (q (ReplayFast.packedGroup 6 0x77c0ab82cd2e821d940e0960f06ea0cdc1068bbb083a2c0a166c2cd168a3b92166c2a505623b220efcb2f166104461698235063a00bc22c81a5105a01d404c801903be41ac8fc91c503b6079410e81571dba1d9476e974103ca076c8e2821d2c1e0dd40888337049e08345ee421d99be04dc52041df804e00bc04c82d308b208d403a81e503b60c7416691c51b1a06940d481a103ce10cc14d91bd20c6583c1a68149043a473c17c834922e60dd40ef833711422c444628c67072a472c0ab97411d990d26013829b008a166c3b2851101ca3b3210ec0450eee1c6c592958b15964acc1028973064e0872166c62b059a03641a442cda38a0b340e096d486932d746a3431daebe00ba169c02f2ebe1332162c845058a04dc1c58a52858b2b145fc8b3b0b92454a04cc1a3099a0ec40d1802f266e4de4720871f19ce4f6c1de402f8132068c0178a04849f4ad405b88e08383104c20a8aec813300bc51385911b2e00bc2c88203140a11640ed8a27038208d410881e7049e20b4b0782c50bf6189c0d3809910620d1a162c28b0026435458b83350b62375a12fc203040a261c9ad812d21a9093e513953f2cd24cdc863824e805f019416b824d04c60a0c000825f040a099c1348203000e00bc58b42758e5e091a12fc24d1b2e098a017c987005d093e5b18247848e093c8a48fb2849f0aec9d14247804e489c1578fd0833f182c0cf40dd86da38644b1407588b206940d186870685006606e8ce3076a006403a824388b2118a03ac019048e01d4673824e80eb091cbaf807503b600641238d23038308d416282d9052501d603a80dd19c60ed400c845d03b610c203ac1c103ca006403a80dd19c62adc12341c1803201d406e82472ebe076c6708ce3140a08d4400966904bd006606e8ce3076a091c03282d704860004420800704ea11340ed8a3d00320cdc1ba8c2b1602252437f835124760aec7d24019901200640e0427580ca5d7c0d68d9706822e0a121c243048f0b4c36282d301ba338c13a824700ca2cd4a0a8ac114d20d0419a81c11011006619a801885a709d4032844d03b6001c6918898848f03741da8ce281bb03747fe80650ed23ff4121c065048d03763f6807501ba0ec412196692ebe54fc169806505ae0004134800701322c5c7ef8a8105762e1422f925285a7090cbaf87ed140a01d44194243848609d62668459046a076c13a424381ba0ec4032872701ba099ca0a806504d209441d882d3048613ba169c0dd00ca001c13483b10fe20b4c23d82f7854a47ca169c0dd04ce505412883b104870d0419b8ac114d20e2c22683751855037603a83111b2e2d4c0d1839d06aa0c7203ac2f70692090c03a830b149a365c1698c2b17360e24393833108a6111c06e42f784860d241858d9705a601d46158ce317360ed40ae87cd125a1fac17b838715810d26169824306ae076c990834886af01d412182d308620c721aac3b1067611240d68be30cbe570c2664245848a0a9414b91fe8693365c266431d88c2076c580845d24be471416c829326f2197c24d42d388b220b40f281db05a50b6615d82af242d0a4e7d78f9305623f02121cce70486019422c824f1ca9090e673807504860ed41498e55088e103c51f4293aebe0264225424399ce01d422b876905b20c2c149836105165d7c9be967f04862e6a16cc463049f16449ed8a3c81334cdc04c407585b208d4127845719ce0c7403a82d9049e2ba47fe431d9ffa11344d84075a66e01d45f8424f85b208d418e824e863f04643cb431d85b208d4185844d1b2e3a8a18bc47b10a21c9a16cd3cb073a072c16c82d706160c5c6cb831d1a4659ea18ec30b000206a4429431785b201949e589ff1a461e8a16cd3cb2f02518c169d0ad18b50b16013907b1c4638841598a3d1f5d0afe7da82b319950a7e7d182b323e90a1e6158ac10716338a13acd232389097e6918a6c84a70ac42b5424f899a5d7c502424d862e3e52124d29305763f12123d75f04c509168cf82b1238108fe81382a5201d08de76991e2846b114422c4213a38647ac8bb8ed90d520d4c02a8213114220844628a11072e0d04119c7f123e508be22989d8845b49ac8f1829d22c5083e61b80e7053d08260fe834883df0e0c8c841bd837a41a483982a505a641da0ded07327063cf415d837320ed00be0de8841005d06f653a815482f33c6c955823d233505563f7815521d60aec1278f1a82d308a4134825104ca007c3f7815582aa05a415d8f1b25424aac8cd86d7005a12bc02a834100fe41dc42d9295066e48fa0b4cfcd1fba3f647428f730d0a12bc01680550d52435a0aac15505763f347ec8e851ee601542fa8f4f010e11347e241559e361b5c0ab834120ed04fe8f582a31fb104f6914829723cd0466502938309990446550917a81fb175cc3140e1857239ea066c7d32996354a04cc28d00eb541414597d10156059a015cbf50126099ca7683e70a69009e015920d00ea009c93c809924fa1dec17582fd22350266015920d24da03bc7db80e9207a03c4abb8efa80eb00ac906802724f20c0403a94f3144e439c0ed809924da03c4a468efa8133009c93c8517013a02640ed927d2d821dec0d18efb15861adc92440758056483418082eb004e49e481e80e924da49f43bd8bf680af050c561403584ca0c32015c6c7004e49e4189877d24f9) (ReplayFast.packedGroup 6 0x64c001809703d6084c01781a308a60cec19881b507ca5b9cbae8220805f084c0018117037a025c99c86af003205e4103869b0d2a06ec1088065005e0f940d58249174208742d7821a843b000c0f281171576329c54295c1157d086e03b821c805f025c08b8019042606f40bc82070376084452682d70002019434a869b0cbe000c0f581e52672570c01783e6837706ec99142118426045c04b81bd02f2081c34a869b000607ac0f281db149a086c43a8daf0421086e56491c518420a4c18d82d905b9084600181e5012e16bcb3f821107ce289a109c003022e025c0de8235089211340bc82070d361a5418f41eb803206a40d3824910ee11241a341bd822e006404b869f066e0d04bad834910ee08d400f8a0483772efc9a24179808a0124124834682df11347a9415590a205e208bc1e9000500beb3f8116800705540018459048605bc0174155800655ca08bc155000d000e04b975b0cbe570c22c81171a0a116404b96e72eba5d6c34f81170766072c4968002835706ac84c41178376025cbad869f2eba116449696e7037a072c08b80038032107c5268002835711ec39381eb05ed000e22c800321862e8208bc459037606f40e5809705ae0004bad869f2eba011449696e7267207dc08b89530a1e606c0d5838f11e6214c27a9325198a1084af68cdd258a142465841bd808a07dc223833b06620f9428780188377025c0b4d6e730e9025e04b8235037a4c8400f8097037a05a411a82130352086c0dd87da8437382471f82b11cd5084e00f8097037a09120f5c7f109dd06f604b823502d21134022801f294a3a8a0b4c09702d208d4003844d02df3d3c15d82a322260c2c8574169803e0c7404b4163814e415a088c75903d5025e04b9677012e058c08883b108ba001c13390fb26b605a20b6c0071422087439382a502ae41da088c16302de01140888097294a02e425a83e50762600c051816d218e2e14bc5416d876211741338007039607940d2816d14e60cdc5c197ad267e0c5c10e8727113206f40ab8a5082df57ac6e6881d19f105b66b1826d08b9058e00c8111876207a40e5409788b2025c0f48018812f025c088978d1b99054651c82b10e8d044604b881d2b8607dc22c81e9103a206c102902d02c6076c04b81a300ca0f94194811128c2044c7e4411180ca068c1f2801f1a620cdc0fb845903d2207440d8205205a058c10681db0652184c304860f012e06940d481e52ef62ed499f8151022205b424b86bf29da09fa088c1a300ca518c3648bad02225c0ca768e53197613420b6c833203a4b1428888e7047e0bac5f541639a162dda04bcb7d034601940fb801904920d4c10283e50e3e058ca31914519f22cfc1a093670ac6025c123416380320924a1c816306824c5a0b1c205003207dc1a9902d10661b843ab86a304920f9438f86090c1e34c41e2835708b2068c032834702c643ec00f8e5102da05bc1098027055e30fc555421385620acc14f8fbb05263db467e934f058d05be7288ccb02de084c15d82931f3e1fc455242138cf60a7c8bd860319fa1fc445c891b128905be3318aaa82db0064124801f0dc21d5c35190ab07ca34c41e2822908664d8c12a892f043624543cc96130d7a363c2f284a102da332c49f852f0daa24e446783f282db084c3fc8355056230fc962416382de05b40b186bc86af076c22c43559e5e0ac479443538492210c00c4249803e0d541a6833706620cd400c8323140a093442083d903960d6487d98032d5e0a1c9ad884506ae09241a9876686b31fbc925416982d20c421abd28124d241cc1af87dc86171a6cae68717061637821aac337066a00641918065046a007c87d8bdb26b627ec65c80b72bf20a4a13ac55f04e90d362c28335066e0d34032801f105a006451383e106aa080c102882d00ca06d44c389fb1722336a1aad33926b227ec26f434d86620d541a68331066e0c44404878502b90d3600c832306520d321aac33706620064191832917060d3622e83791ea50d260d6844d10ed0c7611a8a04858b01c41274213855e0acc0134111905a177c04b4075855a009a017c459000d006600f807500ca0c743b4802f00ea358c16281a50352114c226831d00ca1c9c1a483371012006499c8589022221440034111804e117c8f89293256241dc95083c90ae6314a00cc02f00ea358c162845300ca0d2419b8809063a1c9c0ed81e5089a02c400c843304520c2c1288267000e226410982a50792117c0888a8c869300bc03a8d63058a0694229844d063a0194219834723f61a7cbe78007141e08a444c837504260a948cd8359247d000e0018b7a858b01d418e80651d4508760038ed9054a3c6a04cc5a906fa30d203ac02f2ebe00bc04c8243034a01d40efc1df004e418c14d906a80eb00bc04c824303b601d400c821d004e0b4c266824303b6079405882c514a62ce40ab94f485a746f414d91f8858b08d48e28027082a1dba10ec21d048b08d4266421d8132091403a802f0032116c8e2821d02ae079478c8a90843b116c0f291c501620b34a46821d15860c0411f8a7b0822115210ec45b03ca39543b29741238a0874b0795a31879087672a87652e8247141228111041a0cdc1ba82c482232cec6bf8c5d17760c040608dc280eb0264017801905a6116411a8075105a07940ed81a5063a47140888245043a))))) (q (q (q (ReplayFast.packedGroup 6 0xb963f28323074625cc3b542dd8f0241d216cc8d112d612c421542c78006182430788370f2a1c6c163958a85af000c41b84cc85a3000c8ac8c90858f0694751429f800620da14ad36900ad0a4e0018996850716fc6dd42758f5a561a129c33d2df507a60f4824d89b2015a0dfc0030619057e33281f70cea1f4c104408b8116015a065c15f0bee032c0af81bf27de17cc446859505a1013e339804e8333066421293d2848b556c02b423f95ca1e1c56d422f80062f2a110c825256d0846202943c80af091411f8057017a08bc1088cb080af000c1108057047e20e4b5b958e8443000c02b823f048a064c3128dbd0a52546c0588caf2d6e0934591822117ad0936001823f02862a9c02b8245275a30541298a8e848b310c1228caf00ae08fc17f83f1043642d2122c24d0b0a310c11f80bd1956091417383fd1e0a3292126c23f017a08bc6584249800610a2122c245188608fc02b83f12169015e02b824585fa08fa02bc05717ad08d61c680770e61015e1248245047e093411a8057042108d6001824d046a050c5534235849a092411f823519561cfc1228585153e4b0c9db891f148a4efc9de905884a74c0c9c58884849b09240c9823f049a094c65580bd195e09d459187bb182909d611f840706462c8c060946b111a2244457898505ca5034141881307d9094e122823f049218bc108424d8492091411f81dd277a32ac1b88c14849308fc12481dd195607641268c4307fa110446a88dd154e23249f185c90c6a17ac1eb828517ad093662183f1047d09261228585000609240a18cab1646310c5ac8ca484932c8c1248c4303162064657986917ad0926001823f017a07b2122c003047e32c411780bd0286077417e8aa3049a0924b868244849b08fcba98aa680af000c05e80568493000c11f8a451642050c1174245847e2b84ba98bd4847f000c63640c3818656c43a29458846b32ac11a92c3123e4efc997822f048a08fc658824318290916c218cb0846b08bc11a93f93086328a11ac19318ae32ac11a822f0486328a117ccab04920914655818d03a207641fa822f276a310c30d909e84935ee45914245ab1a08bc6558a8b072208945d94211995616141088243154e4ef45918ca502624b0c48f932f2b622f5a121c11f00dd084665582430b0a30546528aa705fa16f41084243b086161411a92c3123e4cbc9df823f15e654c45d3423fa8422c8a11acb1b14fe3042117c7ed045e32ac11a8c152f6e2a9c1c88bd7044b101c112423599564d245eb422f964632c4bdc8caa844b213ca0d418382920764b24866f023e060a110cda912210876001862503ba36f210dc00306250866001883d000d084e1c182fd121d02fe00180be84230e0c487420d826627420e5c7810f06072a0f5c03b007e16420f4c3bf2d1e12c41ed8ada83cb35ec34b8b5b2f51076e8848808818f031c90941cba4d23bfc2559270820f41e408341bd80062a242a38fd283770fd40fa41a382ae42d40d2906a82f341ac92880ff066e47d20b7ce55144e3b7402980bb0e160694835925112c60cf48fc416b93a61e4c513415d80065cca0aac99912d6140c3da41178cca19c204bc00302862ac203ac00317e6050c53d40658262505a017c003084d007e3009256803341d403a40038006006434384590346019401740198032007c22980032d22006400f8453000601d4af58096822357ac47e401f8006007c47e4097800600641178ebc8033000c00f8769012e072c00c81a90006007c0508acd10de0f9a04bc003003e025c22688fc812f090c22e93db061e16440d487da8033007c00c4075812e044403a915a8223094cbe14097a426094c919402f86860d140d28025852a164200cc2630007025c01783b502aa000c032892d022e00641a6830b004a05741a08348804b000c0aa802f012e019449681ba8007025c0018695040e0554017802500160584bae8a04804b0ed4417880102f1000e001816f02aa025c01783b5003e009408888750d7605ac4d981bd08ba107c6cb41bd803e055401783b5046a20bc12484a71baa09d20b5c09702aa000c01783b502de007c012811113aa21d2012c3b5105a009440491b10d3e1ac2088c01f000605bc0aa8097005e0ed499c81f702d618bc41785db1012203c34f91450e3a04420b5d52f167a091a001c16f012e00bc1da800303ee00fc70f865d0d361a7c7288809046a20bc4168249003250e41a395cb02d6287c0c997d32cfe024c16187cb037a137c0ed8ce1185a570456a41db8602402cbfc91f7242e0d3c5a841bd837a0e1c9f682f9196906f661687f7043105be0aa80971841055604b802f02aa20bc00c823502de5b9c1da806526465d748e2975b0cba000c0ed81e5176a0894a4e88751591055600f815482df00641a683e482ab00bc04b892d049900be00181e9005e20cc017800302aa09240b781bb812e57341888a0482df00641f2823502dd05560dd80972eb61a7cbae80452dce00bc001933903b606943578155037a08440f594a5041908460aa80972eb61a7c0dd975d008a5b9c0328ba1294a06aa0f5cb9523fa44547a241bd95aa338409b8b9c82ab00bc41980972eb6198499c869f0d5e006400181a50b8207940dd865d2eba0114b73981b294a2ed40038727044a05520ddc0450032000c224833129f900be0de81170032) (ReplayFast.packedGroup 6 0x2400980670585013e1b487ff062500d6866803501c603bc815403593264142015c0350056067402780570c4a0c940288e550a6a52340f04051809e015c192803515e25684a8c404f8942013c01a855702860c945fa8e88809f00d4015819d0aae0c3429a4035833a155c314862f006a4c640278051011e050c31289ef064a025c080844100ae172c03c816308a2150c2528565081e0d843eb813101b656c20b1ceb71e1e0adc77b410180ae111c1c7822f069a01e4060841d19f63a3c781851b1405025e04b8143011e015c01a93190aae114c9eb8388812f014401a802b033a1de49c18590811f0144027802b033a155c24a85d926965bfc6d580470b21014601a8557064a56840b1404f805606742ab86230ba225d402884952756013c3bb878f289254742c840518aae25d401a802b033a01442c8877d1206058c87d933680a3155c4318736806b00ac0ce85571caa14d401a873712ea1e3c9c68862806b00ac0ce85350aae00d4aa98047092a3c7a01ac02b033a39542ab934b00ae00d43c782d8806b00ac0ce855720622344015819d0a6a155c4b58bb501ce51844cc402b8c4a00ac04b819d0aae12d401a81bf04ce4e342ab819d012e00ac25a8035037e099c000862900ae128c2798adb13a6078c25484b1054e3c2201ac9dd0f3100ae04b855703ee0674015808f0f321d2401a8051008a2ed405c819b09d208148674051812e06742ab808f0f321d245138c931c8a0a3c24a814317e900d604b819d0aae023c3cc874b0e9204040284003800600d20c7c003031d0ea600183a888c7000c2c544618006275a22fc003223d085600182148287000c0a1445d80061cb21e5c0030795116e00188c288b3000cc114457800611b222ac0031099114e00193c48703000c1c0445180063192226c00326a1112e0018e168893000c5b84447800631aa220c00318f510ce00188ee8863000c465442f80064342040c003010110b60018a0c8853000c504442780062dba210c0031389107e00189b6862b000c18a41ed800607b220ac003181d10460018c6e881f000c584440b800631d21f9c003180d0f8e0018c7087c3000c4fe43db800631f21ebc00318f10f4e0018b6a879f000c58543cd80062a5a1e1c00318150efe0018c82877b000c63f43b58006323a1d9c00319150ec60018c84874f000c648439d800631da1ccc00316d90e5e0018b74872b000c54a438f80062a6a1c4c00315390e1e0018a9886fb000c52c4379800620d21b9c00310710dc6001883a86db000c216436380062f321b0c00317810d7e0018b4086af000c5e2435580062f221a9c00317490d3e0018a6a869b000c589434980062c3a1a3c00316190cf60018ade863b000c58a431b8006290a189c00307850c46001842e8527000c644429180063202074c003187501460018057011e025c2ab94d5052203a402886cf2dc202f463a40518006155c0a1829300a202f45b340e98006155c0a182931dc63a440748f0c8523000c0a18092811f000c2ab802b011e00043148c7303265f9a047c613103a14841d395de8057023c0f084a30002025c001819d0aae18a40f08057028631cc015831c83c350743be92e4811f000c04b8557033a1e643a4874b0622289c3a982910b42127424a800b0c92015c25181e10286023c18e41e18aae07845564311833a155cbaf800318e6447c21691c4820307dc24a85d909aa4d6c3508c87307d025e2ab94d50c520c4404b81010c1a184c189826f04d2324c022837686271a5438088890d6a1492080c5570a4614843bb95de812f025c05385570c524f0a04bc4b501760c4434a855729aa0674513878f04d219343238701014a1774b5380930c2618541f58ab90aae53544ba83110d2a1c04b53905b0c2a191c2ee8057036a0a4c19d805114be150c5948097189204046624311a83a1ddc2ab84950a3e5354002860703ee221c37c85d92cce149427483110c2a000ca0e87770bb2050c4e081b511fe5d5c1a0964b2dfd0c4600181f70c5201140d28afd0fce1ec43d58143127506762ab819d0d1e0c44a7f87348623155c0ce87810b42597a13bc26f04ee0d2c37b827704de4c9c1a1419d8636184c30a855706224e3402b831312ea524c55c831d0c4a191c2d094ff0b3a18a40ce831f800633c218ec003085a447c3de431b8aae0c4c31286470b4253fc55c8311271a25d4a4980570a3e14843ba948329e607a434d8a4f000610b488f8af48627155c3c48771062611a418d83172c29058e0b1852286370c4c2ab8311271a1e24b5a80570e2e585436884a315b6427425789cc86271dc43c48311271a155c21e95eb03d25ad438a87130c4a1462188c31306221dc42ab803b061a5474a24431186260c442ab866515a2044c4f5830c8123024402e8d5c8627155c18d83130f121dc431e8469063a0c5c37e431d88d2155c314869b007e56f439a807d29fe4dfc3d043138aae0c4c18e879f09e21e7218ec31309e2155c18e43138aae1a6c189831da7425accb45431b8aae0c6c327864d0b4217fca7f851f0e6a0c4e34d83128637155c3c4877118c60c6c34d96b32c290c6e2ab873529fe1684a6043178e2e0a3cb59800b00364db2189c77520e90c462ab89752bba0c36bec94ec8617127c7a742f78f125a2a119c003102e282a09fcfdf21320a8c40a8233027d)) (q (ReplayFast.packedGroup 6 0x114a528ecc84770be422880e5000e02443c38027055a08ec25a8e5527b6420418785130352106a11dc5112f1a400a11cc1431585087e9098eff0032039425a9042840f07c410d8bb50f161dfc572919324fe1da402b82e10142155406b9042812302443c98207035e1e1c1674215835239540508a60840f024410386450ab2015c2518ea121ca12bc870420f9dba12749054207835e01140488787004e1dec3c987572f1a081c250820b041e390c8bd420f841e482c8d0920f0cf624d2107c29b01ca5474808420780ae128c2ad846d08f61404384820704172d1c76e420788460cb416a91a0835f02443c38793004e081c02b81cb0f261e1c01382bf095e082c07581af1f61082e0d79206840f009c15f867b0eae12840d781b70d521b5449b8939109223940e5857905d6304ca34920683973b741598e7a836f3b048bd80eb1ed906be2c880a5a6b64ce44c5827e8123029422884d102d2011c04e809103ee128c9ad964f0ba64abc94e4091814a13440b4809d04f602443cc93351ca905a60b488a717c105a676e8ef701de39ea08ad2771dfe08f48c940a5837e01a622880a500ae128c071800b008e01a43c481612ce101a6013898d201212c403440e3894655f4a62800c814b114404380e300622cac052811506ba174c24080d9255e4a240e28f3102d205d63c4839282d314d413285e8822b00c49ad81150012002c24180d7092a181c54987350a6904569ad8187091a1a7400640e388a204549ad80e305be5f2400640e3a6b605a40b9898d13ce039c0718e7a82e71b2c0c34169841e0a0a08ac4a106ba174c9448169022a1e24093ceff099249c208ac087004e04543be924b04ca143208ac4510eae04540ba812718a105a62e984dd0b5a4a249ab8451090211fc2b4973d294a02e44c39079256640b43e2802702e650743be816882e705cc13e800d08ae1da20b9c2650b0a0b1a043c75706fe00e40b98451010e1df43c48027037e09f4974935b09460d742e984a1251205d412f81af022a049c073903e82eb3bdc8c5926f24d60f5433d8937126a21248e496d916e640e2043d2771dfe464c93880e701da12c402a90ed20863ef4052925f010e228c42f8963034a41ca0b9c03906fe1e4c3c5877f24ee3bfc8c9802724fe015435481bf04fa035416d83d481ab12842518ae4812700e404987930efa1e2401380d500ae05a6228802b0eae20a406c811502d240e4093903e82d300ac05e8430824f039c076900720763cac33d820b008e529480841159d823bf477b87731d19035604980390f2611441bf84a10946025613e81be812700ac01c837f0286189455c941d00ae024c251827d017a0852049c03915c901a60708eb280731e3c77f91930f1e1de493f879124e21d5c3c280270e124c048218e3f1c7a03b48768fbd014a358c04e87692b424c2401c83e8809f0d042c8869705b1007e0d6801f007a047cbe980932ed63c8408a8ad6803f035404a818d036617f4738801f08d206b408f833b02521644b0a931d014e4e940db819900d20c4c85c804f100e23aa04ac0951a2e049c04981ad023e0c441d1829f21461182093ce71035a0cec19985912c2a2c6498e41158f0e0dca06acd17012b10cc74e837f035a04a412b8081012a39c4049846901aa049c8478239022a029c1ec90b106a22d5cbf682e5053e431208ac1ad2c2a0cd408a4127835a019c10f93a506de045206ac1ad1ce254fc06a41159dde591207ec29f12cd02560d6809501ab289c0939614812b06b409487431ce211a405393a51452019c04a833511060e5a04ace7100ce2c6404a40938126546a04acd2506ea583a049c193032206b4b0d8b79024e081c4da8a26812302443c08732812306fcb7380910c5218ac6cd8def1c5a090422482fd0f0e109c1e9853b1c5102460488373012205a40d481a5034206fc1d586430c8a024c08a84d117624e3411f80d48127050ca4e8093093208fca4c87be8123025401d8091028648aa04ac78702d206fc08a849b09a22ec445e87c30b42125404a40918f0e05a40d281bf0076059407e8057059610f4049977f2df208ec6c481d92f9602420b2c017271205cca4e40fd8f0e03f411f81a52dce05d40b981650686072c1a5423f8b4e15a416f84d483971a5c0d481a10f42119c5d6829e82eb03f43c381a5293a126402f84d529321f0c25f849f267d03f63c380fd02ea0b7c614829e81230b0402b87870ee208fc0e580910e0a10e41af44a58c8a0dca24fc7fb053d045602b843d022a281c2284169837e42d40b48ea10eb61e1c2244169837e5f2c0b48ebe8497004c04e81948477072c5f3823f231a092c11d917a85db0bb46b18af8893b12bc903449b822a093223ed0e321c212a4872423fa486491425492468397482490584a9240d04560e5823e821f45ec90796db113e21c4087811523ea0cdc928447b9dfa499c257927488db3b048c484af2319114e3008dda88a3136456d8056888f07dc0fd81170ed106560ca8c6886d31d5c18a430d895e015a16cc59126aa5852161d38d00ad02160428056856f04a4153c03b0359053e0d981ad0322053c9e042818ade23aa0fcc373000d078e1d1970083c31f3ca0f419d87720a020cdd423256d058e24a80568203189c09085d72ab227c206dd83700ad025e2ec8056811f5d9c02b405183f2) (q (ReplayFast.packedGroup 6 0x161466d8ce10c3a16f48a383b506e6089c1d1824303da086c4b341a383463c5211fc6130c2a02b41f5423d8df6015a11dc55900ad08b629897b481971d1406542278b0a33845fb8cdb18be4414661421f85fa0bac1808354843324a456e82af052e3e020f4d5eb03d1083e76984a909623b42002c4d900ae083c10c80051dc1086625484b11dbd083e26c820f00ad085600182a9055e39ca107d2251dc612ac90f420b8552420a103d087055242f20f9d085055242ea0e5c25f267106de459927080a7200402941af800608b426c80571da60a744e341a3a54a12bc94c40918122000a0bcd1e325460a94935417580020caa0b7c00302de05d42559161053a477a0baca01000505be75a8002810f09a4133807f800601fc479808709560a948ef415187e2000a09ec267037d049e09e9270822b3f1c7408fcf09b20c32087c31106460db207fc55300ad03b62e690c90aed03ae31780bd0881038e00c95bd140900961a0802481c3415414f40cd819a0eca06ec5e100ad03560e781b100ce13fa066c3f118b5031e1dc8342814b0ca41a1409ba10208542c8404da012263400184d900ae12c4254804c8127011c25084890cbe570c468896b09622642048ced3054a279494b40879e2e12ac94d407f896212a478482a51da101a63de824c80ab40b418f404d9cfe0aec784402dad0243b2002d21d095e4892001c005043600140018069037d00a63bf821a8007000c0028029037e00b412c95c32ebe199ca528bb5008600e611383230685000e0028029000600e422882070436001400181bf045201340488822807300140df825d045200e410d402d805a015400280270542474c0f880270542001400191d308a201ae3c7821a80ab0014016805504361e3c3b440558006001422885290f82086a016c04d0e6500a60168029000a013402a879304c50156014804d000a000c3368450809b000c02680048053000c0028029005a01363c5878508a100a6002821b0006015422880050efe1e4c013804d0052045406a926924ee3ef493f855d07a901560028269037d01360028251037d00a60148c37163a000c00281bf04d20132014c00500521c5cc3c800300520014026c5f908a100a673d8003000a009c77f802903e21142014c00505723acc3c78754800700140148027037e08a4001806b009a39ec15c8eb304a209940438eea809b01ac0018005037e08a4014804d0a6a094413280870bd101360268003000a06fc114821b2b420152026c06b000600140df8229005203b403f825104ca0134043c093043501fe5c4898c809b2434922804d04361564071406b800600140df802900d614d403481f880d7000c00281bf045200a4013802d2b4201a413188c700d60ae402a80e080d73d640768eb280d308a4128826504d2024404340559f7a1e3c3c9877d01223ed47d984b100aa015c846806a80ab039c0768f2a800700140df82290052009c02a8d6300061a84507935b094604b42c285d300fe01a43c98087810e492a03fc21902864fb41bc965f0a52255477f815720e50156023951d294a00a4468899901ce25ac002802903e21da2029c80304f900a6014802d84360012014c029000a1e2c0ba4029800a00a4399878b0f0a22f2014c43d000a126424a84bd0e661e24b1b8126800b0014063802d05be15a421e80470e661c3c0298029117a1e0437c975d003100a606380290009014e34c89870b5a126483c87c48063136c02b402d805a1144002868f00620014063805500a637bc6f68c972169015600280c719e633d464b8ea080a703c43ad8e291c4e325a018c0050f02484c93880f11dfd00b600280c700521ccc00240298f0e087a002c0c7036e00a4bc680048053031c25a81b6800b01548d0851101363b74029870b03e600c406381b70102001401482e3176a06940ef80a5005a08a4260402d818e015476e8053234200c4903802d036e0204002802905c6083c905816f00fe195407580ff066247d2052cedd240e00b4232920b10b6217441f88e502f22782018c0551dba06dc0d780c700622e8c99c870b0a22128c9ad88550452069402984a1098e4cf419b80dc80ab031c0db8081000a00a4171823b00622e8c28880e5047d00160db8027018e16742b4856d1bda2d546c6800507360bf4072823b00ae0bec6a5975d04da1a540d2807929e639941ee83cd0dee03340a84029839661d40e580c7036e01140d281a906ee08f401480a5241645ec013820b036e031c9038683096a0b02014c027041608f48bd80552342077c01481b7035e079c06389cb04da1a5417681a304ea1c6490782d5021d08f6013820b036e031c07284b50a21072e063978d036f0b3c06341af818e134404e81b7047a06a40e593db061e06ba11ecea101e242d20e5c0c7096a13420dbc0c709a202740138e292412389c871829b149647220d7c3e71ca9068e013820b03be055c16940eb834647e2063c169018e03ac56b84a5036d03ae0638591144e009c0e58b9902d213b43c681af057e01ac2aa80ea836f298c90941af836e009c0e581690f1a06bc11e82be818f031c39940dda0d647d406e91f8818f072c063816881d7015c251820f095e03ac7d840c78f0e031a0e5cedd1cf6072c1558299004e3accade8ecc84770c0417582fd06aa114411d8eff0f0e08fe01392ff0536) (ReplayFast.packedGroup 6 0x3a4162819b0a8e0be416d85c901020c0c1c68117017a237c42c8443233205641fa812f0212048c0588cff17fa1f941d1914283371724181838d256e066c491892b07ea21fc43691990a7204bc4e742db86060e342d2804d0a9a222c0cd892b07ea21b418296ba858b18bc17c858500b603a41c6811702a607b416283a3052a2c9c66642c5817a016c5ff8dbf15dd0a56040838d02a61f941d18ccd1aea25dc15b808c83bf2d2c0ef8163007a00ec67f85b883bf2d2c0b197d3011a14843068976830717fca054117989202f460282f90b0a315417c8585075a1f9405b811726b6060c16280d50ede086c2a4830123fe3e6c9108471009a08f414a880f06820b6cbaf81de85b7016c0ab97550cb2316a162c2f90b0a045c9ad805b0b861bdca998c5b01d2016cbbc892b10da02dc17c82fd04722ef450980c505b5060e05b82f90e460bdc399411785f2161405b8183022e0b14391873305be0bde37b953318b626ac27e847105b701341718c4e858b060c17c809b043654cc62d87690a8e1e4c4b5418385f20eb402d893101360b9c10d80130dee54cc13e82c518b5045e29a961505ee1cca00ec01d001e07dc0fd8117017214d2080c163030502f607482db017a040216dc2db160a0be4074810101aa016c0ee83092986268c87b80ff189d0cb6996803085b7016c16d80e885f30be4074408f8476023a17cc2f918b602f406a805b258e318217cc05b18c20e441128bbc836b189c09681b485c302f406a418380e2015a02dca9100b6050c62d415f8d8608f437b854d111646ac06a405b9522057c07481830c5e016a090c12105c1060e19682f90656060c817432d85f201c407494011c020374058888b0a9a24ac436887c86570e8497042f980e218bc074810118065ee45fe8aef0a8e59249fc81d901762ffc689840c82bf18bc54880e902020be460280e902be0c3c50a81d918a65ee457f415f8ae2047c0af8183205e285217cca91065618bc17c80e88657047c1864329a6b64474246431781aa0a441714315831a07b2187c5d725f90c362f18ca8861712bc01842f98202301209cc48f2956058a02dc585023e178c62d8101180a315453892c300e224ac43682fd00b63122080c2f90202610c5828c5b0202161462a92c31dea247a080c2f918b604e49fc89f518c240bc582892702022d9209cc30b0272100462d8c611ada1512185c2f918b62c146b69649017608e462442fb81160f0217cca9118b6084e2e4821285db189c2eb96391b1255e470f42e5979e110c2c7897885c70a6c0b182a085c3189c0da42db870604cc70a8bbc844f08f40fcc04d02c6015a091c077071a03cc22180bb07ea5aea06ac0d519c2089c16d81d9158617241da8cc30246084c616412381aa338411382db03b22b0c2e4936b2cb6248c43f88f5123e4efc30f8373076a048c62f881907fa5044b1992e719ca1f542ca9199074616145cf8cdb1b8e013411e880e8247048c06a8ce1044e0b6c0ec8ac30b920ed40cc93bd288e204c59f8ce5017602c4a7484e5086e07e2091c0d519c2089c16d81d9158617241b983b5021204b491e8635124224ac36d88df19b6330c0918bf712b24fdc203917d0f6e110c5cf837f0722339411e880885b703541b983b505fa086c86242d5819e4f0211cc2fd09c103d602b96fd0539035611c83b5044e03540c681dd07562704bf090312fd2599408480b10b4a025c29481cf00f202ec07a90f310ce336436d93f7198103561bc82270756046c06a82d51382010c0ee85db29860b6416d81f504920534bb0824b22de19440648ffb1b0d0b6e11381dd1382035416c85db0756046c16a8043076a5fac616838305b635d406480a10e66378a16dc22707560cec1dc83150e66026a16cc5db0c4a11ac87e81e707720c5206ac2d5044e0eac4e080430c4a07740c6811b067e0d0419c83790bb60b64616814d03c603541bd42d9876a089c1c18d7505b228dc064c62d0046032447442d98142113a16ac227138206340ee85b7039e02741d5804301710b4e0b18520818714c4061425f83ee097a167c8b500050b360cf97ba840f081c87241f383e6438a165c30b21d90b1e0fd83168583226492f42bfa772000a15cc00109e5092e005824a843b0c9410e42af859a000a0f1c7e503c508260fb8208855b128424242ab8942122a154c4a1090d015e26e80568543135402b429d89ae015a14dc55500ad0a6637c805685231bd402b40898112015a145c6e700ad0a0e36f805684f71bac02b426d8dc6015a12ec4c500ad095e37780568483134c02b40838106015a116c5d300ad088e24c80568157125c02b404d8bbe015a009c28d0cce0a2c009822304b6000c4a088412ebe343c19580ab2a0a5eec50c97ff0cbe002c4c381f100990616a1c8184844f089c0a18ac3045a30b4099862f04f601e402b807104ba2ce46618b9f00b2339437d938d04823342116c25d173e089c3178143158609ec03c8057076a095c2b88b3919862fdc02c821119ca22341368907045a334213dc3b5044e050c5618b3919862fdc09180b704220304a51888c84db176c3f286f10e49097659c83b5044e050c5618235860608d212bc2570522089c317858508b1095e59c8cdb044e050c56185852c961edca208ce4848314c40618bf6844f089c6708ce516720d6c5fb42279672)))) (q (q (ReplayFast.packedGroup 6 0x24670883c71c8d023e0c6907e810f029c984407f849a01be08e81a30a86257a011c28100450156055828b006100ae01580d4809700f47f540398c8e365404b402f8c92037c2a78096803701bc02d400180aa00dc01481a5007206fc000813d007609c49c48343160e086c3c9877d2aee266400d802f06460a7c0ee814301d64b141c58391079500be0d28343053e077422f810f147d006e977936c800301ac02a80290352069401c801b043606fc3c9802f049a011c00e80b9013a012c126808100020994102935b25664e1c2bd8207205900be001802f008e0aa428380930fa25eb2017c07f005d006e001806b00aa00dc0148039037e016c119815106f21e4c3be8363050a006c0b7824d02ae083c0bc401b808e02e41ce801b013a4db41de8531018a405a035c06b0051015661c8028806f021c0d280290072024461c81f110021edc0df84e30b0a00dc133804500aa023a01bc1bf0b0a0ee406387ed045225ac10d87570efa1ed401b8003004e00ec12d870912b64c04a8e8998806f1d5c215896b0342029401b937b02de00ec089936d02aa333a01bc54d0a8e1b6449c8cb911ca08044ac80370cfe11e20d0c05b019a0fc40b6c547073902460df81a509c616141dc8081005206a40d080390696000402281f101221e243df409184d2099c02a804d265a015a02ac26904ce0aac02a4087810e00a2047d35b0499021e415821a80ab055c017c09102f100a60148087037e00e40d281a1035207740b680550e66031c3b485db07721b947a48269066e2e34366802f08be0b0202ad6610bb6031c568808f0dee54cc3c5831107723d242c287c70dca4dec02a805b065e269422f91b904ce185c152800282db021c0df9827010e06fc5c1803903ad021e014814303ba06a40d081a5007206bc043816d03af1ccc3b4416d8c5206fc1a5876904e209cc6a187c50f1605ba043d44d0c5206fc058800102da023c015935b06ca021a0d5c7a10e69021e0df826504d20b9c0d58087258a334c07b8865120214ac662416d84ce099413480010c5208143df81ab02da2b120d7c02903ba06a40d081a5007206fc17381af0002099c1328045066e1a7c0bb81d70e4e05b406a80030d3e01140a186290c5e02e495987ad0fa625d44a9850701fe11049f684350e7a2ad20ebc629011e02e428392b325961eb49f541af8ed21ccc6a18176814700ec3d38fea8053028c0d081a5007206fc014859f0ed21ccc4ef878b02ee0d2c9f2827105be05ba0bbc08103c900a622380a3035206840d28039037e0004133826904ca011400180b9005205dc19b869f0d9a016c0668151074e11541ce81d90a8e187c1c48dfd079228420bbc20502ee02049594177a05a09d402d881f02a206ac1d34029808a02e404e81bf04ce000c1328269014606a40d081a5007208a432e86a306d61c9c01481ab270e4cfc428907725423c6c9558177256100a60df826506d61c9c334865d04d209443e981af0052160c1168f710efe2d22014c6690cba1f4c0df826504d2094413385070af602ac0eb81ed030216dc01441d78f6e0b9c0ec81db0b6e1fa40eb83f5050e0b4410585c7072223dc543420b817e0b420edc1bf04d20944014c0290d8106be1b5865d04d2099cbc581570a0e15ec103415784d2099c043824c814706a40d081a5007206fc0d7800104ce09441348265008a2e0c4d3950701721f3c0f680a3013a0204194841702ae0dac3f186e50d82169402681d7010e22c4bc5415797061a7c19b80c70d9a055a0d7c0c70b3e1da44ef836b01020ee43d081da818f07f40fb80c682af016c133826904ca2e0cac5800302a2269c3db87cf0e2603341c48727076228444ac82a502ae3c6a0b7c1af02de0932103c0ab00ad059e2a681a280a71d5c10d403981424c24ad080390002020420b4039af9657ac050821b051e4c24ad0975f001a00e40df80810326105c0b3886f00a65f4201cc1bf01420a3c333975f04b202e40d28009007107ce3ac879701a9067e2d285b5054104be14c823d06e100b6016812e813f4e94b0a402da6be037c01680d50aa21ccca169112805b4d7c06f802d0a86153465f402d837e027c103819f049a099cbe5802c833f067c4fb935b02e623f204fc2070596276404f81f2840f04bc3c281bf04d223f2097c12f218907ce9a0824c81bf037c0f9866b0ac21cca06fc2071e96082c7fb8f2101be3a9c09e82072739082e1038f4b21c65acc15d9106840f0284af5952716d107ce09790ba83d30ee414f41bb85320352097c12f086606ec0f48ad72f1a61d20f4c433025e06ec0f995bd0d36430439a80450e221c5417e80b9013a048c29181bc83773afc83e908101421c5c399873505321a64a1481e8825f10cc0f981bb1d7e420438b87330e6a1bb409741bb83e610cc1038ad7037601141028506840f07ccade869b21820114283820b052e081a105d0a5095212ac85497411d3507ce87181f305620a5c88395bd214d06ee0dd82b1040f11f4ba080028377373c880974109563aa2097c699040e11f4254820a8247189404b8648822f25f4074c3e500b502f614880d480b7016c05e811700ee2d9205ec11716ca048c62d82f90bb603a4181805b071a045c05e812f03ba0eac14a810913b606ec3d9412f81d20c0c02d838d0e622c12091c2f90b0a512c495886d00b6) (q (ReplayFast.packedGroup 6 0x16a0dad4ff01a906be9f0805a83570c7c02d41a7a03a03520d1d42f00b50686b43805a83275a9c06a4181ac7603520bcd4d501a905dea23805a82eb50e402d4171903a016a0b7c3df00b505a6144805a82c320ac06a41578f1603520aac78701a904be3be80d482431dec06a41178eea0352087c77101a9041637b80d482070fb402d40f58326016a077c32300b503ae3ab837881d30f1412440e1884a016a06bd2231dce12bc91640c792ee3faa062d167232e08c4952405f80be050404640af8506035203ec79d00f902b646683a881071a642b482df010502ae9d6805a8153600418a81b4814b1d5c1b9409f878a0db204ace5507b217c2048cbed07fe3092047c627024207b40d940838ad2583467f407d8ec6035201ac7710069002e316800a80df0a6c06a406983ee020c83c82ed0241019e38d86b90ced013e25b858d097501260248eeb009e3ac415a8e7900023a7a027c04900ce2edc02780670e662eda033ceeb2b7a3bc415d978d1cf101463c980d4809f1e247794049857e3b6c0248eed01de39e425a8e8a80933b6c0278049043d013e76d8ef105623baa024c7871de5007e567805a801b08ec06a400b8c5207b2003c11f074205140c098492675001600385b5000a002c0fd81f5003e016c024800d009e42ac80e8372809f063402481d3034e002c0fd80070296053408185ab0c5a218499493c0801b002c0fd9121001a013cae6821b1409013e0068049001607ec8908005025225b45398f1104c50036024800b03f644840028007029607440068c1d0252424c3bf896c8093002c003814b2749007e005800702964e9400583c52cd20f1400280070b6a16ac0c681d3034e002c31692eb2579003601e8feb0536424a005c00b03ba007c0fa400b809e001c09480052b0244bc0fb800b0dfa0dca005c005000e052c04991212b024f02002c00500de01f4043818d0016074c03e806f1382003400280070b6e16d42d585a50c5a07dc02480af047e016c19a80510b6e16941a0833b014901460288d848017003403e806f13820014003814b0b6e16d42d281d1031a071406b81b3306a189c02d800b0f2616fc19a808f1b09002e0058069011a2cac07a82a9011e1bf429a878500cd023e19a8341067602940284069810e0cd4133826900d1021e37e968a80fb086c006406f800a013e0d29121003f07f408b400d800e052c0c6800d034a4484c1281d2801b00145138733000a5854513869b000e16ac0c6862d001a069c0d5400dac2a2704003801f068241542254005800e052c5b981fb03ea448405680070296053408185b70b6a16ac2d281d1031a18b40e981a70c32218400280e3001a013c0df806f04c609a40e5806680df1e143e2806780de00c2027c03d011a5bac133836704c605dc1a2400d8436038a002c04f001a001c0c680ad03a607ec890814b03a2001401e808d1fd60a64033819f04be16440968bc280cf001c0a581d1007a3fac04682990b56063431681a70c321c7c0fd91210b6e16d43c3877b0b220954102828d0d823fca002c04f001a001c0fd81f5224216d42d28005023a1e1c3c680310c821642002c1fb2242323464985910f0204b40948187042a0012027c00d000e063431681d303f644840fa814b03a21cbc2af8c8d009e019c74a8ee080cf069c2db85ab0b4a00f404680670b221efc378837080cf16dc2d2826b04de20341b8400d83f607d41b98007029607ec0fa9121031a074c31681a700ce07443c4878f0f2616ac1f3898d001a279c0058811059e3fac0cf40678682086c07081be80a302440744007ad76014400381712d764b04028803d03a25f4c003826b00ba069404f4007800e01f40334007ad76014402e81d1007a3facbe980072bc204ba03ed6bb00a201740e8803d25825f4c0d2825504b6027a033d6bb00a2017403381f705aa019c02896bb258200f40e897d304ce069c0d2818d0c5a4abc9b78205144e01f40d54067a5820144b5d803d03a25f4c13c862d034a069c003805d04361e4c37e80a700424f0c9574051800e04b496081a7034a5aec31680ab00a21e3c04382b9274a019c0478333012902963c7880d053d023e05580512d764b040d2812d000e023c043c78f0f261bf4052833500b601a69ad824d00d211441e483c7041e46da028d6bb258204a40558007034e0694af0818d0c5a15d404380c50dfa289c19d83410f02031c028829f278202a498f8d4e818f09fc51240c5810e04a4b5d811b258215d48b780ab000e069c0d295e1031a18b405381610b220cd419d83411a72016c95e859d0b520a7c406878d02d233bc0628d4119ed031621b83c7037a3832043c1292d76046c960857522de02ac003812d034a57840438a27014a1e1c3c0805b02d2061c002824d00d210dc1e481bd046d02ae00395e106e502967b386fc81330a4414d81f88123029450b400782524b040d381a52d76063431680070122029c97a816102ea4502048c18d2d764b040d281a70122016c05583e4812318b41e280911c7a02646c291d3066a267a048c3c501223f1406282a323b50316723862d0133029c95e4091878a18b406280a70132024495e4099814e18b40828f310666019c04c92bc818b0f1c1e491bb01570cd4b45409383fa07ec32d805b1b0a024c052c3c9078e46ea049c1fd03f6196c02d8a171b09) (ReplayFast.packedGroup 6 0x16d401080310b0a0ee406940218022015400e800d023a02240a0814b029a051c2db85b50b5601342948003020a00ac0c6862d0b0a0ee40fa86f1247a203c3e3805102aa04840b580250b2200840d6833704aa071c0ea86c1030a142c5334055801a04742948011011e015407ec071013d015600185850772034c008800d023a023c00e804d0a52041402a803104e616cca83880d00a205540b59109033a080c19b8341020e05a40a8838881a74d6c4ca8051014f055c131409f871200ac17e8a83125621b401980fa811f076417d4003800601c4008984300d302c4015838905fa1964558401fa1fa00ec2c2935b065249840d281130329000e1dc858500d20134082800303ee20342d98057006207c44ca400380d2000c1dc810525d216140089843009a1f34be48055049a00c4a83815500a2026c10183370172028400f83f1071101a60588011308616141c480a302a22ac401585c50a9a48f4319892111f6004411c8abd017611c40bb804fa576446454385f32bf900ae006802b1581008e0b1804d013209e402080228057004400d8037023e03740f481d9001a00ac0bd83b7037e2e6c14f8e36806f047c008817d005707640d6803b2a3a592200dd843002300ac00d800d166e047c0e1800d0022062c65f8ad30b0a52fc6d88e871032335c61588f1121634dc3f2830d199e01c40b084710a8630cc02787b70d86065a008c11f001a2b4c0e18243185621e45cd953d2a0623e43ef858519ae10242f18cbf146203d405b8261199e01a44488985104e4eec39c85f3102600dc00880d3014e06aa01bc621006d01a6006980e806f14a401b401b805601a400d808f013e35dc12192ce813f070c00d8409011e01a404f813725e1027e08f800d1c0202c404f82e7060603f41d083b716ad027e95f892b11be110caa08658811f023c2c28a21050204aa047c01b19724b0c48f953117bd01a600d8069042a1614af48cc480d329f400d403789f211c4037401b811e006c0348585247a070c17e8b290a8e2ccc57b80ad0b7a295c01b80b71f263f140288fbe806f204c95f892111f6151c1dd811f010202c432c80712a5a000c5e99557035200dc1668fca811f0c4400dc0690386047c0a2830d0036070404f898905fa0fc4902825b037d01a608f808f0346362431385d72c9a085c0a283a1061e049428380690382087a10bc8cd0385068e04781c303460fe457641a3811e0fd408f8217028a0e8410f81a3064e56da10bc1c3119a023e0478b3b1652187c84f408f9676171c047923d0c6a247c9df94e90be6070c2e3923d0c6a24ac46f886d124223ec08f8b291666151c17e80b7088603ec27c838500e211c457b80dd14e1023e07a800d1b124ec4047846f050202c42a392bf124223ecaed92ba842b570453f41fb8b262fb20fcc46f049107a600683b2838700341d9831d038607a411783610c3e151c9e4854b04860d4a0f4c31d0b260e720e1c31d03860d6c1b041c3863a171c0e1923d0c6a247c09b81f9279207a4a81835283d307a41ab41f98b260c720f4c1a30f6e14fc06e9400838704dc2e3812b276210841f08c3101e905e6315824900de058c12880af036a07ec10b41618bc601bc0fc40b58c3e0e72015c00d00560e1c18d83950b260d3a015c02b001a2b02015c00d03da058406f817901b202d40158ff11ffe0c0c178843b14aa07a47f7417982c200340f680df00de54dc48f817914a6037c0378a7b0b8a030411c4179948e54c453741618a8e2ac2015c00d03da036405a8fed00a23ffa006c2e10c4a00340bc862f02c200ac0e18059019608ba0e1c2e10739058610a82e1063900ae10a802b02c20b841e741618c4a00340bc802b02c20b841ed4161838600ac317805902c210420e1c625001a05e40a18215005618bc5248ab315510036170800c82c358745ec400d801a050c10a802b0466103c208839509221734a8f85ed09260dfc20586c302c222740e183f2846700ac1de800d042a08cca3893a9067908ce48288f5001a12440a1821504660c6c2e680791b8e1604a9c8346846724244488289120e26040a1949f069e21b444880792a4a14ccac28109016208ca144c143042a17dc1c497c70639085ebed867683f305140b1862b017a09e40fc87e5075e4be4020897b042d0a1e0388098850702ec0bb4181808e0aa4283869d2899038e0718f52824f06040934247848e0d22140ccc5026e2ca213fc44b053e038a13dcccf01962fca11dc23b0135091e12383e284f3013418b424780b20a4a111c34d04460a4a10cc2190bde56f41234223837235dc22d41e79696023411182a08047008c0694049871a01dc024409583ce0d14930809522de424a13bc1c9000909d604b82a084e708f4111803081ab1d5c16c4087810e0352137c7571691097e3ab869080270f1400940998132035212cc7570abd016e95c805a84a309ec06a424985c60352066c3c5019900d601a80d4833b067406a42438486016a0b5c16b01a908fe13b80d48333066402d423b85ba035211bc8c701a908ce4df805a846321dc02d421fa73e016a10dc7af00b5085619280d4841f0f1422640118022016a105c2c900b5081ebf5805a83fb1d5c21741fba2d203520c2c18500b507dec1380d483eb415406a41dbac8a016a0ebc7570ea1074e9de805a83975edc02d41bd9376))) (q (ReplayFast.packedGroup 6 0x6ec4d785770886165c23780e508ea09340378c1e802f000c0069181247a4fcc4c78af68027006c00180710722005c084815910fe2364009800d185622fc5f9401b800601c41c880170212056443d93bf00261fb40068ad3000a0fd4a7580e0802f005c0388003001a006c0088021003a2e6c18198608043000c1c885cf001a30ac09983f705fa5b4200ec0030722173c00e87b7109500761cf800d0696033417e82051bbe47e200dc0030722173c91e86351256237c00b8445002100660018b571836151c0cd401780e2000c1c887ed02a600340f681ad01622b4c91e843f16520bf432c4013800648f47b24011802625c446f800307220034008844305e204d45f94011802625bc9f180170332004400a4017801a0244961913e80271fb4006829f0026000c1c887ed001a038c00b81bf0d8600645c7811702ae006c5f4808704e205cc163807e8037038c0df82652b7a04fa00cc00d01c606fc22e826506b1005e00187d72e59005605580ef02ee038413b82308027004400183910fda0634040800d05fa004c081829f001e437419889d8801f06a4014800f1c0e1e842664013801a0a7c004c0a10172011400481108023000c1c887ed001a05c414f8011001202e4050800e8023003414f90dd08a6001419d816f13b1003e01480192d6a1332004c04500520062001c0110056002400781d92c924fe406e80bb247a15340098011001e07441fa802b27f248f400485bb01ba153431980032bb6248447d866f01620ec49c2839c8007000c1d3802b0012003c06e854d00224fe491e964901760764009c11f035a02c417e9844801f29ec007838900562ac430f94110012168c0089349044a2a1c1bf805a801f000c5624009802200240108037001e0424002801b1246247448f93bf001a000c6c886c3005600441c4801315762abcaa381bb0029004e3ec8db901c22a1a007c021006e006c009838905fa003a00ac003003a2b12009c021001208fc0048025006e5f4c4b08011004a017cb5d83f5006e023400b80150042006c48f93bf001a000c6c8802b247a0024361862d053e00c4019873926da004c72c925312ee0e043ea963302ed00ce41387d7158900c61bf88b7158900960088129004a076415b817c804b0084004801b02520e2417e8025047e003a012c003001a06fc13f80450475008600486c3000600ac008818d001a189c9fc89f7015260fc96b96390f6e5a6ca3b8021016a0e3cb3185c70fae1fd2010c003001a0a7c0088a7b05e2101c03592291dce486c07398868013003401b80090c4e02a4b2692d7016258e4283838914f600cc178802b15622ad432c806f0201002601b802b001201c41c482fd0d122ac2004c03700360024173800e803b00ac532817f14f5006e00680031b224744015400f8006004449588df071205441058ac5150e26e453d40098006003414f8009023207ca004c0370006003414f8011001216cc0078157003a00841c4801b0062035c1788a7a8037003c29480fc801f00242d98003001a0a7c015801b00e2003c150854d013d003e0158003001a0a7c00485b3003616a4008818d0c5a01045e18699001e261c4fb812d015260fc03e87c900ce2fec0b2839f2711006e006802500ae1a6445e80a905590026001800d053e00ac008818d0c5a002400d802501061a640f28735307e1c5c9ad82df010d00960b3824c8037000c006829f0012004400e8021004a055c316801b00320114b5a84b501721c4c27584172cad00962d38d031c9e0c2c72f402182ae000c00682df04fd00760c6862d0ad2189c3d084ac801301c403480090037055c001800d04fd0026001800d053e0024007807d0e225ad400c400f80220634007801d0146000405c89f70496061c0cf400f801a02a40c3802503cd0026001800d053e00ac008862d001e00ec020803f007a0adc0548cff2aa200241388313169605340bc806d0026031401040098c5a01f401a81c50b7214745a140038056013c001801b001202345a5804104f2004c07e40098b0a000c027801b1696013401580110c5a002400a801702960174b5d83f500a201bc9b681df0e721f54413898327c64afc2c3405180a2161400d80030056004c31b892b11be0e2453296ef150d0146027806100ba018c008814b00121614001801b169602f4026802b0c5a1f948c183a30b721f34129880f0c1a12340d381e700420144115404f8022610c001802b0712013c2a6888b125621b45588a65060601ec998404f871200ac04c8ab50bce29ea019c02b0bce0e22010c37d14aa179c52e40138a8e14ec55440038056004408280030042013c4f18013049a153401981148027013c00889e300aa0ee42c2802100060414015935b010e09f4ad081730026098c4c681d3025e151c29d89330a462aa202ac04f0042000c01581050b0a067410c935b0a9a0932027c0030042009601580250432151c2a6808b1561009613380872b42009411b81b6804b00ac2a3854d0a76022c55481631c9100860018025009e038c010815503d5013e028813d014d0086012802100de000c00880e302aa1644135804f26e6060c7f5806300ba069a027c0250a5201c408f809e804b00ac010806f0b8a14a400180110cde161491e83890c6605444908abd1562074c47d8471016e013a010c003020a003408e804d00aa) (q (ReplayFast.packedGroup 6 0xc005800918362ca410e80a5197e066c5c5885702be2f7a005c003001259d411a8cb71716002c4f98bde801701c403c82268013000c29485490a7a153c2a88301001232fc65b86250286048c04b81630c8e2ac40ee80eb165208d4b418b8b18360eb411e827500ae4be42c283ee8013000c2a4839c8007000c0a9800d001e07b400f800b0f6e002400c92bf0a8e004448f89231256037c997890110da10a4216831d07622564100810b0a7e0424086847300de06b41de801701625554ac297c708ee29dca5484fd035e0fd403981890e121aac2ca81750ace52d2008c01f0c3e000c004800f063a054c00681ed003e4f240d0400f8022003c0828009003e02d400587b70b0a0e741b183b1003a2684100804d03f20ef2007c003003e17240048011016a18d4495886d124621fc47a891f277e0e741cb854700ee3b0c20a836305de0fec32c80f9077a02c405d817708265714c2d85990e72056c08485850306003c1d840118022007c9618923123a005400587b70012000c1d392c908290056105801f0022187400483a721220d8a008c009002200541eb8009003e000c4b48356802b000c006818d0016054c2b480a90fa227dc00a818d0c5a002c00081e52eb6026a00ac18d13ee002c006800302a602a42b4862d0002079404d82030172028416b401180120e74001801f00161edc0048153001a187c95f8923123a004405483bf25920f0c00a909106ad004600580090006006c038807900ee01bc0b181b500425f242bd87c900ae00440dd841e80430024126829d037608b41cc401b8162007c95f892b10da151c07d80090035007e00481e88017002400683b30016006400ec00300f20024127801b85d60d8a00cc0090739005e0048003063a1ee41de400b802e002c3eb80030b92002405a86351246247448f88bb02a60d8c20a80bf12d204cc4ae84192b221ea409d89ad0cfa5952005c0170016000c2e48009016a18d448f88bb02a600341ce8363074e118c20a854712d216144ae83bd072e139c037809904f202240fb83b903ea02149ad8bc3012a007c11b40178012005c1d3800b0c26002405a839d06c6164c84881990639005e02680bd2305002e0018153001a002c00b801d05a6006414f802d03da07240018153001a00b40f68813001220641ce83630a8e4a2c20c81990829006600185c9001202d431a80bb0be624ac436892111f6026413c807108de0e742a384f725760acc07c401780de0072005c00b001202d403780190a52000c2e486350036247a005c009073a005c0018153001a151c06f81ed001600741698193048a033c13b81270412058c0da80d1019e0634006829f021e026401182790baa07ac3ff935b0129007600483bd001202d44d0800906c5005e00185c9001202d431a891f002e14a40378019003705749ca83bc8033002420889a106c1005e004801705a602ec0b682e70006172400480b509ca02dc1ce401780120e740ae852d0779004612880af0ced003e09c8526801300440018153001a0bf400781ed031a1614054829f0011003e0018153001a02a40d089f702a2064415b80b880130204004800e8023006c00b8019002207ec59940118022005c001801b0b9248f431a892b11be007456c912715d90076001801b0b9248f431a892310fe247c9978131042246645a64011803600642a380170006172491e8635123e4cbc008801d04222fe40109561004a267200ec01b0032151c00b800300222cec576802112d200945964019802e000c00d85c9247a18d448f932f165208445ef40178032004466280170006006c2e4923d0c6a24ac46f8bdf080e223c0e94019802e006c00185c905fa08e412780bb00e205440bb40178006006c2e4923d0c6a248c47a891f277e005c0088c2f183630942a3801d003200840128c1f0bce2eba012c09904f20224237935b091a509c34e810921410086001807905fa093a00ecc1b0a8e000c0a9800d03da02b457b80df2aaa5dcc60f85951b8e01ba00dc003001a00446718cbf17e60bc400d827b018254c443280b701e62534143401b8022003467180171856006c5cd83ad0006335c2e18bf3080e0bc465f8621043602dc1f882e9050a235446b88c9115a1b6c1e882bd063207fc891401b801a005c008800317e6101c178838d00ee08d417288190435005e001800d002e006c66b85c317e6100c0068cbf000604cc1c183a505e2333c87b82872da1006e1098002802f000c0088153001a338c6c8923d0c6a24ac46f88bf17f1004e0f690c480231fb400980170036000c2e7800d003a2b4c5178cbf19ae28cc6158565002251f4010986119d257944bf898100f201cc07880e50cfa1a9cb2a89072c4a1d04a6e401d802e000c91e801d128650440088af6803b000c2e7923d064218d200dc00302a608a41898048802f004c00b81510021005e00b8013000600340a981ed0fda054422981ad001a03d4077829f0012040a00bc10900060e442e78153001a005c0f69181247a3d9431a898f00f2247c59489010a8e26bc06f859700de2cb44ce80b2802f005c00280e1003648f4a08401b800600345f982f130c1005e08480030722173c0068017000a0fd400d8c2b2bf621fc00888d90889006e0018391002e004c2e7923d1eca18d49f98079123e248449580191836309448086db11be) (ReplayFast.packedGroup 6 0x3000a18bc03a800100aa00a4023800500062bb40ee8053217d000602a8047004e00a4000801b003a00dc4328869265e21fc0328025287e002a002c0090001000e0008003000a07740044005800606344fb8007000600040078625005e018c1d5800507ea27040218109001a063400c8011157a01e401e837f031e046c3f28ca0800f000c000800f0c4a00bc0318047000d003e00f8000801b000400d814303b200ea001c00100060026033800c80070064000801b001201e4001801d01f5000e000801b001201e402e886b0006236c0208ad88013050c312862f0032000400d899b14a603040158ac50bb654c401f803100ae0034432894f00f60dfc54380f7006629943f280b10d86215c4068645029d000e000801b10ca21a4436932f277e23d443f895728ea00d40018b3b15ee176c3f283ad006600b43618595101a00e43e78b328003005400080550052011c00480610025000602a8047004e008c07a8625012e01140df80010366192c0d8804301720284362801704ce0994134894b06820cb2000c0550002003c3228020808b002402a804700524eba001c20d00050106893800280171c0c005403d8f66000a01ccdc7001500de4a6800a806b013c001403196c2000a016c03d000500ae02c800a804b10d4001402387e2000a010c00b00aa0084bcd40158016000c029800d004a03fc02a8021002a48ca00ec0b70015004e02992268023000c55e804519b900360058055003a037c008800300160074012800c80230154007400d8042489a003c3ab138202c40058109034a016c03440038056000c0ec81430012008c001800d01ba050c004814500221f94016801528f208f412b80310026396c2dc825d000d00c672c811f04826122016c14304da0054a3c40118016000c0158143001207640088223048e1f5c2e3861f038258ca006c00302860024006402b8006050c015812b276200541958a79012500ae1d881430766002c00e80112b5a247c9df803106c5008e1d9831d0a961052009c06701b60182008c0230022000c00983a703960ecc1b1835b0639008e00880030486004e00183b30016187c1b184150b261f7c20c831d00a24fe42de83b08007000c1c440118006050c1c4400d80ce01540248015254d000e005801d00060ecc2e4965b124a25441b180230069000e001800d00e20774008831c801f002c000804c801b003c00680790023017c1b1400d8016003407f800f02620ef40618362801b002c00e86250072005c00882c3047a0e5c0158077001900460058003003a077401b400f8006077418e400380d6000c034815d005a0154024802900a648ba001c01300d6010400783ab000a1894316815300f2000c98685ab0b6e004402a80530fb60aba001c625005e018cbf08017075600144e081cd0a2a012c001931b0379012e5a78062801f01ac0098625005e06342d2863f001e073a020c01300d627041d58043000a189401780e9029a5d84020809d001e005c31f820f03c6052440280c902ba361a007c00b00d6189401780131382027400780410756054cbf09665012e018c03c80d100963c74785802308e20d5a009c013063a0ef4065836280270c74009806900d7005403540138026007a035c0550092444a00fc00b003e00ee03380de8027002c098862b0c4a00bc01d801302124ff443d88811b6221ac0ed80b100522532009c00b003e054c0d681810afe004a01dc00b00f2189409881530ae21884238920101da34540848d81220606c40d6863f01ea00ec4e480c680d303fc091400b80160e7202fc00900bb0064060841d16bd011e0248021001500de06c843102ba00b48274013879a0d1c1ab8079007d00464bb80c700960a9a007c047017100360df8ee08017002c006800f198a004402e400f801a002c0128009001e2ac4110801187fe2f7a007c00f03c232e2007c00d00160024c218b2921962f7a006ccbf0016050c558805f17bd002e005800918362ac40a18cbf001a3314b528143001a331465f81cb16520d6c5ef400d828632fc0a280090b0a047cc21863730922ca4495807110da00dc5ef400b801a002c60d8153004a003c0e9801500a6004a007c00b197e172400486391256237cc20400b801a002c60d8011001d000e06a800280cf09bc001406384be000a030c259000500e601c800280a7014c001405f83de000a02ed0470005016e27d800280af1eec0014055afca000a028cdf30005013e25c8002809b3264001404983fa000a017c02f0005011690c80028083075c001403fb0ba000a01ed419000500dead38002806b26a400140338eda000a018d3cf000500b6b5f800280570c1c00140298602000a012c2ff0005008e39f800280431ca4001401f8a82000a00ec5490005006e2a7800280330bd4001401781d6000a00ac0a500050046001881917be0fc4179400f97be003c1038b28801f000c1848009037208440608405111a2d7c43580792fbe03fc05880d9001e191431d81da801f003c11e8b8c801f000c1b49568801b000c662970d17bd002e005800901be0034662800306125c34ba981dd15c50036001800b001a3064b868ba8801b2f7c00197e30012037c0a981ed080e5c349458cbd20960382005c0030012037c0a983090016176c02681ed00f2306c65f8bdf0006412c1418dc48017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38283 : (runProg 6 (evenMask 217) (s38283,get4 s38283 0) p38283).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1751 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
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
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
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
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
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
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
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
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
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
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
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
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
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
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h62 h63 h64 h78 h87 h90 h94 h102 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38283 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3089,Z7069,(R u1 Z3 1)⟩,⟨(R Z907 u26 26),Z4568,Z7650,(R Z907 u26 26)⟩,⟨Z1578,Z5658,Z1578,Z1578⟩,⟨(R u109 Z2316 109),Z6480,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z175,Z3436,(R (R Z7298 u16 16) u94 94),Z175⟩,⟨Z1041,Z4993,(R (R Z7796 u64 64) u94 94),Z1041⟩,⟨Z1772,Z5775,Z1772,Z1772⟩,⟨(R u49 Z2526 49),Z6725,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3680,(R Z7379 u16 16),(R u1 Z420 1)⟩,⟨(R u22 (R u8 Z1217 8) 22),Z5263,(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨Z1996,Z6014,Z1996,Z1996⟩,⟨Z2678,Z6856,Z2678,Z2678⟩⟩,⟨⟨Z615,Z3884,(R Z7522 u94 94),Z615⟩,⟨Z1418,(R (R Z5388 u62 62) u126 126),Z1418,Z1418⟩,⟨Z2202,(R Z6266 u16 16),Z2202,Z2202⟩,⟨Z2877,Z6965,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u63 (R Z3232 u47 47) 63) u64 64),Z7110,(R u65 Z32 65)⟩,⟨(R Z984 u87 87),(R (R (R Z4642 u62 62) u102 102) u126 126),Z7669,(R Z984 u87 87)⟩,⟨Z1601,Z5693,Z1601,Z1601⟩,⟨(R u45 Z2334 45),(R Z6570 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3503,(R (R Z7323 u16 16) u94 94),(R u65 Z226 65)⟩,⟨(R u22 Z1102 22),Z5024,(R Z7829 u64 64),(R u22 Z1102 22)⟩,⟨Z1837,Z5802,Z1837,Z1837⟩,⟨(R u113 Z2558 113),(R (R Z6770 u16 16) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3759,Z7407,(R u78 Z498 78)⟩,⟨(R Z1279 u26 26),Z5282,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2044,(R Z6066 u94 94),Z2044,Z2044⟩,⟨(R u113 Z2726 113),(R Z6885 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 Z699 78),Z4192,(R Z7569 u94 94),(R u78 Z699 78)⟩,⟨(R u90 Z1442 90),(R (R Z5415 u62 62) u126 126),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2228 107),Z6334,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u49 Z2898 49),(R Z6981 u64 64),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3318,(R Z7143 u94 94),(R u65 Z65 65)⟩,⟨Z1002,Z4926,(R Z7733 u94 94),Z1002⟩,⟨(R (R Z1649 u16 16) u64 64),Z5720,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2479,Z6612,Z2479,Z2479⟩⟩,⟨⟨(R u8 Z308 8),Z3581,(R Z7340 u16 16),(R u8 Z308 8)⟩,⟨Z1149,(R (R Z5049 u62 62) u126 126),Z1149,Z1149⟩,⟨Z1869,(R Z5832 u102 102),Z1869,Z1869⟩,⟨Z2626,(R Z6797 u94 94),Z2626,Z2626⟩⟩,⟨⟨(R u107 Z545 107),Z3800,Z7430,(R u107 Z545 107)⟩,⟨(R u90 Z1353 90),(R Z5330 u87 87),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2061,Z6118,Z2061,Z2061⟩,⟨(R u63 Z2801 63),(R Z6919 u16 16),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z4376 u87 87),Z7593,(R (R Z749 u16 16) u47 47)⟩,⟨Z1459,(R (R Z5543 u87 87) u102 102),Z1459,Z1459⟩,⟨(R u43 Z2245 43),Z6406,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R Z2971 u26 26) u62 62),Z7012,(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3359,Z7215,(R u65 Z117 65)⟩,⟨Z1024,Z4947,(R Z7776 u94 94),Z1024⟩,⟨(R Z1675 u94 94),(R (R Z5750 u62 62) u126 126),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u113 Z2508 113),(R Z6688 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3620,(R (R Z7363 u16 16) u94 94),(R u8 Z356 8)⟩,⟨Z1167,(R Z5226 u87 87),Z1167,Z1167⟩,⟨Z1890,(R (R Z5864 u62 62) u126 126),Z1890,Z1890⟩,⟨Z2661,Z6823,Z2661,Z2661⟩⟩,⟨⟨(R Z591 u16 16),Z3847,Z7469,(R Z591 u16 16)⟩,⟨Z1387,Z5368,Z1387,Z1387⟩,⟨(R Z2100 u72 72),(R Z6198 u94 94),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2847,Z6942,Z2847,Z2847⟩⟩,⟨⟨Z810,(R Z4484 u102 102),(R Z7617 u64 64),Z810⟩,⟨Z1509,(R Z5568 u87 87),Z1509,Z1509⟩,⟨(R u107 Z2277 107),Z6442,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u107 Z3028 107),Z7040,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3100,Z7087,(R u65 Z19 65)⟩,⟨Z936,(R (R Z4581 u62 62) u126 126),(R Z7654 u94 94),Z936⟩,⟨(R u63 Z1582 63),Z5665,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u109 Z2320 109),(R Z6492 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z183,Z3462,(R Z7303 u16 16),Z183⟩,⟨Z1088,Z5002,Z7805,Z1088⟩,⟨(R Z1780 u102 102),Z5780,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2530 49),Z6736,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z459,Z3688,(R Z7385 u16 16),Z459⟩,⟨(R u8 Z1221 8),(R Z5269 u102 102),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2018 u47 47),Z6032,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u49 Z2682 49),Z6865,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u45 Z633 45),Z4060,(R Z7532 u94 94),(R u45 Z633 45)⟩,⟨Z1422,(R Z5394 u102 102),Z1422,Z1422⟩,⟨Z2206,(R Z6284 u16 16),Z2206,Z2206⟩,⟨Z2881,Z6969,Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u63 (R Z3237 u47 47) 63),Z7116,(R u1 Z37 1)⟩,⟨Z989,(R (R Z4688 u62 62) u126 126),(R Z7677 u64 64),Z989⟩,⟨(R (R Z1620 u87 87) u127 127),Z5699,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6580 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3521,(R Z7327 u16 16),(R u65 Z233 65)⟩,⟨(R u22 Z1106 22),(R Z5029 u102 102),(R Z7841 u64 64),(R u22 Z1106 22)⟩,⟨Z1849,Z5808,Z1849,Z1849⟩,⟨(R u49 Z2579 49),(R Z6775 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3763,Z7415,(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1286 90),(R (R (R Z5290 u62 62) u102 102) u126 126),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2049,Z6078,Z2049,Z2049⟩,⟨(R u22 Z2750 22),Z6889,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u78 Z712 78),Z4220,Z7573,(R u78 Z712 78)⟩,⟨Z1446,(R (R Z5524 u87 87) u102 102),Z1446,Z1446⟩,⟨(R u107 Z2233 107),(R Z6348 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2916,Z6993,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3322,(R Z7151 u64 64),(R u65 Z69 65)⟩,⟨Z1006,Z4930,(R Z7737 u94 94),Z1006⟩,⟨Z1657,(R (R (R Z5730 u62 62) u102 102) u126 126),Z1657,Z1657⟩,⟨Z2483,(R Z6628 u64 64),Z2483,Z2483⟩⟩,⟨⟨Z317,Z3589,(R Z7345 u16 16),Z317⟩,⟨Z1154,Z5196,Z1154,Z1154⟩,⟨Z1875,(R (R Z5841 u62 62) u126 126),Z1875,Z1875⟩,⟨Z2645,Z6806,Z2645,Z2645⟩⟩,⟨⟨(R u107 Z554 107),Z3821,Z7448,(R u107 Z554 107)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5335 u87 87),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u8 Z2065 8),Z6132,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2816,(R Z6924 u16 16),Z2816,Z2816⟩⟩,⟨⟨Z758,(R Z4398 u87 87),(R Z7599 u94 94),Z758⟩,⟨Z1468,(R Z5547 u87 87),Z1468,Z1468⟩,⟨(R u43 Z2249 43),(R Z6416 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u90 Z2982 90),Z7017,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3394,(R Z7226 u64 64),(R u65 Z127 65)⟩,⟨Z1028,(R Z4968 u87 87),(R (R Z7781 u64 64) u94 94),Z1028⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5757,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2512 113),(R Z6698 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3639,(R (R Z7367 u16 16) u94 94),(R u8 Z363 8)⟩,⟨(R u22 Z1203 22),(R Z5231 u87 87),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R u109 Z1931 109),Z5972,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2665,Z6833,Z2665,Z2665⟩⟩,⟨⟨Z599,Z3859,Z7479,Z599⟩,⟨Z1393,(R Z5374 u102 102),Z1393,Z1393⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6230 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2859,Z6946,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z819 78),(R (R Z4508 u62 62) u126 126),Z7623,(R u78 Z819 78)⟩,⟨(R Z1515 u94 94),(R Z5573 u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2300 45),Z6454,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3045 107),(R Z7054 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3104,(R Z7098 u94 94),(R u65 Z23 65)⟩,⟨Z959,(R Z4592 u102 102),(R Z7658 u94 94),Z959⟩,⟨Z1586,Z5674,Z1586,Z1586⟩,⟨(R u109 Z2324 109),(R Z6530 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z190 u72 72),Z3467,(R Z7310 u16 16),(R Z190 u72 72)⟩,⟨(R Z1093 u86 86),(R (R Z5010 u62 62) u126 126),Z7812,(R Z1093 u86 86)⟩,⟨(R u43 Z1789 43),(R (R Z5786 u62 62) u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2550 113),Z6743,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3715,(R Z7393 u16 16),(R Z483 u26 26)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),Z5273,(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨Z2025,Z6046,Z2025,Z2025⟩,⟨(R u113 Z2708 113),Z6871,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4092 u102 102),(R Z7536 u94 94),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1432,(R (R Z5401 u62 62) u126 126),Z1432,Z1432⟩,⟨(R u43 Z2214 43),Z6300,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2885,(R Z6973 u94 94),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3310,Z7134,(R u1 Z41 1)⟩,⟨Z993,(R (R Z4702 u62 62) u126 126),Z7683,Z993⟩,⟨(R (R Z1624 u87 87) u127 127),Z5708,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z6586 u94 94),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩⟩,⟨⟨Z247,Z3553,(R Z7332 u16 16),Z247⟩,⟨(R u22 Z1110 22),(R (R (R Z5034 u62 62) u102 102) u126 126),(R Z7851 u64 64),(R u22 Z1110 22)⟩,⟨Z1856,(R (R Z5814 u62 62) u126 126),Z1856,Z1856⟩,⟨(R u113 Z2602 113),Z6783,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3771,Z7419,(R u43 Z519 43)⟩,⟨(R u90 Z1335 90),Z5300,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u8 Z2053 8),Z6092,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R (R Z2783 u86 86) u102 102),Z6898,(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R (R Z4246 u62 62) u126 126),(R Z7577 u64 64),(R (R u78 Z720 78) u94 94)⟩,⟨(R u90 Z1450 90),(R Z5532 u87 87),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u107 Z2237 107),Z6364,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2934 113),(R Z7002 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨Z88,Z3326,(R Z7162 u64 64),Z88⟩,⟨Z1016,Z4934,(R Z7753 u64 64),Z1016⟩,⟨Z1661,Z5738,Z1661,Z1661⟩,⟨(R u49 Z2490 49),Z6658,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z344,Z3601,(R (R Z7353 u16 16) u94 94),Z344⟩,⟨Z1159,Z5201,Z1159,Z1159⟩,⟨Z1881,(R (R Z5848 u62 62) u126 126),Z1881,Z1881⟩,⟨Z2649,Z6811,Z2649,Z2649⟩⟩,⟨⟨Z559,Z3829,(R Z7455 u94 94),Z559⟩,⟨Z1362,(R Z5355 u102 102),Z1362,Z1362⟩,⟨(R u8 Z2069 8),Z6148,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R (R Z2837 u87 87) u127 127),Z6932,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨Z773,(R Z4412 u87 87),(R Z7603 u94 94),Z773⟩,⟨Z1487,(R Z5552 u87 87),Z1487,Z1487⟩,⟨(R u107 Z2269 107),Z6426,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u90 Z2992 90),Z7023,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩⟩,⟨⟨⟨Z141,Z3413,(R Z7261 u94 94),Z141⟩,⟨Z1032,(R Z4972 u87 87),(R (R Z7786 u64 64) u94 94),Z1032⟩,⟨Z1742,(R Z5763 u102 102),Z1742,Z1742⟩,⟨(R u113 Z2517 113),(R Z6715 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3652,(R Z7371 u16 16),(R u8 Z372 8)⟩,⟨(R u8 Z1209 8),Z5248,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1956,Z5992,Z1956,Z1956⟩,⟨Z2669,Z6844,Z2669,Z2669⟩⟩,⟨⟨Z605,Z3864,(R Z7488 u64 64),Z605⟩,⟨Z1403,Z5378,Z1403,Z1403⟩,⟨Z2155,(R Z6246 u16 16),Z2155,Z2155⟩,⟨Z2868,Z6956,Z2868,Z2868⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4536,(R Z7629 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u22 Z1521 22),(R Z5578 u87 87),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u45 Z2308 45),Z6462,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3067,(R (R Z7059 u16 16) u94 94),Z3067,Z3067⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u63 (R u45 Z3121 45) 63),Z7103,(R u65 Z27 65)⟩,⟨Z971,Z4612,Z7664,Z971⟩,⟨(R u63 Z1590 63),(R Z5684 u102 102),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u109 Z2328 109),Z6552,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3495,(R Z7317 u16 16),(R u1 Z200 1)⟩,⟨(R u22 Z1098 22),Z5016,(R Z7822 u64 64),(R u22 Z1098 22)⟩,⟨(R u107 Z1819 107),(R Z5792 u102 102),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2554 113),(R Z6764 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u90 Z488 90),Z3722,Z7399,(R u90 Z488 90)⟩,⟨Z1254,Z5278,Z1254,Z1254⟩,⟨Z2035,Z6054,Z2035,Z2035⟩,⟨(R u113 Z2718 113),(R Z6877 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4113 u62 62) u126 126),Z7561,(R u109 Z660 109)⟩,⟨(R Z1437 u26 26),Z5409,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u43 Z2224 43),(R Z6314 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2889,Z6977,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3314 u126 126) u127 127),(R Z7139 u94 94),(R u1 Z45 1)⟩,⟨Z997,(R (R Z4716 u62 62) u126 126),(R (R Z7704 u64 64) u94 94),Z997⟩,⟨Z1630,Z5714,Z1630,Z1630⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z6594 u94 94),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3561,(R Z7336 u16 16),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨(R u22 Z1114 22),Z5043,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1862,(R (R (R Z5826 u62 62) u102 102) u126 126),Z1862,Z1862⟩,⟨(R u113 Z2612 113),Z6788,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3794,(R Z7425 u94 94),(R u43 Z531 43)⟩,⟨(R u90 Z1343 90),(R (R Z5308 u62 62) u126 126),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2057,(R Z6108 u16 16),Z2057,Z2057⟩,⟨Z2787,(R Z6908 u94 94),Z2787,Z2787⟩⟩,⟨⟨Z724,Z4296,Z7584,Z724⟩,⟨(R u90 Z1454 90),(R Z5538 u87 87),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u107 Z2241 107),Z6392,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2949,(R Z7006 u94 94),Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3339,(R Z7176 u16 16),(R u1 Z101 1)⟩,⟨Z1020,Z4942,(R Z7771 u94 94),Z1020⟩,⟨Z1671,Z5744,Z1671,Z1671⟩,⟨(R u49 Z2502 49),(R Z6670 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3616,(R Z7357 u16 16),(R (R Z350 u72 72) u87 87)⟩,⟨Z1163,(R (R Z5206 u62 62) u126 126),Z1163,Z1163⟩,⟨Z1886,Z5857,Z1886,Z1886⟩,⟨Z2653,(R Z6817 u64 64),Z2653,Z2653⟩⟩,⟨⟨(R Z586 u16 16),Z3837,(R Z7459 u94 94),(R Z586 u16 16)⟩,⟨Z1371,Z5363,Z1371,Z1371⟩,⟨Z2092,Z6160,Z2092,Z2092⟩,⟨Z2841,(R Z6937 u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u78 Z804 78),(R (R (R Z4416 u62 62) u87 87) u126 126),Z7608,(R u78 Z804 78)⟩,⟨Z1503,(R (R Z5559 u87 87) u102 102),Z1503,Z1503⟩,⟨(R u107 Z2273 107),Z6434,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3009 43),(R Z7030 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3427,(R Z7293 u16 16),(R u8 Z159 8)⟩,⟨Z1037,(R Z4976 u87 87),(R Z7791 u94 94),Z1037⟩,⟨Z1754,Z5768,Z1754,Z1754⟩,⟨Z2522,Z6721,Z2522,Z2522⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3671,(R Z7375 u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u22 (R u8 Z1213 8) 22),Z5258,(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨Z1965,Z6005,Z1965,Z1965⟩,⟨Z2673,(R Z6851 u94 94),Z2673,Z2673⟩⟩,⟨⟨Z611,Z3880,Z7502,Z611⟩,⟨Z1409,Z5383,Z1409,Z1409⟩,⟨Z2178,(R (R Z6258 u16 16) u94 94),Z2178,Z2178⟩,⟨Z2873,Z6961,Z2873,Z2873⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4548 u62 62) u126 126),(R Z7643 u94 94),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1574,(R (R (R Z5584 u62 62) u87 87) u126 126),Z1574,Z1574⟩,⟨(R (R u45 Z2312 45) u47 47),Z6472,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨(R Z3077 u64 64),(R Z7064 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3091,(R Z7073 u94 94),(R u1 Z5 1)⟩,⟨(R u90 Z923 90),Z4572,(R Z7651 u64 64),(R u90 Z923 90)⟩,⟨(R u63 Z1579 63),Z5660,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u109 Z2317 109),Z6482,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z176,Z3437,(R Z7300 u16 16),Z176⟩,⟨Z1042,Z4997,Z7797,Z1042⟩,⟨Z1773,Z5776,Z1773,Z1773⟩,⟨(R u49 Z2527 49),Z6727,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3682,(R (R Z7382 u16 16) u64 64),(R u65 Z434 65)⟩,⟨(R u8 Z1218 8),Z5265,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2006,(R Z6026 u64 64),Z2006,Z2006⟩,⟨Z2679,Z6857,Z2679,Z2679⟩⟩,⟨⟨Z616,Z3885,Z7526,Z616⟩,⟨Z1419,(R Z5390 u102 102),Z1419,Z1419⟩,⟨Z2203,(R Z6278 u16 16),Z2203,Z2203⟩,⟨Z2878,Z6966,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R u63 (R Z3234 u47 47) 63) u64 64),Z7111,(R u65 Z34 65)⟩,⟨(R Z985 u87 87),(R (R (R Z4644 u62 62) u102 102) u126 126),(R Z7672 u64 64),(R Z985 u87 87)⟩,⟨Z1604,Z5694,Z1604,Z1604⟩,⟨(R u109 Z2356 109),(R Z6572 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3505,(R Z7324 u16 16),(R u65 Z227 65)⟩,⟨(R u22 Z1103 22),Z5025,Z7833,(R u22 Z1103 22)⟩,⟨Z1840,Z5804,Z1840,Z1840⟩,⟨Z2575,(R Z6771 u16 16),Z2575,Z2575⟩⟩,⟨⟨(R u90 Z499 90),Z3760,Z7411,(R u90 Z499 90)⟩,⟨(R u90 Z1281 90),(R (R Z5283 u62 62) u126 126),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2046,(R Z6068 u94 94),Z2046,Z2046⟩,⟨Z2734,Z6886,Z2734,Z2734⟩⟩,⟨⟨(R u78 Z702 78),Z4206,Z7570,(R u78 Z702 78)⟩,⟨(R u90 Z1443 90),(R Z5521 u87 87),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2229 107),Z6336,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u49 Z2902 49),(R Z6983 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3319,(R (R Z7144 u64 64) u94 94),(R u65 Z66 65)⟩,⟨Z1003,Z4927,(R Z7734 u94 94),Z1003⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5723 u62 62) u126 126),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2480,Z6616,Z2480,Z2480⟩⟩,⟨⟨(R u8 Z309 8),Z3582,(R Z7341 u16 16),(R u8 Z309 8)⟩,⟨Z1151,(R (R Z5052 u62 62) u126 126),Z1151,Z1151⟩,⟨Z1870,(R (R (R Z5833 u62 62) u102 102) u126 126),Z1870,Z1870⟩,⟨Z2628,Z6800,Z2628,Z2628⟩⟩,⟨⟨(R u107 Z547 107),Z3806,Z7432,(R u107 Z547 107)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z5331 u87 87),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u8 Z2062 8),Z6120,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u63 Z2805 63),(R Z6920 u16 16),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R Z750 u47 47),(R Z4379 u87 87),(R Z7596 u64 64),(R Z750 u47 47)⟩,⟨Z1464,(R Z5544 u87 87),Z1464,Z1464⟩,⟨(R u43 Z2246 43),Z6410,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R Z2972 u26 26) u62 62),Z7013,(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3388,(R Z7218 u94 94),(R u65 Z118 65)⟩,⟨Z1025,Z4949,(R Z7777 u94 94),Z1025⟩,⟨(R Z1677 u94 94),(R Z5753 u102 102),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u113 Z2509 113),Z6690,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3632,(R (R Z7364 u16 16) u94 94),(R u8 Z357 8)⟩,⟨Z1168,(R (R Z5227 u87 87) u102 102),Z1168,Z1168⟩,⟨(R u45 Z1892 45),(R (R Z5866 u62 62) u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2662,Z6824,Z2662,Z2662⟩⟩,⟨⟨Z592,Z3848,Z7474,Z592⟩,⟨Z1388,Z5370,Z1388,Z1388⟩,⟨(R (R Z2101 u72 72) u102 102),Z6204,(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨Z2850,Z6943,Z2850,Z2850⟩⟩,⟨⟨Z813,Z4496,Z7618,Z813⟩,⟨Z1510,(R Z5569 u87 87),Z1510,Z1510⟩,⟨(R u107 Z2278 107),(R Z6446 u64 64),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u107 Z3033 107),Z7041,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3101,Z7091,(R u65 Z20 65)⟩,⟨Z941,(R (R Z4582 u62 62) u126 126),(R Z7655 u94 94),Z941⟩,⟨Z1583,Z5666,Z1583,Z1583⟩,⟨(R u109 Z2321 109),(R Z6498 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z187,Z3463,(R (R Z7306 u16 16) u64 64),Z187⟩,⟨(R (R Z1089 u86 86) u87 87),Z5003,(R Z7807 u64 64),(R (R Z1089 u86 86) u87 87)⟩,⟨Z1781,(R (R Z5781 u62 62) u126 126),Z1781,Z1781⟩,⟨(R u49 Z2531 49),Z6738,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z463,Z3707,(R (R Z7387 u16 16) u64 64),Z463⟩,⟨Z1245,Z5270,Z1245,Z1245⟩,⟨(R Z2020 u47 47),(R Z6040 u16 16),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u49 Z2688 49),(R Z6868 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u45 Z634 45),Z4076,(R Z7533 u94 94),(R u45 Z634 45)⟩,⟨Z1423,(R (R (R Z5395 u62 62) u102 102) u126 126),Z1423,Z1423⟩,⟨(R u43 Z2210 43),(R (R Z6292 u16 16) u64 64),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2882,(R Z6970 u64 64),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3307,(R Z7117 u64 64),(R u1 Z38 1)⟩,⟨Z990,Z4696,Z7678,Z990⟩,⟨(R Z1621 u127 127),(R (R Z5700 u62 62) u126 126),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6582 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3527,(R Z7328 u16 16),(R u65 Z237 65)⟩,⟨(R u22 Z1107 22),(R Z5031 u102 102),(R Z7845 u64 64),(R u22 Z1107 22)⟩,⟨Z1850,(R (R Z5809 u62 62) u126 126),Z1850,Z1850⟩,⟨(R u49 Z2587 49),(R (R Z6778 u16 16) u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u78 Z503 78),Z3764,Z7416,(R u78 Z503 78)⟩,⟨(R u90 Z1287 90),Z5295,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2050,Z6082,Z2050,Z2050⟩,⟨(R Z2755 u62 62),(R Z6892 u94 94),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u78 Z715 78),Z4232,Z7574,(R u78 Z715 78)⟩,⟨Z1447,(R Z5526 u87 87),Z1447,Z1447⟩,⟨(R u107 Z2234 107),Z6350,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2921 113),Z6997,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3323,(R Z7157 u64 64),(R u65 Z70 65)⟩,⟨Z1007,Z4931,(R (R Z7740 u64 64) u94 94),Z1007⟩,⟨Z1658,Z5733,Z1658,Z1658⟩,⟨Z2484,Z6630,Z2484,Z2484⟩⟩,⟨⟨Z320,Z3591,(R Z7347 u16 16),Z320⟩,⟨Z1155,Z5197,Z1155,Z1155⟩,⟨Z1876,Z5843,Z1876,Z1876⟩,⟨Z2646,Z6808,Z2646,Z2646⟩⟩,⟨⟨(R u107 Z556 107),Z3823,Z7449,(R u107 Z556 107)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5336 u87 87),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2066,(R Z6134 u94 94),Z2066,Z2066⟩,⟨Z2819,(R Z6926 u16 16),Z2819,Z2819⟩⟩,⟨⟨Z764,(R Z4400 u87 87),(R Z7600 u94 94),Z764⟩,⟨Z1471,(R Z5548 u87 87),Z1471,Z1471⟩,⟨(R u43 Z2250 43),Z6418,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2986,Z7018,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3395,(R Z7229 u94 94),(R u65 Z128 65)⟩,⟨Z1029,(R Z4969 u87 87),(R Z7782 u94 94),Z1029⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5758,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2513 113),(R Z6700 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u8 Z365 8),Z3641,(R (R Z7368 u16 16) u94 94),(R u8 Z365 8)⟩,⟨(R u22 (R u8 Z1204 8) 22),(R Z5232 u87 87),(R u22 (R u8 Z1204 8) 22),(R u22 (R u8 Z1204 8) 22)⟩,⟨(R u109 Z1936 109),Z5978,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2666,(R Z6839 u94 94),Z2666,Z2666⟩⟩,⟨⟨Z602,Z3860,(R Z7482 u64 64),Z602⟩,⟨Z1394,Z5375,Z1394,Z1394⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6236 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2864 u64 64),Z6947,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z822,Z4513,(R Z7626 u64 64),Z822⟩,⟨(R Z1516 u94 94),(R Z5574 u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2301 45),Z6456,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3047 u127 127),(R Z7055 u16 16),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3105,Z7099,(R u65 Z24 65)⟩,⟨Z960,Z4601,(R (R Z7659 u64 64) u94 94),Z960⟩,⟨(R u63 Z1587 63),Z5675,(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u109 Z2325 109),(R Z6534 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z192 u72 72),Z3488,(R (R Z7311 u16 16) u94 94),(R Z192 u72 72)⟩,⟨(R Z1094 u87 87),Z5012,(R Z7814 u64 64),(R Z1094 u87 87)⟩,⟨Z1807,(R Z5789 u102 102),Z1807,Z1807⟩,⟨(R u113 Z2551 113),(R Z6747 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3716,(R (R Z7394 u16 16) u64 64),(R (R Z484 u14 14) u26 26)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),Z5274,(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨Z2026,Z6048,Z2026,Z2026⟩,⟨(R u113 Z2712 113),Z6872,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4100,(R (R Z7538 u64 64) u94 94),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1433,Z5404,Z1433,Z1433⟩,⟨(R u43 Z2216 43),Z6302,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2886,Z6974,Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3311 u126 126) u127 127),(R Z7136 u64 64),(R u1 Z42 1)⟩,⟨Z994,(R (R Z4703 u62 62) u126 126),(R Z7684 u64 64),Z994⟩,⟨Z1625,(R Z5709 u102 102),Z1625,Z1625⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z6588 u94 94),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩⟩,⟨⟨(R u8 Z251 8),Z3555,(R Z7333 u16 16),(R u8 Z251 8)⟩,⟨(R u22 Z1111 22),Z5039,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1858,(R Z5818 u102 102),Z1858,Z1858⟩,⟨(R u113 Z2603 113),(R Z6784 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3773,Z7420,(R u43 Z522 43)⟩,⟨(R u90 Z1336 90),(R (R Z5301 u62 62) u126 126),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2054,Z6094,Z2054,Z2054⟩,⟨(R (R (R Z2784 u86 86) u102 102) u126 126),(R Z6900 u64 64),(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R (R Z2784 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R (R u78 Z721 78) u94 94),(R (R Z4248 u62 62) u126 126),(R Z7579 u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨(R u90 Z1451 90),(R Z5533 u87 87),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2238 107),(R Z6366 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2937 113),(R Z7003 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3327,Z7167,(R u1 Z89 1)⟩,⟨Z1017,(R (R Z4935 u62 62) u126 126),(R Z7758 u64 64),Z1017⟩,⟨Z1668,Z5740,Z1668,Z1668⟩,⟨(R u49 Z2492 49),Z6660,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3613,(R Z7354 u16 16),(R (R Z347 u72 72) u87 87)⟩,⟨Z1160,Z5203,Z1160,Z1160⟩,⟨Z1882,(R (R Z5850 u62 62) u126 126),Z1882,Z1882⟩,⟨Z2650,Z6812,Z2650,Z2650⟩⟩,⟨⟨Z565,Z3830,(R Z7456 u94 94),Z565⟩,⟨Z1365,Z5358,Z1365,Z1365⟩,⟨Z2080,Z6152,Z2080,Z2080⟩,⟨(R (R Z2838 u87 87) u127 127),Z6933,(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨Z774,(R (R (R Z4413 u62 62) u87 87) u126 126),(R (R Z7604 u64 64) u94 94),Z774⟩,⟨Z1488,(R Z5554 u87 87),Z1488,Z1488⟩,⟨(R u107 Z2270 107),Z6428,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z2993 u126 126),Z7024,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3417,(R (R Z7264 u64 64) u94 94),(R u8 Z146 8)⟩,⟨Z1033,(R Z4973 u87 87),(R Z7787 u94 94),Z1033⟩,⟨Z1748,(R Z5764 u102 102),Z1748,Z1748⟩,⟨(R u113 Z2518 113),Z6716,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3653,(R Z7372 u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1210,Z5249,Z1210,Z1210⟩,⟨Z1959,(R Z5994 u94 94),Z1959,Z1959⟩,⟨Z2670,(R Z6847 u64 64),Z2670,Z2670⟩⟩,⟨⟨Z608,Z3866,(R Z7492 u94 94),Z608⟩,⟨Z1404,Z5379,Z1404,Z1404⟩,⟨Z2175,(R Z6248 u16 16),Z2175,Z2175⟩,⟨Z2869,(R Z6958 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4545 u62 62) u126 126),(R Z7632 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1542 u14 14) u26 26) u62 62),(R (R (R Z5579 u62 62) u87 87) u126 126),(R (R (R Z1542 u14 14) u26 26) u62 62),(R (R (R Z1542 u14 14) u26 26) u62 62)⟩,⟨(R u45 Z2309 45),Z6464,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3072,(R Z7060 u16 16),Z3072,Z3072⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u109 Z3150 109),Z7105,(R u65 Z28 65)⟩,⟨Z972,(R (R Z4614 u62 62) u126 126),(R Z7666 u64 64),Z972⟩,⟨(R u63 Z1591 63),(R (R (R Z5685 u62 62) u102 102) u126 126),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨Z2329,Z6554,Z2329,Z2329⟩⟩,⟨⟨(R u1 Z206 1),Z3496,(R Z7320 u16 16),(R u1 Z206 1)⟩,⟨(R u22 Z1099 22),Z5018,Z7823,(R u22 Z1099 22)⟩,⟨(R u107 Z1827 107),(R (R (R Z5794 u62 62) u102 102) u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2555 113),(R Z6766 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3735,Z7401,(R u90 (R u78 Z491 78) 90)⟩,⟨(R Z1275 u26 26),Z5279,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2038,Z6056,Z2038,Z2038⟩,⟨(R u113 Z2719 113),(R Z6880 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4114 u62 62) u126 126),(R Z7563 u64 64),(R u109 Z663 109)⟩,⟨(R Z1439 u26 26),(R (R Z5410 u62 62) u126 126),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z6316 u94 94),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z2890,Z6978,Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3315 u127 127),(R Z7140 u94 94),(R u65 Z62 65)⟩,⟨Z998,(R (R Z4724 u62 62) u126 126),Z7708,Z998⟩,⟨Z1636,(R (R Z5715 u62 62) u126 126),Z1636,Z1636⟩,⟨Z2475,(R (R Z6597 u64 64) u94 94),Z2475,Z2475⟩⟩,⟨⟨Z300,Z3572,(R Z7337 u16 16),Z300⟩,⟨(R u22 Z1115 22),Z5044,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1863,(R Z5828 u102 102),Z1863,Z1863⟩,⟨(R u113 Z2614 113),Z6789,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u43 Z532 43),Z3795,Z7426,(R u43 Z532 43)⟩,⟨(R u90 Z1347 90),(R (R Z5310 u62 62) u126 126),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u8 Z2058 8),Z6110,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2790,Z6913,Z2790,Z2790⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (R Z4305 u62 62) u126 126),(R Z7587 u64 64),(R (R Z746 u16 16) u47 47)⟩,⟨(R u90 Z1455 90),(R Z5539 u87 87),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨Z2242,(R Z6400 u64 64),Z2242,Z2242⟩,⟨Z2960,(R Z7007 u94 94),Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3351,(R (R Z7179 u16 16) u94 94),(R u1 Z104 1)⟩,⟨Z1021,(R Z4944 u102 102),(R Z7772 u94 94),Z1021⟩,⟨(R Z1672 u94 94),(R (R Z5745 u62 62) u126 126),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u49 Z2505 49),(R Z6672 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3617,(R Z7358 u16 16),(R (R Z351 u72 72) u87 87)⟩,⟨Z1164,(R Z5223 u87 87),Z1164,Z1164⟩,⟨Z1887,(R (R Z5858 u62 62) u126 126),Z1887,Z1887⟩,⟨Z2654,Z6819,Z2654,Z2654⟩⟩,⟨⟨(R Z587 u16 16),Z3842,(R (R Z7460 u64 64) u94 94),(R Z587 u16 16)⟩,⟨Z1383,Z5364,Z1383,Z1383⟩,⟨(R (R Z2097 u72 72) u102 102),(R Z6166 u64 64),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨Z2843,Z6938,Z2843,Z2843⟩⟩,⟨⟨(R u78 Z806 78),Z4470,(R Z7611 u64 64),(R u78 Z806 78)⟩,⟨Z1505,(R (R Z5561 u87 87) u102 102),Z1505,Z1505⟩,⟨(R u107 Z2274 107),Z6436,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u63 (R u43 Z3011 43) 63),Z7032,(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3432,(R Z7294 u16 16),(R u8 Z160 8)⟩,⟨Z1038,(R (R (R Z4977 u62 62) u87 87) u126 126),(R Z7792 u94 94),Z1038⟩,⟨Z1755,Z5769,Z1755,Z1755⟩,⟨(R u49 Z2523 49),(R Z6722 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3672,(R (R Z7376 u16 16) u64 64),(R (R u8 Z379 8) u16 16)⟩,⟨(R u22 Z1214 22),Z5259,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z1966,Z6006,Z1966,Z1966⟩,⟨Z2674,(R Z6852 u94 94),Z2674,Z2674⟩⟩,⟨⟨Z612,Z3881,(R Z7503 u94 94),Z612⟩,⟨Z1410,Z5384,Z1410,Z1410⟩,⟨Z2195,(R (R Z6260 u16 16) u94 94),Z2195,Z2195⟩,⟨Z2874,(R Z6962 u94 94),Z2874,Z2874⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4556,Z7646,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1575,Z5653,Z1575,Z1575⟩,⟨(R u109 Z2313 109),Z6474,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3079,(R Z7065 u16 16),Z3079,Z3079⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3096,Z7078,(R u1 Z9 1)⟩,⟨(R u90 Z924 90),Z4576,(R Z7652 u94 94),(R u90 Z924 90)⟩,⟨Z1580,(R (R Z5661 u62 62) u126 126),Z1580,Z1580⟩,⟨(R u109 Z2318 109),Z6486,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z177,Z3439,(R Z7301 u16 16),Z177⟩,⟨(R u22 Z1044 22),Z4999,Z7798,(R u22 Z1044 22)⟩,⟨(R Z1778 u102 102),(R (R Z5777 u62 62) u126 126),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2528 49),(R Z6730 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3683,(R Z7383 u16 16),(R u65 Z440 65)⟩,⟨Z1219,(R (R Z5266 u62 62) u126 126),Z1219,Z1219⟩,⟨Z2015,(R Z6028 u64 64),Z2015,Z2015⟩,⟨Z2680,Z6858,Z2680,Z2680⟩⟩,⟨⟨Z617,Z3886,Z7527,Z617⟩,⟨Z1420,(R Z5392 u102 102),Z1420,Z1420⟩,⟨Z2204,(R Z6280 u16 16),Z2204,Z2204⟩,⟨Z2879,Z6967,Z2879,Z2879⟩⟩⟩,⟨⟨⟨Z35,(R (R u63 (R Z3235 u47 47) 63) u64 64),Z7112,Z35⟩,⟨Z986,Z4656,Z7673,Z986⟩,⟨Z1610,(R (R Z5696 u62 62) u126 126),Z1610,Z1610⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6574 u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3506,(R Z7325 u16 16),(R u65 Z231 65)⟩,⟨(R u22 Z1104 22),Z5026,(R Z7836 u64 64),(R u22 Z1104 22)⟩,⟨Z1843,(R (R Z5805 u62 62) u126 126),Z1843,Z1843⟩,⟨(R u49 Z2576 49),(R Z6772 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z500,Z3761,Z7413,Z500⟩,⟨(R u90 Z1283 90),(R Z5285 u102 102),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2047,Z6072,Z2047,Z2047⟩,⟨Z2737,Z6887,Z2737,Z2737⟩⟩,⟨⟨(R u78 Z708 78),Z4208,Z7571,(R u78 Z708 78)⟩,⟨Z1444,(R Z5522 u87 87),Z1444,Z1444⟩,⟨(R u107 Z2230 107),Z6340,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u49 Z2908 49),Z6984,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3320,Z7148,(R u65 Z67 65)⟩,⟨Z1004,Z4928,(R Z7735 u94 94),Z1004⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5727 u102 102),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨Z2481,Z6620,Z2481,Z2481⟩⟩,⟨⟨(R u8 Z310 8),Z3585,(R (R Z7342 u16 16) u64 64),(R u8 Z310 8)⟩,⟨Z1152,(R (R Z5054 u62 62) u126 126),Z1152,Z1152⟩,⟨Z1873,(R (R (R Z5835 u62 62) u102 102) u126 126),Z1873,Z1873⟩,⟨Z2633,Z6801,Z2633,Z2633⟩⟩,⟨⟨(R u107 Z548 107),Z3816,(R Z7433 u64 64),(R u107 Z548 107)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5333 u87 87),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2063,Z6122,Z2063,Z2063⟩,⟨(R u63 Z2807 63),(R Z6922 u16 16),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z755,(R Z4382 u87 87),(R Z7597 u94 94),Z755⟩,⟨Z1466,(R Z5545 u87 87),Z1466,Z1466⟩,⟨(R u43 Z2247 43),Z6412,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2975,(R Z7015 u64 64),Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3392,Z7219,(R u65 Z125 65)⟩,⟨Z1026,(R (R Z4950 u62 62) u126 126),(R Z7778 u94 94),Z1026⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5755,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2510 113),Z6692,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3633,(R (R Z7365 u16 16) u94 94),(R u8 Z359 8)⟩,⟨Z1172,(R Z5228 u87 87),Z1172,Z1172⟩,⟨(R u45 Z1904 45),(R (R Z5869 u62 62) u126 126),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2663,Z6825,Z2663,Z2663⟩⟩,⟨⟨Z596,Z3854,Z7475,Z596⟩,⟨Z1391,(R (R Z5371 u62 62) u126 126),Z1391,Z1391⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6210,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2852,Z6944,Z2852,Z2852⟩⟩,⟨⟨(R u78 Z815 78),Z4498,Z7619,(R u78 Z815 78)⟩,⟨(R Z1513 u94 94),(R (R (R Z5570 u62 62) u87 87) u126 126),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨Z2294,(R Z6448 u64 64),Z2294,Z2294⟩,⟨(R u107 Z3035 107),(R Z7044 u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3102,Z7092,(R u65 Z21 65)⟩,⟨Z953,(R (R Z4583 u62 62) u126 126),(R Z7656 u94 94),Z953⟩,⟨Z1584,Z5669,Z1584,Z1584⟩,⟨(R u109 Z2322 109),Z6510,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z188 u72 72),Z3464,(R Z7307 u16 16),(R Z188 u72 72)⟩,⟨(R (R Z1090 u86 86) u87 87),Z5007,Z7808,(R (R Z1090 u86 86) u87 87)⟩,⟨(R Z1782 u102 102),Z5783,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u49 Z2532 49),(R Z6739 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z474,Z3708,(R Z7388 u16 16),Z474⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),Z5271,(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨(R Z2021 u47 47),Z6042,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u49 Z2694 49),Z6869,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4084,(R Z7534 u94 94),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1430,Z5399,Z1430,Z1430⟩,⟨(R u43 Z2212 43),Z6296,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2883,Z6971,Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3308,Z7125,(R u1 Z39 1)⟩,⟨Z991,Z4700,(R Z7681 u64 64),Z991⟩,⟨(R (R Z1622 u87 87) u127 127),(R (R Z5703 u62 62) u126 126),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6584 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3528,(R Z7330 u16 16),(R u65 Z239 65)⟩,⟨(R u22 Z1108 22),(R Z5032 u102 102),(R Z7847 u64 64),(R u22 Z1108 22)⟩,⟨Z1851,Z5811,Z1851,Z1851⟩,⟨(R u49 Z2588 49),Z6780,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3765,Z7417,(R u90 (R u78 Z504 78) 90)⟩,⟨Z1293,(R (R Z5296 u62 62) u126 126),Z1293,Z1293⟩,⟨Z2051,Z6086,Z2051,Z2051⟩,⟨(R (R Z2781 u102 102) u126 126),Z6895,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R (R u78 Z718 78) u94 94),Z4236,Z7575,(R (R u78 Z718 78) u94 94)⟩,⟨Z1448,(R Z5527 u87 87),Z1448,Z1448⟩,⟨(R u107 Z2235 107),Z6354,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2924 113),(R Z7000 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3324,Z7159,(R u65 Z71 65)⟩,⟨Z1008,Z4932,Z7742,Z1008⟩,⟨Z1659,Z5735,Z1659,Z1659⟩,⟨Z2485,Z6638,Z2485,Z2485⟩⟩,⟨⟨Z326,Z3595,(R Z7349 u16 16),Z326⟩,⟨Z1156,Z5198,Z1156,Z1156⟩,⟨Z1878,Z5844,Z1878,Z1878⟩,⟨Z2647,(R Z6809 u94 94),Z2647,Z2647⟩⟩,⟨⟨(R u107 Z557 107),Z3825,(R Z7452 u64 64),(R u107 Z557 107)⟩,⟨Z1360,(R (R (R Z5338 u62 62) u87 87) u126 126),Z1360,Z1360⟩,⟨(R u8 Z2067 8),(R Z6136 u94 94),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R Z2834 u127 127),(R Z6928 u16 16),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z767,(R Z4404 u87 87),(R Z7601 u94 94),Z767⟩,⟨Z1477,(R (R (R Z5549 u62 62) u87 87) u126 126),Z1477,Z1477⟩,⟨(R u43 Z2251 43),Z6420,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u90 Z2987 90),(R Z7021 u64 64),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3399,Z7234,(R u65 Z130 65)⟩,⟨Z1030,(R Z4970 u87 87),(R Z7783 u94 94),Z1030⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5759 u62 62) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2515 113),(R Z6710 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3644,(R (R (R Z7369 u16 16) u64 64) u94 94),(R u8 Z366 8)⟩,⟨Z1206,(R (R (R Z5233 u62 62) u87 87) u126 126),Z1206,Z1206⟩,⟨(R Z1939 u102 102),Z5980,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2667,Z6842,Z2667,Z2667⟩⟩,⟨⟨Z603,Z3861,Z7483,Z603⟩,⟨Z1395,Z5376,Z1395,Z1395⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6242 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2865 u64 64),(R Z6950 u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z828 u72 72),Z4515,Z7627,(R Z828 u72 72)⟩,⟨(R Z1517 u94 94),(R (R (R Z5575 u62 62) u87 87) u126 126),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2306 45),(R Z6458 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3052,(R Z7056 u16 16),Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 (R u45 Z3117 45) 63),Z7100,(R u65 Z25 65)⟩,⟨Z962,Z4603,Z7662,Z962⟩,⟨(R u63 Z1588 63),(R (R Z5678 u62 62) u126 126),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u109 Z2326 109),(R Z6536 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z193 u72 72),Z3489,(R Z7315 u16 16),(R Z193 u72 72)⟩,⟨(R u22 Z1096 22),(R Z5013 u102 102),(R Z7816 u64 64),(R u22 Z1096 22)⟩,⟨(R u107 Z1815 107),(R Z5790 u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2552 113),Z6758,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3718,(R (R Z7396 u16 16) u64 64),(R (R Z485 u14 14) u26 26)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R Z5275 u62 62) u126 126),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2029,Z6050,Z2029,Z2029⟩,⟨(R u113 Z2713 113),(R Z6873 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u109 Z657 109),Z4104,Z7542,(R u109 Z657 109)⟩,⟨(R Z1434 u26 26),Z5405,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2222 43),Z6304,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2887,Z6975,Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3312 u126 126) u127 127),(R Z7137 u94 94),(R u1 Z43 1)⟩,⟨Z995,(R (R Z4704 u62 62) u126 126),(R Z7686 u64 64),Z995⟩,⟨Z1626,Z5710,Z1626,Z1626⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z6590 u94 94),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u8 Z260 8),Z3559,(R (R Z7334 u16 16) u94 94),(R u8 Z260 8)⟩,⟨(R u22 Z1112 22),(R (R Z5040 u62 62) u126 126),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1859,(R Z5819 u102 102),Z1859,Z1859⟩,⟨(R u113 Z2604 113),Z6786,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u43 Z525 43),Z3774,(R Z7422 u64 64),(R u43 Z525 43)⟩,⟨(R u90 Z1341 90),Z5304,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2055,(R Z6098 u64 64),Z2055,Z2055⟩,⟨(R (R (R Z2785 u86 86) u102 102) u126 126),Z6904,(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z2785 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),Z4268,Z7580,(R (R u78 Z722 78) u94 94)⟩,⟨(R u90 Z1452 90),(R Z5535 u87 87),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2239 107),Z6384,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2942,(R Z7004 u94 94),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3328,(R Z7171 u64 64),(R u1 Z91 1)⟩,⟨Z1018,(R Z4938 u87 87),(R Z7765 u64 64),Z1018⟩,⟨Z1669,(R (R Z5741 u62 62) u126 126),Z1669,Z1669⟩,⟨(R u49 Z2496 49),Z6664,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z348 u72 72),Z3614,(R Z7355 u16 16),(R Z348 u72 72)⟩,⟨Z1161,Z5204,Z1161,Z1161⟩,⟨Z1884,Z5854,Z1884,Z1884⟩,⟨Z2651,Z6813,Z2651,Z2651⟩⟩,⟨⟨Z568,Z3831,(R Z7457 u94 94),Z568⟩,⟨Z1368,Z5360,Z1368,Z1368⟩,⟨Z2081,Z6154,Z2081,Z2081⟩,⟨(R (R Z2839 u87 87) u127 127),Z6934,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z775,(R (R (R Z4414 u62 62) u87 87) u126 126),Z7605,Z775⟩,⟨Z1489,(R Z5556 u87 87),Z1489,Z1489⟩,⟨(R u107 Z2271 107),Z6430,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2999,(R Z7026 u64 64),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3418,(R Z7277 u64 64),(R u8 Z147 8)⟩,⟨Z1034,(R Z4974 u87 87),(R Z7788 u94 94),Z1034⟩,⟨Z1749,(R Z5765 u102 102),Z1749,Z1749⟩,⟨(R u113 Z2519 113),Z6718,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3654,(R Z7373 u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u8 Z1211 8),Z5253,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1962,(R Z5996 u94 94),Z1962,Z1962⟩,⟨Z2671,(R Z6849 u94 94),Z2671,Z2671⟩⟩,⟨⟨Z609,Z3868,Z7493,Z609⟩,⟨Z1407,(R (R Z5380 u62 62) u126 126),Z1407,Z1407⟩,⟨Z2176,(R Z6254 u16 16),Z2176,Z2176⟩,⟨Z2870,Z6959,Z2870,Z2870⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4546 u62 62) u126 126),(R Z7634 u94 94),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1572,(R Z5581 u87 87),Z1572,Z1572⟩,⟨(R u45 Z2310 45),Z6466,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3073 u64 64),(R Z7061 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u109 Z3151 109),Z7108,(R u65 Z29 65)⟩,⟨Z982,(R (R Z4616 u62 62) u126 126),Z7667,Z982⟩,⟨(R u63 Z1592 63),Z5688,(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u45 Z2330 45),(R Z6566 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3498,(R Z7321 u16 16),(R u65 Z221 65)⟩,⟨(R u22 Z1100 22),(R (R Z5019 u62 62) u126 126),(R Z7826 u64 64),(R u22 Z1100 22)⟩,⟨(R u107 Z1828 107),Z5798,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2556 113),(R Z6767 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3756,(R Z7402 u94 94),(R u78 Z496 78)⟩,⟨(R Z1276 u26 26),Z5280,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2041,Z6058,Z2041,Z2041⟩,⟨(R u113 Z2720 113),(R Z6882 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4115 u62 62) u126 126),Z7567,(R u109 Z664 109)⟩,⟨(R u90 Z1440 90),Z5412,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2226 107),Z6320,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2891,Z6979,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3316 u126 126),(R Z7141 u94 94),(R u65 Z63 65)⟩,⟨Z999,Z4921,(R Z7711 u64 64),Z999⟩,⟨(R Z1647 u64 64),(R Z5717 u102 102),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨Z2477,(R (R Z6598 u64 64) u94 94),Z2477,Z2477⟩⟩,⟨⟨(R u8 Z302 8),Z3575,(R Z7338 u16 16),(R u8 Z302 8)⟩,⟨(R u22 Z1116 22),(R (R Z5045 u62 62) u126 126),(R u22 Z1116 22),(R u22 Z1116 22)⟩,⟨Z1864,(R Z5829 u102 102),Z1864,Z1864⟩,⟨(R u113 Z2616 113),Z6794,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z533,Z3797,Z7428,Z533⟩,⟨(R u90 Z1348 90),(R Z5328 u87 87),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u8 Z2059 8),Z6112,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R u63 Z2795 63),(R Z6916 u64 64),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (R Z4307 u62 62) u126 126),(R Z7588 u94 94),(R (R Z747 u16 16) u47 47)⟩,⟨Z1457,(R (R (R Z5540 u62 62) u87 87) u126 126),Z1457,Z1457⟩,⟨(R u43 Z2243 43),Z6402,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z2968 u26 26) u62 62),(R (R Z7008 u64 64) u94 94),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3352,(R Z7180 u16 16),(R u65 Z115 65)⟩,⟨Z1022,Z4945,(R Z7774 u94 94),Z1022⟩,⟨(R Z1673 u94 94),Z5747,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2506 113),Z6674,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3618,(R (R Z7361 u16 16) u64 64),(R Z352 u87 87)⟩,⟨Z1165,(R Z5224 u87 87),Z1165,Z1165⟩,⟨Z1888,(R (R Z5860 u62 62) u126 126),Z1888,Z1888⟩,⟨Z2659,(R Z6820 u94 94),Z2659,Z2659⟩⟩,⟨⟨(R Z588 u16 16),Z3843,Z7464,(R Z588 u16 16)⟩,⟨Z1384,Z5366,Z1384,Z1384⟩,⟨(R (R Z2098 u72 72) u102 102),Z6182,(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨Z2844,Z6940,Z2844,Z2844⟩⟩,⟨⟨(R u78 Z807 78),Z4476,Z7612,(R u78 Z807 78)⟩,⟨Z1506,(R (R Z5563 u87 87) u102 102),Z1506,Z1506⟩,⟨(R u107 Z2275 107),Z6438,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u63 (R u43 Z3016 43) 63),(R Z7033 u64 64),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩⟩,⟨⟨⟨Z161,Z3433,(R Z7295 u16 16),Z161⟩,⟨Z1039,Z4991,(R (R Z7793 u64 64) u94 94),Z1039⟩,⟨Z1756,Z5771,Z1756,Z1756⟩,⟨(R u49 Z2524 49),Z6723,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z406,Z3675,(R Z7377 u16 16),Z406⟩,⟨(R u22 (R u8 Z1215 8) 22),(R Z5260 u102 102),(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨Z1967,Z6008,Z1967,Z1967⟩,⟨Z2675,(R Z6853 u94 94),Z2675,Z2675⟩⟩,⟨⟨Z613,Z3882,Z7507,Z613⟩,⟨Z1411,Z5385,Z1411,Z1411⟩,⟨Z2198,(R Z6262 u16 16),Z2198,Z2198⟩,⟨Z2875,Z6963,Z2875,Z2875⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4558 u102 102),Z7647,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u63 Z1576 63),(R Z5655 u102 102),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u109 Z2314 109),Z6476,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3083,(R Z7066 u16 16),Z3083,Z3083⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3097,(R Z7086 u94 94),(R u1 Z18 1)⟩,⟨(R Z932 u86 86),Z4580,(R Z7653 u94 94),(R Z932 u86 86)⟩,⟨(R u63 Z1581 63),(R Z5664 u102 102),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u109 Z2319 109),(R Z6490 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z181,Z3460,(R Z7302 u16 16),Z181⟩,⟨Z1068,(R (R Z5000 u62 62) u126 126),Z7803,Z1068⟩,⟨(R Z1779 u102 102),Z5779,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2529 49),(R Z6732 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z455,Z3684,(R Z7384 u16 16),Z455⟩,⟨(R u8 Z1220 8),Z5268,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2017 u47 47),Z6030,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2681,Z6863,Z2681,Z2681⟩⟩,⟨⟨(R u45 Z631 45),Z4056,(R Z7531 u94 94),(R u45 Z631 45)⟩,⟨Z1421,(R Z5393 u102 102),Z1421,Z1421⟩,⟨Z2205,(R Z6282 u16 16),Z2205,Z2205⟩,⟨Z2880,Z6968,Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R u63 (R Z3236 u47 47) 63) u64 64),Z7114,(R u1 Z36 1)⟩,⟨(R Z988 u87 87),(R (R Z4668 u62 62) u126 126),Z7674,(R Z988 u87 87)⟩,⟨(R Z1619 u87 87),Z5698,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6578 u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3519,(R Z7326 u16 16),(R u65 Z232 65)⟩,⟨(R u22 Z1105 22),(R (R Z5027 u62 62) u126 126),(R Z7839 u64 64),(R u22 Z1105 22)⟩,⟨Z1847,Z5807,Z1847,Z1847⟩,⟨(R u49 Z2578 49),(R Z6773 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u90 Z501 90),Z3762,(R Z7414 u94 94),(R u90 Z501 90)⟩,⟨(R u90 Z1284 90),(R Z5287 u102 102),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2048,Z6074,Z2048,Z2048⟩,⟨Z2746,Z6888,Z2746,Z2746⟩⟩,⟨⟨(R u78 Z710 78),Z4216,Z7572,(R u78 Z710 78)⟩,⟨Z1445,(R Z5523 u87 87),Z1445,Z1445⟩,⟨(R u107 Z2232 107),(R Z6346 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u49 Z2911 49),(R Z6992 u94 94),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3321,Z7149,(R u65 Z68 65)⟩,⟨Z1005,(R Z4929 u102 102),(R Z7736 u94 94),Z1005⟩,⟨Z1656,(R Z5729 u102 102),Z1656,Z1656⟩,⟨Z2482,(R Z6626 u64 64),Z2482,Z2482⟩⟩,⟨⟨Z314,Z3586,(R (R Z7344 u16 16) u94 94),Z314⟩,⟨Z1153,(R Z5194 u87 87),Z1153,Z1153⟩,⟨Z1874,Z5838,Z1874,Z1874⟩,⟨Z2637,Z6802,Z2637,Z2637⟩⟩,⟨⟨(R u107 Z551 107),Z3818,(R Z7444 u94 94),(R u107 Z551 107)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5334 u87 87),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u8 Z2064 8),Z6124,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2810,(R (R Z6923 u16 16) u94 94),Z2810,Z2810⟩⟩,⟨⟨Z756,(R Z4384 u87 87),(R Z7598 u94 94),Z756⟩,⟨Z1467,(R Z5546 u87 87),Z1467,Z1467⟩,⟨(R u43 Z2248 43),(R Z6414 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u90 Z2976 90),Z7016,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3393,Z7223,(R u65 Z126 65)⟩,⟨Z1027,(R Z4967 u87 87),(R Z7779 u94 94),Z1027⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5756,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2511 113),Z6694,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3637,(R (R Z7366 u16 16) u94 94),(R u8 Z360 8)⟩,⟨Z1201,(R Z5230 u87 87),Z1201,Z1201⟩,⟨(R u109 Z1930 109),Z5960,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2664,(R Z6828 u64 64),Z2664,Z2664⟩⟩,⟨⟨Z597,Z3858,(R Z7478 u64 64),Z597⟩,⟨Z1392,Z5373,Z1392,Z1392⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6218,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2853,(R Z6945 u64 64),Z2853,Z2853⟩⟩,⟨⟨(R u78 Z816 78),Z4500,(R Z7622 u64 64),(R u78 Z816 78)⟩,⟨(R Z1514 u94 94),(R Z5572 u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2299 45),Z6450,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3041 107),(R Z7053 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3103,Z7095,(R u65 Z22 65)⟩,⟨Z958,(R (R Z4584 u62 62) u126 126),(R Z7657 u94 94),Z958⟩,⟨(R u63 Z1585 63),(R (R Z5670 u62 62) u126 126),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u109 Z2323 109),Z6518,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3465,(R Z7308 u16 16),(R Z189 u72 72)⟩,⟨(R (R Z1091 u86 86) u87 87),Z5009,Z7809,(R (R Z1091 u86 86) u87 87)⟩,⟨Z1784,(R (R Z5784 u62 62) u126 126),Z1784,Z1784⟩,⟨(R u113 Z2549 113),Z6742,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3712,(R (R Z7391 u16 16) u64 64),(R (R Z480 u14 14) u26 26)⟩,⟨(R (R Z1249 u86 86) u87 87),Z5272,(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨(R Z2022 u47 47),Z6044,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2705,Z6870,Z2705,Z2705⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4088,(R Z7535 u94 94),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1431,Z5400,Z1431,Z1431⟩,⟨(R u43 Z2213 43),Z6298,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2884,Z6972,Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3309,Z7129,(R u1 Z40 1)⟩,⟨Z992,(R (R Z4701 u62 62) u126 126),Z7682,Z992⟩,⟨(R (R Z1623 u87 87) u127 127),(R (R Z5705 u62 62) u126 126),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨Z2435,(R Z6585 u94 94),Z2435,Z2435⟩⟩,⟨⟨Z244,Z3540,(R (R Z7331 u16 16) u64 64),Z244⟩,⟨(R u22 Z1109 22),(R Z5033 u102 102),(R Z7850 u64 64),(R u22 Z1109 22)⟩,⟨Z1853,(R (R Z5812 u62 62) u126 126),Z1853,Z1853⟩,⟨(R u49 Z2591 49),Z6781,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z512,Z3767,Z7418,Z512⟩,⟨Z1306,Z5298,Z1306,Z1306⟩,⟨Z2052,Z6088,Z2052,Z2052⟩,⟨(R (R Z2782 u86 86) u126 126),Z6897,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u78 Z719 78),Z4240,Z7576,(R u78 Z719 78)⟩,⟨Z1449,(R (R (R Z5530 u62 62) u87 87) u126 126),Z1449,Z1449⟩,⟨(R u107 Z2236 107),Z6356,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2928 113),(R Z7001 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨Z87,Z3325,Z7160,Z87⟩,⟨Z1009,Z4933,Z7744,Z1009⟩,⟨Z1660,(R (R Z5736 u62 62) u126 126),Z1660,Z1660⟩,⟨Z2486,(R Z6650 u64 64),Z2486,Z2486⟩⟩,⟨⟨Z341,Z3599,(R (R Z7352 u16 16) u64 64),Z341⟩,⟨Z1158,Z5199,Z1158,Z1158⟩,⟨Z1879,(R (R Z5845 u62 62) u126 126),Z1879,Z1879⟩,⟨Z2648,Z6810,Z2648,Z2648⟩⟩,⟨⟨(R u107 Z558 107),Z3826,(R Z7453 u94 94),(R u107 Z558 107)⟩,⟨Z1361,Z5353,Z1361,Z1361⟩,⟨(R u8 Z2068 8),Z6140,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R (R Z2835 u87 87) u127 127),(R (R Z6931 u16 16) u64 64),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨Z772,(R Z4408 u87 87),(R Z7602 u94 94),Z772⟩,⟨Z1483,(R (R Z5551 u87 87) u102 102),Z1483,Z1483⟩,⟨(R u43 Z2252 43),Z6422,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u90 Z2988 90),Z7022,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩⟩,⟨⟨⟨Z139,Z3412,(R Z7256 u64 64),Z139⟩,⟨Z1031,(R (R Z4971 u87 87) u102 102),(R Z7784 u94 94),Z1031⟩,⟨Z1731,(R Z5761 u102 102),Z1731,Z1731⟩,⟨(R u113 Z2516 113),Z6713,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u8 Z369 8),Z3649,(R Z7370 u16 16),(R u8 Z369 8)⟩,⟨(R u8 Z1207 8),Z5247,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1955,Z5982,Z1955,Z1955⟩,⟨Z2668,Z6843,Z2668,Z2668⟩⟩,⟨⟨Z604,Z3863,(R Z7485 u64 64),Z604⟩,⟨Z1397,Z5377,Z1397,Z1397⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6244 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2866 u64 64),Z6951,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4516,Z7628,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1518,(R Z5577 u87 87),Z1518,Z1518⟩,⟨(R u45 Z2307 45),(R Z6460 u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3061,(R Z7058 u16 16),Z3061,Z3061⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 (R u45 Z3119 45) 63),Z7101,(R u65 Z26 65)⟩,⟨Z970,Z4604,Z7663,Z970⟩,⟨Z1589,(R Z5682 u102 102),Z1589,Z1589⟩,⟨(R u109 Z2327 109),Z6540,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z194,Z3493,(R Z7316 u16 16),Z194⟩,⟨(R u22 Z1097 22),Z5015,Z7819,(R u22 Z1097 22)⟩,⟨(R u107 Z1818 107),(R Z5791 u102 102),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2553 113),(R Z6763 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3719,(R (R Z7397 u16 16) u64 64),(R u78 Z486 78)⟩,⟨(R (R Z1253 u72 72) u86 86),(R Z5277 u102 102),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨Z2032,Z6052,Z2032,Z2032⟩,⟨(R u113 Z2714 113),Z6874,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u109 Z659 109),Z4108,(R Z7556 u64 64),(R u109 Z659 109)⟩,⟨(R Z1435 u26 26),(R (R Z5406 u62 62) u126 126),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2223 43),Z6312,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2888,Z6976,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3313 u126 126) u127 127),(R Z7138 u94 94),(R u1 Z44 1)⟩,⟨Z996,(R (R Z4714 u62 62) u126 126),(R Z7701 u94 94),Z996⟩,⟨Z1627,Z5712,Z1627,Z1627⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z6592 u94 94),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),Z3560,(R Z7335 u16 16),(R u22 (R u8 Z263 8) 22)⟩,⟨(R u22 Z1113 22),Z5042,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1860,(R (R (R Z5821 u62 62) u102 102) u126 126),Z1860,Z1860⟩,⟨(R u113 Z2605 113),Z6787,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u43 Z530 43),Z3793,Z7424,(R u43 Z530 43)⟩,⟨(R u90 Z1342 90),(R (R Z5305 u62 62) u126 126),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u8 Z2056 8),(R Z6100 u64 64),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R (R (R Z2786 u86 86) u102 102) u126 126),Z6905,(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R (R Z2786 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R (R u78 Z723 78) u94 94),Z4274,Z7583,(R (R u78 Z723 78) u94 94)⟩,⟨(R u90 Z1453 90),(R Z5537 u87 87),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u107 Z2240 107),Z6386,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2946,(R Z7005 u94 94),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3333,(R Z7175 u16 16),(R u1 Z100 1)⟩,⟨Z1019,Z4940,(R Z7768 u64 64),Z1019⟩,⟨Z1670,Z5743,Z1670,Z1670⟩,⟨(R u49 Z2499 49),Z6666,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3615,(R Z7356 u16 16),(R (R Z349 u72 72) u87 87)⟩,⟨Z1162,Z5205,Z1162,Z1162⟩,⟨Z1885,(R (R Z5855 u62 62) u126 126),Z1885,Z1885⟩,⟨Z2652,Z6814,Z2652,Z2652⟩⟩,⟨⟨Z579,Z3832,(R Z7458 u94 94),Z579⟩,⟨Z1369,(R (R Z5361 u62 62) u126 126),Z1369,Z1369⟩,⟨Z2083,Z6156,Z2083,Z2083⟩,⟨Z2840,Z6936,Z2840,Z2840⟩⟩,⟨⟨Z776,(R (R (R Z4415 u62 62) u87 87) u126 126),Z7607,Z776⟩,⟨Z1490,(R (R (R Z5557 u62 62) u87 87) u126 126),Z1490,Z1490⟩,⟨(R u107 Z2272 107),Z6432,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u63 (R u43 Z3005 43) 63),Z7027,(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3420,(R Z7289 u64 64),(R u8 Z158 8)⟩,⟨Z1035,(R Z4975 u87 87),(R (R Z7790 u64 64) u94 94),Z1035⟩,⟨Z1751,(R (R (R Z5766 u62 62) u102 102) u126 126),Z1751,Z1751⟩,⟨(R u113 Z2521 113),Z6719,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3656,(R Z7374 u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u22 Z1212 22),(R (R Z5256 u62 62) u126 126),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z1964,Z5998,Z1964,Z1964⟩,⟨Z2672,(R Z6850 u94 94),Z2672,Z2672⟩⟩,⟨⟨Z610,Z3875,(R Z7500 u64 64),Z610⟩,⟨Z1408,(R Z5382 u102 102),Z1408,Z1408⟩,⟨Z2177,(R Z6256 u16 16),Z2177,Z2177⟩,⟨Z2871,Z6960,Z2871,Z2871⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4547 u62 62) u126 126),Z7639,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1573,(R (R (R Z5582 u62 62) u87 87) u126 126),Z1573,Z1573⟩,⟨(R u45 Z2311 45),Z6470,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3075 u64 64),(R Z7062 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z3153 u126 126) u127 127),(R Z7109 u94 94),(R u65 Z30 65)⟩,⟨(R Z983 u87 87),(R Z4632 u102 102),Z7668,(R Z983 u87 87)⟩,⟨Z1599,(R (R Z5691 u62 62) u126 126),Z1599,Z1599⟩,⟨(R u45 Z2331 45),(R Z6568 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3500,(R Z7322 u16 16),(R u65 Z225 65)⟩,⟨(R u22 Z1101 22),Z5023,Z7828,(R u22 Z1101 22)⟩,⟨Z1833,(R (R Z5800 u62 62) u126 126),Z1833,Z1833⟩,⟨(R u113 Z2557 113),(R Z6769 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3758,Z7406,(R u90 (R u78 Z497 78) 90)⟩,⟨(R Z1278 u26 26),Z5281,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2043,Z6062,Z2043,Z2043⟩,⟨(R u113 Z2725 113),(R Z6883 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4116 u62 62) u126 126),Z7568,(R u78 Z698 78)⟩,⟨(R u90 Z1441 90),(R (R Z5413 u62 62) u126 126),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u107 Z2227 107),Z6332,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2892,Z6980,Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3317,(R Z7142 u94 94),(R u65 Z64 65)⟩,⟨Z1000,(R Z4923 u87 87),(R Z7729 u64 64),Z1000⟩,⟨(R (R Z1648 u16 16) u64 64),Z5718,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨Z2478,(R (R Z6600 u64 64) u94 94),Z2478,Z2478⟩⟩,⟨⟨(R u8 Z305 8),Z3578,(R Z7339 u16 16),(R u8 Z305 8)⟩,⟨(R u22 Z1120 22),Z5048,(R u22 Z1120 22),(R u22 Z1120 22)⟩,⟨Z1867,(R (R (R Z5830 u62 62) u102 102) u126 126),Z1867,Z1867⟩,⟨(R u113 Z2617 113),Z6796,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3799,Z7429,(R u107 Z542 107)⟩,⟨(R u90 Z1349 90),(R Z5329 u87 87),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2060,Z6116,Z2060,Z2060⟩,⟨(R u63 Z2796 63),(R Z6917 u16 16),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (R Z4308 u62 62) u126 126),Z7589,(R (R Z748 u16 16) u47 47)⟩,⟨Z1458,(R Z5542 u87 87),Z1458,Z1458⟩,⟨(R u43 Z2244 43),Z6404,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2970 u26 26),Z7010,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3357,(R Z7184 u16 16),(R u65 Z116 65)⟩,⟨Z1023,Z4946,(R (R Z7775 u64 64) u94 94),Z1023⟩,⟨(R Z1674 u94 94),(R (R Z5748 u62 62) u126 126),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u113 Z2507 113),(R Z6686 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3619,(R (R Z7362 u16 16) u94 94),(R u8 Z354 8)⟩,⟨Z1166,(R Z5225 u87 87),Z1166,Z1166⟩,⟨Z1889,Z5863,Z1889,Z1889⟩,⟨Z2660,Z6822,Z2660,Z2660⟩⟩,⟨⟨(R Z590 u16 16),Z3845,Z7468,(R Z590 u16 16)⟩,⟨Z1385,Z5367,Z1385,Z1385⟩,⟨(R (R Z2099 u72 72) u102 102),Z6186,(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨Z2846,Z6941,Z2846,Z2846⟩⟩,⟨⟨Z809,Z4480,Z7613,Z809⟩,⟨Z1507,(R (R (R (R Z5564 u62 62) u87 87) u102 102) u126 126),Z1507,Z1507⟩,⟨(R u107 Z2276 107),Z6440,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R Z7036 u64 64),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩⟩,⟨⟨⟨Z165,Z3434,(R Z7297 u16 16),Z165⟩,⟨Z1040,Z4992,(R (R Z7795 u64 64) u94 94),Z1040⟩,⟨Z1771,(R (R Z5772 u62 62) u126 126),Z1771,Z1771⟩,⟨(R u49 Z2525 49),Z6724,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3677,(R Z7378 u16 16),(R u1 Z414 1)⟩,⟨(R u22 Z1216 22),Z5262,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z1969,Z6012,Z1969,Z1969⟩,⟨Z2677,(R (R Z6855 u64 64) u94 94),Z2677,Z2677⟩⟩,⟨⟨Z614,Z3883,Z7508,Z614⟩,⟨Z1413,Z5387,Z1413,Z1413⟩,⟨Z2201,(R Z6264 u16 16),Z2201,Z2201⟩,⟨Z2876,Z6964,Z2876,Z2876⟩⟩,⟨⟨Z883,(R Z4560 u102 102),Z7648,Z883⟩,⟨Z1577,Z5657,Z1577,Z1577⟩,⟨(R u109 Z2315 109),Z6478,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3085,(R (R Z7067 u16 16) u64 64),Z3085,Z3085⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38283 ok38283)
