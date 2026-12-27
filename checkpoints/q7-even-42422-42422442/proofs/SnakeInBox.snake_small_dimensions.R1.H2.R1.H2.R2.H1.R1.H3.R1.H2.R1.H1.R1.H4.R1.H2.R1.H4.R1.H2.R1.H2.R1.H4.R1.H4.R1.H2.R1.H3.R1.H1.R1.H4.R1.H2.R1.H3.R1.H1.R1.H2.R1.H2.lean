import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s38622 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506487) (lf 7231916403891613597738) (lf 57349)) (node (lf 12953329817) (lf 8855193839290336739344) (lf 12953329817) (lf 12953329817)) (node (lf 1441187619047702576) (lf 7600977402648716738632) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8929278100447367282850) (lf 140750239547404) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 84122371432583) (lf 3408241) (lf 1153049059767681072) (lf 84122371432583)) (node (lf 128104447385737) (lf 7822194189957278826520) (lf 128104447385737) (lf 128104447385737)) (node (lf 119311039013061) (lf 114361021128752) (lf 119311039013061) (lf 119311039013061)) (node (lf 15772246187) (lf 114359947919380) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892706439) (lf 918841536971112478) (lf 140753058463804) (lf 13892706439)) (node (lf 16040583335) (lf 864777997927317534) (lf 16040583335) (lf 16040583335)) (node (lf 132506252353743) (lf 936842190108573704) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419347121) (lf 1062942981286101034) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12282224791) (lf 1080969471201927232) (lf 12282224791) (lf 12282224791)) (node (lf 11437512784544503578646) (lf 8265006130714777223212) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510288969) (lf 13959954444) (lf 6510288969) (lf 6510288969)) (node (lf 3195139) (lf 9002803831672416895012) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335443) (lf 3408201) (lf 882798990016872490) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 819734305072136208) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663171) (lf 954875279242330188) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 792721504877281294) (lf 16443613413) (lf 16443613413))) (node (node (lf 6198790635083801870468) (lf 3383707) (lf 1153025970157371442) (lf 6198790635083801870468)) (node (lf 26941055131685) (lf 864774699392434200) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214667) (lf 129756533751916) (lf 5302214667) (lf 5302214667)) (node (lf 132507057823917) (lf 828759098391920660) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 97317584773257) (lf 927848736896958504) (lf 140751448604740) (lf 97317584773257)) (node (lf 62126769446953) (lf 954849990474891294) (lf 62126769446953) (lf 62126769446953)) (node (lf 8855446076609906966672) (lf 855785093397463048) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2007157) (lf 13960151200) (lf 2007157) (lf 2007157))) (node (node (lf 119307817394325) (lf 1008918477656555596) (lf 119307817394325) (lf 119307817394325)) (node (lf 9076653869361651925142) (lf 8855392013067104190508) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761883) (lf 792724797103849484) (lf 761883) (lf 761883)) (node (lf 3293453) (lf 114360215633956) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221568645) (lf 3539285) (lf 828760199782613040) (lf 13221568645)) (node (lf 15503532199) (lf 918813496874467344) (lf 15503532199) (lf 15503532199)) (node (lf 8412670172896167502018) (lf 116007604027400) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9076870068535266164902) (lf 765690006005432334) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 909820593553129611) (lf 954870333050617872) (lf 1062953978012991550) (lf 909820593553129611)) (node (lf 33538124849165) (lf 1008889887468552216) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249124504285601153036) (lf 828740405888663560) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175194319) (lf 114359141892116) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013723795) (lf 94568939716652) (lf 12013723795) (lf 12013723795)) (node (lf 106114751766697) (lf 8855256902879259574312) (lf 106114751766697) (lf 106114751766697)) (node (lf 134704738771093) (lf 936853185225015304) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577781943) (lf 127557308776552) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269907) (lf 123156242038880) (lf 1269907) (lf 1269907)) (node (lf 8254906429) (lf 7822338321638029361206) (lf 8254906429) (lf 8254906429)) (node (lf 1585320401457348696) (lf 140748897206284) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3440927) (lf 1153051257985663012) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355835527) (lf 3228003) (lf 1062946276330930224) (lf 13355835527)) (node (lf 57727649128457) (lf 7822131139562495524888) (lf 57727649128457) (lf 57727649128457)) (node (lf 8486430125394151096454) (lf 950352991003951142) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1080992019110461608) (lf 1044913185855340558) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9961376916589078724614) (lf 1008895936929988632) (lf 1044939574134423612) (lf 9961376916589078724614)) (node (lf 12819243179) (lf 7822194193255813709854) (lf 12819243179) (lf 12819243179)) (node (lf 114912858300559) (lf 6493992579054663139336) (lf 114912858300559) (lf 114912858300559)) (node (lf 1657386792662138928) (lf 1044925284241702948) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 14295408773) (lf 900825483422728227) (lf 14295408773) (lf 14295408773)) (node (lf 4094058533) (lf 8855355982071061905448) (lf 4094058533) (lf 4094058533)) (node (lf 103367511432038938879508502) (lf 78069352218636) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17249001663) (lf 6567806592340562624548) (lf 17249001663) (lf 17249001663))) (node (node (lf 88521357615247) (lf 6346391609265000529936) (lf 88521357615247) (lf 88521357615247)) (node (lf 1564735) (lf 900825486644019264) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 107764488110092) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195179) (lf 140749837746214) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 9002803834970951778346) (lf 1106053)) (node (lf 123705863905425) (lf 7379472327789397770256) (lf 123705863905425) (lf 123705863905425)) (node (lf 175926223011888) (lf 7822347338732888768584) (lf 175926223011888) (lf 175926223011888)) (node (lf 7047258181) (lf 140750642249740) (lf 7047258181) (lf 7047258181))) (node (node (lf 110511187370119) (lf 3506545) (lf 1071957878330212402) (lf 110511187370119)) (node (lf 128105521160329) (lf 7084369463003828371480) (lf 128105521160329) (lf 128105521160329)) (node (lf 119310502109321) (lf 13960151123) (lf 119310502109321) (lf 119310502109321)) (node (lf 13429734148749317144652) (lf 6567779561946705330196) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9346855575561) (lf 1008895937332641822) (lf 140753461166140) (lf 9346855575561)) (node (lf 1071961176731369638) (lf 8265042151815214858270) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 132505178579145) (lf 828759097586614280) (lf 132505178579145) (lf 132505178579145)) (node (lf 132506789224625) (lf 855780696961564720) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 13745439023113) (lf 105561169879104) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107957927) (lf 8265042159511796252716) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973286937) (lf 765702099425329164) (lf 5973286937) (lf 5973286937)) (node (lf 3350935) (lf 7010564478907416199204) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3391821) (lf 1071950177185005610) (lf 872488965)) (node (lf 1026915284316102818) (lf 7822284257551779889168) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 42336097181701) (lf 8265096221399022469198) (lf 42336097181701) (lf 42336097181701)) (node (lf 16443547813) (lf 114359947870222) (lf 16443547813) (lf 16443547813))) (node (node (lf 7379454317793767399558) (lf 878288798419763216) (lf 1153052358436831282) (lf 7379454317793767399558)) (node (lf 33538124898341) (lf 900803496411463704) (lf 33538124898341) (lf 33538124898341)) (node (lf 15772278987) (lf 738665108095467528) (lf 15772278987) (lf 15772278987)) (node (lf 15906676941) (lf 828760197903564820) (lf 15906676941) (lf 15906676941))) (node (node (lf 792721505079378056) (lf 107213658980392) (lf 1099005866386817128) (lf 792721505079378056)) (node (lf 11216124835161333661736) (lf 6715389554328785485864) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 679955) (lf 1062950676256882696) (lf 679955) (lf 679955)) (node (lf 8121131093) (lf 104464342564924) (lf 8121131093) (lf 8121131093))) (node (node (lf 101715631349897) (lf 112163273244748) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115288719529) (lf 1080958476622889004) (lf 106115288719529) (lf 106115288719529)) (node (lf 104576584825608356753915930) (lf 140748628738060) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3375377) (lf 1098968476816998436) (lf 3375377) (lf 3375377)))) (node (node (node (lf 882795696851320965) (lf 3359067) (lf 101166881407024) (lf 882795696851320965)) (node (lf 12282290311) (lf 8855391997673941401616) (lf 12282290311) (lf 12282290311)) (node (lf 8412670172895966150788) (lf 116010288283660) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642313) (lf 7231916388498450808846) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 42334217707533) (lf 107212048367632) (lf 1044942878038360132) (lf 42334217707533)) (node (lf 90673421238059478307602444) (lf 7084306415907579953182) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306155323589) (lf 9002650693891923230728) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958123) (lf 140747420958740) (lf 1958123) (lf 1958123))) (node (node (lf 1677893651) (lf 900827140072210486) (lf 1677893651) (lf 1677893651)) (node (lf 132504104607917) (lf 7600923341861002149928) (lf 132504104607917) (lf 132504104607917)) (node (lf 1098997070630109332) (lf 1044949471886901256) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 13872496543863466164312) (lf 17181573280) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805797013) (lf 5829855753602429288464) (lf 10805797013) (lf 10805797013)) (node (lf 4093992987) (lf 8265069186607118663734) (lf 4093992987) (lf 4093992987)) (node (lf 193520556818520) (lf 882802288551657484) (lf 193520556818520) (lf 193520556818520)) (node (lf 3178789) (lf 792724797909237798) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1122313) (lf 3228009) (lf 936853187909369904) (lf 1122313)) (node (lf 92919941079177) (lf 6346436649659320827928) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259986953) (lf 950357389318963242) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080992018976014504) (lf 8781532962685419290638) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 113809185431691) (lf 89620399194136) (lf 1044942872669356092) (lf 113809185431691)) (node (lf 11879637135) (lf 7084369466302363254814) (lf 11879637135) (lf 11879637135)) (node (lf 1071971074416656582) (lf 936838891573641224) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 132507192107217) (lf 140748495519780) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 2080579607) (lf 918839888039215168) (lf 2080579607) (lf 2080579607)) (node (lf 7852154917) (lf 8855446054063609479208) (lf 7852154917) (lf 7852154917)) (node (lf 1777815) (lf 140747017928716) (lf 1777815) (lf 1777815)) (node (lf 17181884606) (lf 936842191987621924) (lf 17181884606) (lf 17181884606))) (node (node (lf 720663361889681550) (lf 7526983229984559317008) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 4228309023) (lf 8855355995265201438784) (lf 4228309023) (lf 4228309023)) (node (lf 1876163) (lf 130854232637452) (lf 1876163) (lf 1876163)) (node (lf 3391789) (lf 1044926379994873894) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 8560090984400371990570) (lf 1597573)) (node (lf 352291) (lf 8264916043329066860560) (lf 352291) (lf 352291)) (node (lf 141300197695665) (lf 8265096218100487585864) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315693605) (lf 134154378182668) (lf 7315693605) (lf 7315693605))) (node (node (lf 110510650499205) (lf 3424633) (lf 114361155158066) (lf 110510650499205)) (node (lf 8560118005452542083208) (lf 8855256894083166552088) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560262142083443769540) (lf 14161674300) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13429720636300764741676) (lf 936838892378947604) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1225005488064806924) (lf 89620801847326) (lf 1062963874020294718) (lf 1225005488064806924)) (node (lf 1450033) (lf 8265060166213724373022) (lf 1450033) (lf 1450033)) (node (lf 132505178579089) (lf 9002803816279254106120) (lf 132505178579089) (lf 132505178579089)) (node (lf 8892402629997261095088) (lf 140749300826160) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10330573011789929414664) (lf 954873085252239432) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 135802505339063) (lf 8265060173910305767468) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564368537) (lf 90163980304396) (lf 14564368537) (lf 14564368537)) (node (lf 3211529) (lf 101166076100644) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409392645) (lf 3440975) (lf 1153025969620500522) (lf 1409392645)) (node (lf 1368103) (lf 7527172381168909221904) (lf 1368103) (lf 1368103)) (node (lf 117111747322053) (lf 8855446078252865290324) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927719) (lf 738668408241160206) (lf 7449927719) (lf 7449927719))) (node (node (lf 2885787659) (lf 864780748316999696) (lf 13960151100) (lf 2885787659)) (node (lf 59927477723179) (lf 918817894920978456) (lf 59927477723179) (lf 59927477723179)) (node (lf 1679437) (lf 74770817318920) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 9002812830075578630164) (lf 1957999) (lf 1957999))) (node (node (lf 7674638256168252850312) (lf 864785697394393132) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11879686313) (lf 7822194198753371848744) (lf 11879686313) (lf 11879686313)) (node (lf 1728659) (lf 855758700152324104) (lf 1728659) (lf 1728659)) (node (lf 134706416615636) (lf 129753110380604) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 7969822190145161576596) (lf 1008922875703066708) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105565532897448) (lf 7822284278442500816950) (lf 105565532897448) (lf 105565532897448)) (node (lf 14094516378) (lf 93462515236876) (lf 14094516378) (lf 14094516378)) (node (lf 3375385) (lf 8781532974780047196196) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4764803079) (lf 3375457) (lf 1062950678941237296) (lf 4764803079)) (node (lf 22542605918217) (lf 1080943083460100112) (lf 22542605918217) (lf 22542605918217)) (node (lf 6912860231) (lf 116008006680590) (lf 6912860231) (lf 6912860231)) (node (lf 108807751488355205487820840) (lf 936846588557803534) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9887797121270329483274) (lf 819744752580083736) (lf 129756332228716) (lf 9887797121270329483274)) (node (lf 130304007577765) (lf 7822176178857304195102) (lf 130304007577765) (lf 130304007577765)) (node (lf 129756131049668) (lf 666607515668217864) (lf 129756131049668) (lf 129756131049668)) (node (lf 1958095) (lf 747687708834709540) (lf 1958095) (lf 1958095))) (node (node (lf 5704458261) (lf 954863187500105782) (lf 5704458261) (lf 5704458261)) (node (lf 1466419) (lf 864783495485456424) (lf 1466419) (lf 1466419)) (node (lf 974937) (lf 140751448113160) (lf 974937) (lf 974937)) (node (lf 1007723) (lf 6494001601647080685604) (lf 1007723) (lf 1007723))) (node (node (lf 1261716) (lf 7379382255796850196496) (lf 1261716) (lf 1261716)) (node (lf 4228210715) (lf 8855446061760190873654) (lf 4228210715) (lf 4228210715)) (node (lf 140752589619408) (lf 1098975073886666764) (lf 140752589619408) (lf 140752589619408)) (node (lf 3326245) (lf 801731997163995174) (lf 3326245) (lf 3326245)))) (node (node (node (lf 40133852274697) (lf 3195245) (lf 8707746005082144538672) (lf 40133852274697)) (node (lf 128104984289447) (lf 7600815246673852039192) (lf 128104984289447) (lf 128104984289447)) (node (lf 99135754527523827993837576) (lf 950367284923760682) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7449960491) (lf 1071971070053826574) (lf 7449960491) (lf 7449960491))) (node (node (lf 10671497359) (lf 878296495940796446) (lf 127557308317756) (lf 10671497359)) (node (lf 16040468623) (lf 8855256897381701435422) (lf 16040468623) (lf 16040468623)) (node (lf 1071970524325265550) (lf 6567788562548890320904) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 132507192074417) (lf 140748629737510) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3691241495) (lf 954868679756480547) (lf 3691241495) (lf 3691241495)) (node (lf 7852236821) (lf 7527091331768779194412) (lf 7852236821) (lf 7852236821)) (node (lf 2023623) (lf 81367887151116) (lf 2023623) (lf 2023623)) (node (lf 2105585) (lf 1153014974101405732) (lf 2105585) (lf 2105585))) (node (node (lf 855771350710796430) (lf 8855148803294062952464) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575583) (lf 8855365002464456196160) (lf 12953575583) (lf 12953575583)) (node (lf 1892547) (lf 13959135244) (lf 1892547) (lf 1892547)) (node (lf 3309873) (lf 936853187238281254) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1597575) (lf 3227973) (lf 1062950678538584106) (lf 1597575)) (node (lf 1400995) (lf 7379517363785671557136) (lf 1400995) (lf 1400995)) (node (lf 1597507) (lf 1008916275747618888) (lf 1597507) (lf 1597507)) (node (lf 15906709733) (lf 1099008059235991564) (lf 15906709733) (lf 15906709733))) (node (node (lf 92919001391241) (lf 3539321) (lf 1098976173398392882) (lf 92919001391241)) (node (lf 11611234443) (lf 7600923333064909127704) (lf 11611234443) (lf 11611234443)) (node (lf 8560262142083443769480) (lf 116012436930622) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726093) (lf 6567788569145960087572) (lf 15906726093) (lf 15906726093))) (node (node (lf 97316511015049) (lf 864783498371137576) (lf 1153052359242137662) (lf 97316511015049)) (node (lf 35737416605713) (lf 8855364983772758523934) (lf 35737416605713) (lf 35737416605713)) (node (lf 132506252353681) (lf 936846588155150344) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577896691) (lf 1098976176351641650) (lf 16577896691) (lf 16577896691))) (node (node (lf 101715094462613) (lf 109962102505544) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802505322675) (lf 8265069181109560524844) (lf 135802505322675) (lf 135802505322675)) (node (lf 1008925627771322520) (lf 1044925280483049484) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3391755) (lf 1098979475154960420) (lf 3391755) (lf 3391755)))) (node (node (node (lf 4630683653) (lf 3375445) (lf 1062963872678117418) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 8855337954478412857360) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111478853765) (lf 950352988990685192) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257831) (lf 8781388847497343172622) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476787339) (lf 918823943845543952) (lf 134152767569980) (lf 11476787339)) (node (lf 59926672416805) (lf 8265096191712208519192) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551661581) (lf 720654014831771656) (lf 59928551661581) (lf 59928551661581)) (node (lf 1648379043718676558) (lf 1071957876316946452) (lf 1648379043718676558) (lf 1648379043718676558))) (node (node (lf 82814444134824463330082835) (lf 918828892922937388) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12953460905) (lf 7084369471799921393704) (lf 12953460905) (lf 12953460905)) (node (lf 102762089264516544363790356) (lf 1062924286098374664) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023667) (lf 1044939577892864062) (lf 2023667) (lf 2023667))) (node (node (lf 1269787) (lf 116559172272212) (lf 1269787) (lf 1269787)) (node (lf 105565532782744) (lf 7822320307239519846454) (lf 105565532782744) (lf 105565532782744)) (node (lf 794719) (lf 1044928579017981964) (lf 794719) (lf 794719)) (node (lf 3490073) (lf 1098992669294493732) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208302727) (lf 3490145) (lf 855780690384879664) (lf 11208302727)) (node (lf 57727112241161) (lf 7084261376612771282968) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490512007) (lf 950352990869733412) (lf 13490512007) (lf 13490512007)) (node (lf 128108608430249) (lf 1071957875914293262) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 17043571204103) (lf 900827138058944536) (lf 1062977067757174888) (lf 17043571204103)) (node (lf 129754184655018) (lf 6715389548831227346974) (lf 129754184655018) (lf 129754184655018)) (node (lf 12322848423038629232654) (lf 87970057519112) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 62129856913457) (lf 101166076919844) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14295408787) (lf 1080963977066709046) (lf 14295408787) (lf 14295408787)) (node (lf 100067571941522) (lf 8265042157312772997160) (lf 100067571941522) (lf 100067571941522)) (node (lf 778311) (lf 747675606019325964) (lf 778311) (lf 778311)) (node (lf 2097388) (lf 7231871364596804927524) (lf 2097388) (lf 2097388))) (node (node (lf 10551960982613777399830) (lf 8264825971336519286800) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 532541) (lf 7600959383852160712768) (lf 532541) (lf 532541)) (node (lf 1153045214162190496) (lf 114361155076108) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3309863) (lf 114361558679590) (lf 3309863) (lf 3309863)))) (node (node (node (lf 79791760605864921497911300) (lf 3162479) (lf 1071971072335527984) (lf 79791760605864921497911300)) (node (lf 97318121808009) (lf 6715389545532692463640) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595147973) (lf 1071972721200316458) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 1153049057485979662) (lf 15906726091) (lf 15906726091))) (node (node (lf 113810124955787) (lf 878307491057238046) (lf 17181573180) (lf 113810124955787)) (node (lf 12819193999) (lf 7600923336363444011038) (lf 12819193999) (lf 12819193999)) (node (lf 114912858316945) (lf 8560036922513145774088) (lf 114912858316945) (lf 114912858316945)) (node (lf 141303419347177) (lf 93469226270762) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12282175639) (lf 1008911880586788928) (lf 12282175639) (lf 12282175639)) (node (lf 1387172460931465236) (lf 7379562415175108132908) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 6510288981) (lf 93469226123276) (lf 6510288981) (lf 6510288981)) (node (lf 17248952545) (lf 7231916400593078714404) (lf 17248952545) (lf 17248952545))) (node (node (lf 15100813471) (lf 7084306408210998558736) (lf 15100813471) (lf 15100813471)) (node (lf 1564831) (lf 954868682172563520) (lf 1564831) (lf 1564831)) (node (lf 1925283) (lf 134148203708428) (lf 1925283) (lf 1925283)) (node (lf 3506485) (lf 1071971071664439334) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 90117) (lf 3359035) (lf 936845490925207594) (lf 90117)) (node (lf 15100813465) (lf 756683910288834576) (lf 15100813465) (lf 15100813465)) (node (lf 175926223028284) (lf 7822338331533634011208) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876069) (lf 114362363183116) (lf 1876069) (lf 1876069))) (node (node (lf 92918464454791) (lf 3441009) (lf 9003074054247129382960) (lf 92918464454791)) (node (lf 101716705222793) (lf 8264916047727113371672) (lf 101716705222793) (lf 101716705222793)) (node (lf 128107132035269) (lf 116012436815920) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941613) (lf 140748226986004) (lf 1941613) (lf 1941613))) (node (node (lf 13892837519) (lf 927848736225869854) (lf 1071986461069115452) (lf 13892837519)) (node (lf 16040386703) (lf 7527172388865490616350) (lf 16040386703) (lf 16040386703)) (node (lf 123709085573265) (lf 8560054936911655288840) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507057660081) (lf 140748898172970) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12282159239) (lf 1080971125838446656) (lf 12282159239) (lf 12282159239)) (node (lf 11437512780695877238806) (lf 8855301941074556616748) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8120967257) (lf 127554087092236) (lf 8120967257) (lf 8120967257)) (node (lf 3227907) (lf 1153018272636338212) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597587) (lf 3424585) (lf 114360618287146) (lf 1597587)) (node (lf 95119098552453) (lf 7379562399781945344016) (lf 95119098552453) (lf 95119098552453)) (node (lf 1613893) (lf 8855446073854818779212) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 101165808336910) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379382255801213173892) (lf 734170311808974864) (lf 1044949474705473586) (lf 7379382255801213173892)) (node (lf 33538393350187) (lf 7527172385566955733016) (lf 33538393350187) (lf 33538393350187)) (node (lf 13893214411) (lf 17181573203) (lf 13893214411) (lf 13893214411)) (node (lf 16175177933) (lf 792714902304587796) (lf 16175177933) (lf 16175177933))) (node (node (lf 114909770817673) (lf 954870334661230632) (lf 1153049061109858372) (lf 114909770817673)) (node (lf 62125695639569) (lf 8855446048566051340318) (lf 62125695639569) (lf 62125695639569)) (node (lf 8855446076609906933904) (lf 882806691161735176) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8121131123) (lf 127555698163816) (lf 8121131123) (lf 8121131123))) (node (node (lf 101715094446217) (lf 1008918479804039244) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076626847213796245654) (lf 954857687056285740) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007699) (lf 101166210138124) (lf 1007699) (lf 1007699)) (node (lf 3326221) (lf 1044925280483246116) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074183301) (lf 3359063) (lf 801737494722134064) (lf 11074183301)) (node (lf 100616656707719) (lf 7822347307946563190800) (lf 100616656707719) (lf 100616656707719)) (node (lf 7822338331541218279556) (lf 116012436488200) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1908841) (lf 936842190511226894) (lf 1908841) (lf 1908841))) (node (node (lf 24740152582155) (lf 1008913528579162128) (lf 1071961177267748926) (lf 24740152582155)) (node (lf 59927477723173) (lf 1080947481506611224) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912724082885) (lf 639585917903945736) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974511) (lf 1044916484390223892) (lf 1974511) (lf 1974511))) (node (node (lf 12013756563) (lf 107213927415852) (lf 12013756563) (lf 12013756563)) (node (lf 97318390276241) (lf 819747499211669544) (lf 97318390276241) (lf 97318390276241)) (node (lf 134704470204565) (lf 1153025967338799112) (lf 134704470204565) (lf 134704470204565)) (node (lf 13872496543863466164312) (lf 129756332032108) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1269899) (lf 123158389522528) (lf 1269899) (lf 1269899)) (node (lf 4094058539) (lf 8265060179407863906358) (lf 4094058539) (lf 4094058539)) (node (lf 1585320401457348696) (lf 101166881308684) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3473695) (lf 1153055656032239652) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208417415) (lf 3309923) (lf 1071953475719888944) (lf 11208417415)) (node (lf 10920940892388331929636) (lf 8264852997332330070040) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1646665) (lf 116009617293350) (lf 1646665) (lf 1646665)) (node (lf 8855486620552901755048) (lf 1062927584633257998) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9961593089371192508422) (lf 1008913529116033048) (lf 1062953972912341052) (lf 9961593089371192508422)) (node (lf 11879669903) (lf 8264916051025648255006) (lf 11879669903) (lf 11879669903)) (node (lf 131405666967751) (lf 828752500516749320) (lf 131405666967751) (lf 131405666967751)) (node (lf 1657386792527921200) (lf 1062939682751217700) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 954846693886673028) (lf 900825489529700416) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4094058517) (lf 918826691014000680) (lf 4094058517) (lf 4094058517)) (node (lf 1777875) (lf 114358738862092) (lf 1777875) (lf 1777875)) (node (lf 17248936127) (lf 828755800930730020) (lf 17248936127) (lf 17248936127))) (node (node (lf 88521357582479) (lf 6715326490739862650896) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592311) (lf 7600977398250670227520) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 13960151052) (lf 1892581) (lf 1892581)) (node (lf 3244331) (lf 855775192826740774) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138821) (lf 3440961) (lf 1153018273038991402) (lf 1138821)) (node (lf 8265006124671624741008) (lf 7527046280379342618640) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115691389089) (lf 8265069196502723313736) (lf 106115691389089) (lf 106115691389089)) (node (lf 7047258149) (lf 127557308317708) (lf 7047258149) (lf 7047258149))) (node (node (lf 110512261111943) (lf 3252619) (lf 1098979476094484530) (lf 110512261111943)) (node (lf 6789194545579406164104) (lf 7379517368183718068248) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128106595131529) (lf 17181376595) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429734148749317144620) (lf 828752501322055700) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 26939175854093) (lf 1008913529518686238) (lf 140753863868476) (lf 26939175854093)) (node (lf 1071953479747289230) (lf 8855337962174994251806) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 114912724066449) (lf 792708305234821128) (lf 114912724066449) (lf 114912724066449)) (node (lf 141303419117745) (lf 882802294725836848) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1261021641035644936) (lf 107215269593152) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 101717107957911) (lf 8855337969871575646252) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120901657) (lf 792723697592205324) (lf 8120901657) (lf 8120901657)) (node (lf 3514795) (lf 936846590034198564) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409359877) (lf 3457357) (lf 1098971775351881770) (lf 1409359877)) (node (lf 8412490009117514285188) (lf 8265006115321614434320) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681079912863791333380) (lf 954876378753957966) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 6125057700878335901710) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379454317793767399556) (lf 878296495001272336) (lf 1153055656971763762) (lf 7379454317793767399556)) (node (lf 24741897609229) (lf 7822338305145354944536) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893197963) (lf 765686706262343688) (lf 13893197963) (lf 13893197963)) (node (lf 15906676909) (lf 801722101559345172) (lf 15906676909) (lf 15906676909))) (node (node (lf 936836693155233928) (lf 819749701120606252) (lf 140753059315816) (lf 936836693155233928)) (node (lf 11216124826914660876304) (lf 7084324435803647606824) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1745107) (lf 1071957875511640072) (lf 1745107) (lf 1745107)) (node (lf 7852564565) (lf 107762877497404) (lf 7852564565) (lf 7852564565))) (node (node (lf 119309428072601) (lf 954876383787122766) (lf 119309428072601) (lf 119309428072601)) (node (lf 101717107875993) (lf 7379562420672666271798) (lf 101717107875993) (lf 101717107875993)) (node (lf 1728715) (lf 792726996127137804) (lf 1728715) (lf 1728715)) (node (lf 3522833) (lf 140748494700580) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1105927) (lf 3391835) (lf 882806693846089776) (lf 1105927)) (node (lf 8486322021408760414342) (lf 954842293893496848) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630279) (lf 14160461836) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 936845489046159374) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9887652990688889487364) (lf 734173610880778264) (lf 1071964475802632260) (lf 9887652990688889487364)) (node (lf 97318390292645) (lf 7379454321087469649950) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062963875027697860) (lf 1152999579059339272) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16040911055) (lf 1071971070456479764) (lf 16040911055) (lf 16040911055))) (node (node (lf 46730922074131) (lf 918834390481076278) (lf 46730922074131) (lf 46730922074131)) (node (lf 132503030833297) (lf 7822284270745919422504) (lf 132503030833297) (lf 132503030833297)) (node (lf 1098995421161226388) (lf 1062963870396416008) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1693419988264484952) (lf 140753058922600) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10738679956) (lf 6346364587667236257808) (lf 10738679956) (lf 10738679956)) (node (lf 8254890027) (lf 927841586850152502) (lf 8254890027) (lf 8254890027)) (node (lf 123709622460577) (lf 114361020841996) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195173) (lf 936845490656772134) (lf 3195173) (lf 3195173)))) (node (node (node (lf 40133852209159) (lf 3309929) (lf 1153025970023153712) (lf 40133852209159)) (node (lf 128104447402149) (lf 6715371531134182948888) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259970569) (lf 116010826154026) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 1153029266276384782) (lf 7449976939) (lf 7449976939))) (node (node (lf 87420906365063) (lf 107212585238552) (lf 1062957271447273532) (lf 87420906365063)) (node (lf 16040468647) (lf 7379517371482252951582) (lf 16040468647) (lf 16040468647)) (node (lf 936862535504150670) (lf 8560027915313891016712) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 132507192107185) (lf 101166211137574) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1677910023) (lf 918841539252813888) (lf 1677910023) (lf 1677910023)) (node (lf 7852154901) (lf 1008898683561574440) (lf 7852154901) (lf 7852154901)) (node (lf 1728711) (lf 765693303332175884) (lf 1728711) (lf 1728711)) (node (lf 17181819070) (lf 8560054952304818077732) (lf 17181819070) (lf 17181819070))) (node (node (lf 855771900802187414) (lf 7600770206279531741200) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12953575607) (lf 918839885153534016) (lf 12953575607) (lf 12953575607)) (node (lf 1876131) (lf 134152767569932) (lf 1876131) (lf 1876131)) (node (lf 3178801) (lf 1062940778772791334) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 1153019372550635562) (lf 1138823)) (node (lf 417827) (lf 8855211853688846254096) (lf 417827) (lf 417827)) (node (lf 141300197695649) (lf 8855392028460266979400) (lf 141300197695649) (lf 141300197695649)) (node (lf 7852564549) (lf 17181573132) (lf 7852564549) (lf 7852564549))) (node (node (lf 92919001325701) (lf 3449251) (lf 1044932977064640562) (lf 92919001325701)) (node (lf 8560118009301034123400) (lf 819738703118647320) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7969930299079227113608) (lf 17180549180) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13429734148748914294828) (lf 8560027921910960783380) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 1225005488064806920) (lf 107212987891742) (lf 1071971073275052094) (lf 1225005488064806920)) (node (lf 35737416605737) (lf 8855355976573503766558) (lf 35737416605737) (lf 35737416605737)) (node (lf 132506252353737) (lf 1153018270757289992) (lf 132506252353737) (lf 132506252353737)) (node (lf 9445818464107209818288) (lf 101167016443954) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1261056275853262856) (lf 1008916278633300040) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 101717107859607) (lf 8855355984270085161004) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272265) (lf 855774093314916364) (lf 15101272265) (lf 15101272265)) (node (lf 3227913) (lf 114361558663204) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483134469) (lf 3457359) (lf 936856486041649194) (lf 2483134469)) (node (lf 10846928731713944436742) (lf 7600959357463881646096) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 125907840344261) (lf 1008922872817385556) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040927463) (lf 7231862345302922264590) (lf 16040927463) (lf 16040927463))) (node (node (lf 2885804043) (lf 878307490117713936) (lf 127555697705020) (lf 2885804043)) (node (lf 59926403964941) (lf 8265069170114444247064) (lf 59926403964941) (lf 59926403964941)) (node (lf 42336231399437) (lf 882780298318807048) (lf 42336231399437) (lf 42336231399437)) (node (lf 1648379043718709350) (lf 1153019371074240532) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 936845490254913672) (lf 864785690951942188) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 12953460909) (lf 8264916056523206393896) (lf 12953460909) (lf 12953460909)) (node (lf 1744981) (lf 882780298319200264) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 134151156957244) (lf 2023543) (lf 2023543))) (node (node (lf 7969822186296669536392) (lf 1008922877850550356) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105565532897432) (lf 8265006136212335362102) (lf 105565532897432) (lf 105565532897432)) (node (lf 6510321749) (lf 855777391849848844) (lf 6510321749) (lf 6510321749)) (node (lf 3408153) (lf 1044949473765949476) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2617368583) (lf 3408225) (lf 1071957878195994672) (lf 2617368583)) (node (lf 57727112241189) (lf 6198817661073102192664) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302181895) (lf 950352989795991572) (lf 5302181895) (lf 5302181895)) (node (lf 108807456308923179341512744) (lf 101164599705614) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9887797121270128132100) (lf 878301993096364056) (lf 130855843856494) (lf 9887797121270128132100)) (node (lf 96768634470564) (lf 8264898036627138740254) (lf 96768634470564) (lf 96768634470564)) (node (lf 129756332400836) (lf 936830095480487944) (lf 129756332400836) (lf 129756332400836)) (node (lf 1974385) (lf 765702107344224292) (lf 1974385) (lf 1974385))) (node (node (lf 10182981044251920580612) (lf 954870335600754742) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 450611) (lf 7527172394363048755240) (lf 450611) (lf 450611)) (node (lf 729111) (lf 1153049057083326472) (lf 729111) (lf 729111)) (node (lf 17248985325) (lf 6567788577942053109796) (lf 17248985325) (lf 17248985325))) (node (node (lf 1310868) (lf 7526956208386795044880) (lf 1310868) (lf 1310868)) (node (lf 8254808107) (lf 1008906380142968886) (lf 8254808107) (lf 8254808107)) (node (lf 123709555343520) (lf 140749299908620) (lf 123709555343520) (lf 123709555343520)) (node (lf 3162407) (lf 8560090982201348735014) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40134926016521) (lf 3244397) (lf 1153029268558086192) (lf 40134926016521)) (node (lf 128105521160359) (lf 8264898033328603856920) (lf 128105521160359) (lf 128105521160359)) (node (lf 12101532535098123534344) (lf 116012436766762) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 8255266859) (lf 1098992667818098702) (lf 8255266859) (lf 8255266859))) (node (node (lf 113810124972175) (lf 819744752982736926) (lf 129756331606076) (lf 113810124972175)) (node (lf 12819194023) (lf 819742001653530654) (lf 12819194023) (lf 12819194023)) (node (lf 114912858317001) (lf 828753600028393480) (lf 114912858317001) (lf 114912858317001)) (node (lf 141303419363537) (lf 792727003643379754) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10268893331) (lf 954868685058244672) (lf 10268893331) (lf 10268893331)) (node (lf 7852040213) (lf 7822239236948668891180) (lf 7852040213) (lf 7852040213)) (node (lf 1630359) (lf 1062930883167813644) (lf 1630359) (lf 1630359)) (node (lf 2105569) (lf 828759099465662500) (lf 2105569) (lf 2105569))) (node (node (lf 10805829785) (lf 711647914015047696) (lf 10805829785) (lf 10805829785)) (node (lf 12819292319) (lf 927847084408291392) (lf 12819292319) (lf 12819292319)) (node (lf 1892515) (lf 127550328635404) (lf 1892515) (lf 1892515)) (node (lf 3326257) (lf 936856485773213734) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1204363) (lf 3293509) (lf 1098979475557613610) (lf 1204363)) (node (lf 1466531) (lf 7822239221555506102288) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 1080973869785677896) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 140753326931980) (lf 16443580645) (lf 16443580645))) (node (node (lf 110511187435657) (lf 3187075) (lf 140749434224690) (lf 110511187435657)) (node (lf 15772000427) (lf 7822284261949826400280) (lf 15772000427) (lf 15772000427)) (node (lf 8560262142083443753096) (lf 140751649882174) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726061) (lf 6494019607249497178132) (lf 15906726061) (lf 15906726061))) (node (node (lf 114908697059465) (lf 878307491728326696) (lf 1044949475913433156) (lf 114908697059465)) (node (lf 62126769446957) (lf 927828392710619166) (lf 62126769446957) (lf 62126769446957)) (node (lf 8855446076609906966728) (lf 8560090965708674318344) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16443662515) (lf 140749435043890) (lf 16443662515) (lf 16443662515))) (node (node (lf 101715631349911) (lf 109964249989192) (lf 101715631349911) (lf 101715631349911)) (node (lf 100617327796375) (lf 8855364991469339918380) (lf 100617327796375) (lf 100617327796375)) (node (lf 778333) (lf 1062939679260966924) (lf 778333) (lf 778333)) (node (lf 3178765) (lf 140749837729828) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630814725) (lf 3391829) (lf 1071971071932874794) (lf 4630814725)) (node (lf 10847144912192639614982) (lf 900799098364952592) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125907571875973) (lf 101164197240840) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040911015) (lf 747675607495917582) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624270987) (lf 918841536031588368) (lf 17181376572) (lf 13624270987)) (node (lf 33538393350157) (lf 8855392002071987912728) (lf 33538393350157) (lf 33538393350157)) (node (lf 59929625468941) (lf 6051171642093026263048) (lf 59929625468941) (lf 59929625468941)) (node (lf 1648378493627318350) (lf 1098979474081218580) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 10134659219) (lf 1008900885470511148) (lf 10134659219) (lf 10134659219)) (node (lf 11879653521) (lf 7379517376979811090472) (lf 11879653521) (lf 11879653521)) (node (lf 102762974726248130400632852) (lf 1071931485487333384) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880247) (lf 140750240350270) (lf 16577880247) (lf 16577880247))) (node (node (lf 2080595987) (lf 116561319755860) (lf 2080595987) (lf 2080595987)) (node (lf 4228358195) (lf 8265042165009354391606) (lf 4228358195) (lf 4228358195)) (node (lf 778319) (lf 1062942977795899404) (lf 778319) (lf 778319)) (node (lf 3522841) (lf 140751448342564) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 882802288551755824) (lf 13355786375)) (node (lf 26940786647049) (lf 7379409281792660979736) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503843527) (lf 950356289404665892) (lf 15503843527) (lf 15503843527)) (node (lf 128108474212521) (lf 855761998687207438) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 43432789811215) (lf 918823944382414872) (lf 140753059119208) (lf 43432789811215)) (node (lf 129753983303844) (lf 7084324430306089467934) (lf 129753983303844) (lf 129753983303844)) (node (lf 12322920488879339945998) (lf 114359947821064) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 62129722695729) (lf 90170691387428) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10268876933) (lf 1080971125167358006) (lf 10268876933) (lf 10268876933)) (node (lf 133053122240674) (lf 8855337967672552390696) (lf 133053122240674) (lf 133053122240674)) (node (lf 974919) (lf 765690004797243404) (lf 974919) (lf 974919)) (node (lf 1999084) (lf 936839992964333604) (lf 1999084) (lf 1999084))) (node (node (lf 10551960982613777399822) (lf 8855121781696298680336) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575917) (lf 7822320312737077985344) (lf 4362575917) (lf 4362575917)) (node (lf 876645) (lf 1098976173398310924) (lf 876645) (lf 876645)) (node (lf 3326247) (lf 1044936279760633894) (lf 3326247) (lf 3326247)))) (node (node (node (lf 79791760605869319544422404) (lf 3211631) (lf 1098992670099800112) (lf 79791760605869319544422404)) (node (lf 128104984289445) (lf 7084324427007554584600) (lf 128104984289445) (lf 128104984289445)) (node (lf 110514274869385) (lf 1098994318964588586) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726059) (lf 738678309751390228) (lf 15906726059) (lf 15906726059))) (node (node (lf 13892706443) (lf 900809546275553310) (lf 1062977062656868412) (lf 13892706443)) (node (lf 16040583339) (lf 7822284265248361283614) (lf 16040583339) (lf 16040583339)) (node (lf 123709085573321) (lf 6494019600652427411464) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507057856721) (lf 855777398426681386) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10671546515) (lf 1008913531800387648) (lf 10671546515) (lf 10671546515)) (node (lf 1387172460931350548) (lf 7527136367765052981292) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 5973385289) (lf 96767761055756) (lf 5973385289) (lf 5973385289)) (node (lf 17248821441) (lf 936845490522554404) (lf 17248821441) (lf 17248821441))) (node (node (lf 88521357598865) (lf 7379454313390888255504) (lf 88521357598865) (lf 88521357598865)) (node (lf 1581121) (lf 8855446067257749012544) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 17180360716) (lf 1990851) (lf 1990851)) (node (lf 3359031) (lf 6567833617236861780010) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 90119) (lf 3391803) (lf 8560081977201117233194) (lf 90119)) (node (lf 15100813457) (lf 6715389541134645952528) (lf 15100813457) (lf 15100813457)) (node (lf 1441187619047702576) (lf 8265060189303468556360) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315726437) (lf 1062957271447273484) (lf 7315726437) (lf 7315726437))) (node (node (lf 110510650499207) (lf 3457393) (lf 1153051258790969392) (lf 110510650499207)) (node (lf 128105521225897) (lf 8855211858086892765208) (lf 128105521225897) (lf 128105521225897)) (node (lf 114912455598217) (lf 140751649783858) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129722712141) (lf 6272631656766815633428) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 7600770206283894702214) (lf 954852741804097566) (lf 1099008059235991612) (lf 7600770206283894702214)) (node (lf 16040583311) (lf 7600959365160463040542) (lf 16040583311) (lf 16040583311)) (node (lf 132505178595473) (lf 1153014972222357512) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419314385) (lf 101166882226224) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 6715326495144419672198) (lf 105561169854499) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11437512784544503480342) (lf 864785694508711980) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510288921) (lf 129753110380556) (lf 6510288921) (lf 6510288921)) (node (lf 3252619) (lf 828760198977306660) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 3457353) (lf 1044928579018129450) (lf 7158066364012550996100)) (node (lf 125905692598437) (lf 7527136352371890192400) (lf 125905692598437) (lf 125905692598437)) (node (lf 46734412161093) (lf 1008918474770874444) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 87970460172302) (lf 15906676901) (lf 15906676901))) (node (node (lf 7379454313395251101828) (lf 878285499884830736) (lf 140751448457266) (lf 7379454313395251101828)) (node (lf 26941055131661) (lf 7600959361861928157208) (lf 26941055131661) (lf 26941055131661)) (node (lf 15772262603) (lf 639585914816921608) (lf 15772262603) (lf 15772262603)) (node (lf 16175177901) (lf 936845489448812564) (lf 16175177901) (lf 16175177901))) (node (node (lf 114910844559497) (lf 1008898686447255592) (lf 1062977069367787624) (lf 114910844559497)) (node (lf 62126769446929) (lf 1008893186003435550) (lf 62126769446929) (lf 62126769446929)) (node (lf 8855446076609772716176) (lf 114361558433800) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7852679253) (lf 134152767930484) (lf 7852679253) (lf 7852679253))) (node (node (lf 119307280490633) (lf 1080976073842098252) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653869361651826838) (lf 8855446056262632734764) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 679963) (lf 91263491948556) (lf 679963) (lf 679963)) (node (lf 3162383) (lf 1062939679261163556) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 936846590839504944) (lf 13221666949)) (node (lf 127005875314855) (lf 927820696129224720) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412634141899923931268) (lf 116009482878988) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642343) (lf 828759097989267470) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 42332338626571) (lf 1080971122617221136) (lf 140750240546878) (lf 42332338626571)) (node (lf 59926403915789) (lf 6346436652957855711262) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323595) (lf 936826796945555464) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175194319) (lf 1062930883168141332) (lf 16175194319) (lf 16175194319))) (node (node (lf 7748434236364146507923) (lf 864791194952532022) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030833321) (lf 7379562412976084877352) (lf 132503030833321) (lf 132503030833321)) (node (lf 1098997070630109380) (lf 936856483759947784) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1693419988264583272) (lf 130855843659886) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10671579283) (lf 131952335061104) (lf 10671579283) (lf 10671579283)) (node (lf 4094058523) (lf 8855355989767643299894) (lf 4094058523) (lf 4094058523)) (node (lf 1585320401457348696) (lf 96761050169356) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3490079) (lf 765703200144965670) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13356032135) (lf 3178857) (lf 1098975073886765104) (lf 13356032135)) (node (lf 97318121824421) (lf 8855148807692109463576) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729259987013) (lf 116012436733990) (lf 57729259987013) (lf 57729259987013)) (node (lf 1049465172316979368) (lf 140747018305550) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 87420906365067) (lf 1080953530968047640) (lf 140750239547452) (lf 87420906365067)) (node (lf 16040468651) (lf 8855211861385427648542) (lf 16040468651) (lf 16040468651)) (node (lf 131405666967695) (lf 738665109706276872) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192107241) (lf 1071946882005975076) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1237015) (lf 900825483422752832) (lf 1237015) (lf 1237015)) (node (lf 7852236851) (lf 927833890268758056) (lf 7852236851) (lf 7852236851)) (node (lf 1777863) (lf 1062927584632881164) (lf 1777863) (lf 1777863)) (node (lf 16577847487) (lf 765702100633337892) (lf 16577847487) (lf 16577847487))) (node (node (lf 105014166282391) (lf 7084261372214724771856) (lf 105014166282391) (lf 105014166282391)) (node (lf 4362592287) (lf 7822338327135587500096) (lf 4362592287) (lf 4362592287)) (node (lf 1925349) (lf 127555697704972) (lf 1925349) (lf 1925349)) (node (lf 3309867) (lf 882796790993616934) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204357) (lf 3473729) (lf 828760199379959850) (lf 1204357)) (node (lf 303139) (lf 7600833256674315042832) (lf 303139) (lf 303139)) (node (lf 141300197744825) (lf 8855365006862502707272) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852630117) (lf 129756331606028) (lf 7852630117) (lf 7852630117))) (node (node (lf 84122371432581) (lf 3375481) (lf 140749837844530) (lf 84122371432581)) (node (lf 8560118009301034123428) (lf 7527091320773662916632) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107668971721) (lf 116011227922492) (lf 128107668971721) (lf 128107668971721)) (node (lf 110016382146554406048989228) (lf 738671706776043540) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 26939175854089) (lf 1080953531370700830) (lf 936856487383826494) (lf 26939175854089)) (node (lf 1071961176731336846) (lf 900806794946347038) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 132506252353741) (lf 936845488643506184) (lf 132506252353741) (lf 132506252353741)) (node (lf 9445818464107210014928) (lf 114361021759536) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10330573011789929414664) (lf 918844288233209928) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 135802102669491) (lf 900814491527741484) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101272277) (lf 801730896981164044) (lf 15101272277) (lf 15101272277)) (node (lf 3547567) (lf 9002812838871671652388) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 3539277) (lf 140748897353770) (lf 2483101701)) (node (lf 1026913085091496068) (lf 8855301925681393827856) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 97926681115941660810297348) (lf 8855446074954330406990) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 6272631653468280750094) (lf 7449944167) (lf 7449944167))) (node (node (lf 1138699) (lf 819744752043212816) (lf 104465953177660) (lf 1138699)) (node (lf 59926403964965) (lf 8265060162915189489688) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772246155) (lf 792708304429219848) (lf 15772246155) (lf 15772246155)) (node (lf 15906480301) (lf 7010564470111323176980) (lf 15906480301) (lf 15906480301))) (node (node (lf 936845489248256136) (lf 878301994438541356) (lf 1071986467645800556) (lf 936845489248256136)) (node (lf 11216124835161333628944) (lf 7379472340983537303592) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1728707) (lf 1098979473275912200) (lf 1728707) (lf 1728707)) (node (lf 16443662549) (lf 13959954492) (lf 16443662549) (lf 16443662549))) (node (node (lf 6789122479188201341064) (lf 1008919579315667022) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115288604825) (lf 7527136373262611120182) (lf 106115288604825) (lf 106115288604825)) (node (lf 1728667) (lf 801734195516096524) (lf 1728667) (lf 1728667)) (node (lf 3358995) (lf 936853187104063524) (lf 3358995) (lf 3358995)))) (node (node (node (lf 1006706695) (lf 3473755) (lf 114361558761520) (lf 1006706695)) (node (lf 1384489) (lf 8855446040869469945872) (lf 1384489) (lf 1384489)) (node (lf 5302198343) (lf 14161674252) (lf 5302198343) (lf 5302198343)) (node (lf 62129453998121) (lf 8560081961807954444302) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9887797105876965343236) (lf 878288798956634136) (lf 140750643200068) (lf 9887797105876965343236)) (node (lf 130304007577771) (lf 7527028273677414498334) (lf 130304007577771) (lf 130304007577771)) (node (lf 114362968260804) (lf 6493920521460625080328) (lf 114362968260804) (lf 114362968260804)) (node (lf 1958119) (lf 1098992668220751892) (lf 1958119) (lf 1958119))) (node (node (lf 5704425491) (lf 918841538581725238) (lf 5704425491) (lf 5704425491)) (node (lf 132503030800529) (lf 8265006128515753967656) (lf 132503030800529) (lf 132503030800529)) (node (lf 778329) (lf 1071971069651173384) (lf 778329) (lf 778329)) (node (lf 1693419988130267224) (lf 140753461575790) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10738679956) (lf 6715299469142098378768) (lf 10738679956) (lf 10738679956)) (node (lf 4228276267) (lf 8265096208204882935862) (lf 4228276267) (lf 4228276267)) (node (lf 141302345441441) (lf 1044931877552914444) (lf 141302345441441) (lf 141302345441441)) (node (lf 3227941) (lf 8560081975002093977638) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13745036271621) (lf 3342697) (lf 936856486444302384) (lf 13745036271621)) (node (lf 101716705222823) (lf 7084306412609045069848) (lf 101716705222823) (lf 101716705222823)) (node (lf 12101532535098123534404) (lf 116009885728810) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7315742795) (lf 1044949472289554446) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731956871) (lf 756694358199435294) (lf 1071964470836232252) (lf 9731956871)) (node (lf 12819243151) (lf 7527091324072197799966) (lf 12819243151) (lf 12819243151)) (node (lf 1071971074416656526) (lf 8781388844198808289288) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 141303419363561) (lf 91270203015206) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3691192343) (lf 927847087293972544) (lf 3691192343) (lf 3691192343)) (node (lf 4093943829) (lf 7084369473998944649260) (lf 4093943829) (lf 4093943829)) (node (lf 2023635) (lf 792714901499052044) (lf 2023635) (lf 2023635)) (node (lf 140753999085758) (lf 8707628904894762926116) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 855771900802187406) (lf 7822131135164449013776) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 12953575607) (lf 7822347334334842257472) (lf 12953575607) (lf 12953575607)) (node (lf 1925351) (lf 104457765879820) (lf 1925351) (lf 1925351)) (node (lf 3211569) (lf 1071947978161750054) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 101166478753834) (lf 1204359)) (node (lf 1351843) (lf 774698308798349328) (lf 1351843) (lf 1351843)) (node (lf 1153027620231119008) (lf 954873080219074632) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852564517) (lf 1062977062656868364) (lf 7852564517) (lf 7852564517))) (node (node (lf 110511187370117) (lf 3473785) (lf 1062947375842558002) (lf 110511187370117)) (node (lf 1400875) (lf 7379562404179991855128) (lf 1400875) (lf 1400875)) (node (lf 8560226109437932765320) (lf 17180647484) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175177963) (lf 9002749779680795328532) (lf 16175177963) (lf 16175177963))) (node (node (lf 1225005488064790536) (lf 819747502097350696) (lf 140751448555582) (lf 1225005488064790536)) (node (lf 26941055115281) (lf 918821193455861790) (lf 26941055115281) (lf 26941055115281)) (node (lf 123709085524113) (lf 828760197098258440) (lf 123709085524113) (lf 123709085524113)) (node (lf 9445818463007429755056) (lf 97867272781874) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1261056275853246472) (lf 1008916280780783688) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 135802102669479) (lf 918828890037256236) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272217) (lf 882795691481792524) (lf 15101272217) (lf 15101272217)) (node (lf 3293449) (lf 1044936279626416164) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3490127) (lf 1153029268155433002) (lf 4630618117)) (node (lf 10847144912192706764834) (lf 7822320286348798918672) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 112713432342661) (lf 1080980466855444564) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577798375) (lf 936838891976294414) (lf 16577798375) (lf 16577798375))) (node (node (lf 80396297311661228071944203) (lf 900809545336029200) (lf 129754720993340) (lf 80396297311661228071944203)) (node (lf 33538393350181) (lf 8855364980474223640600) (lf 33538393350181) (lf 33538393350181)) (node (lf 59929625468997) (lf 114358336192520) (lf 59929625468997) (lf 59929625468997)) (node (lf 13503521126143666995278) (lf 101165002358804) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1204243) (lf 878307491996762156) (lf 1204243) (lf 1204243)) (node (lf 11879686289) (lf 8855211866882985787432) (lf 11879686289) (lf 11879686289)) (node (lf 64327135043605) (lf 114358336585736) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147507) (lf 17181179964) (lf 8121147507) (lf 8121147507))) (node (node (lf 7969822190145161576584) (lf 1080980469741125716) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101717040758936) (lf 8855301946572114755638) (lf 101717040758936) (lf 101717040758936)) (node (lf 6510321741) (lf 882798990016725004) (lf 6510321741) (lf 6510321741)) (node (lf 3424537) (lf 1062963872275464228) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9597689991) (lf 3440993) (lf 1098979475960266800) (lf 9597689991)) (node (lf 26940786663433) (lf 6346391613663047041048) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893181639) (lf 116009886548010) (lf 13893181639) (lf 13893181639)) (node (lf 108807751456828358694338600) (lf 114361558482958) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9887797121270329483268) (lf 864780748853870616) (lf 134154378739828) (lf 9887797121270329483268)) (node (lf 1062946280693907620) (lf 8855193846986918133790) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1695823) (lf 792721504474628104) (lf 1695823) (lf 1695823)) (node (lf 62129856946281) (lf 792723705108496420) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10268876947) (lf 1008906383028650038) (lf 10268876947) (lf 10268876947)) (node (lf 942131) (lf 7600959370658021179432) (lf 942131) (lf 942131)) (node (lf 680007) (lf 87970459795468) (lf 680007) (lf 680007)) (node (lf 17181868268) (lf 828753601907441700) (lf 17181868268) (lf 17181868268))) (node (node (lf 1302559) (lf 7600743184681767469072) (lf 1302559) (lf 1302559)) (node (lf 11584834534455200006170) (lf 1080963974181027894) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 140752589619360) (lf 101167015542796) (lf 140752589619360) (lf 140752589619360)) (node (lf 3211559) (lf 101166210318374) (lf 3211559) (lf 3211559)))) (node (node (node (lf 40134926082057) (lf 3309933) (lf 1044949474571255856) (lf 40134926082057)) (node (lf 128104447402121) (lf 8855193843688383250456) (lf 128104447402121) (lf 128104447402121)) (node (lf 12101532535098123517960) (lf 1044951123436044330) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7181262891) (lf 140751448162318) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892722831) (lf 878301993499017246) (lf 130855843250236) (lf 13892722831)) (node (lf 11476983951) (lf 7379562407478526738462) (lf 11476983951) (lf 11476983951)) (node (lf 123709085573325) (lf 747672308961034248) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303419363505) (lf 801734202898137130) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10671562903) (lf 954868679756505152) (lf 10671562903) (lf 10671562903)) (node (lf 1387141673934684180) (lf 8264961094718503436332) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 2023575) (lf 1098959680723648524) (lf 2023575) (lf 2023575)) (node (lf 2105537) (lf 792723698397610020) (lf 2105537) (lf 2105537))) (node (node (lf 10805829777) (lf 6346436645261274316816) (lf 10805829777) (lf 10805829777)) (node (lf 1564855) (lf 8265096213702441074752) (lf 1564855) (lf 1564855)) (node (lf 1990891) (lf 129749620326412) (lf 1990891) (lf 1990891)) (node (lf 3375413) (lf 1044949473900167206) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335435) (lf 3342661) (lf 140749837778986) (lf 1335435)) (node (lf 1351717) (lf 8264961079325340647440) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 8265096220299510841420) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 140753461166092) (lf 15638241477) (lf 15638241477))) (node (node (lf 110512261177481) (lf 3219847) (lf 8560145031993947045938) (lf 110512261177481)) (node (lf 1053936882281627786) (lf 8265006119719660945432) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1663051) (lf 116012436979780) (lf 1663051) (lf 1663051)) (node (lf 130307900154029) (lf 828755799856988180) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114909770817679) (lf 900827139132686376) (lf 1062963874422947908) (lf 114909770817679)) (node (lf 62125695672337) (lf 8265096195010743402526) (lf 62125695672337) (lf 62125695672337)) (node (lf 8265082710607389065360) (lf 1153019370268934152) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16577880243) (lf 12349341756) (lf 16577880243) (lf 16577880243))) (node (node (lf 88520954912905) (lf 954875282128011340) (lf 88520954912905) (lf 88520954912905)) (node (lf 7010591510958326464662) (lf 927836089292013612) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761931) (lf 1071946878649925644) (lf 761931) (lf 761931)) (node (lf 3195149) (lf 855774093315112996) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000343173) (lf 3473749) (lf 140751448391722) (lf 10000343173)) (node (lf 12282306727) (lf 7822338300747308433424) (lf 12282306727) (lf 12282306727)) (node (lf 125908377247941) (lf 116010825875464) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577781927) (lf 7231871352502177021966) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476885643) (lf 927848735286345744) (lf 114361961480254) (lf 11476885643)) (node (lf 59927477755949) (lf 954846691940007960) (lf 59927477755949) (lf 59927477755949)) (node (lf 12249124504285601153092) (lf 6124958618387998687240) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16175194347) (lf 140749837598740) (lf 16175194347) (lf 16175194347))) (node (node (lf 10403094675) (lf 1008913530458210348) (lf 10403094675) (lf 10403094675)) (node (lf 16174686377) (lf 7527091329569755938856) (lf 16174686377) (lf 16174686377)) (node (lf 102762974708232082422267924) (lf 1098953083654209544) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023655) (lf 114362363936836) (lf 2023655) (lf 2023655))) (node (node (lf 253979) (lf 1080987066810892384) (lf 253979) (lf 253979)) (node (lf 4228358187) (lf 8855337975369133785142) (lf 4228358187) (lf 4228358187)) (node (lf 778271) (lf 1071950177184858124) (lf 778271) (lf 778271)) (node (lf 3359007) (lf 8707908128071660404772) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134610055) (lf 3539297) (lf 114361020940336) (lf 10134610055)) (node (lf 57727649128485) (lf 7526983234382605828120) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893165191) (lf 116009483075620) (lf 13893165191) (lf 13893165191)) (node (lf 132506789159081) (lf 882783596854083598) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 43432789794827) (lf 918841536568459288) (lf 1071986466035187820) (lf 43432789794827)) (node (lf 129754184655012) (lf 7379472335485979164702) (lf 129754184655012) (lf 129754184655012)) (node (lf 12322920488879339913230) (lf 140748226887688) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657386792662171752) (lf 882795697656070180) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14295441557) (lf 100066497855542) (lf 14295441557) (lf 14295441557)) (node (lf 1089971177395601554) (lf 7822338313941447966760) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 581655) (lf 792711602964119564) (lf 581655) (lf 581655)) (node (lf 17181868268) (lf 8560036937906308562980) (lf 17181868268) (lf 17181868268))) (node (node (lf 10551960982613777367054) (lf 684626316250775568) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 499757) (lf 8265042170506912530496) (lf 499757) (lf 499757)) (node (lf 876647) (lf 140749434142732) (lf 876647) (lf 876647)) (node (lf 3457321) (lf 1062950678270148646) (lf 3457321) (lf 3457321)))) (node (node (node (lf 79791760605869320014209030) (lf 3342703) (lf 140751448440880) (lf 79791760605869320014209030)) (node (lf 101716168319113) (lf 7379472332187444281368) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035271) (lf 140751649718314) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943819) (lf 801728704534691860) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671480967) (lf 900827138461597726) (lf 1071984262045827132) (lf 10671480967)) (node (lf 16040419471) (lf 8265006123018195828766) (lf 16040419471) (lf 16040419471)) (node (lf 132505178595529) (lf 828755799051681800) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507057856689) (lf 114360619106346) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12282159251) (lf 1080969471201902627) (lf 12282159251) (lf 12282159251)) (node (lf 1499191) (lf 7600923344060025405484) (lf 1499191) (lf 1499191)) (node (lf 8120901717) (lf 12349341708) (lf 8120901717) (lf 8120901717)) (node (lf 3162371) (lf 8560081973902582349860) (lf 3162371) (lf 3162371))) (node (node (lf 123705863954577) (lf 7822176171160722800656) (lf 123705863954577) (lf 123705863954577)) (node (lf 35738356260913) (lf 1008911877701107776) (lf 35738356260913) (lf 35738356260913)) (node (lf 1990819) (lf 114361960480780) (lf 1990819) (lf 1990819)) (node (lf 3408183) (lf 828759099868315690) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 8707655929791062081578) (lf 77978150488493595035746308)) (node (lf 15101075617) (lf 7084324422609508073488) (lf 15101075617) (lf 15101075617)) (node (lf 175926223028272) (lf 8855355999663247949896) (lf 175926223028272) (lf 175926223028272)) (node (lf 7852597349) (lf 1098986069003108364) (lf 7852597349) (lf 7852597349))) (node (node (lf 92919001325703) (lf 3482023) (lf 101167015624754) (lf 92919001325703)) (node (lf 128104984289417) (lf 774702706844860440) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107668906181) (lf 14161477692) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129722466349) (lf 6493992585651732906004) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1187857) (lf 954870333990141982) (lf 140753326932028) (lf 1187857)) (node (lf 855780697633505422) (lf 7822320294045380313118) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 123709085556937) (lf 6567833598545164107784) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303419314353) (lf 96767761154096) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1253401) (lf 105564055994432) (lf 1253401) (lf 1253401)) (node (lf 105015777091763) (lf 7527172396562072010796) (lf 105015777091763) (lf 105015777091763)) (node (lf 8120901705) (lf 747687700647411724) (lf 8120901705) (lf 8120901705)) (node (lf 3293443) (lf 801730897652367396) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3490121) (lf 1062942977796046890) (lf 1089541)) (node (lf 774711505958748292) (lf 7600923328666862616592) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 55530505183301) (lf 1080976068808933452) (lf 55530505183301) (lf 55530505183301)) (node (lf 16443547845) (lf 855771899660582926) (lf 16443547845) (lf 16443547845))) (node (node (lf 7379454317793297612932) (lf 734173610343907344) (lf 1153049059901898802) (lf 7379454317793297612932)) (node (lf 59926672416811) (lf 8265042148516679974936) (lf 59926672416811) (lf 59926672416811)) (node (lf 13758980235) (lf 87970057125896) (lf 13758980235) (lf 13758980235)) (node (lf 132507057627309) (lf 8707655917696434176020) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 114910844690577) (lf 1008913530189774888) (lf 1071984268622545000) (lf 114910844690577)) (node (lf 11215908654132547092496) (lf 1080950780041494558) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 696403) (lf 1044936277747367944) (lf 696403) (lf 696403)) (node (lf 8121131109) (lf 17181376672) (lf 8121131109) (lf 8121131109))) (node (node (lf 119309428007061) (lf 112161125761100) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076653868811560468630) (lf 1008900882584829996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 614427) (lf 114360349671436) (lf 614427) (lf 614427)) (node (lf 3293455) (lf 1071946878650122276) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221798021) (lf 3490135) (lf 1153019372953288752) (lf 13221798021)) (node (lf 127004935774343) (lf 8265096187314162008080) (lf 127004935774343) (lf 127004935774343)) (node (lf 8412670170696942895236) (lf 116009885581324) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500738633) (lf 792711603769704462) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 42332338626565) (lf 89619862323216) (lf 114362364133444) (lf 42332338626565)) (node (lf 59927477723149) (lf 6715371534432717832222) (lf 59927477723149) (lf 59927477723149)) (node (lf 130305886871749) (lf 8781289765007005958152) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943823) (lf 1098959680723976212) (lf 16040943823) (lf 16040943823))) (node (node (lf 1220629) (lf 878307492667850806) (lf 1220629) (lf 1220629)) (node (lf 106114751766673) (lf 7527136365566029725736) (lf 106114751766673) (lf 106114751766673)) (node (lf 972894631594852500) (lf 8560172030501967134728) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1693419988264583256) (lf 134154378543220) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10671579275) (lf 131954482544752) (lf 10671579275) (lf 10671579275)) (node (lf 8254890035) (lf 918834387595395126) (lf 8254890035) (lf 8254890035)) (node (lf 193520556818524) (lf 855780690384781324) (lf 193520556818524) (lf 193520556818524)) (node (lf 3522847) (lf 828759099599880230) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7305658333200028598407) (lf 3211625) (lf 140749300006960) (lf 7305658333200028598407)) (node (lf 101716168335525) (lf 711652312061558808) (lf 101716168335525) (lf 101716168335525)) (node (lf 40136939708425) (lf 950356289807319082) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080992019110232232) (lf 936853185627668494) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9731956875) (lf 1080971123154092056) (lf 114362363183164) (lf 9731956875)) (node (lf 12819243175) (lf 774706005379743774) (lf 12819243175) (lf 12819243175)) (node (lf 131405532717199) (lf 7231862342004387381256) (lf 131405532717199) (lf 131405532717199)) (node (lf 141303419363565) (lf 1098968479770247204) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1677910035) (lf 900827140743299136) (lf 1677910035) (lf 1677910035)) (node (lf 3422855189) (lf 8265096200508301541416) (lf 3422855189) (lf 3422855189)) (node (lf 2023641) (lf 1071934784021839884) (lf 2023641) (lf 2023641)) (node (lf 17181884654) (lf 7010528450110397169700) (lf 17181884654) (lf 17181884654))) (node (node (lf 105014166282383) (lf 7379409277394614468624) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356211743) (lf 8265060184905422045248) (lf 35738356211743) (lf 35738356211743)) (node (lf 1990885) (lf 129754720993292) (lf 1990885) (lf 1990885)) (node (lf 3326251) (lf 114360349851686) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1335429) (lf 3506497) (lf 801734196187250730) (lf 1335429)) (node (lf 319523) (lf 7822194185559232315408) (lf 319523) (lf 319523)) (node (lf 106115288670369) (lf 927851482454802504) (lf 106115288670369) (lf 106115288670369)) (node (lf 7315693637) (lf 130855843250188) (lf 7315693637) (lf 7315693637))) (node (node (lf 92918464454789) (lf 3408249) (lf 855781789896507442) (lf 92918464454789)) (node (lf 8560081976655523119240) (lf 8264961083723387158552) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107132035209) (lf 116011630624828) (lf 128107132035209) (lf 128107132035209)) (node (lf 13429734148749316948012) (lf 7010501419716539875348) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 26939175837705) (lf 1080971123556745246) (lf 1044949475510779966) (lf 26939175837705)) (node (lf 1071961176328683662) (lf 7822338308443889827870) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 123709085556881) (lf 8560081958509419560968) (lf 123709085556881) (lf 123709085556881)) (node (lf 9445818464107210014896) (lf 1062946279820984368) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1261056275853262868) (lf 927851485340483656) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 105015777091735) (lf 7600977387255553949740) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564368585) (lf 101166075904012) (lf 14564368585) (lf 14564368585)) (node (lf 3178761) (lf 1153019372147982372) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630585349) (lf 3359055) (lf 936853187506716714) (lf 4630585349)) (node (lf 1026915284114751620) (lf 864770301345923088) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115943859833552900) (lf 1008919574282502222) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 6493992582353198022670) (lf 7047274535) (lf 7047274535))) (node (node (lf 1006739467) (lf 878301992559493136) (lf 107764488110140) (lf 1006739467)) (node (lf 33538124898317) (lf 8855355973274968883224) (lf 33538124898317) (lf 33538124898317)) (node (lf 8634004080183119200394) (lf 101164196659208) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8855504637150434525356) (lf 936846588960456724) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 936845490254913678) (lf 864785690750451747) (lf 140753327751276) (lf 936845490254913678)) (node (lf 91882494649641645356941328) (lf 7600833269868454576168) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1990867) (lf 140749837500424) (lf 1990867) (lf 1990867)) (node (lf 16443547861) (lf 127554087092284) (lf 16443547861) (lf 16443547861))) (node (node (lf 7969714099905612644488) (lf 113262784872526) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 864792845495894168) (lf 7600923349557583544374) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1663131) (lf 101166478606348) (lf 1663131) (lf 1663131)) (node (lf 3178773) (lf 936856485638996004) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 1044936280431722544) (lf 2617319431)) (node (lf 26940786663461) (lf 1008885489422041104) (lf 26940786663461) (lf 26940786663461)) (node (lf 6912811079) (lf 950352989393338382) (lf 6912811079) (lf 6912811079)) (node (lf 66527500509225) (lf 1153018271159943182) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 81000834017446539126980612) (lf 774708756306296856) (lf 127557308973160) (lf 81000834017446539126980612)) (node (lf 130303739125925) (lf 7600815249972386922526) (lf 130303739125925) (lf 130303739125925)) (node (lf 129756332400842) (lf 828743704423596040) (lf 129756332400842) (lf 129756332400842)) (node (lf 16040911055) (lf 9003056024455457079316) (lf 16040911055) (lf 16040911055))) (node (node (lf 1677893637) (lf 927848737836482614) (lf 1677893637) (lf 1677893637)) (node (lf 8855301943827363070096) (lf 8855301938875533361192) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 729159) (lf 1098992667415445512) (lf 729159) (lf 729159)) (node (lf 1007731) (lf 6272640672762163413028) (lf 1007731) (lf 1007731))) (node (node (lf 1310874) (lf 7084234350616960499728) (lf 1310874) (lf 1310874)) (node (lf 8254906419) (lf 8855392018564662329398) (lf 8254906419) (lf 8254906419)) (node (lf 141302345375905) (lf 1062946276330831884) (lf 141302345375905) (lf 141302345375905)) (node (lf 3309861) (lf 828760199111524390) (lf 3309861) (lf 3309861)))) (node (node (node (lf 22541666230281) (lf 3178861) (lf 8560172052492199690288) (lf 22541666230281)) (node (lf 97318121824393) (lf 7527028270378879615000) (lf 97318121824393) (lf 97318121824393)) (node (lf 12101460469257547055112) (lf 950363986388828202) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7315742763) (lf 1062963870799069198) (lf 7315742763) (lf 7315742763))) (node (node (lf 113809185431687) (lf 774708756708950046) (lf 140750642249788) (lf 113809185431687)) (node (lf 16040583345) (lf 8264961087021922041886) (lf 16040583345) (lf 16040583345)) (node (lf 1071971074416623758) (lf 6494001586253917896712) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 132507192074449) (lf 114360350670886) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2080563219) (lf 927848738507571264) (lf 2080563219) (lf 2080563219)) (node (lf 7852236837) (lf 7379517379178834346028) (lf 7852236837) (lf 7852236837)) (node (lf 1728663) (lf 101165002031116) (lf 1728663) (lf 1728663)) (node (lf 16510730430) (lf 8781415881189735350308) (lf 16510730430) (lf 16510730430))) (node (node (lf 855771900802154638) (lf 8264852992934283558928) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1581247) (lf 8265069192104676802624) (lf 1581247) (lf 1581247)) (node (lf 1990887) (lf 107756703416332) (lf 1990887) (lf 1990887)) (node (lf 3244337) (lf 140748628918310) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335431) (lf 3195205) (lf 114361558712362) (lf 1335431)) (node (lf 1368227) (lf 7084369458605781860368) (lf 1368227) (lf 1368227)) (node (lf 1153027620231053472) (lf 8855446071655795523656) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 6778560549) (lf 140753058463756) (lf 6778560549) (lf 6778560549))) (node (node (lf 110512261111941) (lf 3506553) (lf 1071954575231516722) (lf 110512261111941)) (node (lf 10994736873683535806474) (lf 7527136356769936703512) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8560262138234951729288) (lf 114361960652862) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132507057873069) (lf 1153011674492731412) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 88520417992841) (lf 878301994170105896) (lf 1153049060707205182) (lf 88520417992841)) (node (lf 62125695672361) (lf 8265069173412979130398) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178546321) (lf 801715504489578504) (lf 132505178546321) (lf 132505178546321)) (node (lf 1990771) (lf 855781796473192498) (lf 1990771) (lf 1990771))) (node (node (lf 88520954929301) (lf 1080973874818842696) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015642841239) (lf 7822347323339725979692) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564270233) (lf 114360215437324) (lf 14564270233) (lf 14564270233)) (node (lf 3326217) (lf 1062950678135930916) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483200005) (lf 3539279) (lf 1044949474168602666) (lf 2483200005)) (node (lf 10847144904496058220550) (lf 8265042144118633463824) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 125908377215173) (lf 1080987063925211232) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257863) (lf 8707601871202370748430) (lf 15638257863) (lf 15638257863))) (node (node (lf 10403045515) (lf 900827137522073616) (lf 130854232637500) (lf 10403045515)) (node (lf 26941055082509) (lf 927825094175735832) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132458639373) (lf 140746615259144) (lf 51132458639373) (lf 51132458639373)) (node (lf 1648379043718709326) (lf 114361558532116) (lf 1648379043718709326) (lf 1648379043718709326))) (node (node (lf 3422724115) (lf 900827139401121836) (lf 3422724115) (lf 3422724115)) (node (lf 16174686381) (lf 774711502937882664) (lf 16174686381) (lf 16174686381)) (node (lf 102762974726248130400632900) (lf 1044909887320457224) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147447) (lf 114361961283646) (lf 8121147447) (lf 8121147447))) (node (node (lf 7969822190145161560200) (lf 1080980471888609364) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 864792845495894168) (lf 864791192066850870) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6241820749) (lf 114360618139660) (lf 6241820749) (lf 6241820749)) (node (lf 3473689) (lf 1071971071530221604) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10134560903) (lf 3473761) (lf 140749837828144) (lf 10134560903)) (node (lf 57727649128487) (lf 6715326495137909162008) (lf 57727649128487) (lf 57727649128487)) (node (lf 15503794375) (lf 13959954515) (lf 15503794375) (lf 15503794375)) (node (lf 132506789404841) (lf 1062950676659535886) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1171471) (lf 878307490654584856) (lf 17181573304) (lf 1171471)) (node (lf 1062946280693907620) (lf 756691606870229022) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12322920488879339946054) (lf 101165808287752) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 62129856946225) (lf 801730904363253796) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117108257235091) (lf 1008913531129298998) (lf 117108257235091) (lf 117108257235091)) (node (lf 133602945163411) (lf 7822320299542938452008) (lf 133602945163411) (lf 133602945163411)) (node (lf 974931) (lf 738668406630367244) (lf 974931) (lf 974931)) (node (lf 2097396) (lf 747687702123823140) (lf 2097396) (lf 2097396))) (node (node (lf 10551960965571011592206) (lf 7822104113566684741648) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11585104751533025017882) (lf 7527172407557188288576) (lf 11585104751533025017882) (lf 11585104751533025017882)) (node (lf 140752589553824) (lf 97860561813516) (lf 140752589553824) (lf 140752589553824)) (node (lf 3227943) (lf 882806693175001126) (lf 3227943) (lf 3227943)))) (node (node (node (lf 79790579942186610048679940) (lf 3342701) (lf 1062963873080770608) (lf 79790579942186610048679940)) (node (lf 101716705222821) (lf 756688308335345688) (lf 101716705222821) (lf 101716705222821)) (node (lf 114912455614661) (lf 1062965521945559082) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040960235) (lf 8781695092272004923406) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671480971) (lf 864780749256523806) (lf 134154378182716) (lf 10671480971)) (node (lf 16040419495) (lf 7527136360068471586846) (lf 16040419495) (lf 16040419495)) (node (lf 132505178595533) (lf 936839991085285384) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507191877809) (lf 101166479573034) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10268893319) (lf 954870336271843392) (lf 10268893319) (lf 10268893319)) (node (lf 1387172460931465252) (lf 819749698234925100) (lf 1387172460931465252) (lf 1387172460931465252)) (node (lf 1108004269683425430) (lf 90170691190796) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 17248952545) (lf 7010555471708161441828) (lf 17248952545) (lf 17248952545))) (node (node (lf 12953329823) (lf 6715371526736136437776) (lf 12953329823) (lf 12953329823)) (node (lf 12819292319) (lf 8855392024062220468288) (lf 12819292319) (lf 12819292319)) (node (lf 1925315) (lf 130849266171916) (lf 1925315) (lf 1925315)) (node (lf 3391797) (lf 1062963872409681958) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597579) (lf 3375433) (lf 855777391849996330) (lf 1597579)) (node (lf 3020234789) (lf 8855256889685120040976) (lf 3020234789) (lf 3020234789)) (node (lf 1630403) (lf 8855392030659290234956) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 738678309348737038) (lf 15638241445) (lf 15638241445))) (node (node (lf 110512261243017) (lf 3416479) (lf 9002866889763781591090) (lf 110512261243017)) (node (lf 1417261) (lf 8855301930079440338968) (lf 1417261) (lf 1417261)) (node (lf 5302231115) (lf 127557510496360) (lf 5302231115) (lf 5302231115)) (node (lf 16175177957) (lf 765693304540315668) (lf 16175177957) (lf 16175177957))) (node (node (lf 114910844559503) (lf 918841537642201128) (lf 1071971073677705284) (lf 114910844559503)) (node (lf 35737416572945) (lf 8855392005370522796062) (lf 35737416572945) (lf 35737416572945)) (node (lf 8855378520966094717072) (lf 101164197052424) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1108019665060905138) (lf 104465953980478) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 101715631349909) (lf 954875284275494988) (lf 101715631349909) (lf 101715631349909)) (node (lf 9076653869361651925158) (lf 8265096202707324796972) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1007709) (lf 140748494503948) (lf 1007709) (lf 1007709)) (node (lf 3244301) (lf 882795691481989156) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074084997) (lf 3490133) (lf 1153049059365027882) (lf 11074084997)) (node (lf 11342766215) (lf 8265060158517142978576) (lf 11342766215) (lf 11342766215)) (node (lf 117111747289221) (lf 101164197339144) (lf 117111747289221) (lf 117111747289221)) (node (lf 15503777959) (lf 936839991487938574) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624500363) (lf 954852740864573456) (lf 1044939579503476798) (lf 13624500363)) (node (lf 59926672416781) (lf 8855446045267516456984) (lf 59926672416781) (lf 59926672416781)) (node (lf 12249052438445024641036) (lf 6493893499862860808200) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16175194343) (lf 855765297222090772) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013707411) (lf 1080958479508570156) (lf 12013707411) (lf 12013707411)) (node (lf 16174686353) (lf 8264961092519480180776) (lf 16174686353) (lf 16174686353)) (node (lf 134704738771141) (lf 140746615652360) (lf 134704738771141) (lf 134704738771141)) (node (lf 2023607) (lf 140750643003460) (lf 2023607) (lf 2023607))) (node (node (lf 1302683) (lf 1080987068958376032) (lf 1302683) (lf 1302683)) (node (lf 4228358171) (lf 900819989085880374) (lf 4228358171) (lf 4228358171)) (node (lf 1843297) (lf 1098971775351734284) (lf 1843297) (lf 1843297)) (node (lf 3408159) (lf 9003056033251550101540) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208351879) (lf 3195235) (lf 1044931877553012784) (lf 11208351879)) (node (lf 57727112224777) (lf 7600770210677578252312) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503777927) (lf 116012436717604) (lf 15503777927) (lf 15503777927)) (node (lf 1080992019110461640) (lf 114358739238926) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 43432789794823) (lf 927848735823216664) (lf 114361960480828) (lf 43432789794823)) (node (lf 11879669927) (lf 7527046288075924013086) (lf 11879669927) (lf 11879669927)) (node (lf 131405666967755) (lf 6125057697579801018376) (lf 131405666967755) (lf 131405666967755)) (node (lf 1657386792662171696) (lf 114360216453156) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 117108257235077) (lf 107214598504502) (lf 117108257235077) (lf 117108257235077)) (node (lf 133052920774802) (lf 8265060171711282511912) (lf 133052920774802) (lf 133052920774802)) (node (lf 974871) (lf 101164599328780) (lf 974871) (lf 974871)) (node (lf 17249001711) (lf 6494019616045590200356) (lf 17249001711) (lf 17249001711))) (node (node (lf 86441664369572064459407374) (lf 6198817656675055681552) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362575917) (lf 8855337980866691924032) (lf 4362575917) (lf 4362575917)) (node (lf 843843) (lf 12348522508) (lf 843843) (lf 843843)) (node (lf 3162411) (lf 1071957877524906022) (lf 3162411) (lf 3162411)))) (node (node (node (lf 79791760605869320014209028) (lf 3375473) (lf 8707908134668730171440) (lf 79791760605869320014209028)) (node (lf 128105521160357) (lf 7527046284777389129752) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912455614601) (lf 116010288382000) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943787) (lf 87970862825492) (lf 16040943787) (lf 16040943787))) (node (node (lf 113810124955783) (lf 918823944785068062) (lf 1099005860212703292) (lf 113810124955783)) (node (lf 12819161231) (lf 8855301933377975222302) (lf 12819161231) (lf 12819161231)) (node (lf 114912858284177) (lf 765686707470549000) (lf 114912858284177) (lf 114912858284177)) (node (lf 141303419347153) (lf 1044928582776586282) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10671546503) (lf 1080969474624847936) (lf 10671546503) (lf 10671546503)) (node (lf 34638307680295) (lf 7822284272944942678060) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973385241) (lf 10737909772) (lf 5973385241) (lf 5973385241)) (node (lf 3187075) (lf 8707655926492527198244) (lf 3187075) (lf 3187075))) (node (node (lf 10805780625) (lf 8264898028930557345808) (lf 10805780625) (lf 10805780625)) (node (lf 1441187619047702576) (lf 1080969471739166784) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1597603) (lf 1098982770468175884) (lf 1597603) (lf 1597603)) (node (lf 3424567) (lf 792726996932493354) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p38622 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xff43e591b10651467e1178ce9056a083414b8671077a47b46a642359a1a08d444d87c91a6a35161178ce9041a0ad41b78d4f0e36486c6a586110442467c01d8d450c4e150c398521b84361c6c90d822f19d208346218621244608848cf86170c1644cc6a28d49071a107402285432302111a911c22f19d200cc65a423599ee343411a921ca44319ac345521f815e042c06542358fbe1f4c1178ce9041a0df411a82330bba18c400280531a9a33149108297243d48861178ce90542487e17e8d00a43b086c90e835d0e3648446a7521d845e04fc8cf4235845e33a4106837d071233dc1278234a4370e2c0a0835ca43346042bb86370cc9485e2c78576a42308bc9088ce8a42b186433052139a9e48461b78d34a41f1b94331517d808a45f2434c88b10d11e7644e879ca41b2284446520b8fc61e148d6477d8efa001a904c10b064d1e063c08006a40f222c4395205a3ce0cb2901c41b0c2614d42175135842a44d2900c4c70b611e363c687ba845b085430f822ca3ff18948fec215045947ee31c8660a3eb01842bb4449883a11228f9c0650aed47c63198662a3db0c046a051bd8d160ca48d88870a3731e748d8c89d0fd91f5e31485f9842a08a2117d1f3045e34921aac215237908be3eb821506aa18a48f8822e86ab09fc6a487d7042a353c1aa8d191a6a47ec1b88d010bf2334a1aac27f1a92181c1338cf70c5e1f5c12691f5042a0d541a9836b19a6010c11786250c56352c6a2841b0bf2340433782350bc21f5444e885e8bf317e40218215053a47b48d851b3842a46ca3ebc2150fae34048dc8d191a4a34d48fdc3bd1a820e1c1ad83590e3604fc6a7837119a547ae09f91c6a3731f5c68083c31a691f5e111829f049a47d48dc8d0d059e352c69a8cb50fae34641b1836506a6334c6928d4f04ce09fc8f58cf71a9218bc11a86050db61f6c43bc6930f131e2443b47d7a3ea0f6412691b91a1a08548fd813f19a60dc46a78d250e36099c13f835b19ee35241be87d6a3f747d41ec824d2372343410a835906fa3494133827f19ee35243ebc62f0db61f5c19451f991361f4a8fac20f19ee47cc1338d24a3e747cc8fa8d4ea3ef0854023862b045947d610a8d3506ca0dc468c8cd3008604fc11685e706bd47ce10a8629045a47c6006804319a634d41b191c71a3147be31986608eff1f4c3bf886f0d1546de25880d28faf1fbc11a87858f0a1f5a8d8c215045e18ac6a286251a9646e46868cb509a612e48db91b0a3db0a7c8dc8d0d042a002c1178cb50c4a0afc6a551eb896212e48be8d44a3d319e42d851e78fa6226c3f54143828607428f2c7eb0655478e3ea87e1913a1f828f0c215045d477e8dd879aa3bb1074023862b0889476e20e80470c56111a8ecc77f0fa608d28e4c2150c3e08a28ddc89b0fbd46e68dc8215237546e610a82d10596352c69a8cb51a0247248dc8d450c560cc411651d78b2e12628ead17703a1474e34880d323a321d43d0c84f0f41473e2c78548a39b1e7c8e5c88b103146e665a803505a2352c25c860f083634d41658d01239219bc14f8215066208b42f386291a9e1a444398785103210bc1e185351a3246e466951c981620a7c10a800d004e011c0218d4519a6106c30784b901a61e7c3c28819085e0f0c29a8d191a9e471e38d835ea38b02c415980d2844f085411351c3842a011c315822aa38321cc3e6c88b0f9946fe34080bf053946ee8dd8cd31a4a09dc11486291a9e0dc469a51bd8c521c6c1af800d045d46ee021822704ee34928dcc13f06bd46de1888643127208bc3128d4b05fa1b6c3888b9290c31e1443085e0a36b1f7c44d886ea3670d641ad800d0bce08ba8d8ccb506223314096810b141546be2c685d2a35b08440298236a3571ea48d4c8a10f79469e319915ea34b187432f51a38c461d528d0c71b0e61467e6748d3506da334a761c21b03820d7a749cec31d260dc47d14ec386de0dcc761519d809e18bc11b519b966e19345c6428b85260a2c30f865ea333070c05f85b0a32f158c8cac0b7017616c28c9c40723232244449880aa31f17343b346698cd22b2c586864b161546363a68475112a462e4438824a313164c28a85d2a30f00640048627088d461607591828cd319a456b864915a919a6326864f164d199e33485e30ccd33ae12b824f19d5460e0df81e89e9f083c10682111e9d460624384790aed45fe1fa8306a2c345840f8849b838e009224ac49b0aca12528bec41d0a86189c224517b842a18ac117467d8cfa16c28bcc597036545de0e081c3004945d62cb81b4a2e7214c8b8c89f107545be24f84be906b12ac278478b8f1620d28b6c455094613cc275516b88aa13ba8b4c5070ba1459e25184caa2cb16f42c5816903ba458e0c981b78f7a22843d841ad836e15a40d6516182f607140f8515f8c36197a8aec3d90805456e34c86a90c01456634d86ab0c01455e1f1915586a60e028a9c1510321454604f8496a29f0d4c1ec8378a29b162c3a3514b87ce45028a4c15d03fe166e0d781b101320ec22a6c5270a9a166c29d51478b7215e42d985c4a28b06fc0f551438b6a171a8a0c17103b144fe2da84bea27b35346a586d71a1944ee2dc85850b9144e62da91378b7217062c285c08bf317e42f29135808608ba899c13f06b944c61068220996744c4019802d196544c66ca802919cd) (ReplayFast.packedGroup 6 0xe7e0c792290e8d0e761ce8575073d0fae2a48b2907d64bde39f8b30a57f057495f43eb8a920fac59452bf82f216440d84b318eea1da22a4d2bf14d22cdc2c592f7158a05a4595924f0f7a22843d8818f0a924bf42c6815116614bf69648548a57f4bdc562854916562cdc2ca83e522ba202440588a111261ef4448924f0aa6157c3a387210e524afa2a4cb3316564bdc562854914d205a41f2883b254b051c0e94549a5ee2b1459585b907ca06f42a48591166216cc936915c8a9306f459583e5166e160c2dc915d10164a9493688930abe16cc4488b310e8e14ac0ae87210a914bde594818125ee451297dc1d925f348dc20352f787ee2ca297ac09b22e94bce8bb81caa5e345c444752ef811a020401252e78e521d1a8e7c52b239d2cb61eb87fd100b227c40247fb91421fea594cb2d166e2ca439b92e7040e08045998a690b061dd43ab92ed8e424ba48a652eb8d924502974c5b91122224c42a85c8a5cf2cb43ba83f1158a2cb459483e907de3cea928c5270b66451c3949250a53b1d1c906d20d0ff5210e45088430ac1450639c873d0c010fc60fb929d07e215d43b44b2da2821dcc5948b2b165a45040fc8ac5040629a459b8737252a1ef4450888d229a4b863908756a2832ca45998b371656450456292dba5b622843de9294a5b7160c951c5b925b545068a08b2925c229a40b683b7166e160c5968b2b0e6e07d44fa8771166a0d3c192913b2092216442a885b1126225c3da914d06e2063a8a0cb2925c229a459b85830b722cac39b92e7158a0f9c3ab8721229a223444888a111261ef442a92a322814b9e59492e1076e2cac1f183f921894b8659681ff13ea2cac59481f3158a0f9c59b85b90b0605c49528407064a2cd43b892e0a5cb14ac0ae92e38b221522970cb2b16522cdc59681f3158a160c39b92950f7a2284446875725bb1c843a352d58a26164c2e84b2da5c20edc79392dd0ef22cdc59a92d523122cb433386491e454b7696e8b32a5c34b7459992df8b2a4b2296ecb2916564b445628b370b7a160c0e781b922961ef445092db90a2172296cc14725af16cc394924aa5ab27d45958b35069e0c94782481190262042969c3b11e4d20ce4438832a5a306fc0e752cf8d46144426752cd80e2064a965c73722a94b263b985d4a58f161c962c6490e954b0e0fc92b8a58318e433152bf96624a1e2959286a57b00f404092bba2ee073a95cc18107e6451295bc0f700494ad628284eea56714342e841c5838a00922e1c5810b854ac607a916ca4db202440788a110b61ef442c926d03b11f1e40987c6a55f143c2e952ad86de3e3a3ffc8930ffd4aae0c792a990aa4a9e44987b4a47348e40ec52a59012203c450885b0f7a21640ec92a38b421712950c7b124b2063a94fc6c109d14a761f89144a4c349843de483b8b0a16e40de928103b11c7e297871e8f8b1f1441d8404a53714ac2a452998862151294bc4f90946133294ac171249d4a4e24e84d0a52301a40c9528f830249ea946c549028e063a945c52b0a894a2642d8858a50f05742a45285840a1752941c13f06b14a060db818ea4ff2b1493ec169249d49ee0fa9144a4f30fe493bc6c30ed949d60bf80ab88b215da054c0a9001202aa939c3f90ed1483e3198619241d49c619286c3166949be35886e0a4db154c2e2526b8d921802934c3532135499e36486cd0c01499629381510a75498e3618766a49b16cc29385850b7a493235fc353211d1af635e86bf0c0149864508850a30b05fc8c241c7838e03940f452478afe149c923525fa28e497620188591077216c40747b38a4e15fc0b48151031e1ec43d988a1113e1ef441d81d90b4214ea92dc6a30eb149660a381cca4af05740e6525582b60554012525388aa1262928d1730a75493e2de83e5037a0762926c53b1076227c42985c2904320ec44f8820a497149c2bc853b249345cc8a352478a76063c922c83b113e1eca921c6330ecd490606d8112a47f216c3e24f1386a63c4a91ec7472477216442d8896a473100c91bc7bd1142202291ac1790e7e0e82110c03b044148ce2c78546a46310c42a3522f8b16064a3e9c0790fa6226c3c7463f8c7e18f42bb522d8e7e1da2915c7710ed948a644b922790b61ee2912c61b0cc1488e30e91810cc9487630c86aea43734d40328d19045e0d8467451b1a3621f2a90cc0bd0b6101960328d24a4271bf430c863904e219828f5c21b23d5484633891eca3f701742bb518f8ace463a8f6c0b3052d476620d84b9085d353e8dd87c899ef086c38d835c9037213c40d4cd3a3f21f22621c457093101960328c4308223542621d1ed045e33a4106921d06fa0e2467b8cd318863524305862f04a608848ec87c8988748741c6838b00ca086c62182852422353c38d91c70c3604fc39883b90b2248642a34cd3843608bc674803719a604fc8e392128cab18bc32a51ed9a6a08bc67482c11969467e3378690a27b0cc43574d458daa48823efc45900491c7605880d2846b106c29a842c80cb34341178ce9046a093c67b824d0712086c12e8d490c72092c0318065002a310c1ae85e70e3a15dc1da85970cc908d668682351a8a34043ef8d349a8b343411a822f19d20bdc1798d4d1a8234d415a91ed0da644f436c8d490c32331613991fa8fbf35143e4889b0fbe467c0598cc505fe0ef46a051ed9a8a)) (q (ReplayFast.packedGroup 6 0x16a23ccc84b0b51158642285608f07211c2b041398f5a04e205ac7990169001e3c18006a72318bc11cc20f0471170e2dc85c2a71f05c40ecc5bd03b14e3638d814107160d7294cc58f25314e2e0df81f302ea07aa941c7372299452e2de914a83f7165c0fd523384364a0a908c52b2465480e01c9202a38f084490851a18c52468268cc21b238d110620e8440888f107422341458a620512115c2150455092e10b824a8a9714ac2a545478a56151a257c421095d110e20e8442888b10742224461883e118214ec219053933a61178ce880cb019468c435f84360d7a1aec21b06b90d6610d835886b7086c1ad5133843644ca9acc59326b14e2639c871ea37f08648df51698b2645a29c3c02524aa08a60b981ae832b0654114482f89464a7a0caca7b07d62e140ca9385140e01bc98280a90ef233743bc9385140e01bc0fc8adb105e35429c2c20527071464891c7790bad06565c28a7b07d62e0c32587732246281c1a7806f0646065468990810b26123c2e85123970a0fac5c1864b126a081494291890bae16345bc86670a1e2dfc03a8d5316f610949c19122a6fb07e49be8192a7070104221538183020fcc0f8537f81b62df41fa86d10edd4df60b48adaa6f706f41f09352a6f307d456d816926ef05440c7537582d205b456d85c516d94dce22b857690b324c449a814702c205640c7816502d22b6c0fa918510b14dbe0eb85a709b14d9e22a84ff09314d8624f84bca51b00540b145c18b0a16e40c992a90b81491e25184ce907705a441d4859838e0092114c3b9045117161fb928e845308a42b385c50b320fac5bc8b850c9e21649b38931126a1d9c35e87550dca1ba4867485994f60fac5bc8075170a193c3b886671e46349c8678123015117165c28b810b8a163c5bf85b3248e29ea2e2c58f16fe2e041f58a7b170a16148a3885910b6225c3b88b8308e3192c9b6422994f62e04238822907d62e142e28b7f0ee22e0c32587b58a56161489d885910aa216c44988970f6a4a322e4c5b90b91171653d8b8108e208a43b88b8507d62e0c32585b30b0a16e49b785c49fc317bc330422987d62e14498936116fe2b1411493731706192c86d8f9b0cc218e47f082511a5e123c86b4ac58a561cbc56252438e7a490a9b9d36116fe24c449a93730ece1d5c3ac872f26d14dce49889350eae1af6397872d0d794dc639b933516d94dbe42c885b112e4db6394874ca65f054499753618b66491e0a88729248e4d842a2c16916da4cd456d447187d629ec5c28b8116f2193c2a2847116fd4dae0b081ca8a8b2de45c28a7b07d615148a353698d2a45029b3cb8507d62de4327866721b54d9622a8576a6c70dcc7c8536182da491a9acc5070ba5481e19186e09033481c40c48258c3e198a3dcc82108d9151642c885510b6224c44b87b5268d11c629580750b164d642af855b03261edc3dc888710b6209444b84710e9a108c3908544a6bf221c2ad882508e503ae978874881cb03940758024a68f162c03a864f268d4d762dc85c4a6b7145c04d81af0ae612629acc52b0b16193c9ac874b0aba225444b888710b620943dc84710316108c0a38546a6b3162c03a864f26af064c914874aa6ab13d4265528d8e961d342af872125194d4e2de816903b14d468c88400a69f4a9c0c9534d828e4a6a3dec5530f79208e4498822a6974aa40c553498f6a224c4058402a68f4cb40c941fb82ea07ec04d81aea68b1dc4931534387f22caa999c6c326654d0691d874aa67f1cfc358933d87ea1dba99dc6dd09ae1a0c94952b58d821d9c2b880f525694ce639b874aa66f1a0c3ac533587ee48b2999c3f90ed514e62938538a663151494c84370d5d4c0e9818408a65f1ca492352fb8b7a4bea3dec5bd080e202440588a111261ef444881d9265b157c3a5532b8cee4502994c64b0c9e2e2a993c6e3264b22444498882905f16f496a85010a1a4c945bc8b7d16f6207c06d844d093e22844175325a5aa14045bc927116f94c8e2268b7ca643036c5be531f8642101a98ec0690136281c1918112a63745b45be4787800e213c3c353198c32180298bc169031d4b8e29592e2a62b149c0a3853aa6271ccc39b857702f22db2988c1ad261f06bc0bc83b0a61b115494f530b8ae606ba41fd18b0f6d204e42d883e8f57204c3d5419587d602a40ca8d12905f20bc26c5309914220ba983c321063e284a0cac06f00e629f20c5c1950aa6062a3ddc7bb0b76136c4098836a60b1de496a5303831e4bde953880aa53314ac94c52318a5648c2938c64f0b0e01cc91cc44d08e548ae42e8b3590221022595c7710d861daa442c88711092ca63518754958b10dc2a24a6980d212624fac4fd22d515262de923887d715241f5820716521cfc2a483eb165607e41028203158a27d453483e502d2493c3de88a11012101c9388325166a0fd4915527f87ca05a491bc403246e493a1cfc58b073d2cde97887468a93152459483ed87da4bda599c64908e52cbe25185b08a932ccc2a48b290e7e2cac3b78b2f166e0f9456281bf030207c418183b907492cde59b8b2f14d2160c2dc83eb0b92214442c88a110b61ef4407840724e227d40fa927e965f2cdc2c185b907d607fc0f989f5158a0f940de85c910a21b444508b2f0f7a036c0ed5301893a16c297fc15d03a14bf62c191470e5248f22a4c3f51651) (q (ReplayFast.packedGroup 6 0x163496441c589ae1b743c5888881e7014453d8b81170a4e6c4289309038a05942ae816d02d22db456d83f70e7e07bc06b80f316fa4ebc3b741c594f62e145c0858527362154953818f170a0624028819514f624c449a939f00d2020c047811b038a3fcc5c0539f94f64dd40a38051273e4eaa9dac17b00494e7e53d8b81170a4e6c42891a900a206540de81e9a73e075a0e2c16502d22b6c0e381c503d14ebe35884dca73f035c19d8128a66315a48c15123837206fc56d83e903b10cbe3138444831301440ca8189065e448a8d8d2f10a6d448e5c28f2119b60a2404e8f4116f219248918b828c8f128c274432f80a23c84034819503122e148c485d716f21de45c186491e820a14099418980a22e040c4933115b62e1449889351e423a049cf93af16fd06260c48b8500a20654083824d1e42336c144827d050602747a08edf1e1a2de432380370c9244c48d8832ea767127c26c418980a22e040c4933115b64ea45bf8931126a3c849d78e80a763169c26c53afa30a05840ac8025076606040e3533194f616140b49331031d0626028814703124eae56d9393837e072a0c4c05114f63c84015818900d22e040288107032a09349d585b51b0204cc06a8277050a1e7c76f93931e814eb63059130a75729ec2c2935d10a246a40288195037a075c06b833b02614ea65c093a1970a47668ec939f8b6629ec2c2939da6ba214c8b8935aa7334d748b9853aa72f208423753938c161f34898539181ae13621e3c3c70f5948863c385e0a3db1dcc91650d58c3a111242cc23d0619109e11e83a480a329ec5c2858b03ea081456d8b8102d24e6c42a92a7032629ec5c28205170201449cd90d516fe048c0fa8adb02d2162c0838933125e2144429885523524c2441492a710b2063c015814923da2e0c28b85050a222de45be8b7b00d6113424f85b519d6135c06e800710e61e7c065916f0982109c91051ed9096162c9bc8b790b1e47b494d8b6d0e424a0a9bcc84b273e4e8c21193638e42152a8f6c58f0a164a6c5bd872127251ebe3be87aea1ab29ec5c2858b040a2e042d9935d10aa4a9c9bc405180a229ec0fa8adb02d208145c08b851fe7162c644d1ed032501467f99363040a2e0453d8b850b1643542e48721191201a453d81f515b605a42de8b850b16041c0ca824d126224d442888552612212c9538859031e00ac9c886d3069a413419787ef0f260144399939680a31d24421805108d201e29c8c721170a162c5c193a325062de45b6858f272648c45bd50d594f607d456d8169040a2e045c2858b23da435442c818f0a960dcc7c9917b808e45ea7f9ca7b03ea2b6c0b4820517022e142c5933103263fcc0c7533194f62e142c591eda54e4e927f9c06926c608145c08a7b170a162c0ca8931126a051c9cc8b7907664e743908ff30b6a2dec397872d23da2e0c97493a2a3db0d3435184cf09a6129421f860123c2091432b828e9fe74e74390837d14f601a49cc8b7900d607d456d8169040a2e045c2858b020e0654126935d10a22154425882327462e0c1a693a123da4cc48368ff3065e1fbc3c293910472113c23651ed96f2108c8f68643274f1d242ad846ca74719243a6539d80d24e645bc8a7b03ea2b6c0b4820517022e142c581950a96108c9ce85a127462e0c9cf93a590aa17229d1c34d025a035c0eb92a3a3524a8a9cec42316f201a453d81f515b605a41028b81170a162c0ca935d10a221544258823273e2e0c9d091ed0c864e728f6c34d16f247b48ee828ea74308f40ca51ed869a1a8c8f6812d099e1c442738b7ca73f208c4258649273b11b42ad874aa737162c2e45399840a2e0453d8b850b16163c918929b16f61c842da935d10a22154984884b27260eca9cbc771272b1af43b353938e8e1d342ad864326ce2df424f933f09ad4dbe24f84d6a6c729ec1028b81170a162c5bf85b326ba214c8b8933b26b71ca429d533ba3b22dfa998c46b0e994c36234874aa60f011422252bd894613aa922c18d248a14e2936c4c50b61492e211924aa3db4c248d4844d23d9492e0a88538a3db33ac06b833b025947660a88a7a829700ac0a580790f021e428cec03d0082151a8a4c1832287016c2bb417d82fa00926a2c5bb267533ae2dd936e914314ac998489f83fe4af244ec5b92285226e2c89148912716e493648918b2e4d6a445c5b324951ece2de87b2910f0804968487d86e24d8a43cc4fd261921c618993068443185c110486d8c0a3512431c20f23d9217e30791d890b70954675484f84b246720edc5bd03b508ce1078232846f083c11b423b841e08ea14bc211052d10ae20d842a885b106c216442f883610ba29ec5270a7913662dd84d88a77149c29d45378a4e14da2e3c5b90b8d077e2de81de83af16f40eb41dd8b7a077226ec5bb09b9135e2dd84d689b716ec26d478390b61e0a413c85b104d001e44580068f27222c3c94845913a21123c0c89d0f01205e44e88168f9722743e5484d913a21c2415c88710551f7644387dc8ac3224c2b0484b912622423ccc89f0f3102d644f80b49053227c41447f7913e1fda3f4c89f0fd11eb645087ac8273228409c48039142200a403c80710f92126403886c903b201c40e47a7909e1e9a3cac84f0f291df644d877c908f226c43c47a591361e922f0c8630bc1211642f85e08b5321342d447ad9092) (ReplayFast.packedGroup 6 0x14045bd8b7d084a11349cb85368f6b1cfc9bf45cb8a26164c2e941eb83020fcc0f5409794f6207c5bc858900a2281c03880970f6a172c5c0850103f22df456d844d01b605a49a791728b9729ec40f8b790b1217242e58b8500a216fc105937127422dfc53d881f16f21624503807110aa212c41192a70316051c9be8746a74329ec40f8b790b1201445038071012e1ed49d08b810a1a14040fc8b7b16fa2b6c212844d01b605a4237882322e50e860c0873f07ee0e829dfc14703154df62c487210a96108c9df846e903f172c04b87b500a229ec28984fd0a122e041058b7d16f616140df849f0b6a4d7442888550ff64c249538b85103e2dfc9be8147031e15740b684d916da035c9c0537d8b1e24c449a929b0d7a4cd43b58b6d07c247660b692ca903f2e1404b87b50a2647645c045cb8ee2025a05ac73f07ee1dba04bc09703f202d45bf8a7b170a162c40f8b7b0f6a025c2e585cf00a2281c56d8169037a0e145be84fb16f201c49be87b1235207641f48b6d10431b441e9c73f0ecd0e160b4858b093e036c0eb87c10f86212c9538833031e13640a3855b25ba4a6a05ac09703f2207c5bd85b714f62e142c587b5012e2e0c0288a0710422b6c04b87b50b9e207c9e88051037a29ec0b485bd0e662dec2db8527170a162c5038195049a24cc497849f01b6075c3df87c10f861e6495387ff0ac220cc228845309b61ac439f876b16da0f849db83850702063c0368237026e0f4c3ea8781018a02d29e8c09703f2207c5bd85b714f62e142c587b5012e173c5c18051140e2b6c0b493d110432df427d8b7900e21094324872910414f465bd849f01b64c5240fc7b5012e2e0c0288a0714f6141c27a8b7916fa01c42c4844d170a192440f53cb80aa028a40fc473103e46a498493cb03f22b6a9e5c1692677036c67553158ed21d9c1f086b103ba136c95bc8330f8502ae02e80aa812f1ed40288a0714f6025c5bc852300e22e0453d85850b9221549538051041606fc081933aa49748c494c81470e424c8a04bc051041606fc53d8b810b0a1ed40ca8931126a172442a92a7262a492c034809708fe022c9db8b6d03024e0439f85770a624ada98acb8114f6163c5c2925116fd1316262875b03a21c8498a52518b0a4942925cb810f6a29ec2c285c910aa4a9c425885300a2082c0df924b0a422dec22a85b5170a4f2c5b6816d25064ce40c787210c86051c24b929b08464ef45bf53cba7020fdc39f84e50edd4ef68b8926b8e5214da925cb8114f616142e488551096214c8b888512612014410581bf170a4ef4935849708622dfc2d9924aa4d7065449889350c86196c32c933916da06041fb873f0ede15dc297926aa6774edc9c08b6ca647063c922c55f0e8d20be32184968f6b1ed49918779278a2dfc4178b7b0b6e4c145bc842500a229ec5038071170a162c0fc8adb02d24cec922482f8f6a07e453d87b526462e149828b7900a2281c0388779278a2dfc29385d10aca2b6c4178b6d0ace4f2a9e4d15b094a132a991d3c90f6a1dcc0288a0714f617442c98b7900e24c8a9e4c7b5170629ec5c2858b00a2281c9e48b7900e24ebe32493af16da4f3e3b993cd8e7e4f2e1fa8768a7931ed49e3c77322d14c6e06b80db26354f162c685d0a77719ac30286530d1a2134433532396f62de42e88d510b1a2dfc212939b224120be2c581690b7a1cdc9db87b1108620bc99153afa76e48a499c482188ea208429b51738f8220c467551538afe454a3dac051140e29ec5c0820b0b0a06fc3da8b7900e245cc5bd85b50b86215495393af276e2db49dd9380a77f15740c95173a2e62e0402887b5041629ec2c286a3277e17229e1c755094a1cbc35e93c1a2821d9a9dfc051140e2de453d8071037e161442a92a7275e4edc5b6938100aa028c02084d2a6c719249b153758aba11ba8b9cb831702014450387b516f229ec038858522e62dfc5c286490b9221544258823254e4d8e23a8473084615742ad818d0e86051c9b1517380a2281c10581bf0f6a29ec5bc80711702486c2d985c327762154953858526ea45ca9ddc055232f028c01e81d0a2e7014410581bf22e529a634186de8f6b2e14028820b037e29ec5c085850b92214442a930910964a9c9df8b7b232e2dfc2c78a690c861ed2534ca7b0b1e14ac53493bb0aee126439980690e8e062c9a6c721269929a62b98a6926e9465e5c08a7b0b0a1724429917110a24c240df93c127864ef49e284930ac6159c2b485b107f207c48cb876f09cf19f427384aea78b2e0453d85850b922154953819500d20a2413a93b716da06041fc873f07494f0e5c08a7b0b0a172442a92a7092a01a40a8818aa7774eec9cf53c196f616d453d858524954efe5c0805114f616145c285c910aa212c10593a916fe4a64218872109a61d4c9b88746a77b15cc225856b08aa16c45be849d09b24eee06b9172a4a30544928539f889611549cf53b9894e13329dbc16d03254ebe53d806519d20d9c0c553ab889a13629cfd3b316f94e6e0208442a6eb05940c9517387f207c20bec18302f904c607a81309fe745cc29b47b9836e075a3c5c4250a7212f4415883c831314e48b8885326b903ce2db84250f7214e2028c05114f60624079851516f21624952850f16f614645c1850316fa2e14324878b26ea063a3c5c44d0f6e462c236842516fe)))) (q (q (ReplayFast.packedGroup 6 0x2e142c1859125361c842a3842316f62de4327939696f72e0408a8b850b0601442c8929b0e422e0c498893524622dec2da87710d7a4d743b388550e66212c3a353138ae64c4c3a34b8380a204540ae8b82926701441d589330e8d4e6631b915ea6e311542744b8380a204545c185911702151c94d8b8508461c842c1937116f219249cbd36927494dfe0bb81aea6e32e045c18115170a160c028859125361c849188b7b0b6a4d7442a884b26da0fac04f87470e6e2db41d5817922f14db6325874ca6d3212c41193a6a6c74a242e3532183fe026c0d6531d8d821d9a98dc69f26d14af624f87aca527159c2ba81aea4d716bc267524b8c4e111a5bfc44d26dd04565c08b7f0b6615e408a8147170a4e643948b7ea2cf16cc2bc8425031144fe0228446940f4a5c251881f888e188c26747b583e2191607b80fd0049045608a8b7917022dfc2d985790c8a2dec21287b48c8b44fc3518a07022a2de45c08b7f0b6615e4028935d10a621548b8884b1046191429b842322ce2df42268b8524d606b403484730c9e0fac0498087103d19163228b7e940f44fc08a8b7917022dfc8a388512612492c50392bd084610945bd86a322ce2df4226931b15b6036c94984d8a63707cc02852bd96fe2e042bc85b30f6b451c3da8852a2cf13dc8b3526b80a21d343a3864f0e6e0fac1d58b6ca49707fc02852238aba11340eb8b7d01ae4af289fcb8116fe04545bc8b8320de2e12891c23f00cd41be2d985c310aa212c2bc8729274533ae04c81ac838f05d40e3918524a929ee2b28573036524ce39b8b6c925f1b442784891894613c2391c62b089111c639b92fc822b04545c08b7f0b6615e40288471012a02243918b85103e051c9ce481f926224d49794723926224d40288095011245dc27ec19d03a111c627e865d16fe11c496c8b8488e301442cb8723035e22442b98175140e126456d850908e22dea391c0510b2e16cc2bc8931126a07cc0ff8adb140e11c45bd85092636126422a8b7d26ba207c342c83310ad13f65bf85b30af213f40a387228bc3157426c44fd89fa01442cb931089fb01445bf85b30af207cc0ff8adb140e17845bd935d10a645c423881470d0911c62bc85b326ba214498491a908e213f45be849f01b613642ae81d70f7706e40e844718af216cc9ae8851261211c442980510b2e124c21187b5a77a2e122f0cb7f00a207fc50381f315b64c6c5c285090d4601442cb85b30af24d744288853261245c449980510b2e24c449a85730ae2112c2b5845508ae2df426c849d0996488c40f447188aa4c849cf4115970601442cb8b8116fe16cc2bc8115170a4d7496c885110aa46a442585e1035e027c23883ea8bc301440bc817516da2b6c2d3c3e9098b06f49c7419582ee4e1a08acb8117062dfc0ca8a070b6615e402881f326ba2b6c42e88570f5622145c284c516f6169c29085e100d2027c242848f07d60d3c191864b20de045425c86e28bc311545c08b850af216cc9ae88551096214c0288597277a108c24b864326d9169e5bf84c517022e0c5c28195140e15e42d9935d10ba1eac42a884b10a645c44148851261201442d3809f07d6192c99c87b52639169e5bd8b7f032a281c02885970b6615e490d87bb273e24ca262cb811706065450385790b664d7442e87ab10a645c442893092352014498d84c50bc224ba262c4f316fa29ec2ae81d703ba06e42d383e109b61ac43b784c50ada16c253dc4dd19d64cfc0b88b6c925f2e040ca8a07170a15e42d9935d10aa212c429917110a24c248d4892f16fa115425186d109d124be98d80510b2e24c449a881f0c8624bc499c493084649aa497c44b265a33aa40fc495093210d4225856b08b245dc98084d88f7701442cb80d701b604245be845509d6124c24e8423227d1e1e2d381d68e1b115429045e1813e4c741f5454587c207ee358876e832b01442cb85b30af207fc04d8b8526ba21443fd92d9035e07ec0b2817915b62db40c5c3e92595025e33b86ae80db1dc49e64051812e01445038a7b0bc201b40c593050ef22e145bc85d50bae01c42c6850d16fe2dec2db8729103d062e9b88a7b170217840368097126224d40c581b9037e070456d87710f0e16d45bd86a30eaa1af468c87670e7e2db41d98f12831729ec0288a07032a2de403893710a562e042f0806d012e24c449a87710b62072c0a3818b254e215489b85b516f61a8c9e141958bc201b40ca865d14f64dc45c08097126224d43b881cb028e1c345bd85b526ba2154953818f02da1512386c7710d46142494c86bd0e191e1e0b4935d10a246a459583e103b11c8e9ae885322e21a1629d86458e522e122f0ca7b0b162e120b5c16901b61eec0c7406d970601b40b58b7914f601445038071275e2e120b5c0970b264b220b3cb370a7501b65c18051140e29ec5c09371170a172442a884b10464a9c0368b7900e24d8a036c051140e29ec5c08b8326e22e142e48855254e212c42891a9012e24cc497924b16f601b40dc81bf15b605a4891406d8b92215442592a70b1e14ac2d8849d00da1c8492c932280db16d42e48855254e212c429882925364a2c0a384232646063c0c5913f097a1c9c391855f02ce05ac03680c50d0a1d2c3c386450bc1492e2c7924aa6e34ea45bf5123a246075c3dac7b516d94d3e953917281ff03fc8c1481f8a1a) (q (ReplayFast.packedGroup 6 0x72420b43b58eea0fb46e38b310ace15b43c683b526563ddc10a833305a50ed6210841d0b62151c0e4815d082a105c1da834106a624b27bbc3531255371e59887750ed60a7c3ac94551b8e517481687750ed61d6433b8219053a007c9954dc787760f0c7bb82b50582371c1728db29eef364c7b382bb05ca3ddaa31c4f50ba151866fd82ab205910362068660a8bf35e41548d76a8bb0a7c1e68ded05660aac87194551f39516e1628f64a8b30ea41da545786a64232a2ac6770c4a20148f04dd5854a37528d1c72f23464a2a7a8c2591ea1514e2c1864b28a34d049ae544f84f2089aa26c3e921410f560de818b07d20f52a25c02100464502a24c6250bf12016007801122810f563fe880507a9511ea019130a88b16342ea544383ee4b42a20c58326b950fe2ce935ca87b07dc20b52798ace49e2a1dc5b526b950e62c280710b924aa49db47158e2a139438754378c864ea2a1ac043008e151a0f7c75903de1d5a9a6c84b254e4d32918c58325d24b121c1c58f253248c4390814727b5084e1078213070550ce44286de88eb162c3248071032620fc23a54318b16063a9a6c58b269a4a0aa17c42308e94d369a6818ea7b71cdc9ed542d8a4650a4290542b89560092a14c58f2461509e33c84aea84b17b432f539582c2074a24dc08302f703b409440e582f603920f7d31b272907b611f830681cb03940bd81ef03da05fc24d542381ce03b401254218386070404780830049507e2858132a5d71da4975876aa83b179c1ad541b8ca621243e853a98ad215cc24b538fa7524e3a91fc60b22623b5e66982369cfb00341ae4e7b8bea1cc2209c09d0825102e2058e7b06ce0d8c76d440b9cfa3c541b68ed68753102c1d44b7996f210aa400c3e902e2062c0de8801247e077a0bdc17b228950663568758a82f1ab426854158ca601e4a09c79510d550462728520a81f127c26d540d8d4a1d62a02c18b280a169a9dac17f2769502e07881ec965b0d4c1f48b2d03153ab61b08eac8f071e0c3a545d98b2614542ec40eb8afa03ac29d450f8a1e175a59bcb370a6d062e0b8818aa81317d43575407838212bc2d85405a47e200273fc1c103990ea61d481d29cf739fc1b08e7a90270bf43b743798a76204c1bc54038f9a1e7a209c65d0a2e12521d4c3a90817102c209878ca8031a9416e53fda7fa500ca008fff058236aaa01c2a1056e0ad46d8540185520aac6e253fda7fa3dd46c582af1ebd4ff69fe8d8905763d929ffc2a9055a41829fec2a5054636429fdc13b03094fe62f78730a01341946e882af20114a36004928ca7ef010c9fac62923c10ea619c83a89e27002c00d81628f1b463459887590e323c4a1d4c3a90eea105a3a4c729179911a62c193f488cb149c2328839108245c4421878d111e06442348748a5031a9416a454d82d24a049a94467808a1122232c5270a9a14f423381910f621e34421889908c9119e233846b108622343a453f58afa162c55c53f38b6e14ea9f8c48d08fa15da9f6c6370c6a15da1d6c3ad09d54f862d9853aa7a32af42c28c32875b0c1427443a9875a0ea4978c1630382073a956c6290e6142ae978853a881b186c9e843a98752010c919840d1e3610341f093f127d93f0e7e190ab255a426a855c36506d23eaa7e1cfc32156442a799cf3327bb4f741b293e0a7e30d8477453efa55644e29f1c16d031d3cce79993e31e314fb6794840d1e694fae2be81678e5216dc0b353e9884a14e2911d2230e8d4f9e2c5884b254e4f963a5855f031d44ce38d9132a7c70d8477353e186de3b5a9eed3dd1e294f7e28085d6a7bb0da476d50ab86c242aa9edc16d073d204e40987f89aab489c0c747e18fc21fb265ccd551972043c7105175813e0eac0bc917497072e0c9ae53d98872058490853d78f121a329eac6a3099529f653f916914f91e2e2bd878aa7a701bc08953d18c321d729e1c4e50a454936394924ca72f4e5c8a353bd8e42212c94153af884216c2232c4650e914ea69309146a74b109487353a3a352169a9d0c57503e14e7e1f4939d837a21448d4938ea72f21549539376a6eb196432d8600a65746343ba87590c422cc4995876aa31b1dd43ab4f138c421cc25c2c6770c012e0e91d92829703002c8ea478781b61e1c26d4b7b81b6075a5bcc81d0fa11b1e36586c70c012db694d928b0eaa057c49ac623088924c63b387690d620f8449884dc8d7b11842bb411581b64eaa028c6bd00a24b7c08a493390961d2a498c8370f8e076a3c1c783112d1af608a820300a117862f081d689ef129c268411580a2045427b859102ba4a6c39686bd257e2db41ad8f128d7b0454028859102ba4a6c3908547084613dc5bd8b79170224d44988b83231a2e142c183ab12662db444688950e6e0d4c3fd918b0ee21af43b3876b0aea0f840d7838100d24dd2989c7c711314636028811509ee16445c083eb02ba151c94d8b852622108c390858300d24c4c5bc864f23194c4e08a80510b2213dc0ae9311233a24c449a808922ee495a911c89716fb4a249ae4adb8d461a7c22244f780a204542c8852b170205740f9854725362b6c5c286270e42160c9cb83eb16f6172442888552352212c411893326262de42118051022a05745c18591036601a4049846f088a112c2268b7d09ee06f49114b7b822a01440ae8b7aa72f2e0408a805102ba) (ReplayFast.packedGroup 6 0x50de2119436884f0fd439f81790756109aa7cc0fb106953de47988f5004953d60bb8089035d53ce0ae81d2966f161c2db84250e522cda939c5d50ace49ca73dc5e51cf553c61ed831b080153be2c5815102cd53b607a86d109dd53ae18c94e987b610029f4c5b727d1126e19d849aa3830b148e054e783fe495a7fdc2571ff50f561a983d4965b06f459654e58ef2496a0e3c1f5038d4b162c092c481e715ec07954a78cf6529aa45c1252915538e1528fcea3df186c8f75455807a51529ffc2a127fd4f4623493d0a76f162c99c45298b164eda09cc5290271527e313949ea42b18cc90a544f807e513a110c20d0441217e01a885e831315e42d98188a9c316342a352af84064aba562c58f158946160fa9184a9bf1f140ed542b89de13b422e942aa9bb06fc0f981cca9b7170c42b88850dc5536633385251e81485e2959216a9af113426b54d5830206fc0f894d38a56139e2d880bb09cd53461029188a99f016c23d8460a757127c9d554cd9e3e0ff478254cba16a377c25c90aea81707d40df940aa9931deca2243ef87de0ccaa63c1330252531607a851aa977107420f85f10bd2163ca5d54c38be217a43328cf90cc1530620e84210a2213329aac41d08424d52a5fc58d251552f620e841f0be217a42c9851529771244249809d0cc13df62858f7ca973107421084d0a96f449483a86d7224d52d628584cca96709e4115545d91d6192446c4f5d8b6a488a687d45d137d33e628b8f7c90b733bc687885b1eba096c67c546d883a107c2cb8496a8d751b4a3554b1843a516c1619468a2a3165c20e841f0cba4542a57c52d083e52a639f94a8a7ab107421093d4a95b167426d43398b220ce2a55c4210a5a3f360df85b09efb107420f809b0b2e124a687ccef1a1e3df41288fcca95305e42bb54a7859a1abaa52d20d0315528e4b5842512ed528628182050bad527e2a18446a93b13248ee4fd180a63f42427c20f109d526e02c80a0a933086414e85f70049525e9159146a92b06f49a954938c3e0a04a48c03f0455520e13a9482a91f1e543e7548d8bda1aba3f0c2a50fc1522e1438709069d522601a921ea90f18e4125548580b2015418554838c72016412554818cde0a5a9abc16926ad51fe335868ca8fb00f405243c788c6146a1e2c3c5078d51eea0180caa8f31e8490f54778f42032aa3ac04f287951ce3e587ed065551c63388296a8df1b643168652a8cf014ca1e544d80a608daa1ec631046d50ce029862f046d506e2e385c90b3a153c26c532b8ca64ca642487da9a9f353c14b52af8b2a1752930c25d04be342292ec0350856473406651e7805a44c28e0c611213a470434651b98c5a46e23f0c0b10fc146e6305941b213b00cc8985093890a47723f0c67106561f8414b4ffb80a63fea808c32b2372033a7fdc62f1fa30cac8f382369f9f02c414b4ea99f9e3aa41b68f849f9f0d8c1b08e8a9ea708040e94e998b2a08249574d8d81b64a8c0ed499d933e26740124cf18aea1d9c18087688b97080c2e5413d827a02dc0124b318b0217223a7c54f0aba4d7493081d88ab315542ac874f037a1eb24a0c5870c924da249fc591011a057c0d7492ba4ba4d723c6cdc51eea0b148304417808218742458444882b434482686db219d103633d8625059e1aba1f8c64b0c922d621a0c2cf28910cce3ba83330eb10ce60ae854686670d0419c932b08422cc42b685b1083a17dc2f485670eea1dac3c68547082a1bac19986ae876b3e5469382511fb50d063ba833926562cc42f4876b0d5a105c1a043478b060d1c2e44349910a215a1a0c33926562cc4011873907da0d741a04347a866215a1a0c3b50eea404c84d83bd21410ce61da87750ed6086c10a82190682363436183388683086410a82d3068e0a7c598873d0eea0d041a4840d07e10d1e10c8215068e0b4a19cc339127e25041da8b310e7a1dd420683eb0c96404248ac4630cbd0ce610d83b50eea42841f6892b0eea0fa4477833928790fc61da901104361dd41f68cf11d3224541f8944d11d93a6610a82170436097412b8f5299e30ed410c821b042a3a6467894671f0d3a6610d83b507d63f3c74c833320853f3e10d83b50eea428274cc21904360ef41998ffa99e3404400782170436005c1298cf11fa202847e781a31d31404610c821b212642741de90109ea3188c313875c99df33bc12e825704c2337a677cf5104be094c677519ba3364ca48334f519ea23382994cf830582374a8cdd19b1f560adc6fd519b856a0aec6cf500fa01e3e8c6f982b720bd403e8078dcd056a3662807c2c105763df27e9c46308553a661b68e989ec31aa43ac4dd787d64ca48cd8ba899e3375c12f825319e1375e7e982511a3536b601e80a69b1b36346eb900f058236b26ebc2a90556375a6c6cf611f0e0abc6c64f71a8de3dc46e082c1205951bea3782af0552367aa37d4611f5551b6a368fa1055637c2a36c2af0552365aa35d0231b6e0b047b4545ba8d6516c6d882ad1b21516e159945aa8d737d47d282ab204d51a6a3482af05823db2a34cdbb0552366aa33cf89077a3d82a32c2b321e5488e2c19222a42b1b9490a4417843219fc20b829ca8bb270c3248994a8ab06740504f77839216c26e3c3c32061105e00f9140876b2cc42b685670eea1dac3c683b504324cac210841d0b62151c17284158eea))) (q (ReplayFast.packedGroup 6 0x1b445f7897b12f206f436695b302d2075425895bd234a082c51595af2a6a2f728d2c23d0e1a1ac419d85a92b6e1c8474991cf234a152aadbd5b92b6d56f6aab86292b771cb493355b98b520b743419324ab6f12c40288687264a19242d48bdd2aae18a49ec91e0a64b1d1499286dc8b53190c324828f013a2f722abc49f0aaa22343a3855b0aae135c41985a88aab127c98487ad0aaa4dbaadac3e517e956ce1f28a9cab63193c1f28bdc94e72d3493f8a72ab5f4f640e581c322ee56b60be95849f3342e41b68f989d533aa47c8908706ce3ad2ad5d1a903b156a62f485f10cbd569e21084ab24a94fb69f6865ea1b3039c92a50c9a1b2379425c90c8ab4b17ac2f98660aa1b05dca8692ba8e47011c39155a3888601140e955a18b6e109432787292361567e2f2959d8bda1982acdc04323f9566631094a6ab2f1a1c3715595a0aa0dbc7b95593891e199aac8c1c106b9563e0219566ab1b1d0439d9158a1a71b6486948018252035c40054c9840e5322ac5c485233a1112ac4c3c32039561e2c581690321561622c9216a813179ca0455838cf60a72ac0c21504320b4aabfc3611f3155f676181d0a9a70c24a698306a6274a0c98985a69f3750145474ebd9d7a42ec1b68f9aaaf741241b1904096af192c5ab50d589064352abcc249074d55de8fc8232aaeb126c95d55738086058a1cfc169073d55c606d84d8aadf01540504b7b8da214821ccc16916f50e5e1cc83970aed55b611e8306aad715f42c38c10aad3116424c55678c4a4782ab2c62923f9555e8e79556aac311742785535889a54daa6ac64f0b6e10948d85439820200928b3c73722cd4efe2c185b52a694df61508ee8a2cf160c3a34b83a6361d62386c70d1706221c8b38bfaa6774b5c5fb51678b0616d40f9938b037e4d7442a884b07ee2ed439b807f24ae2fda5c1c70d288625fc5fd8983153e2e0c5ef933b176a50e451681f5230a4df40a3916717ee058495d537d8e1a510c54f8bfb17062f7c99d8bb5287228b40fa9392a677160c2da8bdf26ba215495385c5145a01c49df8bdf0b6a1714516807126762fdc2c1935d10aa4a9c411884b0b824df4922533b8b0616d49ae885510461094237855d0b812e0e386944317f6160c54f94d5176a2e0c0a3933a97071cdc2c185b529de2fdc8e7872117055356386944317f62a7ca6a953b17ee4f640ac870d037e06044c1897f07ee1ed2a6ac5830b6a12c49ae953b10aa2fdc42591cf0e421d1c39983f729aa1dbaa9ac7291fe54da639b94eea67705b49f7470d87de2feca9a95610e1a4cec390956507de2feca9a95610e1a1ca499dc5830b6a2f7c9ae885502f212c47f98bf726d20ce2386d53507de2fec57f956102f2160c2da85970e1a14ac0ae92872ac61c84516935d10a221548d4930910961d1c399855f0ab64d9499d8bf08e1b0fbc5fb87292a6a0fbc5fd95610b0616d49ae885310aa45c442593f30a6e051c21187450c861c34ab1c1ff22ea4c3a386c59709621c3404a808912fe260c8ea470d892e1c3424a5561976a558439095632acb4b945fb5563976a558ca7f8bdeaac7165cab08721250e1ca45fb55618e6e3d729b4c59102ba544c211919d26d206cc32783ab169d24c606d8930aa6b0fbc5fd858315fe2a7c89c885110aa46a442592a72ac22ed4a9d931717ee051ca9a8bdf2272214498491a90e7e52541f0876f0da21ac45bf8bf0aa6b2fec57f8a9f0b06260c4bf8ac50b1e4a6c390872d0e8e1ccca4a83e12a6955861f78a9f15fe2fec9cf9138aabf188c233555d8e6e1d1aaadc05901493fce2128ff326b9556627684f108aa149233ec5b10cfa1b442575557a3ba152aaaac72125c9554e2c581930e9601a43218292aaa3051c0e848a18eb6163c45053bd8b4e1f049de918caa9f2144aa6d1a92929552e42a9549a54e551e9529316aa8b4aa489b554382ba544caa0d19d035d54fe442880caa7b1ca4a80553ba9de157c99747bd837a0f943de952aaa7321c418c83eaaa6f127c06d81d7256e1362a9ad2670edd5486a908f04aa670c8418d83eaaa3b547478e553187b249faa97c3df06321022a96c3db24fd54ae0de83e525f54cbe2db932eaa5305640b08024aa4f3c1ca92d0670b9e4172a91d1070b9e43caa90d04d0b9e415a0dbc3e502d252540db922eaa3f12e483653578b164d5aa8ed0b10b9e42ea78fc1bd07ca0f6ca6f4ef79e3e3c741de8ef6aa371dcc3b4430d8d860fd418653ff9efe4ffc80355198f5a21faa8bc1c3039d501e20f852d0aed3c4e0e180bf039616c42958f128037006c298940684531a1c36f41578b22055c11451b18afa46c2840d51721021bec84255178e0a1bfc83f551585d60b9c3b75513867216441979286832b15a40ca551188ba146a6e8c0ed049254122cdc5670aea1cfc2cd4d6d9ba214d46b6550f82ee019a891c0ed08b2448aa86c5eb0be6119ca86530f8b2e026c9879320aa1b19849d4550ba89217e43148754aa13070c25580c0aa0f416c83285351d454c2e2b2930aaa0b116403354c38136530ca3655038932124c973c61d089106c62cb81af0362027c1d8503da07a42941e190f880ff15f4973407d80fa000403f47458e8a15443a655018b6e15f43248425236346c43a6529d8e6e4a740c5493f86724a1c49f832ea9ff1cdc59b54fd82f20264a7dc3ab0369) (q (ReplayFast.packedGroup 6 0x11d42bb47fd966e05ac189809b0b2e07fc25891752bb2542c0a3815b2bc61ff42be85b70e52059c29d87330ab61cdc41c884122e22f249848811111e1d1424f83e5268a2f441ec935708011ff60ff89b3136255d21eac339083a5772189c16b2a160574ab58147166e0f5418987fd0e52059c39b8bbb29aa2cfa3fed56b18222f345b3873707ce05c4327874b0dc722343fd92ca86270f5459b816b2a160574ab5814707de1b8c2db87290a7621048b88811111e1d141f887fd0aae0c4a3fecb6929aa305a189c72916b25354ad883d917120c4c20046e387aa2cdc258816b2a1605740ad844307de30445b3864f0ffa155cada866718620f648748df3064212e4371953f08011ff639f93ea87ab2cdc258816b2a1605740ad84432ad6051c0ff80992baa0f540b38737219a1dc498d8f3e87ab2f341ea8b9f068620021eac3df02e20f9c965835307aa1ff43fd87f710120dd41508400abab109c0b5550babb605aa5accb592a7a01b45b453eb98222e7c5b3821f0c9e0c4caf2880b101a212c44287450e4246c4acb8c30a3631dc43b3950b1f061bac3aa50cd977654f45e84b3782d607fc1f78b37219a05745fa85b70afa051c394853b22e2223c04d84b127d61d1439b8643176645d45a6864b17f6145c3b8849508ce45f434f8754a19b026c2cb897b12f207fca7a81af02ca05e40e58bb322ee1cdc1f493d925962fd43fd95d4966f0fbc0b58bdd09622cdc0a3815d02b62fd422193eb0b6e1ca4212953d0e6e46c45fd8bb30c9e1dc45a683ab21992cde0ff8bdd2bb22fd42db8729084a2cdc8d887370c9e2ecc6758b4cabcb0f94a7455e388aa13fca8155e182f2027c1d59178abbf0c4c4ff4ceb875633aaaeed17729cd576e0ff81d2abb307fca7955d78b22572694387212ba505ae1f795c902d55756446807eab931dcc3ab87212b92574e0de83e507b257342a98548aba3127cab855cf8ee61742ae6c3e5037a0f648ae8549144e202aae5c649064a1ef2ae4c1c5279e571ea028a88ab6f1e143cf518f863608a21c2c0c9070a463a97cc1bd07ca4be40ed54a18b2613ec2e8535f8e7e0fd49af53a78a6e20f48b8918b111e4e9a9bdc64b0e89464e8c987468d031a042575337864a1022513c84b2489045624f8114905b0c4409447df8c924eda271c38b0aed11d620f87de872f0c6c1ef8408870b04443d5882c838b54c40e2953b280a4f3c5d841c5838a1dcc9e28385266e0e5c27d9405279e2eba1cbc773278a16348d1852b02d2289c271847512ce258ca0283971755138e3b9858d23464f1429588b11166501450b83978e7e546c3b384e30d8e0e5c396871ea66f4cdc98284fb17e14cde9bd8501144d0e162c681c5037a0e14a0293cf142d289e0b4858b144e2f64a028071266e2eba9bdc1690b1628b45ef940500e22ed499bc1930e7e1ec4a8d91a926f507163b9858b29a208149c294a1250a51142b387670d62571c99b81c52b6e54f45ec41c597b62fb4324849f0389571e5fb95b717e1571614283b8ab871e743c855c19016101a99ec73f267949de39f83f524ed4f7e06d8ccaa6bf1ddc93b53578db2135a8c7c0c90d0e13023dbd1ab02211b069ab935f0f6d14063bb86c10a024f7c8c785d0ab7f1e643df55bd82fa1cfcac2447588ea56e42118721297d12f621184bcab73162c0388649032648a43a255af8c32197aabbc3210c961ef2a9ac1710a915366427804f0fa5534e2ad84d6a637108c2128413177516a62d48024a34b16bc0e8516b8e5e4a6a864c72f0d561d6a7cdc7370b16202440587fb10964a9c1c0928306d6063a5c1c77117064d120b5c16b1f3605ac1f795311bc350145d94d55a68a1dc498d8754956713fc8b545578ee250320b5c1bd02d6155ca988d5513b2457440491a90e7e0fd40ed876f01b61b445594d5587de155ca98806d07b205ac1fa8d55077242b26aac73f07ea1dbc368810706fa12c4126823d21be3f8c28d8463013a34c403e804f2aee1e3a2abc3ef02d607542588a9d0b161cfc1fa93450ede1c3435886d10d9a2fbcadb8bf51bc2155c10585211e6d155e1fa85571aa937861dc8b4d217a192c28d90bf158a19826aac73f268a1c341fa876f0da22fbc24f86cd0d6225ec4bc84b12b7a4694adc8b4d0c9607122d4c17d0486020c077845d00cd12ee3ac87570e5a456225ac1c30b610dee04e849882d70fbc1f0873f0ede1b443588b2b2b66162c1f294d906f61c345f781470b3a16dc0b595b51456155c1dc8b4d0c960714adc84bb096a47dc6f045578e7e1dbc3688bef16561c344bd89790d6212c411e85a90aae1cbc312875a8aaf0cec59592670e5a155a1bdc3ef07c21cfc3b786d10d622cacad9858b0b7a0f940de870d17de127cadb95b529b2051c0b08d5502d628ac1bd83b9169a192c0e286832b7247dc8fe861f21910dee11e81470e1a25ec4bc86b107c212c419d85a9043a0dec39085578aae07243ad840d29a5155e0b0957486f7155c1e0837a9aab05a46aa87f88b530cec24f95b90b520712a6cc3ef2b660f8439f876f0d621b441f28bef16561c34adb95b5093e25ec4bc858b03aa12c4ade9535169a192c0e295b9041656bca6c41c58dba0714441855b126556e6341868700a20cd416e55b7893e162ca77872902a2156c9f984d7106620f2a9ac3e107de2cac1f2873f0ede) (ReplayFast.packedGroup 6 0x3ce60e781d30d5a16bc0ad875b293e134234fc1650c9e118c34f86671e463ce41d854c78372073a43dc84b21991a7e3b88f4b2486199434f861b0ea91a2e345884d10f529d61dc81651e4e1dc453a5391a2b61d6a79cc3e507ea3ce2503c4f9140d29d6231866707723c8c324864f2a6229d29bec7711e4d29ce1f2954e82cb059496f8a72a53b026c0ab929d298600927a6c09b1e994a762cb815f26fd3b8610f8ee0a3130c44a63513f8436085c1d351238da2146a7a6c17722453bc69c881289827192c3704c058abe01fa5e6cc1d178626c62be872925390dee28b93450aea0dec4d84b67839e1ab4935484185e24cf20b2c165022a29cc4208ef116ce5014ae98bc312aa255c39492ef17992d9eab1917502ba574c3948c312aee2d9a0b2c16510812ee63988f3282cb29ccaeb83e5037a2ee496d83d92ba62d5c2a48729112605942da92f5178257cc1d84bb987ca0fd41ec8f2896531dc496786a30a222ca42d784d30c4e44fc0e54713867e1dc436186a30a221c4a4c9c1cb0b5e4b3a420ca731de22ee44ca8993180a4bbca02956b10822eea5dcc58310825014ae687210e524b945dc484198260f941fa84270cce573479c87210e524b944204c13ab9a1c8439492e518253c461a486e09de3061c08386d3067e01b459587710d864d147938f111e9a166c1d881a3049a337403e878f0f2a47e43f8947506563bc4179826726fa3c0a602c115180929cea988a73231216fcafa8aa3822a2a8aafac7730a1d572e96485672a3556ce142849895730954a3a4a73abba572c08a95312b662ab41ec95f314e62ae46038abf2a1a4b3a603c3210c96301a55cc7210e524a6455c55f3813a0ceca0f506583064192aeec5832bb957c642e881116ad57be7a487631e6d57b61219504abd7192c19086e0a9db1154a764dd183063742af4c0432ac9579e3969356abcb56ec8e755cb954e572caeecb572bab203c94485c8aa9305a492795490f812a9ea988aa6aba31dc459455cb8b06162c55355c985da1dba237c44d08dd56d60bc9542a47316fc08a483f828e33aa0c8c191107e48e2ad8c8370f8e075aad6c11517d156862c587370f0555e625484e886f715c42b3865d06f555d65448a9f0e6e48c2a9fc6490c9e2d3aa9ccb4b26f62fdaa99c33f026554362d781ceaa17508c0945503a3ee1342a7fc5af22ee10fc26654e782d2458c0eb51fb80c247eaa6ac5a71755530e0738128903f207c26652fb87ce05c497d542fa356044a186c23d06191ede3db81daa7d7144426953a7828e4f9a500c811080921c643895392a66280297bd2f708114dce21f9372a6ff10e49b9d19d286a01229b2c7c503b14d5e933933ca6a3193c3a2532788620ce2977d4e70b22057419c81c3038210fc01292ef26fd4c762b585b0a63710c42c78475010a124a97cc7852879301e9a8874496a72d4c603864f16c12d4e325864916a54b2e19280db29bd4a1e1448f40a48b4f64ad69528a36316849ae50cd8e521d1259ad37b06422cd444c50658e7e55e26f0c55324893556368933c9267157c4994c2982d2075a513c553144d3046190840896af0f948ae49f5863e101a4d8c3b125e921063248b568e9310943de416b8ff6062a08ac11502d6059e3b992ae822b05ac420872125ca1d248328c1102ce0454ae58c31136626c46aa47bd8afa16dc29b47498f7a059c08a816b10821d240b8872125ca1ca44d989b12a560c946aa8c308e931c8497287488f7b05ac420872125ca1ef43948de08f7b05ac420872125ca059c08a831f20ca4be43de80d701b6192c6148bc913ea30c2832c729108137862138b6697931b0c3688c2c97131ca4ae94b379ba6344c0848e4e9083574c08a48318e824dca3a6c52f0e7615da371c31f16d104561f7874d17ea37840b5815d022a165c94383ef0dc6059c0bc873f2bc221045a68831166e212c2ab87450c961c323a6c3ef02d604542cb86e30afa1d3494e8bb28e9b05ac213873f02d615f41f781150b2e1b8c0b38b4d0e9a2cdc2ab870d06464db43258895110a2d6699f86e0966f041c02883dd062a4f343a987710e1a0d3c34390608e9b1d342ab875b0e1a1a0c191936d0c964c9a3a6c10700a20f7410f831523620d3c83246e38e421ca49438bf4822b0fbc0b38bdd0b0e1b8c5fa85b7084a1ca440085370c9220e45fd87fb26121dc40c5811517662fbc39f931c8dc70fbc5ee816702d612c42c892870e421d345a686e31bc12106295921726ca112cae88bee8e9b161c039864f29aa1d345fa88950672462ca1746e38b220574a89919d0ff9059e0b386e3148e1ca41f795d314551b8e0b586e302ce0fbc4208a2a943b0f641a9835b210d21062cb95c88dc7059c1f78a2b02d628dc37189ff2bae5684523482d8c461102371c167146e0fbc515816b09621b8c523842729fe2872400c587274d1b8e51b85870b22057494395130e4246743fe8a1d0e6e0f9c0b886e30e8d1ff60bc83ab03650c4e2cb81ff02ba4f64a7a83d482cf05ac189809b0b2e07fc1f784b10ffa4c3ca61815d02b6059c1d892f50ae6540c28b950c82cf05ac1f7831303fe1ff49878147166e026c400857d0e52059c2af85b70a7621044088839235206f41f283d903be100406b882c90031cfc0b5817906260fbc0ff87fd261e05742cb815b02aa26c40e795170b5a))))) (q (q (q (ReplayFast.packedGroup 6 0x6420d8c45b0aed05ae0b283d5113605ac5d6847117c905ae44d83d50b7e06c40b285b5277e2ec42c1935d02d6214244dc3d50b7e06c40c8816511362f943948a7526a22d1c96c8cea94eb16cc44b92890b85227e3b786b116fe1b445f6489b8b7e06c41ea816503224efc1be8a751136109c5a5489ba77e2fdc32485830b6a4d7442a884b12e625dc23185bf26a21c840e9889f0eb61a0c8c494da87ab160c0c8816507aa226c5d68737294a2d4a44dc5830b6a16fc0d8935d032205941ea88550b0616fc44d815d0aea4d149bc8eea96a74b7497243d5832216442df81b108c656d20d8c1652a8606440b281b10132026c5eb85b507aa0ec479387711e26496a1eac165032206c404d8bd70b6a02644b18081011a01b41ea925a836306440b281b117ae2d4c5b68bad0e6e3d3497e8be49e9b25a44b58f4d06764a725a9c16506f62fa40c8859712d22d1c9888147165a0c4c5f24b2d8b0616cc39490ab26f50dee0c88b2d22ea0dea0d8c19102ca2d4c5b692b525a616d42c1816526ba21443fd81b1028e062c3ded2d7176106c62c185b526ba21443fd819102ca06c40c588551096214c8b88bb10e521ef4a1b8744a5a72eac5ed87370e523d7295ac16503222d4c5b68f13032205740c8859102ca4a6c3908f5d0e6e25141894f1397561cdcaaa8f5c96db45d4a7e8ceb0b22051c96b8bda96a72d4c2da81651e262db492d4c1397ee304c5a54b6d82ca3bac2c185b526ba215c44288551096214498481910b2e4c440a392d70322165c0b28b4b0c96056c3a5954b2bc6156c0288b6d17d9496e2c18b4517be2f6c394917fa6ba48ec9bd4f1383223bc62c8815d26212db624f83351de12d4e2da819102ca01b41bd8bab0e6e2d4c4d88bda96a71dc42c88b6d0e42488a596c77100da4b4a53ac06d1761200632593388eab1ccc2af855b0e6e07645d683e10ede1ac4368936f175d16a63908f5c8b471dc492d453d8e7e0f843b786d1293e2a62232c50b013a4a64218872d092a19649e4937483d306f4a73419196a61d542d495f502ca16a49c1805103222a741ee81e92be62a520f4c58302ca19240f48a9b0b661ca496b91471002051c42888570846072c3fd88850b5e062c2688a890d0653fa0f4c64902ca235446b85bd03d213e454c844d08ca2a240b88737165a168c3c1446589360cec11e81d32a523c4c073917e83d3235446b8a74832316a4af9858b02d205942d485bd03d22f74324819117ea054439484650e8a156c446888f112e4c248b892270a7614f4ac3859d084601a494b8bef06763bc20c8c97912f605a495a84f903222fbaa61c18b241a4eda0c8c33b0936074c0a39529032201a4a6152b592f225ec53ac49b256907a62c581690b92214442a91a9254e4c5c0c9814700d2072c0dc81e88b5305942d485bf0ee60454a228be513624f3c5d645a982ca550c2c18a75152e50ec42887fb0b522a54aa38a9b2b2f4a9496b5547813a235446b93d903162a2439f833b1ba2530c8bb9245039916a60b2954314ea2a5c2c1943b10a24c243fd88d511ae4efc54d818b1512527c54c81cf03a6070c0e081610b5153fe99f86dca93f4cfc5bf4a7582ca527caa1475582ca1d5453a94ff293e1c4c54f54ff8e262feaa4fc58b0b922154953858b2a8d4c36a608982a56b14aca7f81cb2b9a16c253ac16514ea3baa79fc5830ee250ec42887fb26124ad454c818b16fe2a2435883d29e47188c2244eeb8e1a2fa25a9d30d07721b4c77585bf29a204543b986670a1e2d4c86d4eeb87723bac0b2938300a20f7478e4eeb82ca550c2c1816507721b4c7758a6d152e192c2da8f2326ba3c84333848d09062154425937b0e421ca49458a9a9dd7160c0b28eeb293e2d1a775c5830da605943258f231dd64a9479f4eeb8cce4f6456291fd0cc23b6439e86330c721dbc77583e104a257e466b8147082e4842aa5c3172b2d3cfe98b92a710aa3cfc8a38be496cf05945fd8b4d2a86144435192cf16ce134c8df805123ee087c6c78f9705663d8aa4fd54b22714df61568ef8a61b05943aa930d076e56b49be949eab5b0edc78e530d8eaa0594986806d293d550e08a8be6a93f1c345f483dd00a24e0ea4f850b16cd4c361dc8f1c8eab05942df93830ee6143cad6459b884a268a2b0d30d0ac10fc692195af22be1d520b2d5d70b360fc40b295430c92161cafb5543822a57f474c9542abfb04544df89bd18464bbc5c48c30abf757548ae5543aba61c8439492e5183d527e0e781d30d5a16bc3ad84d126830114a4f42438486019a79fd139022933769f3880a8b370fc42cd49338b0e4de22cdc1650b0e575c08a95310b3606f41f2864912652f3639487b295b7203c9448b308b372afcafa8aae87e3166c1f88a752706059423187711e4e0eac9a285670aea1c4c08a95431799166e53a83f101320594231877119ba4d14399859b26823cfc022949f15b61d529a0c58708d64d0459855f98a9a4c5c2d09544ab9b129ca944b5f900e1f6a53ac7711e4e01b41d9469f8a8e0cbc94d43f196be1a7c53a81650b0e118cae692df16d20fc4afbc1bd07ca24ca5afca750d3e059423195d727062494493811516be4bbc59455d782ca5736af88b30aac704545af532d90a221548d4884b265a07625becb7d101d24ce1ec915d0a9224cc405487b90f62152aa7c043044d) (ReplayFast.packedGroup 6 0x54e47a6842309a21aa434c86ad053a01441a785f927f90cfe351850909950cb6297873083f74b9419c872d0c4e1074218896326ad01ae42b888510aa212c4289309235211941f785830b7e0754105873f17b601ac19f81bd065a2a7c54d87290c9225043a184230abe156c94b81d915320f840fd8d44865b1cfc42b888510aa208c4289309235252541f0876f24a21b44238406b87de11940ea85bf04162f6c42893090a561c4c0358a9f065a07242d8849d09462a6499f94d6865b24cc42a406b837a1cfc0838855254e212c42891a906fa12c42c18169268e52540eb83e10ede4c5c0c98b450292053c035898112fa2d3c368833b047a2fc406e877d0f021e6c3f587d5019a0cb41198da097b707542df83ef041611946f2833f17b6215c44288551096214c8b88583152a2a7c54d850b0e524db47a68a6d0846027426984950d06190ca7f4bdb87de37940de846503aa16fc1058855254e0cfc39f8857110a21448d4858302d252540eb83e101ae1dbc358925117b6064c2858069025a0c4419d8c12867f214c8b885830a221a8cae884d30e42108c7a6833e9bcb0fbc42a92a708ca1cfc0ea85bf0416041c42585830a5645d46f28147039216c421084a723124a649228721264623528c4c583262e2a526f2c855254e21448d484b128522a544b2896117be06f4a4a816903ae0f8498b8193009a1dbc0a4814f0da22f6406e877d0f1e1e6c03c80cd049a192c33383b91bc945d628886a309a61b4c2189174a2f302248bc517f894613b219fc1bd10aa4a9c42891a9067e2a6a8bac855254e21448d48bdf152a14440de833f82d2075c06b833f252204b2855c7292ab91196a0284649de31c8477847838b664d6a232c5a30f0607fc8ba83ef028e57742324b5389a6150c3ad4465976a251c4a28a8921562d145d5846516a62ce28bac3ef0f0607fc2d195dd176a2a249288bb128522d145d550d98b061722855ca89249a2ec23c1d5dd0f053df696b8bce8f7b5754204478383aa16fc1f7820b0b46160c5da85c910a621548b887bd1efa2ec42d987290a6e108c3c186ad20df264c0e847838b060fbc50b85a3176a1724429917103aa16fc10588550f7a3df45d885b30e5214dc2118857110a25144a38051063a06f40e8878313253df619c92e52852108c390894117551ef60a3815d0f793d362d985369e73128c98e84f08f071a0c35486990dbe226c8a086b117561dbc3c183e11b1a2eba789c23f2a1d3bc691e85c89d330c6418f83ea9913197424844cd894613cc2664bb380e232225b6c54b008e18ac8f08a752aad2d9ea1491eb25312d4e2c194292532051c390931724524dea5a2c5830c92172442a93a726f12cb607d943894eb1ab43ad49938b5e1342419c57100cd1f762c193168f87036c3c3c7870aba13723c1c4a309e64dc23a4c813061117863e191a910662144a1f84d8887b16d49ae885123524c242f04377887a0dda2f0c49f01b61782266c43109991416282929e87ab50145d64377894a4502131d1a5099908c62da858304624d7439488512a9a2a6a118c5b50b064d744288853235245c43a49495153505ae54a8bdb02d24cba098c191026205940b5837b011a020404c82311d32098c0d18b4d0c9e118c79c8b6700a2089c369821f0cce3e52131ce9912f225ec979423187aa06440988081011a0dec0b581650462098c04c814714ea54fc2318667034602040468f3900a22cb499d9255094e207c09292d716960c5c827426388c6144435192cf27aa134c25384470bd64952118c3d5032204c404c8081011a0dec0b58165132654fc23186671e72072c0288227046245dc4bb8dd1123508c65a98918826306440b58e9902ca2d145b68bf5026226c45d94131826205940c8816b168a33ac74c897912f6056c0aa8b28826305940c8816b1d322d145b68bf50e52149c1bd878317f619242318b4d02624dec5d9888f112a05e43fb87dd1e7201441ee873f043e0c5c1bb826306a208c41fa83a696db05ac0b281911d322d144bc897b25dd2d160e9814707aa2d140c8816502b6055459692d712e62ca25a2c1911de205940c8837b0f062db45a28ee182b6074a6e8c729228e48ec9a84b6d969e41bc5a54b4582ca0dec3c1953f168a04a42318667066a01441138ee096a717ac2fe89730e621ca410f8fbe968b05943c1819103a6051c0aa8a7528462cb696b89768f0705ac2889532889735247d982511fe904c61bd86490e6e05c42c3819102d63a640b285bd0f06112c2268bef09f2128c32384eb05e204c2594c33b2a150e961fa95150749226e32494da88e3161c5fb8bed0c9211342368423267e35121bdc19102d63a640b2847116520dec5d989b117e90dee594816b1136142c0c88f7d01360dec2388165283e04ac596814702b657cc04d83b114ea4bd40738194965b165c04d932126224c2cad94b29913606440b58e9902ca2cb44bc8b28965b064444d809b0b2e05e40d7814722ea05ac1bd847102ca29d4594c09b0b2e05e40d7850b1efa04ac6e890d894eb25cc48c8b2d12fd226e238816517b6226c4d88baa913705941bd8bdf08e22f6c0c8816b1d322f7496c87291d322f742d9858319d645fc5a2437b86f605ac5948471832205ac993819102d605944b3896325dd05ae0c8816502d611c496f8be688e305ac08a43d5a9e6)) (q (ReplayFast.packedGroup 6 0x7fc95e893e9f1f0fcc9c54f1b855a467a759c38706b13a0e74183671e353a5e9968eb31d2e0d8c7c74eb386da0d84759532d9f563b241b3909aa64734fc23590eea643115c24b531180761f2c40b82210d0e10aa254c4a909e14c2e25c91c0a5eb523c11052f38b065142977d1f723fa187c24b523ba3fe0b6411347438b0619242e1923b0e854b7683e86d922554b4e2c8815f2a814b3e38d835a83bf06f40b883e903bd4b061029444a57b07fc97752bb8ee24cd295bc04d0052042403c52b58c12213c21588170fa94aae14192a38352028235ec6bd05f20b4a35ec04323fe0be416c45c18d7a170294fc5530aba11ca94ec58f26fd422e845957f21713d4e0ad8f52a52f00fc1164f7f84ba42723c6c05904d2029a35ec6bd0f1a0ad415b8df48f1b1af46e782c10f191af616182c5057237122e0c6bd0b82362c163878c8b830af42e046bd9efe366c15d8fa48c7f18fc35e52918ee61d5a939c1bf0f5f07d40e741538f5e054a8d8c87f11124c2494485c70b9216742a784d6940316ec2da92bc8f871cfc3b747878f8621445008786958b21445624ebb83f2451275ac0290c0a12e4745c46b085530ae167956697973ad475d836f1d152d2e192922b0b8d076e0de83e503b52d1e1f28754958b07740ed855323611f0e98491a90f851e1e2e385c90b3a2d1a3b6c0db23524c240ec83e10f0e1db24b8d27300d625c4562914716952b16939820100d62fcc1f2885110ba46a440885a71796109c4fa8b6492e349cc3aa820100d60fa41f28bb70e7e4cf435889710d0a2b125a5cc2b16622d2a3aac1d910a21d52939c1070b7e075492dc3ef041549369519494a47b51641d952298ee649ca910c57927c13d362bc8f4ca3df160cab551758af64fa2889c59729e93cfe37691ee9dd7162c9914c8ba72a4aea2f0c58101b61782609d11322221b548874b4ba64e303a3aac0db0eaa17242d0859d0a9e076c95b9570968f154c4ba4ac5a28e2cc45fc932717c128062d085c692eb036cad884da92e3036ca56896092cb2044203496181b61d542e383e110a21dbc8d493090f0f1ac43c3489f940221722f0c44d0bc11e0e35384d08eab171c0ec88508e4f1b3c278471385b247fc16945c1857e36422b0c13f2ae51516955913a84830904149453da7ee563c3ad44bd9ac6043c72544658c3e09ac960443d894655821eac02f244108c62bc846483b34c248d480db03ba076c2ae93b0829f05a40ee406babba01aa0a4c5830f0501ae03583ef029207fc0a78583046216d49ae8857110a215442581d90b7e109c99e806d0d621b4477583d50e521c4c9b681bd087a27e21eaca2916960c8c609423183b216fc5f291470e522154425842700da2d1c9bd8eea83b305e497285910e5e1cb4a57816b8e7e0fd489f9356829f0fbc035858307aa16d49ae885123524c240a79175037a1d5497e414f87de01ac0a4858307aa16d49ae885123522154425930925ca1c840de87550e8d052603583ef0b0616fc0ea820b097a06f40b5923d280a16d49ae885110aa46a4984884b04621cfc0a48a9b0e524bf46f0855b03b20f843b786b10da24dbc54c41498b0616d49ae8855254e212c4289309235206f42de816924a21f740eb819312e225d40a4814f009a48a499e8bed0d62127c9b7855508a203742ad85590ea21d2c3a38607244108c68ba9251151105ae2c1923d280a16d40b5935d277e08c44288bb107c24c2439f889e897b07542df83ef041601ac2c1853d158a163c2a2856111ae2a5c46a85b526ba214c414922926ae2a64396849f097915861f7806b0a7a151439f858f158a07542df820b0b0605a42b0913910a221548d4930910964a9c3ee8193028e01a48e792110e421cb420e87470e8a156c3219367292a0f843b786b126de25b4933456187de01ac29e85450b0617244b4896b158a215495387dd028e579499e4545ab8e160c1ea85b526ba2154953884b10a24c248d487dd028e06f48e7875525b914f60ea85bf07de082c03585830ac2151454b8a951e7e16d477581bd26ba1924428932d261214f22a2c3ef00d607542df820b0ac21cfc2c185bd02d217042da913910a221548d49309254e1f740c98149029e01b47758b4512ca25840de81d7009a4cf435886d117b2151424f80dd0aaa11442ad85590ea23d7439392208b830fbc03581d50b7e082c2b08bd7168a01b477545618b060ecc1ea85b526ba21448d494d50ac23cfcaba45618b064d7442a884b0b7e16f40b48b450b823bac3b8934519161ccc2b0523d952e49445f244bd8eb64a2c34184bca45313fca7651898b2e52ba8bac5a71761151654a8bd926a615149b7500f8b2e4ea40d9500b87ce101a6f2c6ad05b5368629693ae9a8b0abc8054bdb82d254aa5acc4271d3129ce0a3842320dd2606192889a92fb06741494471abe2451a232c72127c107ee2c18a730b9101aeaee85830b9207ec231806b03fe11941f785a308e21c843ad86ad00a2109ca9f866728920d3c807447187de21540fd85a3109611c4232842700d5250632486dc9267134426984a30a451a8e2f485fb0e6111c6a9f874483f701ac0ff8857110a2154425885322e211941f781fb00da11c4213872914522d2c3518bf688e3160c213953927c2051c21384708e272fc49b68b488d470c8c3258b5888e3160c0e885af0386) (q (ReplayFast.packedGroup 6 0x3c0678082c326f93c0678082a91e61487637e921ca5db0a0c0d183b8a36b00fca5951a3808224d28c1d1831df3468c76982c11df1468e15782ab1db5460e14f8ef32b1e074a7cdc27728913df68fc884e9dff3bfc1578f2e9de73bcc78082af1e613bce16382b31df13bc67798ef09e37189489a95569de73bcc15d82a51df13bce6bf82a31af13bc67798d7b055e3c1a5eac46301452f460b693968d8305a42c5864900e21b049664bcf8c2246d478d4bcda53e4b325e2c16d1f352ef60b6934c976b0f940de945896833534235911e95e3544c2214a918b1e02a21bbc37722e9287e0ff816492b705742c881b28f8b0f943e285a689bb113426e495982ea07cc0789182897f07cc0df925687ff07cc0ba810323050dde41c930916fd0cce06b86d11de103965ea80e502ce2f441998f7d15e10cce50780e581ca159c1998af106ee07e4964437781ca2a445ea858b0e662f449768bd1152203945ea83ef176a468c50f9251179e0f642b6833315e206fc2d8849d0b16159c4ac895b25164a6c211814707fe0ddc5e243ff8b6a44e49e4885310ba20a440884bf021e1022199c33307de0ecc1ff83ef176a0f941ec90ac87ff0fbc07283b30ace1dcc2e88bb51522468c50f8bd50b160f845e68bcf037a49f40db83d90a9a46a4034807100de051c4048bbd168253841ff84830622043414982ff1ca5468e072856723462bc49b58bd1040a4b229b5cbd524f70fbc93ac06b0261468e1f780e50aea07d493d83b30ec23c9a072c3ef176a0394a288af107f21dbc3688bd528b62a448d18bd1037e25644ad83b324a20f645e78c87216216c4290942d0a46129c0b081590b1e49d401240e597aa516c54891a317a2514457881bf12b2256c0fa9251179e4dac1fc80e4a90f2174408947d87b21022a34c175283e0bb49c5545ba8a22bc44ac895b29ba05d4a0f815b02aa1912a2cc1510a9951468d18332979b059c5488bcd17a9468e0b38a9111822bc4a8d83e123462f3c0a8857f037a15328d1c7730ece25644ad858d0eae468cadd543fa54e57025e5c16917950cce1998bd0838f06fc0e381ca86670ccc5ea4313a57a0c4ca89433386663df60358f7c866706f40358583152207ec5da833307c24a942a64f7d83a6051c0ae8f7ca87354342684e8b8c123a2a99cc6310ce24ce2431d1f9237646b42ee8862a86f0a14331444ba86e3d6c12c844aa86f087412f844aa83f07cc8c14651846e4ca43284e779cee39a42358cc69a0340cc2358d00996700bc65953e980d604529f0c3f90edd03fe0bb80fe861b08f418686c30e914f269a5935ca43346fc33d92190539481e3259206a773148494c8522a76300cc9d7c66f0162034c9d4d1df052d4e9e0b8952aa74314bc1af4b4f91f204544b549f980b251f2438c76306150c5e18c88c4862b21c40288315169e0c744fc4315862a0c5c51653839af6042466a51cda39a034a9bfc46b24b94cb60df88f911ee45da91cc0b7037e041291bc4b924b93d7e1598f5ea4531ca44eb51638c6a46043334f99a1ea43c436a90f2979701bc2bf9163292921f65e5887d1f313d861b78f8494970d948454a499f220da48434a4784f6472251ec273290d06ae0d5819b0aed28a60d1803d05060464ab74a1b8c220b1484e49ed837e07e496487730ac6159c2b4876709ce460a4ebc9d7072e0fb451449d793ae27b450d94051495275e1cb944314510e5e5258397143628f47b08a470b064d7442a92a725b627b41fc81bf2716275caa893e2895f040c2574397872e01b45244397a4520f843e186d31ec20f944f686d103020f641cb81bf0a4207c464884e6a45348a442e881122b948a651e8f61148e4d742c18a4a947b3d8452385b514792df65be84049ec3292c7b08a3d872e28f27b0c8c1247227b2778c4f522fd290e0fc85d4946b0f6491b4a0f87f24e2a4fec3f3265922fe2c295d5080516960cb813b02c50e5e1cb83ef14510e5e52588bf0d8629242d289ed037e0fe49c589d70b16230452385c910ba20444fe8a1b030207c417882fd072e283c35682d893fb16944f683f92716275c4608a470b1622fc3618a490b92215442586b12aba1c8453a875b141e1a0c18d8346918307e491445a5917e1b0c52486d1148616ec4608a470ee645a495793cf146a275c50d844d0c9205b41f393b72b4222342d295aa918322fc3618a490da2290c35885830b9246c496d88512bd6286c8d489fd084e49f44eb48bf918222fc7b08a29267a286c9bf8773148e292c77892db13d93bc645f88c1267a286c9bf8773148e292c39b858307f21dbc39c873d22b63bc43ad537fa67a286c3b58a4b07f250144f64f618eea3d8434c87589ec31dd47b093c0a4174e843b74f8d8b56133a500d43b1402214277dd4cd1e393b9e90588629d8f0a7c3574eb186ce0dac7734eab9d2a3ca41dd83cd1df13a561dd83c31df53a26744937f1d560dbc1b08eb09d133a2474a8fa906d63e1a74ac36306e23e32744ce891d1a0d9474a4eaba6fe3aac1b48ec6a6ff0dcc1b6836721314de6a2d9469058e0ac46c4536d8dae51fa9add56f00aa4e2c0825351834606a40e65347891a199a97ac02f25ea01e299dc7db0fce4ce611b8005052d17660fe85d8a59b1624966531b8a164f64a1484312772056498d9528a65b0604081919f837e07c249fc5910626) (ReplayFast.packedGroup 6 0xfe479d41fd80de22f40fe899b04132654104835da95623f2104c58307ca06f40358d8d02ca22da0fec1fd041222f42c0943b10a246a4037835d0bb201b44af83e32956131448945d9a9561604a1d885126122dfc358885d1022214c414849f0b6a17dc00f85d902ca1dc42ab876b053a23c41f08d791e060f6c20282a5098117669f487710aae1dac47883e107b6100a2cac7710eb10d760fe8209117a12c4037851d06b9143e039921a8a1b06048cf435d8bf6008c2c0943b10a24c2424f8b7f0d62217440885b50b761dc4651876b07a60f841ae90a5078a100a104c8bd03fa007c00c82090b4622ec28e94ab0ee2240408280db1ce90c361fa873f067a0c32104d4c11352436442891a929562cac036890107c213144a641fd83fa268ca6089a31386161c45e806f11861434104880b1096208c9388927084e255caae87212ba108264618a0f12160f94104450d9386238c03881b72686242a104d4eb0f0624f20fec9c303bf04540c8d4ab1215029e4e1891313360f942f040758142124a037d4ab00ea22cc0c8891b131622f447c80db00de235c053816712f5029e06d806f11ae14b420f875503be0fa442a8947104652a4938859712cd01be2c5806e80eb0644286897b00ea23e4a7e898a80eb1dcc0fe891b1316107400885f10bd2006410485d90a1e511446b89670cca029ca51864f00ea351a286c98b24e649d447c41df883a451c19c89768323077c459819111ae262ca5588f903fe04c2209d39f0b9108262ca82090ba906460ef88b3083a14344c1841312ce06444bd8f850962146420e8777278a528c89041919316061c93988f900d606427c2d30d12d514364c5850d1f0a251ca5594c311f13e160ef88b31316171447c8187032223e4035820512f53c5ea7093f7297d143636981df1166262c20e841f0c8619244b394bd013a25ec24b858f1f090dee035837a83bf14340ef8773084214b42d885bf1306041c4c588bd002217c42f480191fe64cb491c8f1701b625ac73c91690cbd3fce210852d0b6216fc324896722d225ac78bc0110032045499641df92f622f420e81df12ee0ce446b913b10a246a478b41df92f6451c42891a903be235c78bc3991e2d077e2138a0f128e23e406d81de9f0b49444bb4f17a95623e23c1c41d08421e0a644c41d083e3222286cf170a1a25ea644c5930a263222286c777020e004400c92af11ae4b544b380a300e23e144b5850d1aa13e1645e877725aa259c22692af11ae3c9c47c8f61a4f2290a793c1bd02d254da78bc98b0b063c5c3b8935d10a246a493b89470b4e4d0c47c4f178b6a168c4b54f018af23fca74acf291d2a3c5a1ccc1bd07313bfe20e842129693b4ea589378935f422c7b08a48935b23144df8755121d26ae7c29041054240324b7d1df2901253e190840088df462c2374903837a4e3a46fd531121522f645e94ab120522f645e88df1da654c44b749218a1a4f5245ec8bd02ce26b245eced312de107419c89ab0b6626bca5589031b42287c0dc83e5117a4e3c44989f5129e109c4904ed39da60fb44a74ed3935e5014a2189029b070a0494b4ca79e023b4a5c7c41d06711ae60c094068d6f1adc2ee86b896e3181c235823496df0b2c8da4a7f8cde538a118c1470461287677f8d829413042c653477982da50c495494408a0350748fe43f1843e3e12199c3d9117d064e0b68192840f23047938207143a3c9c9e78051040608141f88a090666501450a433380a2080c10283f1141216fc1998a8529ca29fa199c05107ce16fc5b7811506664c143bc8501268a159c9598b8f269e2e1a199c5bf2a161dcc8b48b8b00e24d3c8b2833317352dbe53e8ba9260a2e3253ec171259a4e8c3d84a09840a080c50280e514f24c145b78071036e2dda1f8c0510b7e4b1c08a83f1140a29e45b886c1278e2dba1f8c5bf022a1b4c028877314fa53d48b483f1141219241d990da94fb0f9c91e832520162f1453e52c7942a0c949d38b76832701c42c4943f0325287679393cf15b24b1c4f08a1d040e01441018a5500e216240b681930f621fec573873707c6455250ecae71e4e28741018a54943b3c9c9e7820715b2061c56e80510ee645a456f83b32a762b843ab872d14394b1e1028f27a79e4b7c3b994451e4d48f639b8325258e4644805519d8ee6175a793d23d1e4d45269538eea979b45248ce80a0912b01c432492c7112a225c8c592271799546ea988050aa172ea408a8b92a9ff173c83454fd840a04c28aac16d22a90e9639f83a4a9af535ca3a54f59416045450a541f82ea507aa76cbc5080d539e1928bdaa9af334c8f34a7f94fe0454543534f81b611340b4934f25995356a1a93f4958b2b94573864915b918fe8f9863e8bc3036c2f081d9158953366848cf3049e338a8abc7fb22ad52ce39c835a9d1700bc74554ad8a16133aa52c03d02c507a603481b680df01bc0f446bf87c61afa8d6c053235a1bae07087a70fb11abe33b86eb0d5d50de2419436a93f18b43298f7d10c9523e42386b4a8b71644945532b84b218bc235802f0c1e4ad44278687265535e63418d78846b00e411a5451853e45ea11cc04f0c5e096411c5397853e00fc113537d853e513a9adc2ed26b54dae02582368ca318bc02986509de720643444d799de635fc6bc82b11b093b4e7698ee305623b6a9a6c2ef0ecd)))) (q (q (ReplayFast.packedGroup 6 0x392104c0db03b646a440483e5022a0c94a78900b0411084e109814b00ea07f4037873707c60cfc48789bf037e07e450788e70b1605b495087fb22a90cfe03780a303fa01d40a5833f07c60f14405884b254e52ac20e841f1216164c0b388cd276e11b4294433fa956242ca5e88a8829701d40fe806f117a160c19f814b06f6283c2e4885110ba20441c084d7121e22a41e2c325080d0e068d483e50b4e0764457437b8b06172442891a906f649f42d388d286f717dc109c0110046007c00c864e82970cfc0fe806f0146118c45e810706f6172c86c8463083a215442592a702961ae42c792112516051c3908de12862132a0a5c4190022008c00f80190996193c2d9852710ba204442a92a7109621443fd85830b761cdc1f193b702da14a49f1884324be101c109838104c2114c1e284a102951ae6a5589068b973bfc2c1841d0672026ca3686430b96215442587450e961ca439b89528b9750ec8a3899e89af0044011801f00320f841f1938b29ed0cfe051918900de22f426b833f03fa160c03785c910a246a493e807502ca07f42c1806f0b92217440894ab1152144e192947c89af07f40518463083a0dec26584d703ea36840e4921124a2241a26bc8bd014607f477f846306f6160c2e4885110aa4c2495385c51202127c99e86b109ae15749529430867f22945a384ca80eb01b403a41df8146077c2c789b300de238c0fe858b176a242a0efc06f118622f400f80190e7e1ae4a03890b041604141f280db1c460e3c713407583fa028c037851300ea172c8a88cf912ae249c461831f141e4e9c485407580ea1074210833f03be268a03ad4d100e9144e0fe806f0022008c00f80190b06144c2fb88d30b9221448d4927d0c9f52aca7b45f787c61cdc2c185c910a221548d487fb10964a9c2d3955d099605b49f1836b070117862c7928a8a9b0f8c8ae451383fa028c037841d0672454467c85130a9a166e407928921b115361f1854d124627d44eb454d87c6101c2a6859b0bb352ac454459b8aae3a62289c41d06720044011801f0032254c48b88af0b660c7c2e3885d1022166c4fa83e529ed01d620e8011083e00642c98c890a2601d2236c069105d0e1620e8421282d082620e8421129a505c49641fd80de0e144e180a3041223ac0fe89bb08da451a104c1fd1376165c104459ba7160f844b24209938652bc4af82090a9b0f8c4814385870a059c47543858ee601bc0519305297a23244e383250b2622f40fe89bb003e00648b48a431352244c082849f0b6e0f9406d8bcb1c9e0e144948331040d07f620e833911d6029ea988208814701bc05180a703fa270c4cd8581171e23ac2e4846d90a246a493e8209a956244a0fec0a7171e01bc0fe80a3014e082405194ab08da13164858115134508262c185c90412214442a91a91096131446c854d0abe4b122a6d24f099752ac46644c5a4fa2d141ae4209932e271c4df8587171e239c2e48851235249f40b2d4ab121d029e05181fd02ca01bc0538209132e26fc4db93bf1349082605181fd02ca146c03780a723de56a445e84c50d62082420e8649223615342cd943b084a2154425933d0996254a2cdc0110046007c00c899d228e4cf442a894d1096132e39b92c4898b131428d91ef2b5222f420e80110046007c00c84cb0c92446c89387630ebe443c1f283e30a9a1654480899d129a451c35c88570b32221421395eb123d1656a1d868516fd15362cd89b28997131428d88bd132a26444c691470b662144984936f281e15742ad80d725e626544c8914710ae22148c789372bd6247442a92a70662132c36d90790ec61d7c83483e507c623f44a486b9084e1662265d5eb123a132c36f44c58a3656a445e912b1a1e19243258991131a24748a3885110aa215c98492a7110a13148c7936f281e24dc2ae80d7066241f4265c325116e04b40348099245e5172262d12b0bee17a436a92dd227a44ba0b2c8bd00de028c0fe80a723de1314a5589b3120e0f940de8d8d02ca275a262c06f03fa028c05388bd0412028c03781fd014e11b42d994ab00de07f405180a7117a11b48f7935d10ba204420e8421098a148c26586830d5a15341f281bd1b1a26b4a7888aa8a9b243c4c088a8898b0594487864929721a0c35694db063623c20b2c06b02c911b605181fd2b5201bc68794ab1216368423694b9143e1ab4471952d127911b645e8019118648e429180db1cd9029e45e89c3138e26ec8a3885110ba46a440894ab014e244c46483e524fa169c0ed94f111d6257c06b894303fe52bc19a8129034a074a051c06f02ce028c46c94ab2a6223f2051c06f03fa028c3b992c1072f1a8c3ab40a3a956059c00c88bd003e04140088019014656a4210852d0ee616c40dc8397114a233447380db28ba39e21cbc44d083a162426283e524fa1f0442588230b2a2324462854d0c92051c236874529c214d41cb459580e24f7a262c9131152243c03886491aa507f603788bd00221084296801903fa13149c28167014617844908557040e16c40dc864f0bb21e0c4548071063203246568cb50e0616523c1c589084214b42d881b9089a10741f28f270a9a051ca70945913ad193e45288cd11ba0c641f280db01921eda2f0c7771ec1176645d934f120113160fe806f133616fc26288fd022a24844c644c583f24ae44a483e30eee) (q (ReplayFast.packedGroup 6 0x104463a829f0a5e14b42b5856d0506230c054800f08c6311c17882e90c82318412985cb0972456463b42d798d6033c02a804112460b5a4c8c11905a525de0208f2285af033c0208387043a14ac16b8447090a31ca16bc62305ad180e30582530c5e194a208c60318a610441b98c7a8c07033c295899b18d509ce23180a8819f31cc1398c67187200b406782e918c209444cf40cf84e6319c63586031872313c02680cf04e6319c3848c6b050a26740168387053e16ac2b5899112ee31544d287cf0f2a26a463889af08c6149429184f10c6626b449949af805a16b42d5856b0ade01ec2e581870962082c29081f105de13c24d4c7090b5615ac241861d286e148c31984f0932309cc4c88c6692ef30e41288c6104e6319c2b69514819f30e41c3821d18ea033c63989a905b5033e63a80cf187215b44d78c4712ee1dba4d7cc75019e041c61c802d04be26943e7879504e6319c4ce8c6b0b5a15bc4d78c4f009a01ec62a8187081e082c17781f0935f09cc6338c75187200b412f899f934a1f248fc899e819f30e4016825f134a1f3c3ca87a104e6319c4ce8387053e31cc4db8c79135e1bdc2318c47137e12c406780af189e047c9e149bf88c6264429249b7987200b41398c6704be26943e787950fa231cc3c487c923f20e1c14f89b7135221b463b49b780f201344cf8c4e935f01e4026804f189e0ba4630427398e630e4016825b134a1f2c3f687cf0f2a1f248fc8311138e118c4df8c75135e26dc627804d021a01dc4fa827318c127d60c38387053e31ac119832706fa0fec1d949b798720c444e389bf18ea26bc3778463133a13944db8522935f30e418889c7137e31d42318c79135e04344fa8c4e938f30e4016825b134a1f3c3ca8311070e31ac10e898d189e311c16b810f00f2013c63089c718ea186437d8cc493eb31d461c802d04b626943e491f918d631e455c8c6100be4cf451e49c798ce0e1c14f8c47060631e436c91b8937f0e1c10e89a905ad26de08e8c549367173c63e42738dde31ac1398666935f00b412d89a50f961fb43e491f9070e0a7c6358ab918c209cc31c89ad18ee1b5c19549ad8c321bec33149a98a56118c2358c71099220b24cecc7d133a31ca4d2c387053e44c430a860b18f6104463a499f85e20ba463c947518c126563198994933b173c62a4387870e0dbc63640c18a5a14c410b8059004a16b42d580a1023203024cdc53112cb068ca52492391863152473c46b11cd0e1e63d83870ea631f2301c40f18a90e1e1c3896518d91046297852b12450e1e1c38c7a875316b40e84387870e31ac63e841118ee1844297852b0e62186c3138c75075231c401d8c75070e31ac1f59131050609b43e48c391efa31821d4cc6b049a097c1dc8c39035231521c3cc6718d614ac63682b50c0631d412e83eb075201441fe8c6f18d614c41b0836f18d231ec1c38cf68c0731b415a8c7d18d614bc295899b18c2093c1f58289075230e4028802d07fa31bc3b18c7915721f543e5913106de180c3988c7a933731b415a8c6b04e60fac12d8c3929060e241b08c68932b14bc2968619170926460938c54931b01340868078930300f40ce816292ef04240878c4f05da319a4b2c2c3055231da4afc5630b61255e3ce80cc92a7519c4a6c7d90f4e038a4a4c2a31be9250e4a189491b560ac46e24949858e0acc7ff49439b9e401c157906085430a8415b82bf054a3db2150c9431b360a846dd4943854e0ae46c4493789723272496c52b0b6124a62d584e8924f249c524908a924f292c4d749238c361cc2490c9330a49247e2318934923b19c4a3a91e3052d246e6b68dc8922f11ac6a5490188d610b210fc21f16d123f637b941091cf00bc95a48d38c2e4c422c4c5891765172e01d85ca9193162c9f148c5810e3c4a461c121255522f615b8f7e91773bfc98d48b78b6a3c02421c01f108510be30b842e915f01a465940ff83e603fa11ac61304691e3601f878c8e97060c3a5468187ea419205fc0bf0d0116ee9aa806e8aab16ec2aa48ab8b0a4fba3c5c5b70f15210e00e8b80905f15f485547838b0a4c5a3bdc5af24ad1d2e04595ec885f00ec2174745864a4d9420285532ba91ae619292fb080e16849b1880e8c9f09fcab245f7816247322e5c61716f208822cac611226114a67ca82591ea9135e2ea8522894312846798fc704c23f6a250c4a104aa095c69344a19a12096482742278bf2089c2f2800b053911b67a184b91e79118630891e6883315bc2d843818b2e02540d7437b899e148c21a84d0867f03843d2879a8427118c23042098bce3f820fec6d127c107a61fc86d10206482a0efc5670ecd06de0648e0c832316d42a8855b26ba1a149b7414b8b021652051d18d07da1c84989895680eb5324351877b0ead01be1f7814b00ea07f4051806f117a08240f48107032207540db918903bd06de06d841d083e164c1098203067e239c39f81b702d201a424985070b9e269424f9314867f0c9408a8bdb278e2372109d359022a2694192816717b623720c8c191279e08220c8c14b032107a6104814b00ea07f4051806f03d2084c48585c51185084ea5e92c3115107a620e841f022a0dec2c994bd11764d642838203092607a44524209829601d40fe80a300de22f41098209022a0cfc1bdc8c31dfe268a19fd4bd278e22ea104c209280a) (ReplayFast.packedGroup 6 0x49a25a3cb4715dd426e29090f8a12f0fd4072508b84e23fba832c1bd2b7d414608a8c36a09f03d43e794791cc940a68ef947095832ab453181151581406e6bc8f30a0170adc76d4f919bbe3e4415590148c8f3cc43238edaa013377c7c882c5216922567d38df7055640a22afc8950abe56e2803cd831a7d401682482b71f213fce39795e69f0b100c7c2880b0abe4a9ca184fe18ea6425c36b90949793036c5e44fdb9a1604247234b5f8c6208dc5af86b29f7b24d416e4f9b8a565614a88857692fb067c4be465fa7e2197a4a7c69b22b24dd49904801900246444a745bb8b1a107403785bb25161d4ca314f95a79e03927c2c403232245326a3cd4728553dfe2f193f898d7181463549018c12240247ec11f11f9204e17c881283bf1dcc0ef4c55805a3152634c4b918d103c61f980f09efb0b447cd48bd8c1622f2421c0131085046608c935a9edb0964a4f4cb9816646b20e3c1f3038d287e1fd8a1e98cf18b46334a0999724e0c0868a089ec30fec1d98f1c9ebf11d424c4f558216332a78bd17b1e2d3cee11e833b051d33763258cdd1821112e225921a83631d040d841ef8ee207ba793d16b2bce4a6a792c3e526c93c5623d80a48d730f9c35c4bcd8a562f32371c3250dc53c4e9c487f48d0b503c34285c69e0b01bca114647858a35fa27ac4f50c8d3c0e171902c889b0c6c1928a1481e711340794f01a5ee4f8a5bec3e316f93bfe39d90669deb1d9c34d91409db3373c1f54ed785de419a3fac6d100de499a2a9c42701c91546192832113fd0de61a9914f06f21fd42a9855122ad3aae9a493e29d4305dc0da4e9d8db63d0274ad5590a413a2668c910a947b0f8c1ec8353147a1002713c5832bf530865a584030b42167c51eca3d07ad227e44f85c6983f0bf40964c1d8e8a275a601c10f1e092f96278806e961f1a7414d82d895571cdcaa9477795562c3c3bb83ef17c908061008f3495572aaca218be495570f64555489f864a227a555c777161e2aac5e0d27313ad2aae3bb8b0f155630749a18c21183e43645aec32524552aae3bb88c1161d1dde3bb8c1d16ba2aac0fd8c2096bb3a244eb8c2118062f047138c1f2aee2d72744c3fb143e3082713cc211d1201b45e047779842389c60f8e890eee49dc5e04e279842059c7138aaa96bb109c5ae4e2787f653f47134e899806275c96d8c1d1c9f0feca7e4c03820e393c5558c211806389c60f4e4f82ce307496d8c209c4f539c4eb4c0382d249f43e092a70ee207ec60e93051806498c9668567250a275a70ace151c4e3e8c1638d989c4f0b0c1628df29c2b38547de82c121f537861298cf29b9f34fc7d5825f220137062c293c89b7f14bc2d84dbb8e623f0a6d5c15d1d2d03ae99781510abe03aa6d0d56727ea1d726c6c2571b19366e027862f2829363690294329a8b1cec8338d451ba536268028dcd055e417a6b6d05b1b920abc8004d53854a0aec8124d4b88d6311a39dc73b205a0aec6e04d47883e1084274806e9a2f345c6a38dc3057a379a6a3c2c70576414268bd0491bbe0afc85a4d0f853a02f40e74c738e5a1d5a4a4d009129237e4152902a92930aec1518dbe928755ec750473b854a0a8c6fd42a792860a9c39d82a512911cee1539027057636ea153c2bd057e0a9c6d843578bfa1cec01283570e3d0ab62c88c7285430a841564c73a2f631ca67cc2a51d41331674e901b06d64032639d4d525150ab663982ad058a3d7a156cd8b055a36aa659c26b23911e2e24f878a99470c4408684bc9943187c33041df83be175264ec7190edd3226a2292af02c531f643f86de98f73c74792836f1db131e62d7950296ff3a547558b7f077a3bd263bc17722f131d62ae943098e70a849ff48198c1e31a440c869098e30f941f18af298df139c0f84c6d8d521342449c1bd07ca224c2014c6b8daa51fa634c60f006a10aa633c6d5277531867868cdb021e360262cc62505a246d42648c5892af255c3c84c5985a2476c8e1827b09313156305825f2261314e15582af18b9313e2f1948c988f09645da4c3981620944155891c9797305c2128c30976b00a4a6c4bb3871e15da5c7c61f04f6198a236c46d1b012e1603792ea88d34f4423485790afe2b025c0cd3119fe0f3468b4b7f9d563c525b4d0e516d2426a5bcc21704320c225b4c3cd20592d1e1a9835b2135292e52589269657115c0d54a4b833e3a22524d0c10daa430a521c3031fdd28f6401880881e3060407881f093eb14c49d049c786a6421a49bc937194126fe08780d4936f06a405449b3890a4e6a4d7c10b065526a630789a58dae19ac25c868c8efb0864297852d0cf64c622efc2572865083e029820f23f21df42ef944c933f095cadb9432933b218c3cd482d8a5615ac2b18f23105a010424c499b8ce251c436c862d0fce201c359499180a60382491d1cd2405104601f827d25450e1e40e87a301a90b5e08b956e845b16b42958531007e058c067c19d039d030613f822c806f31b4297853106be31a401b8c590a560d949568c7a806f14ac2988c6b019e00dc4b28c52806f315416b8c4f006e104463a838701823184129862f00a63b5c4d240c1819e048463581a9050602a420784110ad6158c0608041092216b42b782e703e226cc1054387870e087416942d7870e087416b8c5505a631ac06781a918e208741c3899100aa))) (q (ReplayFast.packedGroup 6 0x118c69f851d21f2043c1c39107006a07dc6498c950df6103481680b101961e7c3cd91cb23763f3c2ed86730cea10ac21685b50af2451c42888530f5a45c40dc81d1028e4b8429d45cb8cba0d021c3c035057e12e41c38c688a3b37ec833810f006a3eac8cd825b04424bd43e7800528ed113e227851d1efa42ea28ec44f1a7e37ec01a80a908c6441c30784b918d2206c40e886b0f461e5c28e829f056640b416f8fef148e440412c862f256e194c73286d505fa442228ed14f01a639940588f02889f34fc6fd80350152118c7d58617089e441c87c870308e60aac81682e3294e0b7c73286191fde04248808dcf176911ce8c481f70b7e11cc8808c550f921f3c8dd87a1229e399447e82e3221251c481644738e0646240fb85bf0c32529c816847301961e7c3e691e704a2484c7f74473820e04242908e6509ca455a227cfab1a7e00d425c8c69058a172c40e82510f463fbc8a7834b85d23992054cdfb0152419c1a5844f21de47749cd8041082e3eac8cd9513220200cc45e87cf0f42487c73290f902364f2a227c34b0152419c6fd844f08e6147401f87150fc30a7cab3475d815e177c029894c8e2b00fc36990f90dd2442438a879b0f4246ec3f8875d0fc2399402a882502360292412c24d06551f8631291c7205a0cac167824d04551d76083810b1e6a399402a841121751c5601f8035243e399402a811b014a1ade13e90ba8a3b11cc369844f1bf600d41a580a920ce07dc2df919b0d8a1f243e788470f42487c73290f902361ba428e910909aa1ada362cfab044222f4126824f22023fbc30c86390cc911ce1a581f70b7e43e42398524889f37ec01a834b0152419c88382bf0c1e12e487c875d0da6113c362810701aa21dc3d146c5a20e183c83382bf006a07dc2df851d0e2a399490f87a30f12269436291088e2b00fc02a871505020292227c75d21f237ec054834b00d207dc16e844f08e7048c79a444fa20e12e483382bf170e160436990f90c1e16fc505851d02162cc426a8e6510aa139438a88232212190c33589a508e621bc227948e8ebb43e46fd91070972183c0549067057e00d41a581f70b7e1494083811b0246035473281d30f3e02bc0a391cb24ba217c2c085b3228e214c8b8875d0a7513f631984fc8ebb1c843ae44fd850220921a5c7e121de477427e8d3f0152419c3f090ef23ba3eac12d919b083a43e41a58dfb0052043c88384610f9e1e8490f80cb1cca02c408e902d03a6568c10c804502b2508a3f0d0f91a7e02a48338dfb0fc2441c74486d31d6b1bec37491010dee4422744cdfb0152419c69f87e1220e43e41a58029021e07dc2df851b09aa3a24206902d0e7602c4065879b23761e94a38910909ca399402680e29d1337ec69f802920ce3eac8cd825b0c2e413c8984a319bf600a4833810f1f56466c12d8617288e03523f0d0f90052043c0fb85bf057e183c25c80d50f3e1e6c3d191cb0f4a1e2474589a522024424377851b09aa1394732804d015e038a1a5c0a920ce37ec69f810f03ee16fc1a590f90a4a1bec37486d32202442413086f721de47747d5919b28e622f237bc261021e1f84816802908d61824a378d9b10d63fbc3ca92b705ea399227ec623126a3eac983800d1d920dcc7448e96869737ec69f80a920ce043c0fb9107057e463c36990f9069643bc8ee8fab04b651cc230434b83ee34fc8c782bf0052043c21184b90c1e28c406a93230f4644043c486ef134a4422054d18b1d6a462c369834b03ee16fc88390f9024a1bdc28e91090cd613f47d591ad21de010457880a9050642ea27ec279007e02a4052805b00aa13c42d784fd039d46b66fd930b049a46460548f35035242ea76cc1250a490d2e6fd918b0696441c75ac70321f10d2e3698d3f03ee16fc87c87090dee44048848eb509aa1474083834b069a047c73280af1de643bc8ee8ed89de7181425c937e9d6b19ac880862d1a7e3ad487791dd1f56373c1628461291e1f2275ac66b0c0a12e47798eb4a31302c40579188a31707dc8c7918b21f1463e2df852521f1462e0938f34a3133c0c7324ed99f560b1476c5179897243e48b5c48521dd45961748feea2af0ba48848c391fdd454617e8e64a29f02bc08480caa29b043c6fd513d8c722092551caa314b52d3674c95df14211b8e231851c8aa351540e843238aa21b8c5fd8323169915465268551145508068fc91e483ef08049a181f6a25f0bf438750c3853e0d3a84dd323220107de10081f703f23cd20fbc1f72136430c10041f783ee0802861c1f51e6907de0fb8103283e27f43e250ab837e07a20fbc1f71e69080610083ef21552a8e5518aa8a13b1f543e5909d1bf542ae861935f2155430e85592af0f894306ab18b6aa15742ac0de927721820f94a9a8bc3022a2f4a860cbe7022a2ff2855c90912162e0a51fc115147d3c960de8f24840308041f789a29daf2a5c08a8aa09723277408a89d2968f05442bf93f293474f343e2c3b32175080695782010eb21d5c31089a32812025c1e98b471e6a07fc6fd87c5184a293c0648ba68f8b4fa45f38c2317222f0c18d87c493471d643ab862121563cd40ff8ed727d226844d1909b0da23bd276bc7590eae18845fe8c371382270c5278ef525d60c9476b50ab8eb21a6c3ab86211216242477a91410ed20fd448487590eae188457787f50e36) (q (ReplayFast.packedGroup 6 0x12c47d5919b0c2e08cc3cf87cd23963f4c3624233846e44240dd805f233637ec26490ef006a419c258921f01a639940588232846f06ec02f919b1f5637ec26490ef006a419c258824f2202097445e862d0f921f3c8fc87a1243e034c7328005016240b411b842c849f06ec02f919b1f5637ec26490ef006a01dc83384b1091e1b143e487cf23f21e8490f80d31cca0014058902d05ea3fbc127943c837706ec87c423385fa40b20ddd1070572440430290670db606ec03b805f096237ec15f83870b2a44243068fef04ae18bc119902d05fa3994359c10b1ff5183601f805904d202942888dd705ee0b622cad10700be0ae46fd9067057e440436d84b10cd618b4635853b90de13f642386b2870f01dc833838722d50ae60dd8d8300ed09d624784fc846719bc9eb933a837743e488390671f56017c2588dfb04663fbc0dd91010db609748e0866b0cde442417b902c846700cc83382b90c22017c258824f0b2a1f243e787d123761e843c48a7f046506ee03b848f00b2520c13a90bb071206ec74b4233a43e4db429d41bb834636b203bd0671a7e1c940dd8077046643e22a4c029015e255c95b4233853e189410a805f096213248778dfb0e7600bc087823322120bf4732804d015e03343cd87a501c6135417d8b848467017c6fd810f099243bc01786f722021bec6598fef009e095455c87d90f2a01e423190bb04fe199a03bc1bb0e4a34fc83390f900be12c426490ef1bf600bc08780d50f3e1e6c3d0878523961e4c8dd87f11d1644041198fef009e095455c910900ee40b47e785dd046d08ce6fd84c921de12c431c826b135a118c21585db1f9e0d0481641bb8e4a34fc83391071bf60afc014805f0962043c06a87a30f121e6c3cf87850f261e843f891bb14fe40b425882bf0c1a442403bc7a5021e00a417e8e65009a02bc17b8fef04aa08cc1078077064e03840b681bb07ce1522306d36d157231ac307860d1fde4404877910b04d6011cab247259a7e017c25887251462209687787ad899243e2392cd3f20ce3eac12d802d00be12c488382b90b2a1f3c3d089bf1bf51c56016947b18a91bde36c86f68cbb183c91b46158906477227ec6ef09f9025e37480968c0f00bc304898d282651ba1cac3950aed11fe384848f1db111ce3bf8ab8885b0bd47f740a984a202a21e8c8d30fa902a616f8fee80bf02a41e890ef085a0f44877805f08e6011c23f906718561cec6fd80a900be0f448778473008e30ac81680b11a7e11fc8338615021e0854014841d08c643e4241910101961e7c3c9865d00f2181c025910b22fa475230ac24d23fd11fe1e890ef08e6017c168917a88e737ec69f802907a243bc02f80a908c63eac23990672336043c12d847f1f5644c430a910b22fa3a5c339c71b2af914768a795c3131911ce7d58dfb1a7e00a431184630a3a43e423984830c16440228ecfab1a7e0a7c15586af205a442433d82e3294e487473286d32202373c305862d256e504c329405f87a243bc054805f085b121487c41f784f247da02fd10707a243bc20e80a908c637ec69f8029085a0854023872303ee419c08782bf0a3a399487c84832202098436d86051b363fbc02f91d52a5202e416c917a83ef02a41e890ef1bf610b4a2883d121de37ec054842d1a7e118c0fb85bf21f2120c88086050a3a399447e91090daa3db47f7826523ed14761e890ef0c56011c6fd80290152118c8a7879f0f264adc12691fc885b34fc01484631f560b142169067021e096c230847f8f9e1e843ca80cb089f001403c442d9f560b1469f802908c607dc2df90f9090644046e78c550f9e1e848a78e6511fa442436a91b887a302a46fd844f08fe00fc3929067070e441c3f080a9089e118c23f87251bf6419c1c3910721f2123c88081f70b7e147481680b107a2399408d8715133644221e8c6090162172c25985b5006a324c64a921f0f3e1e6c3c291cb2376177c216829728e23fbc8a386732212214418087ad07a2439228ec03f18550e1e23191790c1e31a415f83871036172c085887521f202c4732851d20591c9623f844f0e4a441c40ec62505a246d2392c47f089e02a42318dfb22f243e4247910126fa31a440d88750c1e07dc2df85cb18d602bc88488fd1cc914ee8849151205911fe2278dfb006a02a423181f70b7e3eac30b853b220e11fc833919b21f2123c88088bd04ba1f3c3e887a11092487ca378e652212046c38ac6e9282111fe6fd80a9089e14ec8838fab03ee16fc39282ab205a43e4092870308fe1c5429047259bf602a4227853b220e46247d5846303ee16fc87c81250e0611fc247852122021c54816881d221218b4392882504a64592412c6711a9e0882392d1090ce2185c1068dfb006a106c73284f1238e16bc3f181d1239621840a3842d0e4a222a40ec8fd05d639947f7825310c61f241104715859a0b94a7c95828b9700d48e6842a8a773eac01a846322f231a4162881b103a21d43d180d3016202bc8168e6521f2147624782fd220231ac884444f884602a42318dfb1a7e113c833810f0a3a0e1c883853b1dfe10343698eb50b96125229dcdfb0152118c22790671a7e043c01a853b22020984304865d0f3e487c0658e65000a02c403c902d0f2e0bf4424946f2211197613088690f2651bc03c898d2212013c5218e648a7737ec054844f20ce) (ReplayFast.packedGroup 6 0x4246cb49ad9ce2042470746659b6e0424721439588c619921c9c3930729269672082ab1c6125364a68cb0920300bc48046b78da201bc10c86b693372ffca028afe930307042d8414182820d624b7d0f11a6a11ac87349578e3e45624a6ccff0556339247ecda51be632c44738dee91a740941558fa290ef00fc8fe486f854a37c2435c00d06b10ade62e8c7f056e312a38ec71d03a521a66b88def0a6a37e2430c03718a6312a423cfa31be60aac81248339f3a407c1558dec904b3be46bf47d18d563bd238ec1d1037e082a119c233209106ee0dd8f751a16097c82f469384d6123c01f955a8d1f1c7466c460d8d1e176c349440f881e18323d6c66b16bd1e8e2ba88328f13408ca328df08e77118c2924725824e3cc238ecd7f0212389237ec057228510b6027842c887b148c21e85248def187c8f840a98bf610843fa80a88de3398c6b082c51c611b168798fa1058a37c235bc2fb25d5184605781091de518367ed8dc48c0f42447d083671d8116560cf820a89eb4ed40f844d7821e37c2217c03f2935029605780a481ab13d42b2946281a3011c268400381a2000c06a434b820a0d2c8fa4317862e260a216c02900f1103e2078cb10216330a207c10d021e35821a5c05d02090ae64ef89ff04eb01ac501425ba3764ce2119d0b304c2347a0ddc1bb19ca09847d141bb84ba096c69b414d88c6147a08cc1a91e6102b61c48cf68153107c5f2407788c6111202fc46b0c0d001e054805f0f5a017c2588077000e02a405682d1103a34fc523910105d604647f740ad800e01dc0548fab015a09341758fef04a6485488040d3855610b2056cfab0152001c03b805f096202b469f80d3205a37ec01982ab085a1e7c3e691310442182c8779101050e122c90740ada1f23eac054805f096213248778dfb0c2e034c81682ab085a500c8f340a9a1f2001c03b80a91a7e02b4126805f220e37ec258812505e20b94732902d015e0acca4087e50f42471401a916b232102b603b8007220e02b48808dfb05d63fbc31782eb1fde0bc473282e5205a19bc1598ee6815302b488080a91fde017c6fd80290962053473280af021203343cf8785109d053603b82f1000d046647390ee815b441c003807700be1bc43198dfb02322e3c0568077000e0b9481682b30162017c25880290571046602f8dfb220e12c47d582c501a64ec481640d380ee0b9400340ad9a7e09d424584d28153001c1758076800f01dc02f84b1015a001c40e8d3f015244040698fef11ce2092052c02902120292069c0a9220201dc0568007103a34fc168805f096209948e18dfb21de4c8c8c4860924ba04241a540a980ee02b400382d1148d001e03b8fab000e02a473282e328c102a67d580a9220204647f78253041a02b4884807700be12c402994670faa205c6fd91890066034c87c8f35099243bc20d842f0f0214cc09a814d13023b2208ccfab000e06eca3040d3a202017c2588d3f1b9e04242a487ad264502a60038fab28c2017c03b80ad1f5616549098fef0dfa442425882e31cca014c6fd9189006602a4066879f0f361e143d2946701c6093485d825109aa34fc87c8125091e522c9a3840f09ad02a637e81091a7e43e41439592800f3eac003902d221219c403b805f096202a2003cfab000e4404305910900ee0b8c73281bb1fde094c84e9466800f3eac884807700be12c40038232815337ec8c48118800f01dc0568fab00be12c41718e6501520b7c7f78053217637ec8c4803301a61e7c41291cb041a106c21780070a6604d40a689651d9102a67d5859500ee0b8c73291091a7e00b46fd914f0f3e1e1405483eb28ce422a2cac0ad221201dc02f84b1053e0b34119cdfb205a46243388119a75210b2056c077015a046414f944f220e08cc7d54119815a0a7c88491070b2a046481682b31bf5046669f807700be12c416f8fef0c1a440412c8dfb005204647328109015e0292306ca4700ed16567d580ad070f441c119c2c51bf504661718076815b4424883866b00ee017c2588233220218b436a8c6b10de21cc8dd884723960e1c2ca8d3f04f200fc306902d238e51c435a8e65015a135408c460d84f22dbc16586290c56442c87792032a9e3b222cad10900be12c463588750f4221bc8fc8595109e3fba2cac07700be12c416f902d1bf602c401480d2870f442402f84b118d621bc8dd91f900ee3eac1c3902d238e39941748fef04a64ce2216c0330e390e1e02f84b118d621cc3e68fab03763fbc1298a1b1bf508ce8838233200e01dc6fd805f096200a41c3827b059647221c3d3af20590ae64b780d2846701dc88382331a7e43e4127c2870e12564a119cfab0c22442403b805f049e40b411984b105d239945e791c6849f18440dd82339fde0944a6b41bb85be01de03b90f8814b519cadb80cc80ef01dc11981bb007e1f840dd82330c4a01dc10a805f1bf61324877803520ce12c4127910904ea440430482b9205a02c406985cb0f3e118c3c280a51fde177c73284e500de0c1497540a5807e085402c8269014a0c0427c8b84857301dc119824f221209d488081bb0c4a00fc02f8dfb099243bc01a9067059e0bf41158e6504d2487c4cf8fee849f06ec119862500ee00fc02f8dfb099243bc01a84b1046e40b416786b7045508de058902901a508ce0dd805f1bf61324877803520ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x81c57385830e6e4bf418692e50e42144e9749166899b113428982070e922ddc2d383e9120646a43aa830d10a22e7444e8b31172a13345c64749840e01ac2a6c20703a6051c0ae92d70619144e2268207037a144c1f6805107ca0f643a2451387da01440368ba92ba61c843948b96889b0fac1038a55150e501453c83ed2bba01421f5c54d150624ec1f283e10a9a0fac947854d00da153439f820715ce1dbc3648b4d15ca23c4477854d040e2d147f988a115b90fae103858507d6278422685c910ba20442898ae4889b01b42a643eb8a9a4aec226854d040e27f450683e10302467c06b8585142617247b6885126121d241f583d918211d26506873f030206fc11e83a70ede27d426ec6b12602136a226c54d25760f84103854d0302467c39f80d712720c4474c832513fa1d2411e8b9b0d620e9c22685fb24a243645c9830d10a22d9c98484dd171524e6103883b8b0a521c2e4444d889a2ea23d8c3b3052515363d883ef00a2153441d47b187de20ec3d882070b0a061c2df880b254e4f8c45dc1470e3920ee1f78051107654c456c483ba6861ec4502820701ca44ec3ddc85d10220fbc28980508f630fbc3d8951b24e62b623d8c2070b0a2f440b682070b0a0c343d887bb037e07d40e68147031e4a9c42a935d0b6a52ac49c83fe8f771eec18687b1040e161447788f115be16d49ae8855109607bc57393b7177a163c56247bb861a081c1f7805107ce20ec0a392750f622e5489c885123521eec8a547b187de014410385850f624f8c0a3942903a2074c0dc81bf117601ac8a591a910a22cc45c648bba852081c56e85a315ce2d1457247b1840e1ec495391a910aa4d742d0914b24e6081c47788bb16622b725a6d25106192b8e42a92a715c305b49bb4a11a72a0c4a49ec4230bc124ee199820684633f0c1188e96840f081c5d38a1116ea24ec49e8ae315c22a0e1f68050942324ec49e8ae315c201449de8a82927b2d349398a1092772d34508893b127a071c5718b4d142207fc5b9815d061a2e9c09889b1173d2dce5a695db14212d365a683ef00a20f8c5b98b74969b0fbc02883d9169a2a0c5b98b7508062f145d34b4d941e2d325b9cb4d07de2dcc0284b4d87de014457183d917422dd41f7805107ca06f4570810707ea109c5a694df01b62e6436887c297430fbc02883e5146b05c451a4b9f87da2dd25cbd2e506192dce7c78ae115c64aec5708ae3030206fc5b9873f07ee4cf40f886b101ae07a41818b99074e0f6420488092612136c24e89f50b612dce5d281bf064a03c45084ae1aa622a0a540c5a10b3e0f5a3d5d3d908ea485a1ffd18519150c361868207173d0c365d18ae117822e8c570830d28860142186c3ff150216145d18ae11eaa0f841f18b73030227f48cf8b9701ae3db42e4885d0f563df4186851317413df61f58e9927a53d561ff833315010ffe5d18ae1283e4e2c06b83e11eaa01441ff8b971eda100c7aa83d900a13db6404880f26124a24a0d43ff97460ffc5704f559746221c5704ba397463db47aa83e500a13db67aa8e2700a13d561f6918d16e61c840c5920d22cd3c461888f11296d2d4e5a9926b03a11d0636a912a8be3164429581790e82057c2bb845f0be617c40ae91d49baf41d46eb90769e231b648964e559caa042c6f1415f82be4b8c008800f1fe538de57b806b17d535966b28d57058e38da6b2c2c305823592771cee305860b046c24ee39aee0b1c7714d6b854635ac29a8db49d370aec1578e9b0a6a4002782c2c721093c0e6bd8d7f056a35da412cef928be2092780c0f51e093bfe27f94ba9deb4b3c3ab4d159a2a0d846714e7f8b2247dca1a956528b535a6a1a82dc829f50bc0a74c93a54a45d259bce7f24ad043659b8c93021a043c6b44ef38b7a4194a4a4ee7924e48cc43e4ed9811655a2750c0871d413b5e76b857308ba458276bc83509e216bc27a4ec98aba4eca3dcc1690f721e0a75ac5b50b661dda51fca3f13dd39fe0ae93d9222645da435d2331cfe0d62280c86b0a01371e6e390a09c0301146e74d43a0d6350c0878e009d4f132416e4e89a1822b4a720d5450f05289e513885486cf3e741b3908e9c6301bc07a80a89c470afc82e4ded9e224d722f4c6d1156d02a62f480a8918b040422e88c49baf1b5483c46bd8d7a04a26e7d1dd1f792aae0b68aaa8a9304242a4475d82161d7211bc2a5046d03ae2db80ea9367562c4d949818a6226026cdc029229d017e130805e8487060c12149a9857e26a2217c269085d0de61ec837881d71ca4075468584b2366a2fbc2b30bed17ee2da868486af17ec1ab4c5998b21c8a6d6c2d118f1206625c88188d7f0f6435f465184ae1942322c10300de19126bed3fd2b0617026a7c5851e0107b619d81ec99ef0c645264c539d4e41c429a90829043314c410806e99670f8c201485987ee14323a4c73f047a1d2442c499b9336039264ac57f24c9324e7aa8cb698d74ca43014c5387ea4baa06ac6d101a9300e1cc91ab24812f9614c95089667109c50b45878b0e2cca5a8cb5102622b225e7c5e528492ed60878dfc97672e3c1768cd71afa04247114b8f99ae300c6be4b87a45228ba5c2c3e72a692dbe41789d687230e445d941b78d0e06da5afc1511dd529fe0b48f24948705e4a7d4a319dae296250dc1f91d7615a42e94a0b83f24cc42e949bf9c6a) (ReplayFast.packedGroup 6 0x160c1b4801d0ee20cc416a820700da23ca1ebceb11e310da61b483e507b223a400e821504361dc46d582d524be26e21b4c2d52ba606f41ec88930b3e0f945ab880910060f5c1b4801d042a01ac3b88ee887474a04028435d96ba1722010c5fd042a17ac10d84bf1b75007616a835d07e200741ec8021121a0e1411880e4804354c4ae9955511c900761f8835d05aa0f6420f801d2bba08c4479873f00420f642c1821511962d1447d91cf2532051c47f8cdd0b6a50ec4768b4b1b822154453806927ce190c79d402187b2086410a87212ba6232c45f83e1083a1da200ec35d07e2107c1ec821704364b9439095d3003a1cfc0bc83a3227e0eac1f08c0711d9007616a835d0e42574c1ec85830042003c00e8017040e53da20fc3d9070a06fc496841f03e61dea20fc3ef0766086410a821b2176249c20ec75305b50fc62fe85eb0e620b541ae821b07e226d41ec85b30e52224c486838501ca0f8c1a983f9213d0fc62fe85eb0e620b541f783d907e216842cf85b31d6a29d4028831b147a25441c2890524ea0f9460e43f187b217f42f5873105aa160c5a583f1070a107c20e820712a1107e1f083e3281622b220ed25f05a90fc61ec88930042003c00e821b002e241439483f129ee0d4c84c43f187b2224c00885fd0bd605ac0bc925111950d7616a89c507b20d744dc85b307e2224c488435d883a0fc448881bd06b90fc61ec8b4b07e110761ec85a106ba24441c2895d07c60d4c61083f1a4e6231a1aec3d9042a086c1f295310e8a23a446381ff02ba102a198c3df281a014216ac33105aa0d744aa83f5070a242439f821704360e9c0bc953111c10e1639f821704360fdc0c083a686bb0cc44e083ef05aa0f6410c821504360df41a9838500a2379484389a1076604541ae438586620fbc1a9837d05aa085410d841d070a24941d883f0883b0cc41f7835306fa270410c8215043626ac1d98a0f280a24221c2c9c10e6e0f8c19e89bd29e220243fd9155031623841aeca0f12110cc6948872102ce0b54198835d01520c445ed435daba623a2198c7730662059c46592910e420b5448883d90432085410d8e9716d2051c1f08f848663008400780a303f23222189d41900a10b561f7897907de261c16a9405279e251216ac3ef0042003c47b80a303f21dcc64442a188160574398416586620142054c219042a56049fe8050814f0b541508050814707e49c94075a8920a9a037d1eb0eb5008e1608f6a803f00440e781d302b645da00cc1c9104900461f794ab00320044054841d0672029c037842111ae23e493a8169116616244b3921110f2051c3a488ab070a25aa00cd4ab002202a420e8339014e0064471890b014625ea00cc011014e02a42dd8075169d004618981652956237c20e80a9297e1c84a708147014e0044011801f003254c41ec8f8507c20f8c8f694f686270594054841d0672238c2dd94ab0a99059622683fb0152107419c80a702ca229493a84ca82cb01bc210841f062614140b24313889a54c42ec4165814e0fec93a83130152029c1ae8b4502c911362268721098a029c29683d921b2029c26280a9083a215442e884b254e2044775952f266e051c02892110aae265a296c0a71662289c2c444c58152107419c80a72ba6132a226c0a9083a0ce42f0844d11b22cc4af884ca889b02a420e854b028e1784053839703f60d721cbcb3100e24d2a189c0a91dfe01ba053c0a9083a0ce447583ef014e262a054c5ff1c620e5c3b8852d084216c40dc94ab0d460fbc18980a9070a1312054c44d00de17fc36880a9267a035c3dd88512352075c0ed8171128d1eee86c91471375113603780110046007c00c88a911f2243c483914710ba20441e28d5529ed0c4e1f786a329560e5c3b885ff00a20c4c22687bb0152210406b88a1122623e448388f50b0616cc1ed8b7c914301441898f1f0e9111362ff897b1216113478f47bb872e1dc41f7805106260064011801f00225264a55852d084216c420e87bb11f2241c77883db0392541c407c753054d1eee1cb877107de014418980190046007c00894990e923bc429684210b6210740e4806b054e26ec3a983db2a0d1d2602883130032008c00f80112932262c4c1858300d6104c6bc8947267e0d1a262c4c513851a8e35192908a9b237447581151199113606b80a8866b0cd402843eb85fa0a9e153831785b20142189c317063a0c6c459430d9d6a171a16dc2db1da60142118c583040f0f8c65983531012203c401928915024d720e3cf010251014622683eb040e01444e5874913c2071c0358a14838f113402883eb1396153450a4051840e0c4caec830d228e214c8b8805103fe081c1f687751ea621ac6d0823080a3071c189820700a25764238830c8eab0f644494313838e0fac1038a8724ea0fb4a028a78838f0fac3aa8313038e1d244774313a95623c20e3c1c7040e0c4c186914710a645c4aed814702922b9a29cc423254a14e2189c1ff24e64e5447888ef06251d569398a54899b07fc508444d840e0fac2268749099a0c345438583119e52ac0f78a850f761722266c2070b7e11343a484cd020e1c7410383eb089a1d240a392d7150d1d2610381f3097e537495c830d028e14f443593dd11151336a21844c878b0f8c1e2444d889a081c2668ae70e922b641f6805107b2166c5ac84088e93)) (q (ReplayFast.packedGroup 6 0xc5614f831491f30a7cac148f5853e4722479c29f1e351abe14f86ae8aaf155c02848f1853e291a3ebc29f0fad1c4e38980508a7b0a7c29e48ef853e4fd2476c29f2b1d23ae14f94088c8f191c0284897853e524a416c29f28911ebe14f93f68d8b500402846ad853e44d2355c29f23851a9e14f91be86ab0a7c1aa46a1853e46ca296c52d00a11a7634e80508d371a6c02842d185a20142111c22300a11a5e14f91e0859f0b3c02842cb85960142166c2cd00a10a6e14d805085330a6402845f9853e17e2115c29f045515fe34b8050868b0d140284337866e01421a7c6a700a10a7614f829c85bb0b7402843438d560142112c22500a10c8e350805085a70b4c028431f8686014216cca7500a1089e3568050843f060441840f1aa6227c2046c3ef011a0f645fd408d811a0144078821f14ea23aa10fc0f117f6087c61b8a1f24fe2afa10fc0f1044e2fec10f933d01ca06f4a9a421f81e22934113808d00a22f2416c830521ca1d4c10f42d99cca1d8c72d422787ca2fea10fc2f105fa0b62078c08d00a22fec4de8b2324e60c7c55f821f07c203c4072873f016a060499a81dd233e30c41a787210ea6089c405840906220c8c17e823d014e46841d3434f937a02340288b23043e0f8493980f101ca06048cf81dd016a06fc53a875b184631bca088995105a158c2b58c8f09222f2a113d2a710962d7c61b421f97f602340288b23063e2afc0df821f01ca02d41fb8181186e3234637840303a229d440581470e42212c8a4421f9646087c6188bfb063e2afc2bf81511d55087e046805124e629345fd89bd097e2afc61b840310164a9c0ee80e502da2ef4966858f182d07760df892d0a5649cc39f80b507ee060463781d10d5a29d425386a30a8624ca0c9c601253503c61f18bfa811b03c45918bfb011a54c455f408d811a2fec0788897164502360468193084e2fec526831907be0a7c1a7821f044e3dd20c9cbfb01e22c8c526831907be29fc55f40f1811a2fec4de81bf03023e3c07883f3233e2afc52680f701fa0c641ed952f1016212c0c981470c0230c42bf9303180a30da0c9c08d1f1e06fc078871c811b023459181bf0f5e03945fd83db03ba2afc1f1808d16460a7c526831903260fe48569059069e0a14141826d04ee43846988fe31f3a31ac42741dd811a2c8c5fd938b283e1dd44ac82ed19ee419a046c08d17f654b455f408d81ca05c45fd89bd03ba30b4475808d0d8a2932475d05118451b1618c83db1e4902360ff80f525621b1427c8a07011a04aa0eec0e502e22fec1f388eb149a0c6406d81dd23522024a7448eb97f6225e50f8c36910f379402847758eea3e3c0b38775063e221c5ff80e50e6e12fc5fb807f112e4a248a38bfa8eeb0c7c3ba8afe863f283c0b38b23121a0c7c4f884cb163e2c9c96c8b2703fe2c8c1fd85b30e5223ac67580e50e6e488a475cb2703fe2b549878dd116150c7e59388eb063e2c7a475c16716464b9448683d90462238e40180e4863f059c591914710ba204442a884b063e20bc072431f884e2b5418f947c91c316eca6e48df87b62bd246ec2c105763dca46cc6391941235e6bd82bd1b0922fe45f82bb054632aa468c8d105760abc7fe48d19b860a8c6d748cf9a7e34141578cb6919b560c3ac48bf995a0abc67d4535917e233c15d82bd1c0a386429a8d7290d32524466950710d20a9474f85352041233e62982c71235233674d8d6b1235096e8fc825a917f541c43482bf1d8a43ac29a9104916719fc2824011802256f21ffc01107fd22b60088b368977004425d48ab80222cb2454c0111dad22960089390914300444ab487980224f0227ac01109e9200e0088ff28fa300444a747c580223c9a3ddc0110fa11ed600887b48f73004497541ef802207ba3bdc01127691da6008893e8e9300449ab416b802205aa363c01116511b1600892bc8d4b0044a1046a380224912331c0111705191e008958c832b00440ca4601802254a20bec01102f904f6008813c8bff004464545fd80224dd22f0c0110d8d176600893868b77004492a45a1802245022cfc01123a9153600891768a9700448ad452d80224562282c0110c0100960088024899b45c464944cb80221332161c2c30d890e5e87882c71c150b0e1cb82c3058e365a262d07f20be0b1c6e6444d963a04546194227844e01d2210d5952091107e16182c71b1d107616d82e50b810fc6231866285ab33141f8836b05a90fc667c8d6e87af3dbc1608dbc870f0e1c7d58d9f058e3f021c3c38705860b0470d43979f6a0b0470643859dc6191a1b4c2f502510cc662f85b085ab375482042a18d4a014200ec01d07de261c00e83ef05420b5410a833106d223dc1c283b31dcd0da610a821b00d63cca198c01d07de0a8446a82d5042a086c198838511ee01ac0b49275037a102c4588147072e22ac3dc896312d2035c06d916d12d90cc639083ef003a0a8446a82d50b06086410d8945076655741a9900d111a1fec8ec83bd210d0a8650783ef003a23dc16a806b05420cc4972872912e50a862fe82150bd6086c1504331842a086c03592e512e60f5c44540218b0a24aa00ec02107b2061c00e83ef0ee201b43e2402186d217f410a85eb0436008448888e903e612fc5dc4021803a1dc41f7821b06624aec01088d10766515a010c01d06621dc4010433185aa) (q (ReplayFast.packedGroup 6 0xa724e4c33d066e0e1c3eb875a92ab2f8c06d8af6914b082c4124387870e1c0c4aa88a5066d268e71b8be6914b229487c4955866e1c06385870105850e1e19b83870e160b0a452cfbb0582384a451ca811ee11ce617182da8c232ad47c8456d801608aa289c5130ada0acc16390148adb36bc1588b4c8a2740646f382af216913066388b0107d22eda229c2e505b50d1e6858dc520c2417c723861120b50cfe82d8d0b20be239c7e442b5856a0adc15d82c118b507f64fd8acb01b62d5207bd53100ff07f41f789cf067e1dc4028831b13ba1dcc4ec807f1392082c96d89cd267a1ac43648347122235e203fc1fd07de273c19f877100a20c6c4ee877313b2160c45181bf07f2172442a884b01ee1c843a9955d139a1cfc9c0807f12f6210431480a681ef07a41fc875b0d060d1c358876f241615b439c873d01ee16c44529426867f0fbc4e781fd07be268a0fec95513b227742c1833f0e4207f439f8513139907f60fe89c907de0cfc390895513b201fc49f89d71176222a0fec33f0e420fbc4e795d313b901fe4ee89d9114606fc0fe83f913aa1dbc35887f521b214bc39685b110a221544eb849d2612212ca69807e867f0fbc4e7895513b2228c4ee85830eb60b64341869b0686274c2d085b52876214442991a9261220a45c586b10da2275424f940f26c24dbc26080af006a157422980cb249e0cfa5c5c76f267a0fe44e69295139125562df89550ee627241898b90970714ac2989572926f24dc6264b7387522dcc47682d096e70ea45b9875b16fb0594af44b73965a0ea2116cb730a5608b4315832c96e708b4a28852b05b21c8a56cc16523ed17de01a84b90bee31a23e8c6fb0819158e14c82a6845b16b40e882150a5e14ac2b58563008608b424b92ef0c3e1a5c39887d10eb50a8e01b8ad918960a8c6244ad9855e0a9463f4ab5956a0abc56c42a996e63d9c16082a8856b0ad415b4b7783a216b448142d585aa33145bb82a520a92dde16a8dea96eb2b0c1608e2c96e720cc15782a896cf2d9c15582af1d192d9e74f82c11d092d7e6b682a5057640825aecd6d054636d255dcdb9157637ca154c8331b660aa46c942b598920ad462248dd96ba23748024b5d9b86377c15a8d8e912b1b6487a486fa04621bc82e43d7912a0f5c15782a91b392d66134830a96af29ac1f48a52969f3ce4aac4ab5956a377a5a6d0b50566377a59bc1d3165b1ebc3ad4b298c4a2c8e571822a961f19ec4884ae79e7a3bbc4738f4095cb3bf479682a91dbd2b8e02181d295bf15942b4806695bb38341579038957f074c0e7803d0a9926964d28ac2908f1894021822a883f107c8044023908e008c1578abe95b33d8c6d782c120292b1628f82c29587356c6ab82a91ac12afe1548d9895770a8c6e6441f883e379c1608f96956b36bc1548d8e8047008c6dc46f19aca1bc2557d0671e0a374a03ac07515092a7e17b80a6950f19ec7634685a4762a120f6c02f0d0903b607681ec87ff07d41ff48b3843222ca4a2c0fb12892a169fe82d2950715340e7483d84361c6c282482b8a9a16c2237c83d08de20f44158839261210942db916f02124eaa2e0cd191d2d0b762e082dc95034ff438082da94f3010c3f084d294eb0a9c47693fc869f0d3c2694a65899e1a9c7694a55840a57d2526ce552099291e25e822e947b088c16e4a27897a486a50aca151e060aec8054a159e063c1c1608ed494270a843884a1191f20b3a506ce0d057a372a503c22709a5281602787d3157122ce31988b2840f0f6410349ed85fa04ba4a9c05312a527867968d8105823b7a4edd0391b6e12e481949cb9f6211ac67649c587620ecc0d1828e938711742a649c1a8f644c24decae3226d248e01a89229377047410549b98e7e0e9a4dad4c50a4926ae7868d81021638a20e5c1bf283e07cc07e80f70395265e0d5820a932b0fe44bd498b847a0cec185444d889a1dda4c1c0990d8d25ee0df86a712f316c42b7856d12e7204c8cf41cb8b76072a4b6c585249925aeaaa89d692cf05849b944bd994612f40848dca92bb19fc14e4957867608aa4a8cdd71e221b6ca5b48e5894a16c23dec2fb09e91a16304846b0d090fb69248f4c80a31ef41f783ed14ca49cc4aa88e511760142472c7bd06861ef44a883ed14ca255404683ef153e255c557889d10ba20440df88e5196603941fc8749030202d42978c6e80a31ef41f68a6512aa02344ab8aaf113a215442588e50eb62b0c39085831116557455d805101c9255e3de83ed14ca25540469273037e239416c81d1044e1c840a3888b157624b449f816102b2150c25284a70b4224cc3bd87aa92ab1dcc18989ec8f7b0fb453288c1011a0fb45329443153e254493989db15860c642c187bc92a30fbc1ec8a9e929f0f644e343ed87da0394a028ac287db0fb44a78ac3267a4f3c36886b1011a2ad43c3813113b5253e561806b279e02324a3c3dd000d2336296875a8e1b067404380930b3d07765f4870d17fd01460ee8050853f0a7c4664075853e01d24a2cbe500a124fe864805092770a7c6be49399ad2014225dc4bb00a124ae7008050924b3a9c02846bd8d7a014248dcdcf00a12286450805092270a7ca484911853e343a156c29f0559025e14f8096921f0a7c78b47d18fa201423ddc7bb00a1242e5878050920f0a7c62749059b5a0142481c29f2431) (ReplayFast.packedGroup 6 0xd361a68df5024634e4014906104aa194473182dd0d6603843cb898d08c62f2437b47978f221e746cd434d8d6619441a6812c8c37186c41e432b97f60caa359cf3121f61e5c3598d388f2f41843288e630bbe1f643ca87d50f3a095c0838df505ba00a405792b71a96118c87591dd019b12c406646518f2e43ca222d34103a504c6319915f0eb503865d18311088a04c432880e0888b111487581311a722f9488390fb0e161bcc830910300be398c3cbc11d1e61111622290f28ca32ad415344459796145c88391dd17d104c619b813107f7048c798413182621c441a6cd8305b904c65e080e197963fac2228d3901c243ac20b833721f6418412b862f069a1b4c08382dd0d563f4460240e19fd6111469c879717a243ec2228d3920c203847318117023627b415340e18c12111469c86d3020e014c2ef8d8d0ca21f641fd87a721e6048c6fa813101c11e5e5738feb088a360c69c4603a0220cac00292f90fdd1116222825504b2418450290fa888b0d345e58603088a118c3cb90eb23ba43cc8838be98e160b72573d1070e0e0b723cbc6d3020e07b460b90fa8c0700bc0168ae6888b013c1a686d3020e01e43cb8849088a43ec0f6860315cf43ac8fb8fa4888b1114502c707220d11160839061140a2fa21a6c34d05ba1b4c0838445180e34e460b90fb15ce099c5fd8fea982f43cc5f2c705220d2b9e6038d39069a0a9c8308bcb0c860a4c17a8e63025a145c88391dd15ce2f92603cf310d67048c8794445869a37d483086d3088a34e413482811fd643ec3598c059cc6045c79844459bea08941a68a3d1796041c85a827f04ce43ec7f58445188d2fee87d81ed28a243aa5f4d1030dda441a222c46308d611148754be5a1d6017c8814bd182423cc25e5c51121e52ee612a8bb8979309fc85a4bc185ee0a9a5dcc2f51fd52ea617b8fea974f015408b9196974b1ebc3a9919a8d6f007428246078d6e181a5d1c33720c10e1e1c382dc97430a740058696973f049ca1645298b4215da1dac3b50a523784671452984be14a25cecd291a4612e46574b9b8322488a5ccc1a904fa0ee243bc27d10ed0cf62d0833c938302bc4dec033138107c60df81f0883316cc2bc89bc83e310640f84b978d4e51442684b9580860302487c2dd121e2b76102816715c62abe97881d28fbb1f7455747898576385a158c78915ba0b1c1588db697273504886846b221d2e4635385b0971b1cb43978504971704a474a4b7d8e0a148a5afd06121f61b648814abb9576354c6c44b5d847e2d7246bc8d71e623c3c15d8d8491af2d7c16388d696bf3c1c15f8d7e96bb521414949ed93da1c425aac03f0fc12d3614c860095cf1bcc60f4ab585ea04b22c2ce0d1c161b5470745458b0a1512524ca49217d080e0ff82028ed305e4295815d06724afc2c8876929524b4c1d581af00b63c524e2c585040d18364e2860c95030ecc420938086d30b7c1b44a7585062752516c02f08d608e602787d30471285e7da86d51f6d1ef617e87bc81c302bc070432d8a560cb24fdc3f9193927168e8800293071c1c14290c286af2b04558806b14b9018605d806106ad22361fb888c92cb16843b747c38ede1f0ca59492b806a183c25c91d291b309ac46c488d830226e240fc3ef2b891f763ee8e1b057a37ea3eec2bf0576441a35bc6b71d5e0db47c546b786c60d8474844ad86220b7224dc27f11e911b60e184ad1259107616d82a70f5e2df219ec6b70ecd068e0be89b88333068c0cc827702ca0cf41d993cd267a1d4c20e433d8346066413b8165003a067c0ae8e7b034e24443ee41a78c421d4c3dc85a1269906660d183b90762066439f83f52a2a069a0d1c1a32bd20ee41d88199279a4cf41fa8753014e0bdc0d3d1eb1371068e0d38753054e069c3a9849b03460be417e933d193a0ecc0ae8731255a186c4e241a3834e1d4c0d1827f05b9068e00e81a70ea6126c3b881a30766200c16e83f5003a1ebc02191a1067a26e20d1c49b003a068c0cc819f02ba05540ad828f0f5e545ca8689830b762594a82881f1256486c2368ae68937277416e430786161d8c18341a7803a4f341d9819f034e06643ac815d02b6198c3108e7b0e621ee42d0852f07c21d9c2bb86b714ea089ca8b85bb09362234af745f18e5e1cb42f8850493bb099caf449d982fa0e9a4eac3372185274e81582ab1bf126c673d8ec70eb120ce00292f485530aa44194965803a056c0aa89650b76019ca82888d268250e24b5c2150432029a446c01508ba11d428f47dd994e0592051c9d313ca285c51780a30fba28bc0c587fb111a28ac2c18737136225ac3a349d3945e285c0518a0f0fbb0e0c3b8940526662792051ca1702ce028c03f47c580d649640a44203840628ba2d4c8ab2ac20092051d2910e4216a40a380a3262627922d4d2910e424f6a1c1ca2d00fe162c51587c5142e05b439b92fd13ae16a40a392312862288c953838310aa50ec51245a9945601fc39b923114460e0c8e785a914491f165158a2d0e7e1f1403f88b124a2275c5a28a2328521a8c0e184a712591f165158a2d00fe289444e8855254e49444eb852b168a288c2c787c513ca06fc1fb933d030231ba3e2c8b10fba051c3e2420383e6080c4f2806b1455273e3a982dc93931dcc3ac456396be2d7219ec56302f90cde19e8337070e20b44e449cd8bca)))) (q (q (ReplayFast.packedGroup 6 0x15343e18144805336941598fc4800327241f78f31009600048818029049e00c44f286c303e60e0c5174031849e04648308031220e0004881802906361b0c3ba90b50eb6066438e424f8002440c12790e302320bec153424f80520754105811920c200c4025800122060954361824e84ab00a4025837d07ce028a127c31516660c6c2a941198062441c0258001220600a44ea82ef21c604640ea820b07d20f9459941198002440c01482f11cc60b9481382eb1fd62754126804b197218bc87d8983216900c601891070002440c01490f30de62dea066c6f3282101f605780530dd6177a018c04b0002440c25880cd08c604646fa80030f3e1f343c28793049e09547d2807d006234e42a4842d1cc60c0c7f54031805210bc7f5862f26d600a4018407d842a118c025818700fa34e40ce803f0112167a127c4b1009637d4001879b0f4a1e7c3c281190002440c0148257041609d483082ef049e0bc417590e31cc63fac029862f07d208ea13ac261069a34e212bcdf5005207540f9824f20c20b7413082571a7210bc7f5424f8096000488182e505e20bac8138e631fd602c44c84119a1f603343ad811903a2066485a4119a4d6120c4c940cda20e00048818029019a093408c893323ee114c16e41198dea1bcc16e91f7069d033608c9061049e12c40258001220637d4001879f0f361f3412a8fa505d60b2c7f5902710c6033212ac0332759093e0009103220e046483086f5026243ea08cd1070002440c08c90fb0dda04c208cc3110232398c00083eb2205046618884b1009600048818df5054e000c3cf87850bbe2ea2025c04b0002440c1f5804b20c2398c0858df480970fbc0009103019a37d40848f311a72046413c804b216904660008453220503361788e62809706a41dc4001800243ca018c411216900060009061006234e408c90b5006234e4000906100960334358824f04fe099c5af8feb157247e43f5832a849f3cc4a91804b00520fbc79886b113fe093c10580b5076d093e02580291e6207cc13a89de8233043c6fa40e185ea0a9a018c001054e0004830804b019a00c46fa81191fd618c485a824f1cc6513408580af0faa1e74070424f8052015412a4119819a37d401f800120c2012c358802904d2556c3498463090a43ec5af90eb0c1251bc42487f3135e0bd47314031819a00c413e90b480634e5c0664001819a0004165802907de00c44ea4001819a409c000803184ee42d2000c3ef0ce200a44ea8df501620a5c3f187e50f0a1e8408c8d39000246dc79883ef0052441c08c8d390ce227546fa80b1052e1f9c40385cf0e1611fc29090fb09aa18b435d4001809600a40008031006a50f476290eb1fd612144fc40e181c2033208cc671005227546fa80b1052e1f943d081191fd60ba46cd8e628233012c48e80b11be9012e0258f3081c3032c00180350962424c875404b823243cc19b824d0052046412783ef13aa038473180cd0596409c8e387e30f0a00fc10a86b106fe012c02c8feb0c6208ec1be8387075e42d21c3c167011210f21bfc54d0aa1093e08c80cd049e0dfc165902686ff04640708e63049e34e46fa91c70fca1e846cd424f849a00a411a4119a16a033408c8d3910ee03340708e6320c237d408581191a72093c35880290c3e43ec5af8ffb1fd6016412ac4111e61093e126939682334184153824d019a098412a90b521f63fac30f863905e617e412680cd042a1ac414d850502320e242804119993a4e22070c1191a7203848308bb9054d03860668119049a038485a824f0c3e0cdc330424f805203341f789d51a720ba47f5804f049e37d42f782e305da409c871867101620a5c3f1878504760df41bf90951cfa0302070c1191a7243ec12c80e0823303341268029007e55bc08c90b4869b06a485a424f8c6203861748fea819b12b483087391cc63e946fa82dd05b643cc06680e11a721c240268109006602bc01482df1fd609444a9946709aa1f643ca807908c6147c25880a481c30b7412780cd85b60b747d290fb019a094c07040cd819a43ac87d8df505b60b741a68d3908d64adc3c791f928ce03821a6c2db05ba0b7c7d290fb1bea00cc16e80291fd6519c3ea87cb275a0fbc53a90b4819b43ec16e8029216a033469c8485050626dc79840cd9f4a0b74014825f019a1e3c3c891f90f96519c62a8feb04da08d61f789d4819b3e9412f8df502120134019807908c600a405782351fd6519c4a987d509aa1f2c3ce8c55070e0334562423585b60b7c16e40e388c64d02070c2df1fd500a6014872521e500a616e9061046a3fac014825504ae34e46c190fa805319447318053069a440ca3387d50fb21e743ca87a721e60fec69c90f30ca2398c07081071bea04a40578029256e548c071846309aa033428d42358ca2398c83080e1020e37d405786f70fde08d43598b5b227a43ec3c18d390f1a07fc7984783805211ac87591dd0d5612c480842358dee1fbc3598651069a2acc23182a71bea398c07090f30a1614541fd8b61017e2e2c0468d390b6a4adc2e387910f2e21540fa81ff102e1aac9538ad500a243ac3c187d7046a44123f7cdf50ca2398c1a680e116be43cc135913d08c6123c69c88f50f2e4ada37bd06101c243cc1fd8d3904c2236487d46b384ce42d21a6c34d17823faa1a6cf310d660b741a6849b2169) (q (ReplayFast.packedGroup 6 0x2b2c19d886b06a61ca435f909920861d8c7f041f580fa03fc575927301aa07d4036807d01fe2bac50c8325141e20ec545420b877e0f0450041f580fa03fc4608aea81ff01f406a80ff03ea2864105806d1c9e2efa105c3ef00fa03fc0fa8a1924ea2efa0fac0ff01aa0f9c10592db03ea2aa451d899903fe132c60a94c7271d082e036816701fe07540fa806d093a01fa07fc0d5064a4e9c07f80d500fa2a2c0b3806d0dea2efa07fd4e701a901f606a93cf00da137407f807d161a07f61f2896c80fb01f49e784dd00da03540fe86f513cd07f606a953101ff01f49e784dd041607f426c407da79e137406a806d07ea01f458683e512da0d2c554407d87de4f3c03684dd01aa49d486c885d102201f418d88df081101f61f793cf00da035493a84dd1aaa0ffc99e86b1236257ac565823d21b2217440880ff14b623ec08386d324a20f64583840910061d6c16c86831606146c36e85fb1fce01f46f8434b8dd614ea0fec4dd03fa2c341a58a3a83fb137406a806d0b0607f44f383250b92215c44286d3084e4cf4334926e83fb137403686d300d6109c6aa866703fa148c3258f4089b30fbc0368a5b155249d44e8834b81b61c92105c3ef09ba01b41a584d914b61bb41f784dd0da6082c39c44d989ba035403684d90eda1e0c4f386f516191e0e036806b147626643c18c150a5616440ae92e50be2057c34f94a911ca270c4b847838e7e01b42d989610e491db626c86d30e7338a46aa852289b307fc3758e2481ff07fc083806d0dee451c07f872910aa212c429917126f6488441f8aca86970fbc26e806d09b20d2c52d89d10ddb49d4554434b80da0d2c3768739116a279c8a3806b0ed2275a39cc34b0dda21448d480d503b6279a376c3ef00da49d40ff86ed03a50d2e06a806d0696451c42891a903b603fa1a5c73f182a14ac2c8815d06724b946aa8843069607fc22246f793ce23ec2658b0689b301b437b883710ba17242e3854f0b3a1364392cd5507fd1bde3e380d503b6137458680d500da1bd62c1835c8ddb051c0ae92d7160d1b0e1f0840689bb216406b8f8f0b8a06fc03686d313fa0ffc29186c313a244ec42893090dd6324426e933c8d87035419286d30b8a27f4291885907ee210436190688dd70f6406a46c185e20bf436046c381aa0c9436985c513fa148c42c873f267a204c17886c1a0060ef482e449d94aa2a8a0fad53101ab035496886c081ab0fbc5f083ef0d861b040fa80d50dd6148c1ff806d03e62a5489d8851261206fc4b186ed1756216499e80d70d6217ec26d8bd7093a16c42978f8d0d9a152a376c3ef01aa01b436081f3152a44ec42a92a703ea22ec46446eba1561b02361d3430d830fbc3608a2315ea03540368be10b06104c5d5933d1aaa1ac43c383fe8d830fbc57a80d500da49d45f046a9834e2b7454240d587de03545eb88c115ea059c54a81c517c10356354877301a91aa61f788c115ea295451194e517be258c1ff86b3063a27243b986830d521a642d087670eda1ac463e46b38ee60c4a07fcb0d12b228ea07cd41f01fe537407c85ba80db30641f786c116122f7435983ef17ba28dc1ec83ef0d822c245ee81bd07ca2e145dd806d1aaa023496583fe8d830fbc9398a3717ba06fc1ec86c10ee2023450781e9064a148c8588a8120b91b061f78bdd07b24cd477a926917751ace1f79275143e2a9a1ffcc0f07de0ffc6058167154a1b045828bd90d6628cc08a8c0129ca539c60646c187fe230460546b387fe302c52a8c01181e04544608b0487ff263c3598b05181e1b0455286c307fe494460446c387de303c5ec8583131e28cc3618c0903de30341aec3d906b91b0e3608aa524a2303a360cc0f0d662c1425f94dd25b23022359c3ef17b20f947138c0e8d2711ac6f9468d9a6612e46584655807e0b72328d14d20cd170600685c08aaf0a6454244f5837e13d22a9c2f7052515466fd9525021e34fa29dc1ff1e51147e29d89f70a3e49cc563451f87de147c29d89f7167e49d45a1453b8a7603942ab83ef1672041c18c89d507de2ce41d883df209114ee1f7851f167e2d0c59c858306ba0fbc1ec8b388a3f147c4608ac68a3f147c59e85bf022a2d0a28fcb4311822b1ca7280e514aa27dc0b38a6b0d824f1c59d43af87de0eba1fdc2bf058e0b7428b91dd20ce1c1446b8347824604741a343b787f60edc000450d82ee47ca280c127104913160df81d0896b12d44e7919a896b12d4477800b053e12d43a98b96896b203c6a244ad842a0864195447f832e0742229c51b0b5e26d42784195832e056ca8b8194887b431c86884b91bc510be0ad8155128a22acab085ba885b1aac59494388823000434383870db60cfa1fdc3fb1c4637c21fdc2c714190ede83b82bb1c190e263ad87af03a10e1e6f982bf09890dfe3ba83e901c90d9e56189a5055e2dd21a7c4a709690d363fa896486570fbc542832b104a221a195c34f06560d34443434f8656007416d8699034e3b9c0cf81d103820d64525434d87661842195c88706560cec1a681ff10490d361dc86108657221c4ea83f510824f3c213850d11490c5618a83671d7d0c5618a8e8f06c63e2218ac36d1d5909d67c9836d2161095e30582530ca9095670482af2069093e81f82af1c2d068e2c88a90828b0fd40d141198cd618c429d868c8097014c3d64031804a) (ReplayFast.packedGroup 6 0x3dc10a80f102b650d457189d7040625a40e885af03d2034411383db000e082e3a98729217107a607b8569019a01fc10a80f1286a275c2be8ae30406028c0ba8179147e01ac10389e281e305dc2a6847f039d033610580f10146198c3b881e9019a42ac29040cd819a061c1a783b321610d3e06680f1030e0ecc80b83bd07f242f2066c1e901e206fc051866307ee060442c80b518de0bf40668036867f1dec2d08c6f0edd0c6e0b283b8806f00dc64c83bd1921082e0f480f1037e42ac1fc80bf12f107a607881bf03d2082c19588c704730fe417182e52415082e0f482d901e206fc0e884ad008618a4196834f11ca168410587bd27c1082e07881bf03d2074416c8227083907a605186630ee207a404680f1037e03dc92889d7125a1a9c195853d03a107a60c380f70146198c3b8838307b603c40df831b0416321c8248235172209341fc832b03d209e413d826528a2347c8598fd5145a42ba105c18701ee028c331877107060c6c10583db096203c41d9823907720fdc4bd832b130a126ca288267067d08e6078823504ee2654195420ba5a203c607b81870146198c3b883830b16496c10580f12a9227bc3b383db06363c74a4b8f0713ae08d44c3826d050a09dc5a2824d080a33647768f2f1db60df401682388ecf089c16c81d328721c840a385430ecd082e05186630ee2061c07b8383041654c44f4420b814603dc3318a3f030e496c3b883830b1607f445383e313c635544f585211e5a315c10548a7814603dc3318a3f030e227442e88110ee245741c140a381ee16fc46080a3114e12b408a88b88cc7061c33183d921760ecc99a925b1e69198e07b88b10cc60e0a008d3d92a2e00442ff40a381460d22463c22705b920de045806c901b051caf0806c8ecf222c4eb445588aa01b22fdc37321ed1016a798f6087bf01aca4b89df064227c218bc29b062d0d562c9806c81470d541fa80a286ab059c3b983f507660f6485d41eb93921a0c94887210ee6464c2038733101a1d9c44286b10dbd03de07b89f3118207aa07bc83703d6059c07b41eb918e07ac3318a5083d720dc2fd83df080a07ac03f8837144217ec18d8a4f1332353a0f5c8370bf60c6c202807f149e0f6c53f89f3037e4cf41fb88590d620bf417881eb20b231fc7ff8a41165e0f341958a4520860d548d88a690eb517ee527840500fe20dc4cb899b13e6216406b933d0d620fdc0c081bf149e27f41818a45137217ec52089a3844e01bc0e8499b880a01fca9888369333051c38e4405949e266442891a9080a283c4f98a21252a20da202cf8f13e6293c4cc885d102220dc1f2840493332cc48a38998880b1b4c4cd8837080a0f6441b499b94a220dc1908427140526664eb806d113a4c9c5204997938a28824c8c2fd05e22a124c7c775000d24de116893693130cdc2cac3eb0e210fbe1f78594930f0fbc53a498587de2e62101c3ef040513061f784c083330fbc0cc48a587de22924aac3ef12a90e0e1f7838293070fbc4d140a387de028a4bfc3ef137507761f781dc92d30fbc4cb496387de2d424acc3ef1335254e1f78b86929f0fbc518471d87de1c72499c3ef25d907161f781c487630fbc1d8491987de25fa47dc3ef131123de1f7898491630fbc45848df87de23da46ac3ef123123261f7898691770fbc46a48b587de2f8a443c3ef15ed218e1f78bea907f0fbc5d6483d87de2f9a41dc3ef12d120de1f78a2e901f0fbc515480187de28923ffc3ef17e51fce1f78bec8fdf0fbc5f847eb87de2a623e3c3ef16911f0e1f78af88f830fbc5d747b187de2fba3d6c3ef15351e9e1f78bb08f4b0fbc5fa479787de2fe23c9c3ef15911e361f78a968f0f0fbc550478387de2a723b6c3ef15111ce61f78a6c87730fbc1dc472587de2c0237bc3ef15f91bb61f78afe8dd70fbc57446bf87de2bea334c3ef14b117161f78bb68a770fbc5ff44dd87de2ff226dc3ef17ed13661f7805700c605dc3d843b387de0eca24ec6010b3d1006a2882dc87ff5144542422d8a5608b48ed43c18382346204dc09b00d903ce3c583770daa03ca1dfc49500d90d4e04f806c86970bd45424349a52227243b986210f7108a6a7f8f0883f30a6c5c641efa6e201b20f5c22906922272032cd351a820eec03241e987c642b206ac01d03dd01f682c876320cd01b60fa834b00fa2c2c0368a0f00a101b603e834b1616230406a807d03d203944e2806c83d301f41a58b0b037e07ac7c7885903f20d4c5d3873f07ee1dbc2e28a3903d20bc42919069176a486a1a9c73f00fa03541a58b0b037e07ac0fc83f70ede1ac40368f8f00a2216406b85c503d244ec1ff852310a21b0498483fd09b63244980434b80fa07d406a834b02ce306c028927d0f821ffc1a9818b01c90d4e9e7834b80fa07d460d80d500da01f40fa83e500d60f64a0290971e5107d600e866281ff06fcaa8854480fb03fc03e88c100d901f607f807d01aa07d41a58325141e27144e8434b81aa03fc03e81f507c60f641a984011842202c51d89c500fe212c25f8b6e81ff03540fa83e301fe0d2c0368e2716190d2e06a807d01fe279c0fa83e302ce296c5868bc5078901f61f781f500fa03541a5806d02ce08141d9886b129d0d2e93980d503ea03fc1a589c514b50d2e06a83d901fe49cc08386f703fe01f4586858301aa07d41f180071002))) (q (ReplayFast.packedGroup 6 0x92c0008453053e03dc46b805f054b0b7424d8d1680bf00041c382a7020e04741a382bf086637bc6b08da500be0bdc6fb40f78546092c16e82a700020a9447a80f705ee1042152c2a304960b74152827f04ce1042152c24b00021a1c14f850b054e0a8c152855301ed0a9616e82a70c3e1ab434b800b253a1ddc29a8e7b05390a8e200824b856e2a14202824b293a092c03682b7081e2aec0e683ab08d60a92125c2b7080a2a1431282a3053e142c28b80971d8e23ac003875323d2102c09481c904960c2c4c5826705a9092e202829f0a160adc542851708161894483809704560024185933d0495102e15b840508160a7a207c405056e0a7c20584050df6001c15b8a8511b20c1a205c11d1de10a9665882a519fd101615b886e875737bc1529020856f0adc1b5c6250cf62e8215bc2b712050c666208902853f01fc26b865100fe0f7c14f8513080a132426b8509081e146425a840b150a3bc44a4862524da078492d81c9055a21a418c8ea306d6410c2fc86a10756412218cc319063a136a16ad59105a914662e79527021e35fa289c29f09fb12d43ad429f80fe103c27e82a701720b741ef85130bca17d414f83890eb62cdc0f085cf24b60ab4398451380fe103c27e84ad054d13f603f840f09fa102c54244fd80fe135c27e850998fe043c62544fd80fe0f7c31284d70a1213f476385130ea647a428c807f1b8a03248c188f303921c8c43487768a3301fc18c831d021e35fc2e781dc8a2714246a244fd89ae13f41ef450980fe0f7c26b840d09fb1bfc32844d7881e342c6588453054a00042058cfe895b02e414e440589921bec37f840488ff1424036447382ce0142230d4a100d91016284909b00d90ffe36a8d3b1fda4cac87640f781ee418c36d90fc87d7334c23041ed99b23cbc2358f2a839b342c0e6905e8233181434440d587d61bfc00086f30e161b4c16e840501aa01fc1ff811903da417c831866b0c0a1dfc42741ed821e37cc6fb86050cd611ca08cc6d31a1634dc69d86050c5e19ac0f680470232246c231946f09fa219208cc6050da612c408c41ed9a761814346811881ab1b4c08385110a2e477403680d501e207b46858cb11a661a3401a860283db013c100905f03da416a100c201287910ce6f781ed1be510161f586ff0e160b7400086f3070e1014036845308d610cc28883fb23ba37ba229cd0b057e32c2219c07f0e161bfc000838708d610cc08784011bdd10ce200905a880b00041c386050da6118c28b807f08020ffc317865310ca219c8fc884d109e342c6998cb1135234ea1ffccf51f92043c6d243eb81a20cdc20283eb07fe04b42ca840b817223e21f5c337080a04b450986e707d5101619b807f07bf34d426b905c87b741bc8ed82dc870717842784381825e26ac03f42b985f22a120bdc17b00fd015e0e9805715c608c6af491ff0eb506960548129038e22ac03f852118c1015e0e7823105ba0d0c542867b0152015c09481a38b42204a094c1290701015e0e7823105ba0d0c542867b118e1b142d682b90152074c01e854d00aa015c02d85a10dfa06945579217034604bc89184528573073c11882b905ba0e0c1a181cf03a600f416e81c102ce2abc644858d235e089c4e789b325150e0e0e7823105722a140b388c103a60da41c183db0266534428c83b90cce3bec1da896287b72a1403f8a0905fa077a1c1c6bd05f20e021b4c36905ea0e06504807e869f0ee449342b983a62b8caf491fd15c6059c31594bf155d08c60e181d312762b8c423822b139a0a9a105c62f04a648fa101c6f90c322a1a0f4c25118c50736235905a81ef1b5c36a905e81e334ec876846b21f9035667a8fe508d63fa2068c49512de01b2066c51700d9028e235806c80ff034407880cd00fe028c00e81e901aa203c101880129e607344eb8953116e01b206ac0cd00fe07a4a6e80d1014603dc1ec8a3f0b06082c4eb852b01aa0ce4a7992e50b2201ac390820713e2278c59a815f29520ae434f847b0ff9082e07b80a301a2033403f81e929ba0f6451f8583003a03c42d9889313d24efc03681cd040e278caf081f507bd07360e69113070215320f4c0cd00fe283c05180f7019a01fc0ae89d7028e034496b8a3e81a3033403f80a301ee07a410181f301a2051c0ae89d70e524b5cae989ee81a307a42d180cd00fe028c42180d1065608c40a08591041508c60f480d1019a01fc10180f703e6028c1ec82d9118e1c8418895d30812166c4f7420b865607440e085af108612b40a08b7712ba24ec4b38a650b522e7a068c84304160744066807f03d2080c07b83d9000e16bc06882ad028251444eb8c6d13261ca42fc875304ee2522068c0cd00fe07a410180f703e6028c1ec822705b2034439095652ba60eac4f7823113c5082e42180cd00fe12b407881d10b5e082c11382d909a20344ab2854d010e31dc4ad91868417033403f81e9040603dc1ec90bb055a05044eb820b0a250ae6066807f03e6028c15c41e9819a01fc0788175895a007ca798175039e089c16c85ad0b5e50e40e984cf1cf64d042198477090214a20bac0130012050419587e111de1d6a0a0c8f9053a39ec3ad40f1819a01fc00e80f102ea056c0bc814103d2102a0bac1e9019a01fc0ba81790aea15cc2b780a3032e25a40a08ea883d3033403f81750aea15cc2b785690146) (q (ReplayFast.packedGroup 6 0x1ee0178119003200a402f82e305d2264417683d7055201ec08f807f046a032404b82ab03c2408447388d3050a184204bc24d01863d3c4578f9f1eca3d5c20d8671009e18c4a3a87d50f0204d41e68f87012e211438b835e812f184c68c8fa880f700a402f82e328d500be02f802f1ac20ba402f802f1ac20b8c6d880191bde00a46c88617041a106c08c88af1b4a013c12880971be611ac31782f11bee51d447e86710faa1f643ed8817108a1e54424890100f6095c39a94ee812f017c0178d61012e07b411a4097823e37c2017c0191bde046402f802f020e08d404b806d08d607b46f9409780be00bc083823508c6025c0f6c2851bbd025e02f802f020e08d408c8df3012e20548fc884f1b4a09b46ef40978046017c08c80190052092c6f78d91005e041c11a8df303da37e4310829f01ae3a2c25895991d8e025c33c82be83db09346ef826d1b4a50cc3ea87db102e2124480872904ad00be02f807f04b201fc06b812b0032034403f805f03fe207c6ef402380520b0c014811900be008c15282db00fe042417186f0804707b400c8029000200bc08c88af00be008c2318265020e047c378804d1b220b6c00082df05ca369415182510fa651d2132cd9105b6000411a824d04e20b941718da505461bc41b983d128e9008e12580230032248412c805e804707b4125805f0046145419d8666804700a416d802300bd09660938d7e83db00a470a811900320004017846b05b6017c16f83aa805f37bc1628f9e8053006402f802f00520d1a017c05f03da08d413b8dde8053017c188821d00521a0c0f682c90fd2220408c82651b4a013c00c8def005e041c08f8d61068237cc219846b04b201e43c791f928ce1b7a1a0c05f024e09ec59441ed80be046413281ed11e2006402f80d1068208d413b8fd5216601fc06488e7215d0d06083811f1cba39846a58e3a83db0464132801900be042403f834106ce034409381ed1dda04246238a1c83db017c03f801903da03421b3c8f100bd0d06014805f06330cec1a0402984ca046400c805f000200a418c80d107560fec0f6836687f7046413280190632017c000802901a20eac6f781ed070d0eae1d58def1fca43a41c38107188d0eae1b38107024e0eac7978d4b1dd90eae6f9932b1b490d9e11a82e505c60d9c6fb8d611be6369436a837286cf0b8c03f836702124cac71d438780fe04241718e5c83db049c0f6436780fe04241718e608633017c18c87090e0e43e218cc02900be09ec170861f042a0ace104959f069900a602f802904f608d430f82b1024e2c8a014c01900020acc132802902324cac1c342b39bde0acc810426580be099416f823506320d9c093901a870f40941598df286cf017c00c834791e2034218cc05f04ca20b208cc3190232253400c805f11e20d9a18cc119129a017c11a82771a3d046618c8cb10032017c000868d05be33d41c38d3707560934172834707fe34ec3ea866b109a04621b3c36701a10eae02f8019196200041c380d106ce08d21c3c05f058a339413d82351a6a0d9e0938cd8868f0b8ca198cc2804701fc171868f03d2173c6fd40198032008ca2882da8047017c011823500fe006400082df05ca0b8c1a38367021237dc6d283730daa37cc13d8285083d0dce126804a86cf0064a2886f0868f00640008cb1058a5144672402380be0cdc01142a5824e0e12151cdf7058a3e9a011c01900be008c022804703a6049c16140238032008c15182a50617112416ac6270eb50a96285926b07122992151d24b0eb5008e00c805f00460a8c0938b5323ba0b0a151c4450eb5008e00c805f28a20074218858f086e0b6c1c281270eb645f40e880bd03820a747af833b2b39006602f86230496008c29582a3054a0b54763830b23d20d1c49a80070ea600648e74347a72a049ca35430b80be0a9419d86aa85ab0a9415180230c46017c21f895706550a9601182a300be0a9402f824b00fe0a8c3119451065625344d286af1d8e0a7c33c8e950ee63dc2152c2f105da21043b5875325ca0ecca2886108547008c29589028047188c01191db088e110400582a483d334d414f8e5e83c33f141558da48047092c311805f08c607a426484831d8e529c791955f0e46008c33c8861129a002400580270b620a8c6c882d500fe08d4084824d06ce3b6c17481e11eae0414427804f09f61f6492d8795030e01ea16ac05f024e3b6a151c05f294e0a8c6b8805f294e3dc43a9837313a50afe03f8e950d1e0ade2e78f7085472d9c155837320561d4c7b8429f821237c20f4c29f03d2070c47c81c1086a017c15182eb065608542a6847518b20bc456f42a591f20caa0f4c05f28a2131c4af84b108c60cac10c82e3240215ac2978c4118ba312c62884990a96152431c81e885470a7c21a805f05460a94a28832a854b08642a68c9124010a8e34c801305460a7419542a388b210d4311822b04ca31642b395c915bd0a7e125862300be529c391946a84970cdc02f40f7892e01b202fc29f0496000422982a300be01b415287dd01ee4fac1fd87050d2637ba07bc05f054a0adc14f824b054613f428d806d0002114c15382bf03a604743ad80f72732469c5e78835053903de0008387068e11ac07b42bf84962cb416e42b78496243c14f42a584960eda07bc2bf1bdd017e125805f05460a94068405f8546) (ReplayFast.packedGroup 6 0x1ec14488dc80f7030c01781f1056a027c03d919b150a080c5bb81c924da19ec0548619034604b20f8c0c3013e00bc44b827f0046006420688d080bf1254036805f1a19071e15a8902813f027c08cc02f056a030c4818a84813f030c3128119013e09c208cc0c3038e2d540618023005e2aec20686830032046484086ff0f11071e061802300da087401781c708d607c411a8ce9117e103437f8d13057632da11acb55018507c60618b550031071e0618b550186008ca28802f0032158c20681190dfe382415d82588233030c33d802f095a04b2061c07b03fe00bc15382dd0712070c4ae933d0766345a03dc02f015201ec02b81cf15c6070435281c6813f0274489407b942a00be017807b28d61404017807b28d6030c19588a30a4a08d408c809f04e10466017807b28d6030c19588a30a4242ac45240c3805e01eca3582b7005e209403dc02f066e14f40e981f1103a189406182350d56049c08c807b2b3e3b1a061c1f10a7a074c19d827b04aa093c3a985cf0b9a4a6c061424f84aa09ec0f88625103a14f40e881c103860cdc0178257049e15c42b98757042a45a43d589b084af095413d81f1103a095c2c99451092d095e13d81f1103a00bc127c06d28a2093c00c425584ee09ec19d81f1103a006429e81d1037e074c017925b055a29ec12b900f00da098c127c255049e11ac4674263842a14f40e881bf03a60cec92d8337005e07c440e827b055a09dc53d825700f6403c29185250d3218942d7875304c63c4c9c483830b425722131cd550d41095e39191db0992475a0f8c53d03a60cdc01782b10eb2098c09385cf046a1c7413d827728a2403c490414189923c8a061c81d005e01ec13691da80f71254142806c805f1a9c0a0836b028219ec48882e30516030c03d821905c207c492d870d051601ec0a0867b12220b8c17081f105be0b9419b80c30432095c3ab802f16ee0fbc0e48291169e36fc2fe8b7c84af09940a0c28b018601ec3ac875b02821c04161898104ae0b9416f82e105c613440f8829f039e074492d83ef268206742418290853f134410c81c3053a0a7c02084850b52148a14fc76f0ae21e8c254837b004905063ad83890f5e070c38e82ad02810a2e19d80c3846a0a2c0618319005d0a2e11a875b0516049c3eb82c280f701ec11a8205053d0a2e59b838480f70cec14582a3005e2dcc481945100f50a8e2e7829f83a62c3c3ad87af07090a2e3ac875704cb19ec5bb86211222072419685b0805f0b0c33d8b77122207242d8802f1921092e895846b224101ee11a827b051609e400c8265049601b4163807a85170e5c892428580320a1412582af1a010a168788e0b055e40da138c3dd003109b6a288265846a09e413d849484af1c2c12b4263824a09e411a425984aa41cc381840c84af148417182e52ab1092e7018cb51c16028e24a80a2848713ec036423785362a12106c4590e96543c1d941b99b32355c2ef8d86828b3a24566806b16c504d63288d3e821f3474823810f1bb904c62d0926281e3165c03640ed942215b416740a58c6e18cc277407b922e4472025cb93077d00be62682c1066100a68298dc31a123f1c0528e44804700a42648625026a046403d85110a16008c10a802f03860724508804b08ca04c40a280ed00da12c400c8cb119fe34cc668869d006a08dc05880f10c761d8c49185051a7a1c6c5c04145828a00641134145828a158c113414580da11942358abb044d04c6232806d039a03b4113856308d62aea076c8bf044d012e01781c3142204d4014811d02320c1c03d402f809600bc0e8404b823200a402580230032142c036945109fa23b40e885ad120622fc2b1846b157609fc468404b805204d408e81ff023201ec52a85110a1601b4011821524e60894111804b03a2210c2cf81b9038208fc56f890b028a03b416783db25361cb41a683e102620832076c87101d904c60e881c106b2093425883b3044e0a4c4a1813103c21b5c85b8eb906c642220a2c1451a320b62106c08d00a22cc442891a926a60ccc376404b844e04640148135023a07fc28884f90a16008c52a8107054e0a644858b830446089410a84b10b4201bc02580250c0204ec2cc875b27da18fc0cc829280970934946823f0a661a043ad83b305164d04149863303c207b46af8dc31b4637a436b804a83db000c3cf87852396217c691904b1fae2ae486541e19fba437472b8d29014a379a09ac119004608540e7805715c60704363407b80f6046619d8029024e073c21689048193332c735846b1cf101ee03d8312812f00242f1845f23fa090c12383b3052501ee25a8756805f1894acd4029805200bc503405fa0da11ac83a402f805229e41314029805249ac0e884cf094a51440e7802323ee07fc023862b063e04b4153875b0a86058c17e82f928961dba014c227008e1f82011c215007e008c35291ff042a008c3528c78804700fc10a81cf03a2048c0118c2b09a6133c8fb84a7013a020c30091da8047073c09082a703a223b411340198046017c0148019005e030c858402f803201ec017811900fe04247294019805201ec01781190032017c04b807f046a0e1c08480c9050a09b471d88e71cc1025e011802900be025c061c127161d025e03d801900be034409581ff103d00a6017811900f600a44d2810900fe017ca3581271df1))))) (q (q (q (ReplayFast.packedGroup 6 0x212caae93cd01c9080e00e8023062602341a483e1011a059c08a80510f661dda0fcc1f7003a1c840c881f9011a0d2461a83e10f6611ca0fcc1f70322008c1898eb50ea907de00e81f8832307dc0468203162616d40c88b1f164e160c011893f121a1bb49ae885d1022081c3ad86830d3616848ae808d0b6a2c9c2c1935d10a620a41f0876f0d621b4458c814b26c224f4036420783ee02341018b130b6a064458f8b270b064d7442a884b121a1c84aae88e2840707dc0468191163e2c9c2c1890d0dda008c16c820711c506460fb808d0046064411382d90e42222c53983ec832307dc04686ed032203941ec89c5131e01420c8cb1303ee023499e86d10d622c9c58c819125f907de01186b31626080c58f85b703ed080e486877303f3071c01186cd097507de0b380510dda3e54948872102a20de20e3c0230f761d620e1c19d0b3d06ce1258d5082e701b428a807e827b008c3594099813201fa090c7212521030601182d8816f141c036409f813e008c29d89190eea075404680b700d60b640e7822712b21c842d784d10ed2108c1f684da817b49ec03f409f803a008c0468775016e0b6411380bd00fe027c4b8924709e60f941ec806d15b6100a04fc01d00460b6400f81d323d61a0404f40bd83fe132ca1c8ee12a1a52b492540b7811a1dd405b875503b902de2da8eb5184e01aca79409f8eea03941bf8a3480f7399c6fe81091a81018601188cc806300c405b83b30e46011c8fb827704ce03048ee822d042a004403d809f00c211dc05e917d0e3a167c0e9811d041902f601182cf076609dc10a95570046191c90b86a3071e0604a8b897f2ad90186011869b0b1e085462184991db206b42968b8d00c220aa04fc0310e46011c8fb8277018247742c7822d042a004404f92531db220ac05f82a6815745f40e8409fa3ba11dc01880b70766011c39182150e7e1d6c90b917d0306167a03dc0310e46011c8fb8277018247742c7822d042a004403d8ed9017a06b203dc031004602dc1d980470e4603048fb91dd0b1e085403d81210b9e45f4a8b875b0c8e1a8a03dc72323ba163c0188023016e0ecc11684770116534403f801123ee09dc10a84bb0baa20c41c7855100c7043c1dd8d4280631c8c03191dd006247dc31582150046196439685050a5a05cc18b4063806218540b9862b042a0044011875b0d3606b42d0804723ba1c8c10a95570b1e08b48c080ab0276027c01240318e4608540118031097605cc008824123ed00c60b9801100f647dc3a9829300620a9c17a81ac806300440b9807b23ee0a4c391917d042a011c8ee84770062085490b80630b3d00c6149863d171a11b42ba875f0ec208fc018407b8c5601ec3ad821500461a6c2d0407b8e46011caab821523ba05cc008875b036611dc90b813b00f6173c09e812880f70044023872323ba05ccaab875b00f606ce011858f042a310c24c88a108b204fc01281c3125a02ec0d6ca47025b04b403f407b8e46011caab821523ba11dc90b813b00f604f602e813d004901ee39191dd08ee485c01182cf0542011c10a8173016e004409481ad00221c8c8ee858f26ce555c0b980b7042a008c0e4892d23ee509c149801300f60e6c12288a0835b4ee492d95090ef505ce023862b23fa055e01181648243167c0e985cf1db102de39191dd008e085473f8121016e09dc63b859e816f0044023822d0e46477409080b70b1e08540ab81b318ee05cc0129199054d055e0088215008e08b439191dd1cfe0484aab80b702ae193c13382a700461d640d6867f0ebe2cac5c641ad83f2115c39e864082af1c8c8ee8215115902deaab872d1cfe0854011869b05a214b42fe8457038e444c0ab9293035a04a40128267016e139c32041c7aaae1cb410a80230a5a163c73f869b0bfa115c3a982d1038e066c0f8c73d0aed071e0d98cf1052504f609e80bb125904860ae8722802300440208af1011204840ce8155003a545c0124121802201045788089023300742cf40ed84ea3ada017cfb306de44a2008c01100820c2c008875b005e01048be872d065e074476184850c0d030e50b82531fee1b547fc408b871a138a008d1a308f612140208977005e00443a9917d1d7a1d4c9e280230d3600745c6858f0a560ee41d9809d0c8e087c92d92171dd24e3474140118022022c04e83b88117007401183b30c8e163c5e692170506155c0be401180223b9a03dd29b24e64fea008c58f253601ec00e8085013a14ac008860102424664342407b803a008c323858f0a562f3490b817d23320594542402f8082008c315822d0e464774849802f05a20b3c03d871310ee022c03f802305a2293410a80bd8b3e180404fc0bb105501ee011802f059e0b448ee8041013a1a12017c1f7005d01d63678504805f0a9c8ee87230082085401191f701162d342cf402380ea1d6c03d8075005e0b744a38b3700461ebc38e85cf076d01ee03a802f05ba2cdc138865512d606742cf875b010e18a4115407580ea19ec14e80bd0d4e00bc1388b55056a16c203ac02f150a2d541384023805e030c04f86190152008c34a86f90df601d432b85050eae1c6c5d2807b0032046413f89430576378a03dc89705123aa203ac09f0186008c01786f90c32466c0768d44804700bc03d8075018600bc0e380c3013e186433d80231d8d01ee017809f03e2) (q (ReplayFast.packedGroup 6 0x13c4205c5710edd10162cf85a9055a0964141950e8807008c06081f1003a150c0718045016e09b412c828305320b8c17082df09ea0f04a8785ba878304cc55743a583a2074c0df85cf02650e861138023063e0a9a0f8c3a106560304af48227004607c21d0c0c10656089c1d0804720dd0e861958227004655940f8c165054d06461e080c1044e06442b480f1041a468419582dd03e20e9496741f187420eca0c8c22703220b7419580c107424b3a0c8c3c10182089c0c884d104ea46820c8c22d018218a41e0871b003a130c25284a70a0a06448d081f1286a151c0be9132845b089c2d5822d09a10f0620183c10181100e060840301c60742201c0c1044e47ac83744018de6139415643ff9d2643fc767836d1f7d0fee1d990b287df490c48a43d1812a0f421eec4552af10f6e1aa845506f10f5e01e810687a30224012438d8ea610720bbc1770719039e0738024879b189448943a7841a151a194c045155d0b0e01182ce84ef132401840d386c6028a053c06d077e0a3c106872280ff027403f40a39e92028c05383a704ee3b7c796836d1d0224cc79040a3814e093416182771dbe034c7968cdb014609447778639244a0f32053c3291dfa3cb41de80a71e1a3cdc1e882ef1e890f4613b8edf01a63cf41948ae504421f2477e825b05ce3bba053c27706520c440538edf1e5a1d4c1e643b7aa321b72161c27706520cdc16140d384ee0ca454283b70fca1e841e884b104ee3b7c1948efd01a636021dbc32904ee2b9477e8f2d1b0202c414b8671077a0edc7a243d184ee3b7c796836f06da3d1c8be8e80879b0dbc7a3438185520d5213bc023070209dc13c83291dfa0b447a1866f1b0202c449591f71e7909de13b8f20876f0bbc79b427784ee028c5ca81d284ef0e0413b91f681473d0466d80a31e790e0602b83b704fa3c82194c2b907a2014419b8381076e015c01182fd07990ae66c089e105720b8c166816505ca0cdc19a8e291e863d1402881090cd61b5466d8f41053e090440c8f3c8573278476f8d811e5a0e9c7868381076e0ae402b89911e6e0f5c7a283fd0f961fb41948f210db24a1a1ebc8bd1e820a2479043d180460b2c1678f0d076e3d0c02b82811d390f36167828107450ede630807e87570d542e943a7849a015a1d1c9510e2201421d0c2e52679039610280e4873708142eb41c3853a004403640e586aa0392067c165075d024e0fa83e103d60142043c0cf0751007e04980870386007a1ccd51711c10e5e04e8128871f115413384ee816b21640df80c103a202d48f582fd074222344ee832a82f70cd40bd438d83ee15da1c4c94500490e1e1888056835f03c404d81ae870b1d943b081c686ff07d4028423d8e7e0fd43a4823d0e3627621bdc33500ad0776011833481ff115427740e582e6174a04fc0f5025902360b68545028e16fc0c3808d0266074a046c16d01fd014604f83f9013e014442c80b50e7e008c0c081bf06060e9c4fa89a318dd01460ee809f27160144072837b138a02321bcc06d25ce0a420eec37b013e06fc48c837906fe136c295892d03ba128c25284a701820744300830b0a822e340bf82ad070706440f8437f813e283c1bd808d00a2494429d437b9182027a1bcc341013d0dce22a84ea820f041c5ea414d820e05321b5c1070dc50d9e083873a855b041c15640a1820e02821b1c1070a410416083810484e7041c1394133820e496a03fc13300fd04ae095807e825f04bc03f426d84da01fa133c26700fd0246048807e819b033403f409d813a01fa042c08500fd026e04d807e866b0cd403f43478a2201fa1a1c50300fd047608e807e824f049c03f411f823e01fa08dc11b00fd048e091807e824b049403f408f811e01fa07ac0f500fd07fe0ff807e840b081403f431f863e01fa041c08300fd03be077807e8103020403f40e981d201fa073c0e700fd045e08b807e868349cc03f433b8b6a2e6a199c57b08dd0cc60c184d8865f345468f431984321ef20d3c2b5034d0c5e01188a086270b7c1b4430b844e2d4a183c5b526c10b6601184ba8593008c3dd42c78046231a162c023140d0b0e01183a28583089c26742bf804614b215bc2270eb10ad6011869a844f008c11342b180460a82157c02306850ab623185228557118c2cc42a988c61102152c463088d0a8e2318442853f118c333406d893201b214ec49100d90a46249806c851710e40364285890601b2141c48500d909d6218806c84e310d4036426d8a1601b2133c4ff00d90996243806c81230244036426388f201b212cc47700d9027604e806c84af19640364255886e01b2129c43b00d9093e32d806c84971234036424588fa01b2120c48b00d908d6247806c84571204036421f891201b2042c08500d90226044806c812b0254036420d8b1e01b20fbc45900d9064622b806c817b132c03f409f813e01fc0fb8919017a1dcc1a4929113924b040e382fb1cf61aa205ec09f03ee064429d80bd0119027e0fb8023041a059c04f821e841b07dc1068773279a2562106c19103ee0144083802324b6083442891a903ba089c06081cf28721c749358399268213cc3f7421f86260772106d13b0119081e22d87268407051c72041f783ee1dcc04f8051032207f404641f783ee1d5a0fcc7f5038d07de01183130e4206440fb81f90406160c75a935d10aa) (ReplayFast.packedGroup 6 0xf34167406580b2028200fc1970265006685580fd066e0d0401588c106c603f405c801902fe4e2c03280d5003e06fc07040fd817200ac00c817f0ae615a49c581bf06822304542804301fa0d8c0708a85035a02840838281038503f605c819081c3078c0e740b9805602fc00c856f1f99019601e8157014100a6032801f83d201ec1de8664803300648cf801f1452467c8a28019007a4e2c16b801f04fa02a4542802905b9018e82e889521e100a601182af0051007e05c8063003d02e68cf801900aa4e2c01e8341020e451416b81bf049e0a1c140825701522a1416e8227017219ec3be833e80c7467c00c938b007a451416b826904de0d2a00fc01f271604d400c919f228a00f416b827900c603f437f80e11a2e04ea070d1450032467c01e938b05ae04d4031801f01fa1bfc02a8341020e0a0c379813d0ac20e7412686ad01c20004a6583fb18ce42da07ec019233e451401e938b05ae09e403189890dce30ac184401f827a4e2c09a8561073a00648cf9145007a0b5c13c80550682041c75d81bf294a14c4087801f02ee1154028816b056a03f200fc5670ede007c6374177853a05d60158722821f043c1a04135a33e00649c5803d0682451416b8ebb051a0cdc08791450032467c01e938b05ae0a34171946b02c903f600f801a80330064070d19f020604f49c58ebb08d2467c06b814707b203f401580e081fb1e0c3d692d70f0d0386070883d09ba54ec3d240e18b92214442a9309254e03843bb87f30f2e31d49d940e1a4a215144318ec90ffd03561b1921a80334e2c0318ebb233e0d0400c83df020603f438280d5049a0ee411940d58dfe038406a410f820603f60158362803300649c58ebb233e0d0419b801f02ca0ee408183632161018e1a081bf233e03f4005800d007a0adc003810f00c616c41af85f5095d018e03182e3033e371a087c9f502ed03f609a83412716467c0cc810f03da0bf40f0910901fa0b8c32890671a7e05d4083823508fe07c488041ed833207845b4410f8332043c0f690310786078485041ed85fa446407e82e31a8644548358107046a11fc0f89116821f06641dd81ed05fa078485480fd05c6043c823810702ea08d423f90a703e31b6402841ed87760ef40cc901303c304fc3224199843608645b48199033f0ef41dd90128333086c10c8dc716d104d68cf8103026905de64283bb193505ae1d98414826b467c0b5813502ed065686283bd203905de19b80a90c8904d675d919f037e0d04298813f066e05d41b58177026a350c85090e5046a0f0c81882a1225d04d675d919f066e0d040ba836b03220bf40ca810f077604d20cac23505621c3a0c8c2b1054d05de5c88d4482eb44540bb90f882d73aec1a0836321f244540ba816b027e05de1dd90a482eb086c10c903c82d719148cf413d837e05640b0801d0f6904ee1a2822505b904de72881091bb10306513812c812f0d542c682a4805707d400fc01f044e007415b84cf058a49ac252875b03a2189c071802b043e025c011838d066a068c0964097803e008c113926b03a2133c3ad82c501c600ac078835504ca543404b8050805704f401540b59ce239b436a8e6e8057008c113801f24d6074400e84cf094e1d6c16280e30b560c2c31387310e32543402285a50aee07dc2dd826300a200ac04bc133016a0ecc20a809723ee08e4195409780a2059420a402b803e089c93581d10eb606640118227003e49ac0e884cf0eb60b1407185ab0616189c39887192a1a01142d285771efe491ca678263005647dc19a82c68057089c011831f0742154c1d140298536068a00fc403045a025c2618047003e00a405b826d04ea3f341e04029803e100c04b91f7008e030431481f100460b2c0c88227003a12c407182a503a607443ac859f0e5a173c0df83a512fe0d1c0918051047e00a413f83b3066205aa014c24d052622cc01481e10dae3ae469590891bd239647ef802b026e000c057820f0f35007e2018097008e0304314801d003e09b405e82a4803f03042018629012e011c0b1813b003d058e0788591054904ee011829903e1007e00e8403012e47dc0b38047045a0304314801f0b3e04ec13a88c5070504ee15287310e3205da00fc01d0046100c04b91f7003e03040f882cb01c606542dd828502ea3a8411f897c812f008c201822d018218a40f882cb044e0074268906f09ee0adca1c84a32bd2173c04b81ff067206840ce85bb033e04ec38c8730827714340bb82930e0a0ab204bc2b7044e50e42e7906f018207c404b85670ad21504155826d02660fe44b940978806089c83780c109a21294251943909ee08b40f884b1063210141a38123023a01443148097027605647bf8212812f57a412680430c52008c165801d02c600942998b8d0e5a091c04b864f116600a40f086d703da37a2202c319044e0adca1c85cf09a2128c1c1c1f50559084e00e8b8d0d6e4a3438c82130aed0c6615b82272872173c201906f0086030426884a50b5e13dc116862903e20074136813306321dec1c189fb0d6d100e0f88227003a0b1c20184d120de13dc15b94390b5616bc251870b0b9e049c15682e305be101411c8132880b06840ce85bb0f4605da0bac19f02e9100e16384c303e2089c00e840303a6074442187590b9e049c0e081bf0e1604cc17182e505c20b7c2028271055a))) (q (ReplayFast.packedGroup 6 0x22a20c8c00304b2049c19b836329f20f840c880450032557c0ae8157032f04cc0e741918c460f84001822b056a064494d8141100a1dba0c8c753059105de0188a8482d70b8c081813b06c504f627883628277132416d4127824e000c141803102760dec18f8369150904ee018800305060a140938335026b0a3c02b41318a56119c1d441278062049c16e800304da188c3418267150a0ad405482850506108c2d08135068204c209ac2f705e61dba098c85b051e0514744889d10a620a41838acf00d62d92085c0a9067a2a12001c10b066a042c0018031124a0b7454280a90c4619ec03b82a9008a074c0e8811d0b5e04c41e38207171a4a6c2b2892e826302a401882dd150a19ec3118130821f1bfc43c410b8216043c09a813b00620aa419182dc827704ec972813c82af16bc0e085a8827b04d4001810f06d6042c01882dd0c461bfc03b8041008a04340e9810312fd04ee09a810f0216189c29f8077127202a42bf81318dfe04c209ac3370215043e0858031066e2492085c00300620ab41b384c9124a0b6c17082e305ca102c44840fd839e0744217813281c70b6436581c68007000c31184c900ee0aa49ca85cf006201dc154858d008a170494d40038062039c07e800301c60b6c0e985cf05c20b943b540fd866a039a001c03101fa0b6c073833702ca014414f82df05c20b940b3827311820ee40858003076a29242e7807107a62d5a085c32903a503f6015858d2536011403b85e701ce0564018816706be05941a740e780620b72070c62701ab00ac03b40d189ca0d8a053c64512fe04cc07381f7106e08fc05340cd802a05642cf40b981ea06b2023c64d00e6346c69b83c31a05000e0118003008e32bc1688d29059633f433780b112562b6469140479a3e011c0708d2c808f04ec01180031a52011c1658caf19fa02c4337892b1a4600c60158030808f0b6c6948d2f0006011c3858d24808f011c693800300a21b541728d2a808f008c0018d2f0e0e1d4c694804700060b2c13d8caf19fa0a7c2fb80b8808f338c68f836d199e01bc19740278ee60fba001cd09004e03f46958d25000634a436b80d100a1000e6928d2f021e011c01380fd1a4a1bec0018619187a007415a82270b420d9c3b7824b048a15dc5c781e5003d011e1138047199e342401380fd1a56349437d805100060c741b184d5019a338c3e88cfd195e19c405880d528e233cc3f38631100e1aea06ac0271a4a1bec46c40cd86da347a023c0d51a49009e6928d271a12000c01380cd008e0144161831d0db233f46958d2f195e2e3c13b810b0162173c6918cc10c12139420083630962172a066c0271a4e033406a8d09049a34a436d80511a3e0af469786f31a5604d44368873239647dc6918c69195d04d66948d090db6014469786f31a5619ac31680030c0a347c15e802b06d6135434586b481ab043c69740cd9a4e342469486db00a2181468f82bd1a5e1bcc695866b237a34240018d1f07fa348465782a702160be466040279a4e0b74684802700a2011e37f8d2e804f000c657810b19821b644c88d2a8007000c67e8023004e34a41678ce3027a347a013c0cd1a12009c0238050819b34940938cd6808f1b5c36d8d2b01fa349a013ccaf0046000c67e86d3004e0b3c694860d000633f40118027059e12c45ce8d250c56011c03b80cc804f0354013832e81ab0cdc16e8ce31a121b4c657802319e6533469786f90dce349c695860b040200144de4027800633f419b82dd0cf632bc67180331a12008c01387cf0f42487c17a8cc0804f32bc68f88bd06de349c69686390c35000e0118003004e035468f4027852a009c1538caf000603f45428d0909420a4c67980571a4a09dc08e8d2319822674a4440b99a460a146924027804e34a4337831f052a349408f8cc1195e0b6c059892b23ee348a013c31f0006347c33b82d1195e338c058803301961e7c3e6836f1a5a18840138d27275a0ed431d8134804f3cfc69740039a4a34ac05c8d09052a32bc54282a701621894a3887e50f42032c0018027006a12c4691861500ee349c06681f0817334ac14a8337023e014466080b9195e02cc3f287a10196000c01980350962338c69182d10c2a34a436a8d26826b338c68f836f065e1adc38d8d2c821f173c66b40fd9a1232bc07e8d29054e0b74692861f1a3e0aec31986ef05fa330408580af05f634841fe8135021e18543d08d230fe21974904824d07e104d608584b104da000c1f887a1049a1fc490440fd826a03f46604135826a349437286191a12347c65782bb0c66042c00187a10fe2055c13683f1049a34bc904876307fa34820abcd091a3e32bc15d81350216000c3cd91bb0f3e472c3c280af1a4a1b9430c863302ae33f45428615052e348c2ed85dd006a10ac1f8824d04d65134679415782ae347a09acd250dca01443418d1f0d6212c407e8cc1026a055e3e88ce3027b0dbc696813b8ea634ba09acd09195e12c4087879b237602bc68f82bb0c8630ec61f8cfd150a185414b83c90796348c33a84b7076d03f665782fd150a0c1407e410f9a3e0aeca44921f1a46009c86a40fd9a42342468f82bb059e0ef467e40e186de338a06ac3bd06023482068c7051a5d02e66608cfd238e34aa025d1f7017206b417f83bf01aa03441de804a81ab340481b40b985ea06b417b8d830746) (q (ReplayFast.packedGroup 6 0x15ac0fb91950209019600f8059000611542748051020203ec0208165066a059c05083db234a0074300405b80620caa028c01f00b20bb419b816500f60144ad282b280a3000c00f805905c60bb419a805b00f6010419b805100620194055813302c61dbc2b8832b016e01dc036407b803e016417182ed066e014400186230c3a019202dc00301450166001801f066a016c03d80590062028c099819d035203b2059c133014501ee00f833502ca010402c807b28d2028203dc01f00820164009801709ea0b8405b803105b50166018805905b601ec30e801f04320a6c170896480b3016400f82cd061e01ec19b8165066a000c018921b135a1994045809700e60944132826318be3e4c1c8811080f7016400f8335000600c403d82cd2436112c4d686650116025e48e80b30162358a03dc01f00060cdc0288335243602d4084858480b70104001805b09de13b407f917f0aca117425582a300ee17ac313819280b7000c50580590082007c19b805102ca0cd40018031012e0c3c166807b00b6036c90d808b04a226fa045ce3f0212369a02dc0c30896443c7cc9127219e327c89283bb0e82428c05185cd118606a402d808b075d036e015841680f7016404b830f003e0b3419b805102ca0cd4001816701b6043c609807b04e60902087c3e3267a147a06dc059003e059419a8311000600c43e387930e72036c6018e3f1c6a39c473783eb28e9025e02c801f02ca0cd4188800300620f84170810f012e1f1c3c9816702761ce204bc10f003e0b8402c833700a2059419a80030062025c7db8e351eb63da43188053238e1f8c3c2823b06fa04447d9864b0e4a036c3ff411198be1874330916301463e4c0cd83ae821f007c170805902ca000c0188111012e3edc71a8f5b1ed218c402991c70fc61e1411d837d021e3e4a04bc0590082007c19b81650006044c30e8661053e098c04b86350482486c1288c651fb20e441d781ab0145044e0188003003e0164170833700a2112c08980b70185044e02c8003003e05948938ff51cda433c81b863100a6471c3f1878504760df40874111803e0cd40b2816705c20f8402c8311000600c4098813d14a6076406d87a9022238fc71a8e711c8630e4089413d803e0cd40b282e107c201641888003006204ec36188090ff60fd456b91d90a3d04ee0ec80db0f52044471f8e351ce2390c61c814e8263059c5678bdb14e101967cc8c13077a40e481b86d52075016600f82df05ce0ba40208165066a000c02c802900ca049e0ce80a280b3007c174800305be0b9c19a80290082085c02c859e8083007c19a80030082049c17482e705be00a2093c0450262049c30e801f066e059419a800300620a7c33082630c6a074c1d484c5026606ac0764131824e007c19b816500060a7c13295ce824f011400191a50582011400f81650062000c19a8127234a074c0208131051624b40df921b027604cc0af83b101d904ee038816714a629bc9f48a768263000c09887731ea20e042e84131826207b41544131808a007c0b280310006049c0e98423026215c422a84c50ede4cf40a28e8905c2147c44e82db10a2214c34191a91052169c1838ace8263011400f8003066a46940e9804100da03c409981bf12bd049e020844a821f059c1d740b7844e004200fc031046e000c00f80b716f22592073c58d0b2204ca05bc0b7002200c416340b780622a1400182f9018102ae0df80678032074200fc6230c3a0e8a006c2eb153d000e00189c9003d000e31180670006007c05b8259045602ac46080e72abe05040e98009001e00342e787b9104206141c2857681cf007c001862300ce05cc14282830062039c087821918e607e2087c03100060a0c142801f02e6019c0738a8502ca0ee408782ef003a071a087c1952175039e2e780e7059a0436189813481cf2a140b283b917663bda055c6230261019e0b3801f81560a6c033801f0c4608640d1401f803e039a033c031003e2494093810f0006019c0a082dc80cf0964141825305ba04340f186ff125e0d8a00fc10f0156049c0018259066e0b8c172801f04a609c40f1813c803f02ac17182e105be043c14c8219024e000c12c828309ea007c2a6950f0781007e0e781d1003e04cc03385ba821f02ac14c8219024e000c12c8031051609d409d810f06c605dc17082e3033213c40ab950d25fe04ca0bbc00304ea049c0878363006208ac141828501560a64145813b043209640bb828f02ae03340e888ab22fa05fa0bbc00304ea049c0878363006202ac145813b0432096417a82f309e222a42d7816ba5fe065a087c00304ea0954055812700620cdc14d813b0432043c16e413b85ca067c37482dc815700c4093813b0156078454240ab806202ac07ec62305b502ae07e803102ee02ac09d819108ce112400682ed10820d6418a40fd806204ec0938177066e0d8c055810109c205ac001828b003a153407e40ab803a000c12c80310276049c0bb833706c613c42d794f902ca0a0c11581e503da078c055817fa5364b94300806702fe060c00f83af18f507960f281ed8c460b520f2c00304b200c409d812702ee0cdc1b184f10b5e0b9c0f1828b25fe06640998b7f0bfe092443541e38b5e119c0e8419180622a140c880310276049c0f0c337033f1b441b1419182ee0074018813b03220b6a0ccc33702d6) (ReplayFast.packedGroup 6 0x32a43ae8cde817f3d646ca875d1c6502b608e8303026901ee0268233058601ea02fc04d04660b0c02f807b83ce3eda02fc04d00460b0c1668643000602b402f82f719de01ec65d8ce71952337c057c035133e487a03dc643115e01ec6ab8e2b1a9638ca03dc98d0f1e1e448fc879d243e06e202fc2331f6233b471c8d9d006a098428e404d80460b0c1668643009a3dec0018f7900be33842358267017e01ec056c11d00460b0c16682f5026901ee01180031ef233847c187531f02362c62d8e2f0252366c3cf91cb16e23ddc743405f80460b3402682c31ef6048c76a404d8046017c1668dcb009a32b40918d7a809b008c166805f1b96000c6e4846b04be4bd40268d5d023a35ea02fc023059a190c0f6807b00be079c00f407b83da182c1618023059a190c00181bb00f6182c3218715137a216c930836d06c20dbc6668d071a2204fc056407b80460b340f68003015e073403d8e49023a3c2a0e6c2c300460b34321825f10b60bd465f407b815e00143218023059a07b400181cd08d601ec08e8cd4839b008c16182cd25ea32fc086c11d021906ee0dd8d0b039a416c41989bc83db008c166803303da0014057820b049a046c13a424d9c960bd47e541ed80460b340f687530c1626f4126819901360ee482b41ed8c160b0c01182cd03da02bc4de824d0332026c1dc842083db008c16681ed1c8e046c82e41ed80460b340f68e4b04eb048c71041ed80460b3408d81eb86de41ea0f3c023059a0302029c0530415078622789bc832b0d54121819482ff03c40bf41cb841a2e34945419588aa070a0bfc353148505c622a8106819f1d640e386830d62066a049c8c107c60df4011822b141e42ac1fc810720d2033c85e408d8072227442e8811052d00e601c8093011a0f8c7138277040d02361f1808d1c4e07b40e581fa8127024c01c821f045605c49d3820082e3069411581e1044a0f8ca76409382e208ac0b388c103ea061410383490b16024a0b8c03902e208aca95403982fe00e40ca81e7279e08920f3c167003a0784100821f0492109c14541e182ce07cc07c80d2832b07840b381ea807300e415081e6807300e42df8181805604cc05180379aaa041a015c181037e4cf442c83f704fe0bf40158036807308ac01c92e50eb60a543418857110a4cfc0cd4039803a1c844018f8f041e0a3c14a85270af2222c1f6885310ae221499f8039004608ac0cd828d0c1e09d421581970332109c0ca42758b72206c43a86910ea219b43cc81bd0542081a068c1bd07ca09d202cc05906fd00ae01580d106fd029e01580a6808f011c1bf4027804e0dfa088c02b02220dfa087c37f0056043a084c37f00560422031c06306fd041e1bf802b020d034e1bf802b01a50a8e01582a2855300ac15441c38056070a080c10106fd03f607e837e854b00ac1bc40118056004207dc02b01f60dfa150c6f506fd03ce079837e853f00ac1ab429d8056255214dc02b13050a66015844c852f0f141bf429580560c32149c58706fd0a3e0158eb4851b37b41bf428b80563a22142c02b158106de0db837e850700ac4a740ed81da0dfa13fc02b18dd036e1bf802b01b509ee44f837e84f3514c1bf40c381860dfa05bc0b706fd09de35c837e84eb1d141bf42718fbe0dfa137d2cb06fd09b6015955e84d7481c1bf426598220dfa131c02b0cf902fe01580be84b32d2c1bf4257a63e0dfa12ac74306fd094e4a0837e84a32d141bf424faa7a0dfa125c89b06fd0926abb837e848f57ac1bf4245aa020dfa120d32506fd08ee2af837e803700ac00d42398056139a11bc02b08cd08d6015917c84671b641bf422d8c960dfa115c32506fd089e190837e844b00ac556421f8056309210bc02b1169084e0158aec841f00ac3bb42098056221a103c02b162908060158b1083f700ac55841f5805623fa0f8c02b11b507b601589a683d700ac54641e780562f1a0f2c02b10c5078e015883e83c300ac5e141ab805620f20d2c02b1341068e015883a833f1b741bf419b8dbe0dfa0ccc64d06fd065e324837e832b00ac5b14193805629ba0c8c02b0f1906160158a5c83071b841bf417f82fe00ac0c2819117862f1c0c181fb15d906461bf802b020e06442c5819306ba0dfc015832517b62c420c9c02b06fe27f40834191805630940fe89fd162906160c380a302fe04cc033818380562f0c5e38e2707c202aa0bfc02b06fe0c949e7894b178e0d242c583e103d505de0b283d920b905ce8d281ef13220dca033c1bf07e6019a0b1c19d2349053e015891e80ff01fc02b414d82821bda0a2c7c300d61ffa077c0ef0c010506015883d022a137209ec12300ad04ee178801e81830bf4060413183ce0062089c2e5003d034636980d0804f1b4c01341118da60d9a087c6d3078d0426369814c820f1b4c1b140d38da6034a080c6d3122903f6369829e81f71b4c0d240ed8da6197a06dc6d31f35030e3699224816f1b4c10440b585020a1c16e407b997e39242358e4c80ef088c024406581062afa02ec3550521016e0218b5923fd016686790d32099014622e80ef09d5010637e8106803f007c02c82e300b6007c02c82e3008200c402880fd00ed0146028801f00b20bb4020833702ca0cd4001835500ca059c50d83ab05ae01ec03683790a56017405a810480bb187402e91630cc102d6295919480f7)))) (q (q (ReplayFast.packedGroup 6 0x8c19a80a9005609c49db92830c861c843ad8005150a0ecc06481cf2a1a015c07d8ae30b5a2d7441540c9805a1cdc2da944110aa4a9c425806b0ef203745558147044608fc2cf409b813603240a6409b813603261fc80aa813700b404d802b01a604cc44e885101924fa426081d8819300b444e8855109600ac39286eb018320bc8b395550d7d026e083809b028a028a04dc02d0b6a1ffca208855109600ac3e0809b097e20bc3f9409b805a00ac3e087ff01560f842da944110a21fec39b91550fd500ae064809b0f6200ac0a2409b81360534015c02b0681026e064809b0181037601685b50e4a09e43c940c1823a0d0400e80dd00d619a492880c10d7d0376016801d00460d0444e8857110a2154953885322e2214498491a90b6a127c3c3872511ee23ec0b481bd292a4cf419a81d70d621b2436680df01ba052c9b7855508a215643a883cf024a00c40e58797168e05448a9872b02720f540c4412585ba0b4c341811f800a067a08ec02b02650326016873f023a03240a080d307ea1dbc358814b01f71b2401183350036015c04e812901f62b8c4c8411d805a026c06481410b6a1fac10181d28193026c95c86f70cd21c9401180a3021e000c46f933d0d921b3492881cb0d7d026e04d80c9023e53cc0bf811d2572048e37b87250f26451c116887a823f00b40f981ff0dee1c9444e8857110a109c99e87930d6209aa064c02d0136047c06481f30dee4cfc0a5411f9f1e1f0a08ecf8f0d7d026e08e80c90135047601681410b6a07540ff81450e7e258204dc0d302f206bc0ad80f1013606d40bf801d29e6545c2ec81cf00ae07dc2d68393054a047ca87411b822205c207bc02d07d24e7444e406d80da000c07b40c9821e028a05fc111014502061a180a2807300b43cb81c50d7d00dea8b81d30b7602040bd402d807200b40648190805b00e4016803706820a6c01b811b014602fc092809d0279046e01c802d035600dc1a082090b0203240c88169017e44ec0348855254e0a6c952818c819300e401681ab006e068c0ff80bd03a6083c0a392d703c902fe0168039035600dc1a08209227621448d48023037a30a406b8335053604a2016c039006e008c0d182050692077c8ce802d066a0c140944037817e230405f802b007200dc0c881ab227621540f1816d08321624107820d177a079205fc039006e064410480bf035604cc89d80a310a2041c8d48d550b4e078a05fc7730072068c0e386d10072068c1a481c70eca4a4439083e1006e064405f820f041205a414e821703b24c5441c859d192902fe05f858d2b9e00e401b8191017e07942c5858d041205a4011800300f6151c3908147073e08ec0c7855b04864a9c14e9173042d02fe01c80370322008c0d581332276028c42a800300f6019442592a70e42051c77581e4806f00e40b38037041e12fc05f40378072059c0d5914710a2214c8d491710192082414d85a7014600dc0f140c98072059c0d594dd028e05240f2403980720d0408d80c9040d04064e4929103be1a0c39086b10481032608d80c90202080208dc0c92a62046c0d28225043e00e405e8b89041d046e0b3810103f504360168128820327241578773007208140728197004e3d2a064c0c92a62040410780c924a2081a080c0c902022714109410183ea032401c8207018309441068023267a200c19a928b002200c400180c11509032601c8101041e03240c280390202083c064802303e216fc0fd829f0492545c0e781d3032607043008161063e020c07d410188e20614103803903fe565a064c01d017900b61028125005902fe14d94f2815f14ac2ff91fb025500be01790f0815b0114151407ba51652fc088820c80f3447c119911a80cb044400183a680c708140e9405f848607ba029c619009f18cc080404d83660efa019c005150a189443b402d80ca015a002c02300be182c026825d000a27041198033005a37dc6f880031bde08843e491f90bbe0bdc6d240338046017c305804d04ba00144e082330ea6384c70e80031c120bdc01d80531b5100b6011805f0c16013412e8005138200cc7088003005900ce1b7805e805b008c02f860b009a097400289c106da0d846ba8deb1bb6381c09f82211d661f2c6ff87ed07fa0c9a002c00500c6008c166813d011e020c09182191505001601180630006013402f825d046601ec0568005005a11ac62a87c923f20bdc4278e3c805b018c002802300f6000c32180c90ea6017c661836f19910016011804d0466017c12e8063000601ec056860b05ee00b46528cbd006626f4002820a805b182c62a802d0f9e1e540f08079009e3562056c643198e39a473b8d6710661c5203dc02305860b34321810c80c7013402f825d0c1608cc011807b015a22f401987cf0f2a018c0f081e71a99018e026823300460b3403180c11681018e026805f0466008c1668643029e01140f3806306da3b2a056c1e71c1d01ee02f82c3015a397c73a875306de39ca02fc05f002201341198023058601ec7db8d971f5e0bdc7ad80bf015e38d205fc2c300f6017c056c117057101ee02f804d04660b0c0918ee500be048c00882c31dba0bdc02f8123009a008c161807b1da202bc6bb407b8586017c091811b1c3d017e026823300460b0c166864300be01ec00189cb015a0bdc0948205021e135405f846b1976) (q (ReplayFast.packedGroup 6 0xba023c027003e0b740078a85000a00ec0218683015203d40968069011e020c2cf80290d62067c43f88892352209c94f924e805300a48cc84ef0ae2009409f845b062d010e16e80a90ea644ac02981c68077009c00f80a9001e00ec1c7812d06e6021404884ab234a009409f804107b243e2020c2dd01521d4c15793890bc100ee00780f4803f00c4007801f234a01441d480a9105600fc05c4035804e089c0cc9074805702941ca401f81460004312801f21ae2e5443b804c803f003c00082c3003e03d402d812c805315ac494401f804e003c0e48001003e18943b1802907ca437a014c02707fa326485e823910ee04b200fc02d05861894011906d20ba320c6408dcb200600d425b84b30162032c3cd91bb003e41e411c812d10ee413200fd1c7005100060158027005a000415383fd008e10f45ca82fb0745003e013822b001e007c018802b005a009c007801f007606dc01889370596276c02083e5008d01061768043042a0bbc07f84ef1a8e15942b88155027e010411781e9078604da01dc027003e003c01d8031234a0f9402382ed05de13b2023c02d221a444425c8dfc8077009c1158031005700ac6e5401f804e00b4007822b0b7a008c16882c300624174640906d1b96400c20d80c5018e12dc2598211003e3a948d283e5037a0f2c01487991de6035c06c87bf06e6493c212816f02a500a601385bd037a076c1e595be803f003c00f804300460b441618215005204fc4554029804e08ac801905d0786411200fc02700460b44115803120ba028c0ea81ad033a04cc83e875320f652fc1b285612089003e05181d50052007c0118047001e0114136814f01ce11540e1801d009200ec0b29214801f00a40238623234a0124276837309d619dc06a82a90aca116c0078b8d2535012600f8023027600a2023c2db003e008c0898028807701146a380ff019a02b200fc029004e008c1158a850022343425e82fd003d00a6014803b004e08ac7bd905d20fa1d4c0f5403b85ba00a60118049008e0b3401d921b0cca00a417782e701fe26b40458073012d00ee01380a300460594023808105de0bac1f28e671f5a44347f880d90076082c90a910e810303fc276816304e5011e0358001808e0002035c3d9004d0126013802d05da035c11585bd07ca06f40ed910d192e437c3db87bf096e12cc25c879922220f2c166902e808f00b46f884b921cd00e644e802c805700b4a8f9076804f00e40ea8027005627240a6402b805a009c0648049010200e42df85b500d6170ca8b80bf10a2214c42a91a91046074c3ad80bd0e420954399855b0e6e0a4c034802b11761eb43b685410c0205840be80db015d00ae3ad81bd12da30a41f080d701ba1dbc1728128804f00b40408039004e4fa40e94027805a1a0c0648081007200ac02380270b6a01ac125950d039e0c442d680a9017e034c07a812881a7020c01e882a817f16fc05f402780720754015814d01be00e40ea80c9055e05340138773008e02040cb8023009200ac1028165039202a40e380e30bc214bc11c85b1251a137c1eb84bd1a91011e15a82af0d06032402480810072075401580fd01a6053494887732bd247ac06f820504e6042c01182cd034e011c46a40df8da2077a069c02d0b6a01ac1c3824a8193034c06480810072160c024802b1aaa104c3b640d38192020401c802b12da0f84069875b005a1c84368876f0e663d7206ecb7f23d619ca069c03901020324035802b12da0f8415782b501ba2dfc10d80d281bb0864069c6d112c9032601c81d5005603040a6404980563554016808100724fa4a79802d01a6020401c816701920504015801d0da200b42c185b52882214c8b893e90a72545c3e292d70382055c0a383d115c60122064c02d0072059c0a080810b6a510442993e9017a0324a79802d01a700e40b38141010216d4a2088510ff6062c3d340c99aaa00aa05ec4cd005902060158d550056032405e80810b7e00e40ea8167050629f42e24081840a0202064c5c50072032407b8140819300ac060c3550486573a05ec03901a6050201cc02b007242ac3924039805a00e401580c9029a16d4a208855109602f433492510d7e355401186eb250609c4390820d25161b4400f40bd8072032401188df029a00ac06086eb01ba1afc05e92e502ba0ce40af872d0e5e17c403280e10bc20f7206ec02d007203240a680c10dd6093c091880d25ad030601685b52882215442580c0819342ac0154039805a059c46087250cd203242c683550072048412240c9805a059c015872511be19a494887732b9e1c8412180e3048a00e2015c02b118200ac06495cb259246740ef82ef06aa0c1408480a902190326016802b02ce081406480dd11be22ec0e288c881bb00b44e482b5055e4f3c3b98167038e16840fc86b1013631cc39286eb0cd24da435f40c980564f3c3e087ff280a1f0a04dc02d093e06f44ba855d126100ae04d8341029a00ac064872501a703dc2e240c98136008c19a80a90682053401580c901a603740ff806b0cd1037601183350682545c02b809901ee19a204cc1d3066a02a42dd809902f5034e3b681ff017a074c96c87a6819300b404d8341029a16d4a2088512352008c19a802b01921bac9f48169037a015c05181d7021e035c1cb40c9805a061c04d8341029a16d4a2088551096) (ReplayFast.packedGroup 6 0x71c3ab86b10e420034531801110fe220c984884b0092153c2ad87468023002400f800b1196071c35887590d06299c0678253006a0392006c7570e42002400f800b1196071c358807f14cd000600f800b0012299c46587570e42038c530803d00a201ac060800100e6298a005c8c100ce0d040df800903a200641f0800b068200ec02c400b804e2a3a004c01f0011000613380008013008c0b3800d00120d040ff8909006d0026011800d02ce00d400e80110016002400a801b01e207dc0368643004a000c083833901f22c740358b25219a22644088012804b03c4152829125ca05740188d190c0d006e0b38111004a059c0888001001600240068b1700522c74151801a801700bc0b3801d005a0044035800b022200ca005c00b000204140f44033804603c40b38011001a0074016806b005e000c08d806500da2c74321811900ee2b4c02e880b10964334592400b8016167a017c02302ce007400885bb005e01ac01f81e8805f008c0b3800d003a00b40a3815d163a00bc2dd95170342056c2a68011017600cc01fc945020d00ce98e82a4805f04440408001162d00b60f983988023007400881f3283e5374a8b80550b7500460b3801d002200040888089012a153404385b1003a569c2cf401182ce00340088339163a007458b81070036022404a854d26a201ac858401b807a15ec01f8081008600b41b88536801b00cc0bc802f0076171c42b8885006a059c6aa8427267a0fd439f81070d621b2405181830336006c32186830eb6346491a89b903525454025800c80b301ac0394033805e283c046808315e500be01181ff2a2e025a00fc01f005e00e442891a900b2035c019802303fe0182017c07100b601a400f803910a24c2401d8ab7005e06f407b874f15264cfc024407180b601a400f8d5501ee2a4a02dc023003e00e442891a900b6016406b8061866a015e0e785ad2a1a074c054805701a604a202dc01f006701ac047401f80c207541428033003e013c2d391a91012016c5b58071006a003a038c1ff0046545c04c40338046013c0ea8bd3005e06f46aa8427267a30bc145806b006601c419a807c80c316fc0b3804f0ee6272447482af056a0b242d086b1013a026c1028063073651140a38343157a018455b409b8d62026c2f4409d93921dcc0b385bf009e23a416486b1056a0abc2d080e50182026c55b4097866a026402b4093806a01aca93409181223e847dc83711d21024604885fb1d8102461b7836d1d99009e0498026811b0234013408f81a2009a016c3330059022ea3e8026810b07f401340218042009a041c2a1004d0206079802c80ff0cec01640798f1600b203ac0eb005901ce13d802680e309bc0134069a7d200b2030c3770059017ea65802c80bb0994013405b84ae009a02cc1db004d014e123802680a30914016404f822a00b2026d531004d01269b7802c808f54ac0134045aa7600b2021d3a500590106a07802c807f1094016403d8b6e00b201dc5b5005900d611580268067089c013402f87ca009a015c3e3004d007e1f38026802f457401340138812009a007c407004d000601380010026005c115907d001e007c07f8373234a0bbc00c401f8206004a00bc013001e005c07f81ef098a04c4a8640178026003c00b8373234a1d8c00c4017898a04c49684013804e00ac0078455000208ac05984610026469402f8373075a0bc4360822880270004007802b01660d5422a802f0012004c00b801f00ba0a9411a80310a5600cc0be874d03620182019c3b31dcd007e000802b0166003c1d5835508aa20dc02a8081003e070a017c0270002003c01580b306aa11541158195005e0a4401e80a105120a1ca90402f800200ac059800f032a008c017804502b200741c4402b801e1154078802b0522049c007845501e200ac148809501120462015c02b001e03c422a81c3005f05d4007861d046e05ca015c00f02ba00c40b9402583e6028a007c00f0002009400e80f9005a009c0b3802900560f648738df1084a12dc12c8b1c805700c415480ad03a2181c2f38ec28053059c0ae92e506721cb401880e102d6181c0af9590804b003c00090ab004e008c115817704e6486c287807114a5007e052921501861d6a000c1dd004e007c054800101ca0d04007807f013e02740428091022e167c1c78373028e12ac3008025027e010483e8757044e1c84569888b15a1007e054809f0002027401f80850462167a000c1dd013e077400f82dd007e077400f82dd006202a400091a500a2167a00fc01f001e0d040ee82af006600a401582a9013e00d43a9802e806b00b401a8023058600ec83c8dcb20da400c214842501622b4406582690f36096c7e5403b805a00d403c842515a209f402c4033a256001486b8a85006600c4026402981ea07741578753005e0b0c0969509007e00a40418684805f007c0ee8a85000a00ba014c67703ba007c054875300524e2403a4029825e07fc09680a900762a1401f849d005100ee013800505f643c483a83fd221d00a601f85610b3d007e0ee801f009e00a2015c0a9005605640b08d4701d203ba014c0290057469407a84ec805307740158643015203d40968083016a0a040478a85008600a2015c1dd003e03d4015401f8c32187c16e400f803e003c0ee401f803e0b740078a85000a00ec021804701fa))) (q (ReplayFast.packedGroup 4 0xb743ad8629065a0a9c8cc8a3d003a08f41d9400580120774005800505ba0ee4006c03100d6017a002c009003a0abc15a82bf0b421c7c05b87530772436c85d908d000a5622005c023066a0004005873f068227d4006806f056a0044026806b164a004c5429199267a204c13181c900ad004e00480010b16051c1a8821b043a00c42b0837503961fe43fb8197244e223c9f24011801a01bc0a3800b0e7e0d44000803910ae221442987f700761a0c035802106ea0f8410e876f150a1ac408f400d8002002c1a081d103a6070468c875b001a00145428b6d002200ec89b808510a621743fb88110002008c004803b043a190c1a8821b00d6008402e837507c205445688b21044655b40cb80a68023000414c804d008a2c92006c00103a2070468c875b0d0627d40068a8516da004401d913710ae221499f819e8023000414c804d00ea2c92006c75b03a23b0c2f3873f0586024443e83ff071603b2005c3592466050a004c1870003002c00f800900021dcc5318a6700765104006885d1022005a006c0230016007c00480010ee6298c533803b2882215c442885126120f840158a57267a35543588a5f01060104029807f066a035c5298721024a55b4161875a8003002c004801f00020f84015922d14ad0006000801f0012002c52f8a671196) (q (ReplayFast.packedGroup 3 0x1e458d40058006002400380048013024c00140078012008c18d400580d65472001c001000a000c89d885d102200d40454003800e02ac005800317a6013c57740038056000a005c00903020012003c3f507c2000c5e983e10006013c1fc8aee800700040028035001e202c42592a700064a0c000816d000a00d401380471649000e01180090002001439080270166000c03d846915c20a62002c0050be617bc2f18341000e1d24004800100d601341d9835b138e2bba003c0050be617bc2f685e300722174408801707c20d32002c00b003a0774002800d055e0ad415f85a10e3e1d4c0358006801b0b7400680090046) (ReplayFast.packedGroup 1 0x62304000804d000600140728205000e065c0804007800600141028063028e03943b989c9233a511434183431642)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38622 : (runProg 6 (evenMask 217) (s38622,get4 s38622 0) p38622).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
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
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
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
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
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
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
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
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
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
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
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
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h29 h40 h64 h70 h78 h87 h90 h94 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u93 := (R u29 Z1466 29)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s38622 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3578,Z7571,(R u1 Z3 1)⟩,⟨(R u78 Z815 78),Z4795,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R (R Z1647 u28 28) u64 64),Z5789,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u113 Z2521 113),(R (R Z7015 u64 64) u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z172,Z3827,(R Z7681 u64 64),Z172⟩,⟨Z1031,Z4960,Z1031,Z1031⟩,⟨Z1874,(R Z6469 u40 40),Z1874,Z1874⟩,⟨(R u113 Z2726 113),(R (R Z7182 u16 16) u40 40),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u87 Z345 87),Z4224,(R (R Z7790 u64 64) u94 94),(R u87 Z345 87)⟩,⟨(R u87 Z1192 87),(R Z5274 u124 124),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2083,(R Z6812 u40 40),Z2083,Z2083⟩,⟨Z2881,(R Z7328 u16 16),Z2881,Z2881⟩⟩,⟨⟨(R u107 Z557 107),Z4575,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1383 u28 28),Z5468,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2247 43),(R (R (R Z6926 u16 16) u40 40) u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3319,Z7432,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3653,(R Z7598 u94 94),(R u65 Z31 65)⟩,⟨Z906,(R Z4846 u124 124),Z906,Z906⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5825 u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2553 113),(R Z7056 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z188,Z3881,(R Z7711 u64 64),Z188⟩,⟨Z1096,(R Z5018 u124 124),Z1096,Z1096⟩,⟨(R u45 Z1905 45),(R Z6658 u40 40),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2773,(R Z7228 u28 28),Z2773,Z2773⟩⟩,⟨⟨Z396,Z4288,(R (R Z7822 u40 40) u64 64),Z396⟩,⟨Z1219,(R Z5300 u124 124),Z1219,Z1219⟩,⟨Z2099,(R Z6840 u28 28),Z2099,Z2099⟩,⟨Z2946,(R (R (R Z7356 u16 16) u28 28) u40 40),Z2946,Z2946⟩⟩,⟨⟨Z604,Z4630,Z604,Z604⟩,⟨Z1409,Z5495,Z1409,Z1409⟩,⟨(R u45 Z2301 45),(R Z6947 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3378,(R (R Z7455 u40 40) u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3715,(R Z7633 u28 28),(R u65 Z65 65)⟩,⟨(R u87 Z969 87),(R Z4880 u124 124),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1778,(R Z5994 u94 94),Z1778,Z1778⟩,⟨Z2626,(R Z7098 u94 94),Z2626,Z2626⟩⟩,⟨⟨(R Z244 u70 70),Z4028,(R Z7744 u28 28),(R Z244 u70 70)⟩,⟨Z1112,(R Z5048 u124 124),Z1112,Z1112⟩,⟨(R Z1967 u40 40),(R Z6738 u28 28),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u127 Z2821 127),(R (R Z7259 u40 40) u94 94),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4358 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1238,Z5359,Z1238,Z1238⟩,⟨Z2197,(R Z6857 u40 40),Z2197,Z2197⟩,⟨(R u107 Z3045 107),(R (R Z7383 u16 16) u40 40),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4698 u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u29 Z1470 29),Z5681,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z6970 u64 64) u70 70),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3463,(R Z7485 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3769,(R Z7656 u94 94),(R u65 Z127 65)⟩,⟨Z1008,Z4931,Z1008,Z1008⟩,⟨Z1833,Z6350,Z1833,Z1833⟩,⟨(R Z2676 u124 124),(R Z7140 u94 94),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z321 u23 23),Z4102,(R Z7771 u94 94),(R Z321 u23 23)⟩,⟨(R u87 Z1176 87),Z5216,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2026,Z6781,Z2026,Z2026⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7302 u16 16),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u78 Z503 78),Z4553,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u26 Z1312 26),Z5393,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2225 43),(R (R Z6892 u70 70) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u127 Z3244 127),Z7412,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z752,Z4769,Z752,Z752⟩,⟨Z1572,(R Z5758 u124 124),Z1572,Z1572⟩,⟨(R u49 Z2505 49),(R (R Z6994 u28 28) u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3519,(R (R Z7530 u28 28) u64 64),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,Z7576,(R u65 Z19 65)⟩,⟨Z821,Z4804,Z821,Z821⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z5796,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2525 49),(R (R Z7021 u64 64) u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z176,Z3831,(R Z7694 u28 28),Z176⟩,⟨Z1035,Z4992,Z1035,Z1035⟩,⟨Z1878,(R (R Z6545 u28 28) u40 40),Z1878,Z1878⟩,⟨(R Z2755 u62 62),Z7191,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z354,Z4234,(R (R Z7795 u64 64) u94 94),Z354⟩,⟨(R u87 Z1196 87),Z5280,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2087,(R Z6819 u28 28),Z2087,Z2087⟩,⟨Z2885,(R Z7335 u16 16),Z2885,Z2885⟩⟩,⟨⟨Z567,(R Z4579 u124 124),Z567,Z567⟩,⟨Z1388,Z5476,Z1388,Z1388⟩,⟨(R u43 Z2251 43),(R Z6933 u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3328,Z7436,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3672,(R Z7602 u94 94),(R u1 Z36 1)⟩,⟨(R Z931 u90 90),Z4862,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1744,Z5838,Z1744,Z1744⟩,⟨(R u113 Z2557 113),(R (R Z7062 u16 16) u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z192,Z3984,(R Z7731 u64 64),Z192⟩,⟨Z1100,(R Z5026 u124 124),Z1100,Z1100⟩,⟨(R u109 Z1930 109),(R Z6716 u70 70),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u126 Z2777 126),(R Z7238 u28 28),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R Z400 u70 70),(R Z4304 u124 124),(R Z7835 u40 40),(R Z400 u70 70)⟩,⟨(R Z1223 u23 23),Z5315,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6844 u28 28),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u26 Z2962 26),(R (R Z7362 u16 16) u94 94),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z608,(R Z4640 u124 124),Z608,Z608⟩,⟨Z1444,(R Z5503 u124 124),Z1444,Z1444⟩,⟨(R u45 Z2312 45),(R (R Z6958 u64 64) u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3392,(R Z7459 u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3733,(R (R Z7643 u28 28) u94 94),(R Z87 u70 70)⟩,⟨(R u87 Z979 87),Z4890,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1782,(R Z6054 u70 70),Z1782,Z1782⟩,⟨Z2645,Z7111,Z2645,Z2645⟩⟩,⟨⟨Z263,(R Z4040 u124 124),(R Z7749 u28 28),Z263⟩,⟨Z1121,Z5198,Z1121,Z1121⟩,⟨Z1981,Z6746,Z1981,Z1981⟩,⟨(R u127 (R u87 Z2828 87) 127),(R (R Z7264 u64 64) u94 94),(R u127 (R u87 Z2828 87) 127),(R u127 (R u87 Z2828 87) 127)⟩⟩,⟨⟨(R u26 Z462 26),Z4480,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1242,Z5375,Z1242,Z1242⟩,⟨(R Z2204 u110 110),(R Z6869 u40 40),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R Z3076 u28 28),(R (R (R Z7387 u16 16) u40 40) u64 64),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u78 Z698 78),Z4734,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u29 Z1474 29),Z5688,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6975 u70 70),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3488,(R Z7503 u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z141,Z3795,(R Z7661 u40 40),Z141⟩,⟨Z1018,Z4937,Z1018,Z1018⟩,⟨Z1847,Z6406,Z1847,Z1847⟩,⟨(R Z2680 u124 124),Z7155,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z330,(R Z4110 u124 124),(R Z7777 u94 94),Z330⟩,⟨(R u87 Z1180 87),Z5248,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z2043 u111 111),(R Z6787 u40 40),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2869,(R (R Z7306 u16 16) u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u43 Z519 43),Z4558,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1316 26),Z5408,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2230 107),(R (R Z6900 u64 64) u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),(R Z7417 u40 40),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩,⟨⟨(R Z772 u111 111),Z4776,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u29 Z1584 29),Z5764,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u113 Z2509 113),(R (R Z6998 u28 28) u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3528,(R Z7534 u94 94),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,Z7583,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4808,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1669,Z5802,Z1669,Z1669⟩,⟨(R u49 Z2529 49),(R (R Z7025 u40 40) u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z180,Z3860,(R (R Z7699 u40 40) u94 94),Z180⟩,⟨Z1039,Z4998,Z1039,Z1039⟩,⟨Z1884,(R (R Z6578 u40 40) u94 94),Z1884,Z1884⟩,⟨(R Z2759 u62 62),(R Z7196 u40 40),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z4242 u124 124),(R Z7804 u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1201,Z5287,Z1201,Z1201⟩,⟨Z2091,Z6827,Z2091,Z2091⟩,⟨Z2889,(R (R Z7342 u16 16) u64 64),Z2889,Z2889⟩⟩,⟨⟨(R Z589 u28 28),Z4600,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1393,Z5483,Z1393,Z1393⟩,⟨(R u107 Z2272 107),(R (R Z6937 u70 70) u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3352,(R (R Z7444 u28 28) u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3683,(R Z7611 u64 64),(R u1 Z40 1)⟩,⟨Z936,Z4868,Z936,Z936⟩,⟨Z1768,Z5853,Z1768,Z1768⟩,⟨(R u49 Z2588 49),(R Z7073 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4010,(R (R (R Z7735 u28 28) u40 40) u94 94),(R u1 Z200 1)⟩,⟨Z1104,(R Z5033 u124 124),Z1104,Z1104⟩,⟨Z1943,(R (R Z6722 u70 70) u94 94),Z1943,Z1943⟩,⟨Z2787,Z7246,Z2787,Z2787⟩⟩,⟨⟨Z404,Z4330,Z404,Z404⟩,⟨(R u87 Z1228 87),Z5321,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6848 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2996 u90 90) u124 124),(R (R Z7366 u16 16) u94 94),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z614,Z4674,Z614,Z614⟩,⟨(R (R Z1461 u90 90) u124 124),Z5666,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R (R Z6962 u70 70) u94 94),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125)⟩,⟨Z3432,Z7471,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3758,(R Z7648 u28 28),(R u1 Z92 1)⟩,⟨Z992,(R Z4898 u124 124),Z992,Z992⟩,⟨(R u43 Z1801 43),(R Z6134 u94 94),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2650,(R Z7122 u40 40),Z2650,Z2650⟩⟩,⟨⟨(R Z271 u14 14),Z4074,(R (R Z7755 u28 28) u40 40),(R Z271 u14 14)⟩,⟨Z1134,Z5202,Z1134,Z1134⟩,⟨(R (R Z1994 u70 70) u110 110),(R Z6755 u94 94),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨(R u127 (R u87 Z2833 87) 127),(R Z7293 u16 16),(R u127 (R u87 Z2833 87) 127),(R u127 (R u87 Z2833 87) 127)⟩⟩,⟨⟨(R u26 Z475 26),Z4490,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1254,(R Z5379 u124 124),Z1254,Z1254⟩,⟨(R u43 Z2213 43),(R (R Z6873 u40 40) u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7399,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),Z4742,(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110)⟩,⟨(R u29 Z1480 29),Z5698,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R (R Z2482 u110 110) u111 111),(R Z6980 u70 70),(R (R Z2482 u110 110) u111 111),(R (R Z2482 u110 110) u111 111)⟩,⟨Z3496,(R Z7513 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z159,Z3811,Z7669,Z159⟩,⟨Z1022,Z4945,Z1022,Z1022⟩,⟨Z1861,Z6422,Z1861,Z1861⟩,⟨(R u49 Z2694 49),(R Z7160 u40 40),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u87 Z334 87),Z4196,(R (R Z7782 u40 40) u94 94),(R u87 Z334 87)⟩,⟨(R u87 Z1184 87),Z5254,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R Z2048 u111 111),Z6795,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2873,(R (R Z7319 u16 16) u64 64),Z2873,Z2873⟩⟩,⟨⟨(R u43 Z531 43),Z4565,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 Z1326 26),Z5446,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2238 107),(R (R Z6908 u70 70) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z7422 u64 64),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R Z776 u111 111),Z4780,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u127 Z1608 127),Z5770,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u113 Z2513 113),(R (R (R Z7003 u40 40) u70 70) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3550,(R Z7540 u40 40),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3635,(R Z7593 u28 28),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4840,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1678,(R Z5808 u124 124),Z1678,Z1678⟩,⟨(R u113 Z2549 113),(R Z7032 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z184,Z3864,(R Z7703 u94 94),Z184⟩,⟨(R u87 Z1071 87),Z5014,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1888,(R Z6606 u40 40),Z1888,Z1888⟩,⟨(R u126 Z2768 126),Z7204,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z385,Z4274,(R Z7816 u64 64),Z385⟩,⟨Z1215,Z5294,Z1215,Z1215⟩,⟨Z2095,(R Z6833 u40 40),Z2095,Z2095⟩,⟨(R u113 Z2921 113),(R Z7351 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z594,(R Z4610 u124 124),Z594,Z594⟩,⟨Z1399,Z5489,Z1399,Z1399⟩,⟨(R Z2294 u124 124),(R Z6941 u70 70),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3363,(R Z7451 u28 28),Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3707,(R Z7619 u40 40),(R u1 Z44 1)⟩,⟨Z960,Z4872,Z960,Z960⟩,⟨Z1772,Z5978,Z1772,Z1772⟩,⟨(R u113 Z2605 113),Z7079,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4018,(R (R Z7739 u28 28) u94 94),(R u65 Z232 65)⟩,⟨Z1108,Z5042,Z1108,Z1108⟩,⟨Z1962,(R Z6732 u16 16),Z1962,Z1962⟩,⟨(R (R Z2812 u23 23) u63 63),(R Z7254 u28 28),(R (R Z2812 u23 23) u63 63),(R (R Z2812 u23 23) u63 63)⟩⟩,⟨⟨Z429,Z4338,Z429,Z429⟩,⟨(R u87 Z1232 87),Z5353,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2177,(R Z6852 u94 94),Z2177,Z2177⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z7372 u16 16),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨Z618,(R Z4682 u124 124),Z618,Z618⟩,⟨(R (R Z1465 u90 90) u124 124),Z5674,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6966 u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3437,(R Z7477 u40 40),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R Z7652 u94 94),(R u65 Z117 65)⟩,⟨Z999,Z4927,Z999,Z999⟩,⟨(R u107 Z1819 107),Z6298,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2664,(R Z7134 u28 28),Z2664,Z2664⟩⟩,⟨⟨Z305,Z4088,(R Z7759 u28 28),Z305⟩,⟨(R (R Z1145 u70 70) u94 94),Z5210,(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨(R Z2018 u40 40),(R (R Z6770 u16 16) u94 94),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2847,(R (R Z7297 u16 16) u28 28),Z2847,Z2847⟩⟩,⟨⟨(R u78 Z492 78),Z4498,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R Z1301 u90 90) u93 93),Z5385,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u43 Z2219 43),(R Z6887 u70 70),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),Z7404,(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R Z747 u16 16),Z4746,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 (R u26 Z1520 26) 29),Z5754,(R u29 (R u26 Z1520 26) 29),(R u29 (R u26 Z1520 26) 29)⟩,⟨(R Z2486 u111 111),(R (R Z6986 u40 40) u70 70),(R Z2486 u111 111),(R Z2486 u111 111)⟩,⟨Z3505,(R (R Z7525 u28 28) u40 40),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z164,Z3818,(R Z7675 u40 40),Z164⟩,⟨Z1027,Z4954,Z1027,Z1027⟩,⟨Z1866,Z6438,Z1866,Z1866⟩,⟨(R u113 Z2713 113),(R Z7166 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z341,Z4216,(R (R (R Z7786 u40 40) u64 64) u94 94),Z341⟩,⟨(R u87 Z1188 87),Z5270,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2079,Z6801,Z2079,Z2079⟩,⟨Z2877,(R (R Z7323 u16 16) u94 94),Z2877,Z2877⟩⟩,⟨⟨(R u107 Z548 107),Z4570,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R u26 Z1330 26) u28 28),Z5464,(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨(R u43 Z2243 43),(R (R Z6919 u16 16) u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 Z3304 126),Z7427,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u78 Z807 78),Z4789,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u127 (R u87 Z1618 87) 127),(R Z5776 u124 124),(R u127 (R u87 Z1618 87) 127),(R u127 (R u87 Z1618 87) 127)⟩,⟨(R u113 Z2517 113),(R (R Z7007 u70 70) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3569,(R Z7554 u40 40),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,(R Z7572 u40 40),(R u1 Z4 1)⟩,⟨(R u78 Z816 78),(R Z4796 u124 124),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z5790,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨Z2522,(R (R Z7016 u40 40) u70 70),Z2522,Z2522⟩⟩,⟨⟨Z173,Z3828,Z7683,Z173⟩,⟨Z1032,Z4961,Z1032,Z1032⟩,⟨Z1875,(R Z6470 u40 40),Z1875,Z1875⟩,⟨Z2734,(R (R Z7187 u16 16) u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u87 Z346 87),Z4228,(R Z7791 u94 94),(R u87 Z346 87)⟩,⟨(R u87 Z1193 87),Z5277,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2084,Z6813,Z2084,Z2084⟩,⟨Z2882,(R (R Z7331 u16 16) u64 64),Z2882,Z2882⟩⟩,⟨⟨(R u107 Z558 107),Z4576,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1384 u28 28),Z5469,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u43 Z2248 43),(R (R Z6927 u16 16) u70 70),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3321,(R Z7433 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3654,(R (R Z7599 u40 40) u94 94),(R u65 Z32 65)⟩,⟨Z921,Z4859,Z921,Z921⟩,⟨Z1731,Z5828,Z1731,Z1731⟩,⟨(R u113 Z2554 113),(R (R Z7058 u16 16) u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z189,Z3974,(R Z7718 u40 40),Z189⟩,⟨Z1097,Z5021,Z1097,Z1097⟩,⟨(R u109 Z1918 109),(R (R Z6669 u40 40) u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u126 Z2774 126),(R Z7229 u94 94),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z397,Z4292,(R Z7826 u64 64),Z397⟩,⟨Z1220,Z5303,Z1220,Z1220⟩,⟨Z2100,(R Z6841 u28 28),Z2100,Z2100⟩,⟨(R u26 Z2950 26),(R (R Z7357 u16 16) u28 28),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨Z605,Z4632,Z605,Z605⟩,⟨Z1410,(R Z5496 u124 124),Z1410,Z1410⟩,⟨(R u45 Z2307 45),(R (R Z6949 u28 28) u70 70),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3380,(R Z7456 u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,(R Z7634 u94 94),(R u65 Z69 65)⟩,⟨Z970,Z4883,Z970,Z970⟩,⟨Z1779,(R Z6006 u40 40),Z1779,Z1779⟩,⟨Z2628,(R Z7101 u40 40),Z2628,Z2628⟩⟩,⟨⟨Z250,Z4032,(R Z7745 u28 28),Z250⟩,⟨Z1113,(R Z5051 u124 124),Z1113,Z1113⟩,⟨Z1970,(R Z6739 u94 94),Z1970,Z1970⟩,⟨(R u127 (R u87 Z2822 87) 127),(R Z7260 u94 94),(R u127 (R u87 Z2822 87) 127),(R u127 (R u87 Z2822 87) 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4360 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1239,(R Z5360 u124 124),Z1239,Z1239⟩,⟨Z2201,(R Z6862 u64 64),Z2201,Z2201⟩,⟨(R Z3073 u64 64),(R (R Z7384 u16 16) u40 40),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4700 u124 124),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u29 Z1471 29),Z5682,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z6972 u28 28) u70 70),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3464,(R Z7488 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,(R Z7657 u94 94),(R u65 Z128 65)⟩,⟨(R Z1011 u28 28),Z4932,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1837,(R Z6366 u94 94),Z1837,Z1837⟩,⟨Z2677,(R Z7141 u94 94),Z2677,Z2677⟩⟩,⟨⟨(R Z323 u23 23),Z4104,(R Z7772 u94 94),(R Z323 u23 23)⟩,⟨(R u87 Z1177 87),Z5217,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2028,(R Z6783 u28 28),Z2028,Z2028⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z7303 u16 16),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R Z509 u90 90),Z4554,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1313 26),(R Z5394 u124 124),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u107 Z2226 107),(R (R Z6895 u40 40) u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u127 Z3246 127),(R Z7413 u28 28),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z755,Z4772,Z755,Z755⟩,⟨(R u29 Z1573 29),Z5761,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u113 Z2506 113),(R (R (R Z6995 u28 28) u40 40) u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3521,(R Z7531 u94 94),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3616,(R Z7577 u64 64),(R u65 Z20 65)⟩,⟨Z828,Z4805,Z828,Z828⟩,⟨Z1657,Z5797,Z1657,Z1657⟩,⟨(R u49 Z2526 49),(R (R Z7022 u40 40) u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z177,Z3854,(R Z7695 u28 28),Z177⟩,⟨Z1036,Z4993,Z1036,Z1036⟩,⟨Z1879,(R (R Z6565 u28 28) u64 64),Z1879,Z1879⟩,⟨(R Z2756 u62 62),(R Z7192 u28 28),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z356,Z4236,(R (R Z7796 u64 64) u94 94),Z356⟩,⟨(R u87 Z1197 87),Z5281,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2088,(R Z6820 u94 94),Z2088,Z2088⟩,⟨Z2886,(R Z7336 u16 16),Z2886,Z2886⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4580 u124 124),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1389,Z5477,Z1389,Z1389⟩,⟨(R u43 Z2252 43),(R Z6934 u70 70),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3337,(R Z7438 u40 40),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3675,(R Z7603 u94 94),(R u1 Z37 1)⟩,⟨Z932,Z4863,Z932,Z932⟩,⟨Z1754,(R Z5840 u124 124),Z1754,Z1754⟩,⟨(R u113 Z2558 113),Z7068,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z193,Z3992,(R Z7732 u64 64),Z193⟩,⟨Z1101,Z5030,Z1101,Z1101⟩,⟨(R u109 Z1931 109),(R Z6718 u70 70),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u126 Z2778 126),(R Z7239 u94 94),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R Z401 u70 70),Z4322,(R (R Z7836 u40 40) u64 64),(R Z401 u70 70)⟩,⟨(R Z1224 u23 23),Z5317,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6845 u28 28),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u26 Z2966 26),(R (R Z7363 u16 16) u94 94),(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨Z610,Z4652,Z610,Z610⟩,⟨Z1447,Z5663,Z1447,Z1447⟩,⟨(R u109 Z2322 109),(R Z6959 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3399,(R (R Z7460 u64 64) u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z88,Z3735,(R Z7645 u28 28),Z88⟩,⟨Z986,(R Z4891 u124 124),Z986,Z986⟩,⟨Z1784,(R (R Z6066 u70 70) u94 94),Z1784,Z1784⟩,⟨Z2646,(R Z7112 u40 40),Z2646,Z2646⟩⟩,⟨⟨(R Z268 u14 14),Z4054,(R Z7751 u28 28),(R Z268 u14 14)⟩,⟨Z1122,Z5199,Z1122,Z1122⟩,⟨(R Z1990 u110 110),(R Z6747 u64 64),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u127 Z2830 127),(R Z7280 u40 40),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨Z463,Z4482,Z463,Z463⟩,⟨Z1243,Z5376,Z1243,Z1243⟩,⟨(R Z2206 u110 110),(R Z6870 u40 40),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7391 u16 16) u64 64),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u110 110),Z4736,(R (R u78 (R Z719 u70 70) 78) u110 110),(R (R u78 (R Z719 u70 70) 78) u110 110)⟩,⟨(R u29 Z1475 29),(R Z5690 u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2479,(R (R Z6976 u40 40) u70 70),Z2479,Z2479⟩,⟨Z3489,(R Z7506 u40 40),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z150,Z3799,(R Z7666 u64 64),Z150⟩,⟨Z1019,Z4940,Z1019,Z1019⟩,⟨Z1853,(R Z6410 u28 28),Z1853,Z1853⟩,⟨(R u49 Z2682 49),(R Z7157 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z331,(R Z4112 u124 124),(R Z7778 u94 94),Z331⟩,⟨(R u87 Z1181 87),Z5249,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z2044 u111 111),Z6788,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2870,(R (R Z7310 u16 16) u28 28),Z2870,Z2870⟩⟩,⟨⟨(R u43 Z521 43),Z4560,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u26 Z1317 26),(R Z5409 u124 124),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2232 107),(R Z6904 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),Z7418,(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩,⟨⟨(R Z773 u111 111),Z4777,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u87 Z1603 87),(R Z5765 u124 124),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u113 Z2510 113),(R (R Z6999 u28 28) u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3545,(R Z7535 u94 94),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,(R Z7587 u64 64),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4809,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1670,Z5803,Z1670,Z1670⟩,⟨(R u49 Z2530 49),(R (R (R Z7026 u40 40) u64 64) u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z181,Z3861,(R Z7700 u94 94),Z181⟩,⟨Z1040,(R Z4999 u124 124),Z1040,Z1040⟩,⟨Z1885,(R (R Z6597 u64 64) u94 94),Z1885,Z1885⟩,⟨(R Z2760 u62 62),Z7197,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z4244 u124 124),(R Z7805 u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1212,Z5288,Z1212,Z1212⟩,⟨Z2092,(R Z6828 u64 64),Z2092,Z2092⟩,⟨Z2890,(R (R Z7343 u16 16) u28 28),Z2890,Z2890⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4602,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1394,Z5484,Z1394,Z1394⟩,⟨(R u107 Z2273 107),(R Z6938 u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3353,(R (R Z7447 u28 28) u40 40),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3684,(R Z7612 u40 40),(R u1 Z41 1)⟩,⟨(R Z957 u23 23),Z4869,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1769,(R Z5854 u124 124),Z1769,Z1769⟩,⟨(R u113 Z2602 113),Z7075,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4012,(R (R Z7736 u28 28) u94 94),(R u1 Z206 1)⟩,⟨Z1105,Z5037,Z1105,Z1105⟩,⟨Z1950,(R Z6724 u70 70),Z1950,Z1950⟩,⟨(R (R Z2809 u23 23) u63 63),(R Z7247 u64 64),(R (R Z2809 u23 23) u63 63),(R (R Z2809 u23 23) u63 63)⟩⟩,⟨⟨(R Z405 u70 70),Z4331,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u87 Z1229 87),Z5322,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2155,(R Z6849 u94 94),Z2155,Z2155⟩,⟨Z2999,(R (R Z7368 u16 16) u94 94),Z2999,Z2999⟩⟩,⟨⟨Z615,Z4676,Z615,Z615⟩,⟨(R (R Z1462 u90 90) u124 124),Z5667,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u45 Z2330 45),(R Z6963 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3433,(R Z7474 u40 40),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3759,(R Z7649 u28 28),(R u1 Z100 1)⟩,⟨Z993,Z4921,Z993,Z993⟩,⟨(R u43 Z1802 43),Z6182,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2651,(R (R Z7128 u28 28) u94 94),Z2651,Z2651⟩⟩,⟨⟨(R Z272 u14 14),Z4076,(R (R Z7756 u28 28) u40 40),(R Z272 u14 14)⟩,⟨(R (R Z1142 u70 70) u94 94),Z5203,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨(R (R Z1995 u70 70) u110 110),(R Z6758 u40 40),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨Z2840,(R Z7294 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R Z481 u14 14),Z4492,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u29 (R u26 Z1255 26) 29),Z5382,(R u29 (R u26 Z1255 26) 29),(R u29 (R u26 Z1255 26) 29)⟩,⟨(R u43 Z2214 43),(R Z6877 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 Z3195 126),Z7400,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),Z4743,(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110)⟩,⟨(R u29 Z1484 29),(R Z5699 u124 124),(R u29 Z1484 29),(R u29 Z1484 29)⟩,⟨(R (R Z2483 u110 110) u111 111),(R (R Z6981 u64 64) u70 70),(R (R Z2483 u110 110) u111 111),(R (R Z2483 u110 110) u111 111)⟩,⟨Z3498,Z7517,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z160,Z3813,(R Z7672 u64 64),Z160⟩,⟨Z1024,Z4947,Z1024,Z1024⟩,⟨(R Z1862 u40 40),(R Z6426 u40 40),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u49 Z2699 49),(R Z7161 u40 40),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z335,Z4206,(R (R Z7783 u40 40) u94 94),Z335⟩,⟨(R u87 Z1185 87),(R Z5255 u124 124),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2076,(R Z6796 u28 28),Z2076,Z2076⟩,⟨Z2874,(R Z7320 u16 16),Z2874,Z2874⟩⟩,⟨⟨(R u107 Z542 107),Z4566,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u26 Z1327 26),Z5448,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2239 107),(R Z6913 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7424 u28 28),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u78 Z804 78),(R Z4781 u124 124),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u87 Z1615 87),(R Z5771 u124 124),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2514 113),(R (R Z7004 u70 70) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3551,(R Z7546 u40 40),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3639,(R Z7595 u28 28),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4843,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5811 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2550 113),(R (R Z7033 u64 64) u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z185,Z3866,(R (R Z7704 u64 64) u94 94),Z185⟩,⟨(R u87 Z1072 87),Z5015,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1889,(R Z6626 u64 64),Z1889,Z1889⟩,⟨(R u126 Z2769 126),Z7215,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z386,Z4276,(R Z7818 u40 40),Z386⟩,⟨Z1216,(R Z5295 u124 124),Z1216,Z1216⟩,⟨Z2096,Z6834,Z2096,Z2096⟩,⟨(R u113 Z2928 113),(R (R Z7352 u16 16) u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z597,(R Z4612 u124 124),Z597,Z597⟩,⟨Z1400,Z5490,Z1400,Z1400⟩,⟨(R u45 Z2297 45),(R Z6942 u70 70),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3372,(R (R Z7452 u28 28) u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,(R Z7620 u40 40),(R u1 Z45 1)⟩,⟨(R Z962 u23 23),(R Z4873 u124 124),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1773,(R Z5989 u28 28),Z1773,Z1773⟩,⟨(R u113 Z2614 113),(R Z7086 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4020,(R (R (R Z7740 u28 28) u64 64) u94 94),(R u65 Z233 65)⟩,⟨Z1109,Z5043,Z1109,Z1109⟩,⟨Z1963,Z6733,Z1963,Z1963⟩,⟨(R (R Z2813 u23 23) u63 63),(R Z7255 u28 28),(R (R Z2813 u23 23) u63 63),(R (R Z2813 u23 23) u63 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4350,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u87 Z1233 87),Z5354,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2178,(R Z6853 u94 94),Z2178,Z2178⟩,⟨(R u107 Z3041 107),(R (R Z7376 u16 16) u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4684 u124 124),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u29 Z1467 29),Z5675,(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6967 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3439,(R (R Z7478 u40 40) u64 64),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R Z7653 u94 94),(R u65 Z118 65)⟩,⟨Z1001,Z4928,Z1001,Z1001⟩,⟨(R u107 Z1827 107),Z6302,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2670,(R Z7137 u94 94),Z2670,Z2670⟩⟩,⟨⟨Z309,Z4090,(R (R Z7762 u28 28) u64 64),Z309⟩,⟨(R (R Z1146 u70 70) u94 94),Z5212,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨(R Z2020 u40 40),(R (R Z6773 u16 16) u40 40),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2853,(R (R Z7298 u16 16) u94 94),Z2853,Z2853⟩⟩,⟨⟨(R u78 Z496 78),Z4500,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R (R Z1302 u90 90) u93 93),Z5386,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u43 Z2222 43),(R Z6888 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R Z7405 u40 40),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R Z748 u16 16),Z4747,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1521 29),Z5755,(R u29 Z1521 29),(R u29 Z1521 29)⟩,⟨(R u49 Z2491 49),(R Z6990 u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3506,(R Z7526 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z165,Z3820,(R Z7676 u40 40),Z165⟩,⟨Z1028,Z4956,Z1028,Z1028⟩,⟨Z1867,Z6442,Z1867,Z1867⟩,⟨(R u113 Z2714 113),(R Z7173 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u87 Z342 87),Z4218,(R Z7787 u94 94),(R u87 Z342 87)⟩,⟨(R u87 Z1189 87),Z5271,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2080,Z6806,Z2080,Z2080⟩,⟨Z2878,(R Z7324 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u107 Z551 107),Z4572,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R u26 Z1333 26) u28 28),Z5465,(R (R u26 Z1333 26) u28 28),(R (R u26 Z1333 26) u28 28)⟩,⟨(R u43 Z2244 43),(R (R Z6920 u16 16) u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 Z3306 126),(R Z7428 u40 40),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z808,Z4790,Z808,Z808⟩,⟨Z1625,Z5779,Z1625,Z1625⟩,⟨(R u113 Z2518 113),(R (R (R Z7008 u64 64) u70 70) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3572,Z7567,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3591,Z7573,(R u1 Z8 1)⟩,⟨(R u78 Z818 78),Z4801,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5791,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),(R Z7018 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z174,Z3829,(R Z7684 u64 64),Z174⟩,⟨Z1033,Z4962,Z1033,Z1033⟩,⟨Z1876,(R Z6530 u64 64),Z1876,Z1876⟩,⟨Z2737,Z7189,Z2737,Z2737⟩⟩,⟨⟨Z348,Z4230,(R Z7792 u94 94),Z348⟩,⟨(R u87 Z1194 87),Z5278,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2085,(R Z6817 u64 64),Z2085,Z2085⟩,⟨Z2883,(R (R Z7333 u16 16) u28 28),Z2883,Z2883⟩⟩,⟨⟨Z559,(R Z4577 u124 124),Z559,Z559⟩,⟨(R Z1385 u28 28),(R Z5470 u124 124),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2249 43),(R (R Z6928 u16 16) u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3322,(R Z7434 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3656,(R Z7600 u94 94),(R u65 Z34 65)⟩,⟨Z922,Z4860,Z922,Z922⟩,⟨Z1742,(R Z5829 u124 124),Z1742,Z1742⟩,⟨(R u113 Z2555 113),(R (R Z7059 u16 16) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z190,Z3976,(R (R Z7722 u40 40) u64 64),Z190⟩,⟨Z1098,Z5022,Z1098,Z1098⟩,⟨(R u109 Z1924 109),(R Z6713 u70 70),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u126 Z2775 126),(R Z7232 u40 40),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z398,Z4294,(R Z7833 u40 40),Z398⟩,⟨Z1221,(R Z5304 u124 124),Z1221,Z1221⟩,⟨Z2101,(R (R Z6842 u28 28) u40 40),Z2101,Z2101⟩,⟨(R u26 Z2956 26),(R (R Z7360 u16 16) u28 28),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨Z606,Z4636,Z606,Z606⟩,⟨Z1411,Z5499,Z1411,Z1411⟩,⟨(R u45 Z2308 45),(R (R Z6950 u70 70) u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3382,(R Z7457 u94 94),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R Z7637 u40 40),(R u65 Z70 65)⟩,⟨Z971,(R Z4886 u124 124),Z971,Z971⟩,⟨Z1780,(R Z6042 u70 70),Z1780,Z1780⟩,⟨Z2633,(R Z7108 u28 28),Z2633,Z2633⟩⟩,⟨⟨Z251,Z4036,(R (R Z7747 u28 28) u64 64),Z251⟩,⟨Z1114,Z5193,Z1114,Z1114⟩,⟨Z1972,(R Z6742 u40 40),Z1972,Z1972⟩,⟨(R u87 Z2823 87),(R Z7261 u94 94),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z455,Z4474,Z455,Z455⟩,⟨Z1240,Z5373,Z1240,Z1240⟩,⟨(R Z2202 u110 110),(R Z6863 u40 40),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z7385 u16 16) u40 40),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4710 u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u29 Z1472 29),Z5683,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6973 u70 70) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3465,(R Z7492 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,(R Z7658 u94 94),(R u65 Z130 65)⟩,⟨Z1016,Z4933,Z1016,Z1016⟩,⟨Z1840,(R Z6378 u40 40),Z1840,Z1840⟩,⟨(R Z2678 u124 124),(R (R Z7144 u64 64) u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z328,Z4106,(R (R Z7775 u64 64) u94 94),Z328⟩,⟨(R u87 Z1178 87),Z5218,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2032,(R Z6784 u94 94),Z2032,Z2032⟩,⟨Z2867,(R Z7304 u16 16),Z2867,Z2867⟩⟩,⟨⟨Z512,Z4555,Z512,Z512⟩,⟨(R u26 Z1314 26),(R Z5400 u124 124),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u107 Z2228 107),(R Z6897 u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u127 Z3255 127),(R Z7414 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z756,Z4774,Z756,Z756⟩,⟨(R u29 Z1575 29),Z5762,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u113 Z2507 113),(R (R Z6996 u28 28) u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3524,(R Z7532 u94 94),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3617,(R Z7578 u28 28),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4806,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1658,Z5798,Z1658,Z1658⟩,⟨(R u49 Z2527 49),(R (R Z7023 u40 40) u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z178,Z3858,(R (R Z7696 u28 28) u64 64),Z178⟩,⟨Z1037,Z4994,Z1037,Z1037⟩,⟨Z1880,(R Z6570 u94 94),Z1880,Z1880⟩,⟨Z2757,(R Z7193 u94 94),Z2757,Z2757⟩⟩,⟨⟨Z359,Z4238,(R Z7797 u40 40),Z359⟩,⟨(R u87 Z1199 87),(R Z5282 u124 124),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2089,(R Z6823 u40 40),Z2089,Z2089⟩,⟨Z2887,(R (R Z7337 u16 16) u40 40),Z2887,Z2887⟩⟩,⟨⟨(R Z587 u16 16),Z4592,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1390,(R Z5478 u124 124),Z1390,Z1390⟩,⟨(R u107 Z2269 107),(R Z6935 u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3339,Z7442,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3679,(R (R Z7604 u64 64) u94 94),(R u1 Z38 1)⟩,⟨(R Z933 u90 90),Z4864,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1755,Z5843,Z1755,Z1755⟩,⟨(R u49 Z2576 49),Z7069,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z194,Z4002,(R (R Z7733 u28 28) u94 94),Z194⟩,⟨Z1102,Z5031,Z1102,Z1102⟩,⟨(R u109 Z1936 109),(R Z6719 u70 70),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u126 Z2780 126),Z7240,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R Z402 u70 70),Z4324,(R Z7837 u40 40),(R Z402 u70 70)⟩,⟨(R Z1226 u23 23),Z5318,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6846 u28 28),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u126 Z2978 126),(R (R (R Z7364 u16 16) u40 40) u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z612,Z4656,Z612,Z612⟩,⟨Z1456,Z5664,Z1456,Z1456⟩,⟨(R u109 Z2324 109),(R Z6960 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3401,(R Z7462 u40 40),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3738,(R (R Z7646 u28 28) u40 40),(R u1 Z89 1)⟩,⟨Z989,Z4894,Z989,Z989⟩,⟨(R u43 Z1789 43),(R (R Z6078 u40 40) u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2647,Z7113,Z2647,Z2647⟩⟩,⟨⟨(R Z269 u14 14),Z4056,(R (R Z7753 u28 28) u64 64),(R Z269 u14 14)⟩,⟨Z1125,Z5200,Z1125,Z1125⟩,⟨(R (R Z1991 u70 70) u110 110),Z6752,(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨(R u127 (R u87 Z2831 87) 127),(R Z7281 u40 40),(R u127 (R u87 Z2831 87) 127),(R u127 (R u87 Z2831 87) 127)⟩⟩,⟨⟨(R u26 Z469 26),Z4484,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1246,Z5377,Z1246,Z1246⟩,⟨(R u43 Z2211 43),(R Z6871 u40 40),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R Z7396 u16 16) u64 64),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z4739,(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨(R u29 Z1477 29),Z5693,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2480,(R Z6977 u70 70),Z2480,Z2480⟩,⟨Z3491,Z7507,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z152,Z3800,(R Z7667 u40 40),Z152⟩,⟨Z1020,Z4942,Z1020,Z1020⟩,⟨(R Z1858 u40 40),(R Z6414 u94 94),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u49 Z2687 49),(R Z7158 u40 40),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u87 Z332 87),Z4190,(R Z7779 u94 94),(R u87 Z332 87)⟩,⟨(R u87 Z1182 87),Z5250,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R Z2046 u111 111),Z6790,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2871,(R (R Z7311 u16 16) u94 94),Z2871,Z2871⟩⟩,⟨⟨(R u43 Z522 43),Z4562,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u26 Z1324 26),Z5444,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2233 107),(R Z6905 u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u127 (R Z3262 u111 111) 127),Z7419,(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩,⟨⟨(R Z774 u111 111),Z4778,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u127 Z1605 127),Z5768,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u113 Z2511 113),(R (R Z7001 u70 70) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3546,(R Z7536 u94 94),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,(R (R Z7588 u28 28) u94 94),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4810 u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1674 u94 94),(R Z5804 u124 124),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u49 Z2531 49),(R Z7027 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z182,Z3862,(R Z7701 u94 94),Z182⟩,⟨Z1042,Z5012,Z1042,Z1042⟩,⟨Z1886,(R (R Z6599 u64 64) u94 94),Z1886,Z1886⟩,⟨(R u126 Z2762 126),Z7200,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4266,(R (R Z7807 u40 40) u64 64),(R (R Z379 u16 16) u40 40)⟩,⟨Z1213,(R Z5289 u124 124),Z1213,Z1213⟩,⟨Z2093,(R Z6829 u28 28),Z2093,Z2093⟩,⟨Z2892,(R (R Z7344 u16 16) u94 94),Z2892,Z2892⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4604,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1395,(R Z5485 u124 124),Z1395,Z1395⟩,⟨(R u107 Z2275 107),(R Z6939 u70 70),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3357,(R Z7448 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3686,(R Z7617 u64 64),(R u1 Z42 1)⟩,⟨(R Z958 u23 23),Z4870,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1770,(R Z5857 u124 124),Z1770,Z1770⟩,⟨(R u113 Z2603 113),(R Z7076 u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z218,Z4014,(R (R Z7737 u28 28) u94 94),Z218⟩,⟨Z1106,Z5038,Z1106,Z1106⟩,⟨Z1960,(R (R Z6725 u40 40) u70 70),Z1960,Z1960⟩,⟨(R Z2810 u23 23),(R (R Z7248 u28 28) u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z406,Z4332,Z406,Z406⟩,⟨(R u87 Z1230 87),Z5323,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2175,(R (R Z6850 u40 40) u94 94),Z2175,Z2175⟩,⟨(R u43 Z3002 43),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z616,Z4678,Z616,Z616⟩,⟨(R (R Z1463 u90 90) u124 124),Z5668,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u45 Z2331 45),(R Z6964 u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3434,(R Z7475 u40 40),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,(R Z7650 u28 28),(R u65 Z115 65)⟩,⟨Z995,Z4922,Z995,Z995⟩,⟨(R u107 Z1815 107),(R Z6242 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2652,(R (R Z7131 u28 28) u40 40),Z2652,Z2652⟩⟩,⟨⟨(R Z273 u14 14),Z4082,(R (R Z7757 u28 28) u40 40),(R Z273 u14 14)⟩,⟨(R Z1143 u94 94),Z5204,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1996,(R Z6767 u16 16),Z1996,Z1996⟩,⟨Z2841,(R Z7295 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R u78 Z486 78),Z4494,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u29 (R u26 Z1261 26) 29),Z5383,(R u29 (R u26 Z1261 26) 29),(R u29 (R u26 Z1261 26) 29)⟩,⟨(R u43 Z2216 43),(R (R Z6885 u16 16) u70 70),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u126 (R (R Z3205 u110 110) u125 125) 126),(R Z7401 u28 28),(R u126 (R (R Z3205 u110 110) u125 125) 126),(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩⟩,⟨⟨Z724,Z4744,Z724,Z724⟩,⟨(R u29 Z1487 29),(R Z5702 u124 124),(R u29 Z1487 29),(R u29 Z1487 29)⟩,⟨(R (R Z2484 u110 110) u111 111),(R (R Z6982 u28 28) u70 70),(R (R Z2484 u110 110) u111 111),(R (R Z2484 u110 110) u111 111)⟩,⟨Z3500,(R (R Z7522 u28 28) u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z161,Z3816,(R Z7673 u40 40),Z161⟩,⟨Z1025,Z4948,Z1025,Z1025⟩,⟨(R Z1863 u40 40),Z6430,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u49 Z2700 49),(R (R Z7162 u40 40) u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u87 Z336 87),Z4208,(R (R Z7784 u40 40) u94 94),(R u87 Z336 87)⟩,⟨(R u87 Z1186 87),Z5268,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2077,(R Z6797 u94 94),Z2077,Z2077⟩,⟨Z2875,(R Z7321 u16 16),Z2875,Z2875⟩⟩,⟨⟨(R u107 Z545 107),Z4567,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R u26 Z1328 26) u28 28),Z5449,(R (R u26 Z1328 26) u28 28),(R (R u26 Z1328 26) u28 28)⟩,⟨(R u107 Z2240 107),(R Z6915 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7425 u94 94),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u78 Z805 78),Z4784,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R u127 (R u87 Z1616 87) 127),Z5774,(R u127 (R u87 Z1616 87) 127),(R u127 (R u87 Z1616 87) 127)⟩,⟨(R u113 Z2515 113),(R (R Z7005 u70 70) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3563,(R Z7552 u40 40),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3641,(R (R Z7596 u28 28) u64 64),(R u65 Z29 65)⟩,⟨Z883,Z4844,Z883,Z883⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5823,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z7035 u64 64) u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z186,Z3868,Z7707,Z186⟩,⟨(R Z1093 u93 93),Z5016,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1890,(R Z6630 u40 40),Z1890,Z1890⟩,⟨Z2770,(R Z7217 u28 28),Z2770,Z2770⟩⟩,⟨⟨Z388,Z4280,(R Z7819 u40 40),Z388⟩,⟨Z1217,Z5298,Z1217,Z1217⟩,⟨Z2097,(R Z6838 u64 64),Z2097,Z2097⟩,⟨(R u113 Z2934 113),(R (R (R Z7353 u16 16) u28 28) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z602,Z4626,Z602,Z602⟩,⟨Z1407,(R Z5491 u124 124),Z1407,Z1407⟩,⟨(R u45 Z2299 45),(R Z6943 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3373,(R Z7453 u94 94),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3712,(R (R Z7622 u40 40) u64 64),(R u65 Z63 65)⟩,⟨(R u87 Z967 87),Z4877,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1774,(R Z5990 u28 28),Z1774,Z1774⟩,⟨(R u113 Z2616 113),Z7088,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4024,(R (R Z7742 u28 28) u40 40),(R u65 Z237 65)⟩,⟨Z1110,(R Z5044 u124 124),Z1110,Z1110⟩,⟨(R Z1964 u40 40),Z6734,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u127 Z2815 127),(R (R Z7256 u28 28) u64 64),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4352,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u87 Z1234 87),Z5355,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2179,(R Z6854 u94 94),Z2179,Z2179⟩,⟨(R u127 (R u107 Z3042 107) 127),(R (R Z7377 u16 16) u40 40),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4694,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1468 29),Z5676,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6968 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3460,Z7479,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3764,(R (R Z7654 u40 40) u94 94),(R u65 Z125 65)⟩,⟨Z1002,Z4929,Z1002,Z1002⟩,⟨(R u107 Z1828 107),(R Z6314 u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2673,(R Z7138 u94 94),Z2673,Z2673⟩⟩,⟨⟨Z315,Z4092,(R Z7763 u28 28),Z315⟩,⟨(R (R Z1147 u70 70) u94 94),Z5213,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R Z2021 u40 40),(R (R Z6778 u16 16) u64 64),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7300 u16 16),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4502 u124 124),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1304 u90 90),Z5391,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2223 43),(R Z6889 u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7406,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4748 u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u29 (R u26 Z1524 26) 29),Z5756,(R u29 (R u26 Z1524 26) 29),(R u29 (R u26 Z1524 26) 29)⟩,⟨(R u49 Z2495 49),(R (R Z6991 u64 64) u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3512,(R Z7527 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z166,Z3825,(R (R Z7677 u40 40) u64 64),Z166⟩,⟨Z1029,Z4957,Z1029,Z1029⟩,⟨Z1869,(R Z6446 u64 64),Z1869,Z1869⟩,⟨(R u113 Z2719 113),(R Z7177 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u87 Z343 87),Z4220,(R Z7788 u94 94),(R u87 Z343 87)⟩,⟨(R u87 Z1190 87),Z5272,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2081,(R Z6808 u28 28),Z2081,Z2081⟩,⟨Z2879,(R (R Z7326 u16 16) u40 40),Z2879,Z2879⟩⟩,⟨⟨(R u107 Z554 107),Z4573,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1360,Z5466,Z1360,Z1360⟩,⟨(R u43 Z2245 43),(R (R (R Z6922 u16 16) u28 28) u70 70),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3317,Z7429,Z3317,Z3317⟩⟩,⟨⟨Z812,Z4793,Z812,Z812⟩,⟨Z1627,(R Z5780 u124 124),Z1627,Z1627⟩,⟨(R u113 Z2519 113),(R (R Z7010 u40 40) u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3574,(R Z7568 u28 28),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3613,Z7574,(R u1 Z18 1)⟩,⟨(R u78 Z819 78),Z4803,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5792,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2524 49),(R Z7020 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z175,Z3830,(R (R Z7688 u28 28) u94 94),Z175⟩,⟨Z1034,(R Z4963 u124 124),Z1034,Z1034⟩,⟨Z1877,(R (R Z6534 u28 28) u94 94),Z1877,Z1877⟩,⟨Z2750,Z7190,Z2750,Z2750⟩⟩,⟨⟨Z353,Z4232,(R (R Z7793 u64 64) u94 94),Z353⟩,⟨(R u87 Z1195 87),Z5279,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2086,Z6818,Z2086,Z2086⟩,⟨Z2884,(R (R Z7334 u16 16) u94 94),Z2884,Z2884⟩⟩,⟨⟨Z565,(R Z4578 u124 124),Z565,Z565⟩,⟨Z1387,Z5473,Z1387,Z1387⟩,⟨(R u43 Z2250 43),(R Z6932 u70 70),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3325,(R Z7435 u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3658,(R Z7601 u94 94),Z35⟩,⟨(R Z930 u90 90),Z4861,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1743,(R Z5832 u124 124),Z1743,Z1743⟩,⟨(R u113 Z2556 113),(R Z7060 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z191,Z3982,(R Z7726 u64 64),Z191⟩,⟨Z1099,Z5024,Z1099,Z1099⟩,⟨(R u109 Z1925 109),(R (R Z6715 u16 16) u70 70),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2776,Z7234,Z2776,Z2776⟩⟩,⟨⟨Z399,Z4296,(R Z7834 u40 40),Z399⟩,⟨(R Z1222 u23 23),(R Z5307 u124 124),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6843 u28 28),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u26 Z2961 26),(R (R (R Z7361 u16 16) u28 28) u64 64),(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨Z607,(R Z4638 u124 124),Z607,Z607⟩,⟨Z1412,(R Z5500 u124 124),Z1412,Z1412⟩,⟨(R u45 Z2310 45),(R (R Z6953 u40 40) u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3388,(R Z7458 u94 94),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,(R Z7642 u64 64),(R u65 Z71 65)⟩,⟨Z972,Z4889,Z972,Z972⟩,⟨Z1781,(R Z6050 u70 70),Z1781,Z1781⟩,⟨Z2642,(R Z7109 u94 94),Z2642,Z2642⟩⟩,⟨⟨Z260,(R Z4038 u124 124),(R (R Z7748 u28 28) u40 40),Z260⟩,⟨Z1115,Z5196,Z1115,Z1115⟩,⟨Z1975,Z6745,Z1975,Z1975⟩,⟨(R u127 Z2827 127),(R Z7263 u94 94),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z459,Z4476,Z459,Z459⟩,⟨Z1241,Z5374,Z1241,Z1241⟩,⟨(R Z2203 u110 110),Z6864,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7386 u16 16) u40 40),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4712 u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u29 Z1473 29),(R Z5684 u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6974 u70 70),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3467,(R Z7502 u28 28),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z139,Z3794,(R (R Z7659 u64 64) u94 94),Z139⟩,⟨Z1017,(R Z4934 u124 124),Z1017,Z1017⟩,⟨Z1841,Z6402,Z1841,Z1841⟩,⟨(R Z2679 u124 124),(R Z7146 u40 40),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u87 Z329 87),Z4108,(R (R Z7776 u40 40) u94 94),(R u87 Z329 87)⟩,⟨(R u87 Z1179 87),(R Z5219 u124 124),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2038,Z6786,Z2038,Z2038⟩,⟨Z2868,(R Z7305 u16 16),Z2868,Z2868⟩⟩,⟨⟨(R u43 Z516 43),Z4556,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u26 Z1315 26),Z5403,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2229 107),(R Z6898 u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),Z7415,(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩,⟨⟨Z758,Z4775,Z758,Z758⟩,⟨Z1578,Z5763,Z1578,Z1578⟩,⟨(R u113 Z2508 113),(R (R Z6997 u28 28) u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3525,(R (R Z7533 u40 40) u94 94),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3618,(R Z7579 u94 94),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4807,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1668,(R Z5799 u124 124),Z1668,Z1668⟩,⟨(R u49 Z2528 49),(R (R Z7024 u40 40) u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z179,Z3859,(R Z7697 u94 94),Z179⟩,⟨Z1038,Z4997,Z1038,Z1038⟩,⟨Z1882,(R Z6574 u94 94),Z1882,Z1882⟩,⟨(R Z2758 u62 62),Z7194,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z365,Z4240,(R Z7803 u40 40),Z365⟩,⟨(R u87 Z1200 87),Z5286,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2090,Z6824,Z2090,Z2090⟩,⟨Z2888,(R Z7339 u16 16),Z2888,Z2888⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4594,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1392,Z5481,Z1392,Z1392⟩,⟨(R u107 Z2270 107),(R (R Z6936 u28 28) u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3351,(R Z7443 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3680,(R Z7606 u40 40),(R u1 Z39 1)⟩,⟨(R Z934 u90 90),(R Z4865 u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1756,(R Z5844 u124 124),Z1756,Z1756⟩,⟨(R u49 Z2579 49),Z7070,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4004,(R (R Z7734 u28 28) u94 94),(R u1 Z195 1)⟩,⟨Z1103,Z5032,Z1103,Z1103⟩,⟨Z1939,(R (R Z6721 u28 28) u70 70),Z1939,Z1939⟩,⟨Z2783,(R Z7242 u40 40),Z2783,Z2783⟩⟩,⟨⟨(R Z403 u70 70),Z4329,(R (R Z7839 u40 40) u64 64),(R Z403 u70 70)⟩,⟨Z1227,Z5320,Z1227,Z1227⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6847 u28 28) u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u126 Z2989 126),(R (R Z7365 u16 16) u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z613,(R Z4664 u124 124),Z613,Z613⟩,⟨(R Z1460 u90 90),Z5665,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u109 Z2326 109),(R (R Z6961 u28 28) u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3412,(R Z7468 u40 40),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,(R Z7647 u28 28),(R u1 Z91 1)⟩,⟨Z990,(R Z4895 u124 124),Z990,Z990⟩,⟨(R u43 Z1792 43),Z6118,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2648,(R Z7117 u64 64),Z2648,Z2648⟩⟩,⟨⟨Z270,Z4062,(R (R Z7754 u28 28) u40 40),Z270⟩,⟨Z1128,Z5201,Z1128,Z1128⟩,⟨(R (R Z1993 u70 70) u110 110),(R Z6754 u28 28),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨(R u87 Z2832 87),Z7285,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u26 Z473 26),Z4488,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1253,Z5378,Z1253,Z1253⟩,⟨(R u43 Z2212 43),(R Z6872 u40 40),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7398,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),Z4741,(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110)⟩,⟨(R u29 Z1479 29),Z5694,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2481,(R Z6978 u70 70),Z2481,Z2481⟩,⟨Z3495,(R Z7512 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z158,Z3810,Z7668,Z158⟩,⟨Z1021,Z4944,Z1021,Z1021⟩,⟨(R Z1859 u40 40),Z6418,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u49 Z2688 49),(R Z7159 u40 40),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z333,Z4194,(R (R Z7781 u64 64) u94 94),Z333⟩,⟨(R u87 Z1183 87),Z5253,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R Z2047 u111 111),Z6794,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2872,(R (R Z7314 u16 16) u40 40),Z2872,Z2872⟩⟩,⟨⟨(R u43 Z525 43),Z4564,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u26 Z1325 26),Z5445,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2234 107),(R (R Z6907 u28 28) u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7420,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨(R Z775 u111 111),Z4779,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u127 (R u87 Z1607 87) 127),Z5769,(R u127 (R u87 Z1607 87) 127),(R u127 (R u87 Z1607 87) 127)⟩,⟨(R u113 Z2512 113),(R (R Z7002 u70 70) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3547,(R (R Z7538 u64 64) u94 94),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3633,(R (R Z7591 u28 28) u40 40),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4839,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1675 u94 94),Z5807,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u49 Z2532 49),(R (R Z7030 u64 64) u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z183,Z3863,(R Z7702 u94 94),Z183⟩,⟨(R Z1065 u23 23),Z5013,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1887,(R Z6605 u40 40),Z1887,Z1887⟩,⟨Z2764,(R Z7201 u64 64),Z2764,Z2764⟩⟩,⟨⟨Z384,Z4268,(R Z7811 u64 64),Z384⟩,⟨Z1214,Z5293,Z1214,Z1214⟩,⟨Z2094,(R Z6830 u94 94),Z2094,Z2094⟩,⟨Z2893,(R Z7345 u16 16),Z2893,Z2893⟩⟩,⟨⟨Z592,Z4608,Z592,Z592⟩,⟨Z1398,Z5488,Z1398,Z1398⟩,⟨(R u107 Z2277 107),(R (R Z6940 u40 40) u70 70),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3359,(R Z7449 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3688,(R Z7618 u40 40),(R u1 Z43 1)⟩,⟨(R Z959 u23 23),Z4871,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1771,(R Z5863 u124 124),Z1771,Z1771⟩,⟨(R u113 Z2604 113),Z7078,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z231 65),Z4016,(R (R Z7738 u28 28) u94 94),(R u65 Z231 65)⟩,⟨Z1107,(R Z5039 u124 124),Z1107,Z1107⟩,⟨Z1961,(R (R Z6730 u64 64) u70 70),Z1961,Z1961⟩,⟨(R (R Z2811 u23 23) u63 63),(R (R Z7251 u28 28) u40 40),(R (R Z2811 u23 23) u63 63),(R (R Z2811 u23 23) u63 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4336,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u87 Z1231 87),(R Z5324 u124 124),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2176,(R Z6851 u94 94),Z2176,Z2176⟩,⟨(R u43 Z3009 43),(R (R Z7371 u16 16) u40 40),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z617,Z4680,Z617,Z617⟩,⟨(R Z1464 u124 124),(R Z5669 u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2334 45),(R (R Z6965 u40 40) u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3436,(R Z7476 u40 40),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,(R (R Z7651 u28 28) u64 64),(R u65 Z116 65)⟩,⟨Z996,Z4925,Z996,Z996⟩,⟨(R u107 Z1818 107),(R (R Z6269 u16 16) u40 40),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2661,(R Z7133 u28 28),Z2661,Z2661⟩⟩,⟨⟨Z300,Z4084,(R (R (R Z7758 u28 28) u40 40) u64 64),Z300⟩,⟨(R Z1144 u70 70),(R Z5205 u124 124),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R Z2017 u40 40),(R (R Z6769 u16 16) u28 28),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2844,(R Z7296 u16 16),Z2844,Z2844⟩⟩,⟨⟨Z489,Z4496,Z489,Z489⟩,⟨Z1296,Z5384,Z1296,Z1296⟩,⟨(R u43 Z2217 43),(R Z6886 u70 70),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),(R Z7402 u94 94),(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R Z746 u16 16),Z4745,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1489 29),Z5753,(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨(R (R Z2485 u110 110) u111 111),(R (R Z6983 u70 70) u94 94),(R (R Z2485 u110 110) u111 111),(R (R Z2485 u110 110) u111 111)⟩,⟨Z3501,(R Z7524 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z162,Z3817,(R Z7674 u40 40),Z162⟩,⟨Z1026,(R Z4949 u124 124),Z1026,Z1026⟩,⟨Z1864,Z6434,Z1864,Z1864⟩,⟨(R u113 Z2708 113),Z7164,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u87 Z340 87),Z4214,(R (R Z7785 u40 40) u94 94),(R u87 Z340 87)⟩,⟨(R u87 Z1187 87),Z5269,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2078,(R Z6800 u40 40),Z2078,Z2078⟩,⟨Z2876,(R (R Z7322 u16 16) u28 28),Z2876,Z2876⟩⟩,⟨⟨(R u107 Z547 107),Z4568,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R u26 Z1329 26) u28 28),(R Z5451 u124 124),(R (R u26 Z1329 26) u28 28),(R (R u26 Z1329 26) u28 28)⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R Z6917 u16 16) u70 70),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u127 Z3298 127),Z7426,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u78 Z806 78),Z4787,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u127 Z1617 127),Z5775,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u113 Z2516 113),(R (R Z7006 u70 70) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3564,(R Z7553 u40 40),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3652,(R Z7597 u94 94),(R u65 Z30 65)⟩,⟨(R u26 Z894 26),Z4845,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5824,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2552 113),(R Z7053 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z187,Z3875,Z7710,Z187⟩,⟨Z1095,Z5017,Z1095,Z1095⟩,⟨(R u45 Z1892 45),(R Z6654 u40 40),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u126 Z2771 126),(R Z7218 u94 94),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z389,Z4284,(R Z7820 u40 40),Z389⟩,⟨Z1218,Z5299,Z1218,Z1218⟩,⟨Z2098,(R (R Z6839 u28 28) u94 94),Z2098,Z2098⟩,⟨(R Z2942 u125 125),(R (R Z7354 u16 16) u28 28),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z603,Z4628,Z603,Z603⟩,⟨Z1408,Z5494,Z1408,Z1408⟩,⟨(R u45 Z2300 45),(R (R Z6945 u64 64) u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3375,(R Z7454 u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3713,(R Z7626 u64 64),(R u65 Z64 65)⟩,⟨(R u87 Z968 87),Z4878,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1775,(R Z5991 u28 28),Z1775,Z1775⟩,⟨(R u113 Z2617 113),(R Z7089 u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4026,(R Z7743 u28 28),(R u65 Z239 65)⟩,⟨Z1111,Z5047,Z1111,Z1111⟩,⟨(R Z1965 u40 40),Z6736,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u127 Z2818 127),(R Z7257 u94 94),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4354,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u87 Z1237 87),Z5358,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2195,(R (R Z6855 u64 64) u94 94),Z2195,Z2195⟩,⟨(R u127 (R u107 Z3044 107) 127),(R (R Z7382 u16 16) u64 64),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4696,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u29 Z1469 29),(R Z5677 u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2435,(R Z6969 u70 70),Z2435,Z2435⟩,⟨Z3462,Z7481,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3767,(R Z7655 u94 94),(R u65 Z126 65)⟩,⟨Z1005,Z4930,Z1005,Z1005⟩,⟨(R u107 Z1830 107),(R Z6326 u40 40),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2675 u124 124),(R (R Z7139 u40 40) u94 94),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z318,Z4096,(R (R Z7770 u40 40) u94 94),Z318⟩,⟨(R u87 Z1175 87),Z5214,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2025,Z6779,Z2025,Z2025⟩,⟨(R (R Z2864 u40 40) u64 64),(R (R Z7301 u16 16) u40 40),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z500,(R Z4504 u124 124),Z500,Z500⟩,⟨(R (R Z1305 u90 90) u93 93),Z5392,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u43 Z2224 43),(R (R Z6891 u28 28) u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u127 Z3242 127),Z7411,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z750,Z4768,Z750,Z750⟩,⟨(R u26 Z1530 26),Z5757,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u49 Z2497 49),(R (R (R Z6992 u28 28) u70 70) u94 94),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3517,(R Z7528 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z167,Z3826,Z7678,Z167⟩,⟨Z1030,Z4958,Z1030,Z1030⟩,⟨Z1870,(R Z6458 u94 94),Z1870,Z1870⟩,⟨(R u113 Z2720 113),(R (R Z7179 u16 16) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z344,Z4222,(R Z7789 u94 94),Z344⟩,⟨(R u87 Z1191 87),Z5273,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2082,(R Z6809 u94 94),Z2082,Z2082⟩,⟨Z2880,(R Z7327 u16 16),Z2880,Z2880⟩⟩,⟨⟨(R u107 Z556 107),Z4574,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1371,Z5467,Z1371,Z1371⟩,⟨(R u43 Z2246 43),(R (R (R Z6923 u16 16) u70 70) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3318,Z7430,Z3318,Z3318⟩⟩,⟨⟨(R u78 Z814 78),Z4794,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z5783 u124 124),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u113 Z2520 113),(R Z7014 u70 70),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3575,(R Z7569 u94 94),Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38622 ok38622)
