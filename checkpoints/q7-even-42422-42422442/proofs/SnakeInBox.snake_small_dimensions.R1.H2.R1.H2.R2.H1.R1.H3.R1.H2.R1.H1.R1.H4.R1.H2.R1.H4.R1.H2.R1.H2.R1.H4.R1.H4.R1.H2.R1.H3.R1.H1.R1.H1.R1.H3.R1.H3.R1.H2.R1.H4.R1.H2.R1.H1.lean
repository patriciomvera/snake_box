import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s37637 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457357) (lf 129755123646526) (lf 57349)) (node (lf 57728185999399) (lf 1008918473160097820) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302231115) (lf 116010825220144) (lf 5302231115) (lf 5302231115)) (node (lf 7449944167) (lf 1044925284241702948) (lf 7449944167) (lf 7449944167))) (node (node (lf 13490069641) (lf 105562780229648) (lf 13490069641) (lf 13490069641)) (node (lf 130303739076749) (lf 9150359772062875484200) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412365) (lf 747672308155727880) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980484269) (lf 16375873652) (lf 16980484269) (lf 16980484269))) (node (node (lf 9346855575561) (lf 123158390112352) (lf 9346855575561) (lf 9346855575561)) (node (lf 16577355943) (lf 1144027567935701070) (lf 16577355943) (lf 16577355943)) (node (lf 974871) (lf 90169349013516) (lf 974871) (lf 974871)) (node (lf 16712130791) (lf 104464745218086) (lf 16712130791) (lf 16712130791))) (node (node (lf 33537051025429) (lf 1008911879311720464) (lf 33537051025429) (lf 33537051025429)) (node (lf 106115624304800) (lf 1098994316951322636) (lf 106115624304800) (lf 106115624304800)) (node (lf 16980386013) (lf 936826793187737614) (lf 16980386013) (lf 16980386013)) (node (lf 1148555360443678942) (lf 12751192112) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (node (lf 101716168335497) (lf 1144052852273938460) (lf 101716168335497) (lf 101716168335497)) (node (lf 100344827939109294114947140) (lf 1044957721445335096) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282196222757367775272) (lf 801734202898137130) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 13624500363) (lf 107213926793244) (lf 13624500363) (lf 13624500363)) (node (lf 7449600049) (lf 9372080988917983051816) (lf 7449600049) (lf 7449600049)) (node (lf 14027448521) (lf 7231970428395444469768) (lf 14027448521) (lf 14027448521)) (node (lf 140203773485263) (lf 828752495148138532) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 88520417992845) (lf 1144026468625399884) (lf 88520417992845) (lf 88520417992845)) (node (lf 16711688377) (lf 9371954905720602493000) (lf 16711688377) (lf 16711688377)) (node (lf 6510288969) (lf 936825693676109836) (lf 6510288969) (lf 6510288969)) (node (lf 136905641238713) (lf 8560090984400371990570) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 105014166282383) (lf 9150539902853831098384) (lf 105014166282383) (lf 105014166282383)) (node (lf 125908377215173) (lf 14966439950) (lf 125908377215173) (lf 125908377215173)) (node (lf 1585320401457348688) (lf 846764700808478740) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293453) (lf 16375513136) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074117765) (lf 3309929) (lf 11074117765) (lf 11074117765)) (node (lf 15771984011) (lf 1008911880251244574) (lf 15771984011) (lf 15771984011)) (node (lf 130306155323533) (lf 15839518828) (lf 130306155323533) (lf 130306155323533)) (node (lf 136904835670185) (lf 130852622024752) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 112711552835723) (lf 918841536971112478) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941055115281) (lf 8265060173910305767468) (lf 26941055115281) (lf 26941055115281)) (node (lf 696403) (lf 8559928838321111941132) (lf 696403) (lf 696403)) (node (lf 16846332147) (lf 8707691955289546227748) (lf 16846332147) (lf 16846332147))) (node (node (lf 10403094675) (lf 756683904920027152) (lf 10403094675) (lf 10403094675)) (node (lf 855787295240175770) (lf 9298167936022699835476) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1007691) (lf 7231970430594467725324) (lf 1007691) (lf 1007691)) (node (lf 17114816755) (lf 8560172049193664806954) (lf 17114816755) (lf 17114816755))) (node (node (lf 303139) (lf 1134993975837704220) (lf 303139) (lf 303139)) (node (lf 15503777927) (lf 127558315409512) (lf 15503777927) (lf 15503777927)) (node (lf 1876131) (lf 801722100888240148) (lf 1876131) (lf 1876131)) (node (lf 3473695) (lf 129754318340146) (lf 3473695) (lf 3473695)))) (node (node (node (lf 40134926016521) (lf 3219847) (lf 40134926016521) (lf 40134926016521)) (node (lf 33538393350157) (lf 8265096195010743402526) (lf 33538393350157) (lf 33538393350157)) (node (lf 100949364644900102929465358) (lf 747685508200841224) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941613) (lf 1098981673909780540) (lf 1941613) (lf 1941613))) (node (node (lf 2080497671) (lf 918841537910636588) (lf 2080497671) (lf 2080497671)) (node (lf 4094107669) (lf 927851487286640712) (lf 4094107669) (lf 4094107669)) (node (lf 134704470204565) (lf 801728703997820940) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641205973) (lf 130852890460196) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12416458889) (lf 9150296708473952649232) (lf 12416458889) (lf 12416458889)) (node (lf 1564735) (lf 14966390792) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 747685508603494414) (lf 1663131) (lf 1663131)) (node (lf 139105067180221) (lf 11945787440) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1026913085091496068) (lf 1135001672419213340) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 119311039013061) (lf 1062972118612672548) (lf 119311039013061) (lf 119311039013061)) (node (lf 7852630117) (lf 9002857866071852417044) (lf 7852630117) (lf 7852630117)) (node (lf 3309873) (lf 130854232637496) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138821) (lf 3408207) (lf 129755526299716) (lf 1138821)) (node (lf 57727649128485) (lf 1008919572671741980) (lf 57727649128485) (lf 57727649128485)) (node (lf 15772278987) (lf 116011227922480) (lf 15772278987) (lf 15772278987)) (node (lf 15638257863) (lf 765703206855852070) (lf 15638257863) (lf 15638257863))) (node (node (lf 1138699) (lf 900827137522073616) (lf 1138699) (lf 1138699)) (node (lf 1062944631225090188) (lf 918839888374759464) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750412305) (lf 7231889363602151653384) (lf 53331750412305) (lf 53331750412305)) (node (lf 130307497500845) (lf 8560036937906308562980) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 44531361898505) (lf 138551552901244) (lf 44531361898505) (lf 44531361898505)) (node (lf 135252682408102) (lf 1144030866470584404) (lf 135252682408102) (lf 135252682408102)) (node (lf 1777863) (lf 91268860657676) (lf 1777863) (lf 1777863)) (node (lf 17114783975) (lf 9003056034351061729318) (lf 17114783975) (lf 17114783975))) (node (node (lf 10478164998020038606868) (lf 7527172381168909221904) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1614019) (lf 14966423564) (lf 1614019) (lf 1614019)) (node (lf 1135030266232471756) (lf 8560145012202737745934) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 9408965512754617893054) (lf 13153894448) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1409359877) (lf 3440993) (lf 1409359877) (lf 1409359877)) (node (lf 128105521160357) (lf 9297915704756752678942) (lf 128105521160357) (lf 128105521160357)) (node (lf 100344827939109294114897932) (lf 1062965523153518652) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638257833) (lf 1044928582776586282) (lf 15638257833) (lf 15638257833))) (node (node (lf 24740957921293) (lf 112163272884252) (lf 24740957921293) (lf 24740957921293)) (node (lf 7449436199) (lf 954868685662224428) (lf 7449436199) (lf 7449436199)) (node (lf 14027448465) (lf 7674728314962298044424) (lf 14027448465) (lf 14027448465)) (node (lf 16040960209) (lf 1044925280483147812) (lf 16040960209) (lf 16040960209))) (node (node (lf 114909770817679) (lf 1135020368882270286) (lf 114909770817679) (lf 114909770817679)) (node (lf 12819341467) (lf 9150539935839179931724) (lf 12819341467) (lf 12819341467)) (node (lf 14564368585) (lf 9395634188) (lf 14564368585) (lf 14564368585)) (node (lf 1121531563521802424) (lf 8560118005998136262698) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 999903581552459918) (lf 9298167898639304491024) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8412670172896167502018) (lf 14161182740) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1013431976714764496) (lf 6272631656766815633428) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3457297) (lf 9002839868166017318962) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221798021) (lf 3309933) (lf 13221798021) (lf 13221798021)) (node (lf 33538393350187) (lf 7527172388865490616350) (lf 33538393350187) (lf 33538393350187)) (node (lf 130306960629901) (lf 5239505895649074839560) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315742763) (lf 1098976176351641650) (lf 7315742763) (lf 7315742763))) (node (node (lf 112711552835717) (lf 1008913529518686238) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308920467) (lf 8265069181109560524844) (lf 16308920467) (lf 16308920467)) (node (lf 1728659) (lf 6272559594774731063308) (lf 1728659) (lf 1728659)) (node (lf 9224480056519836713138) (lf 8560136017098110894116) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46731190509573) (lf 918813493921284112) (lf 46731190509573) (lf 46731190509573)) (node (lf 1126003272882405530) (lf 9372081013107238862932) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1827037) (lf 103363488743436) (lf 1827037) (lf 1827037)) (node (lf 2056427) (lf 114360618450986) (lf 2056427) (lf 2056427))) (node (node (lf 1368227) (lf 900812289282998300) (lf 1368227) (lf 1368227)) (node (lf 44535120437257) (lf 134155385176180) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892515) (lf 1098959680723877908) (lf 1892515) (lf 1892515)) (node (lf 3195173) (lf 9002857885863061717048) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740205152083120300038) (lf 3441021) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 59927477723173) (lf 9150593953745941037086) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912858300559) (lf 828750301493657608) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429720636300764741676) (lf 936856485370658884) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 87420906365063) (lf 1135014320024813612) (lf 87420906365063) (lf 87420906365063)) (node (lf 7852204053) (lf 1135017070146060360) (lf 7852204053) (lf 7852204053)) (node (lf 9002984002601856041108) (lf 936836692819181580) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1135043461982863572) (lf 828753594659766310) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 101165808386184) (lf 864785696119160848) (lf 101165808386184) (lf 101165808386184)) (node (lf 17114341567) (lf 950349690724188172) (lf 17114341567) (lf 17114341567)) (node (lf 6510321749) (lf 846764700405825550) (lf 6510321749) (lf 6510321749)) (node (lf 1139548161054703836) (lf 1044936275599491120) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 15503532199) (lf 113262583201820) (lf 15503532199) (lf 15503532199)) (node (lf 119310502109321) (lf 1004396186532397094) (lf 119310502109321) (lf 119310502109321)) (node (lf 6778560549) (lf 9003074038853966594068) (lf 6778560549) (lf 6778560549)) (node (lf 3547567) (lf 8560172059089269456956) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 129756331606096) (lf 1138823)) (node (lf 31339370061833) (lf 1117009263874179100) (lf 31339370061833) (lf 31339370061833)) (node (lf 1679437) (lf 130856849883184) (lf 1679437) (lf 1679437)) (node (lf 16040911015) (lf 846768000148668454) (lf 16040911015) (lf 16040911015))) (node (node (lf 9597722763) (lf 1008885487811190800) (lf 9597722763) (lf 9597722763)) (node (lf 3288686631) (lf 1116998271979421736) (lf 3288686631) (lf 3288686631)) (node (lf 53331750363153) (lf 828737101985349640) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523735147) (lf 6789167521225479897124) (lf 8523735147) (lf 8523735147))) (node (node (lf 44533509398541) (lf 927851487487967304) (lf 44533509398541) (lf 44533509398541)) (node (lf 12953526441) (lf 1135043458425127032) (lf 12953526441) (lf 12953526441)) (node (lf 1827015) (lf 6936741460621285212172) (lf 1827015) (lf 1827015)) (node (lf 66528306077753) (lf 801734195516145706) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1302559) (lf 7822338300747308433424) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 1004396184921784334) (lf 46734412161093) (lf 46734412161093)) (node (lf 778271) (lf 130851414065166) (lf 778271) (lf 778271)) (node (lf 3350935) (lf 1098992666072973360) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3539297) (lf 4630618117) (lf 4630618117)) (node (lf 1044936279962468516) (lf 8264916051025648255006) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 130305886871749) (lf 14966816828) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712016101) (lf 97867272699952) (lf 16712016101) (lf 16712016101))) (node (node (lf 80999653353768227677749252) (lf 123156241842204) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228177935) (lf 1144019870012129324) (lf 4228177935) (lf 4228177935)) (node (lf 15101206733) (lf 129751499767816) (lf 15101206733) (lf 15101206733)) (node (lf 15973843176) (lf 6789203550022498926628) (lf 15973843176) (lf 15973843176))) (node (node (lf 114909770817673) (lf 1117015865977405536) (lf 114909770817673) (lf 114909770817673)) (node (lf 16845873331) (lf 9298167931624653324364) (lf 16845873331) (lf 16845873331)) (node (lf 16711950553) (lf 9002812825677532119052) (lf 16711950553) (lf 16711950553)) (node (lf 2056315) (lf 8560136020396645777450) (lf 2056315) (lf 2056315))) (node (node (lf 106113677910161) (lf 9372080975723843518480) (lf 106113677910161) (lf 106113677910161)) (node (lf 8412670172895966150788) (lf 14966587440) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1013431976446263456) (lf 6936714443421567451156) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3375389) (lf 8560172053591711318066) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9597689991) (lf 3375481) (lf 9597689991) (lf 9597689991)) (node (lf 24741897609229) (lf 9298059819944828796958) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132620) (lf 76974940848136) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726091) (lf 1044936279357980728) (lf 15906726091) (lf 15906726091))) (node (node (lf 918828891648401546) (lf 1144021518340046878) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7852204083) (lf 9298113870836938735660) (lf 7852204083) (lf 7852204083)) (node (lf 102762089264516544363790356) (lf 6936642381429482881036) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121131093) (lf 8560145024297365651492) (lf 8121131093) (lf 8121131093))) (node (node (lf 116558232961156) (lf 1116971880478375952) (lf 116558232961156) (lf 116558232961156)) (node (lf 8389107757) (lf 9372081032898448162936) (lf 8389107757) (lf 8389107757)) (node (lf 1810587) (lf 8707745985290935238668) (lf 1810587) (lf 1810587)) (node (lf 14020088513050675347548) (lf 129753781469226) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3020234789) (lf 1134999473395925020) (lf 3020234789) (lf 3020234789)) (node (lf 99135164195684672269221896) (lf 1004396186398179364) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990851) (lf 8707664924895688933396) (lf 1990851) (lf 1990851)) (node (lf 3162407) (lf 8560172056890246201400) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11342520455) (lf 3383707) (lf 11342520455) (lf 11342520455)) (node (lf 103915460059301) (lf 9372062969021915398174) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405532684431) (lf 1062937482117349384) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906726061) (lf 1098992669026058320) (lf 15906726061) (lf 15906726061))) (node (node (lf 113810124955783) (lf 112163273834572) (lf 113810124955783) (lf 113810124955783)) (node (lf 7852040213) (lf 1008918479602712652) (lf 7852040213) (lf 7852040213)) (node (lf 729111) (lf 10738565132) (lf 729111) (lf 729111)) (node (lf 2023543) (lf 11140464678) (lf 2023543) (lf 2023543))) (node (node (lf 118759605141640) (lf 8264916043329066860560) (lf 118759605141640) (lf 118759605141640)) (node (lf 2089151) (lf 116007872364556) (lf 2089151) (lf 2089151)) (node (lf 6241820749) (lf 1098966279539032078) (lf 6241820749) (lf 6241820749)) (node (lf 9335178535360133824700) (lf 882808885621522480) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 26940786663461) (lf 138551351017500) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035209) (lf 14966636582) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241445) (lf 765702107344224292) (lf 15638241445) (lf 15638241445)) (node (lf 3293509) (lf 8707800054874742849596) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204363) (lf 3490133) (lf 130857453863016) (lf 1204363)) (node (lf 89464347826477860678565896) (lf 1135030259721961500) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 44535388872717) (lf 1044951123972915250) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 1071947981517602854) (lf 1908841) (lf 1908841))) (node (node (lf 10403045515) (lf 1135014318145765392) (lf 10403045515) (lf 10403045515)) (node (lf 4228259879) (lf 9371900844932887904296) (lf 4228259879) (lf 4228259879)) (node (lf 123709085573325) (lf 1044909887320358920) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040943823) (lf 8707628904894762926116) (lf 16040943823) (lf 16040943823))) (node (node (lf 10035389090457605750796) (lf 927853686511222860) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16711622825) (lf 9298077857433082495048) (lf 16711622825) (lf 16711622825)) (node (lf 1777753) (lf 801717702841729036) (lf 1777753) (lf 1777753)) (node (lf 13872496543862660726840) (lf 1044928579018031146) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10551960982613777399822) (lf 9371864802941729341456) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681079912863791333380) (lf 936826793389326350) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826975) (lf 765699907515662356) (lf 1826975) (lf 1826975)) (node (lf 3293449) (lf 1099008059235991600) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000343173) (lf 3342691) (lf 10000343173) (lf 10000343173)) (node (lf 1044936279962452104) (lf 900825489194156062) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 130306155323589) (lf 1099005867393450088) (lf 130306155323589) (lf 130306155323589)) (node (lf 128108474212521) (lf 107762877497392) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 81000834017453136196747268) (lf 139651063988252) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11142328850567661961230) (lf 9150485875051465343020) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 123709085524113) (lf 6051171644292049518604) (lf 123709085524113) (lf 123709085524113)) (node (lf 15839592656) (lf 97867541135396) (lf 15839592656) (lf 15839592656))) (node (node (lf 936836693155233932) (lf 1144037463741677664) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12819194011) (lf 9371900865823608832078) (lf 12819194011) (lf 12819194011)) (node (lf 2040025) (lf 8707691942095406694412) (lf 2040025) (lf 2040025)) (node (lf 17114833147) (lf 8560145027595900534826) (lf 17114833147) (lf 17114833147))) (node (node (lf 15100813457) (lf 918821190502694940) (lf 15100813457) (lf 15100813457)) (node (lf 15503794375) (lf 122608164274236) (lf 15503794375) (lf 15503794375)) (node (lf 1892581) (lf 765693303735009300) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 8781695112063214223410) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355835527) (lf 3473785) (lf 13355835527) (lf 13355835527)) (node (lf 59926403964941) (lf 9298077834343338311710) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028331806735) (lf 7231763262812585050120) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943787) (lf 882808891795603516) (lf 16040943787) (lf 16040943787))) (node (node (lf 2080514063) (lf 105564659351587) (lf 2080514063) (lf 2080514063)) (node (lf 3422855189) (lf 9371954890327439704108) (lf 3422855189) (lf 3422855189)) (node (lf 134704738771093) (lf 81373255860236) (lf 134704738771093) (lf 134704738771093)) (node (lf 136905641320661) (lf 114360215797796) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14563942549) (lf 864777999537651728) (lf 14563942549) (lf 14563942549)) (node (lf 16980123837) (lf 122604673695752) (lf 16980123837) (lf 16980123837)) (node (lf 1728715) (lf 9003074034455920082956) (lf 1728715) (lf 1728715)) (node (lf 114852565098911132447113276) (lf 936846584397054000) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 125905692565637) (lf 918828887084204060) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455614661) (lf 950362886474530852) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315726437) (lf 8707691946493453205524) (lf 7315726437) (lf 7315726437)) (node (lf 3457325) (lf 8781695115361749106744) (lf 3457325) (lf 3457325)))) (node (node (node (lf 92918464454789) (lf 3539327) (lf 92918464454789) (lf 92918464454789)) (node (lf 130304812884139) (lf 7527046293573482151976) (lf 130304812884139) (lf 130304812884139)) (node (lf 8781650092566125265038) (lf 6272631650169745866760) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980484325) (lf 1099005863165591656) (lf 16980484325) (lf 16980484325))) (node (node (lf 927828394321764490) (lf 116561320345684) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16577405107) (lf 954876383585796174) (lf 16577405107) (lf 16577405107)) (node (lf 778311) (lf 6789140486433576091660) (lf 778311) (lf 778311)) (node (lf 8523800691) (lf 8560118003799113007142) (lf 8523800691) (lf 8523800691))) (node (node (lf 10671579275) (lf 900825488254631952) (lf 10671579275) (lf 10671579275)) (node (lf 106115557171361) (lf 1004406080392364044) (lf 106115557171361) (lf 106115557171361)) (node (lf 6241755165) (lf 6936741461720796839950) (lf 6241755165) (lf 6241755165)) (node (lf 14093884496544902398014) (lf 1098981670956531760) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 31339370061863) (lf 1008916274136809500) (lf 31339370061863) (lf 31339370061863)) (node (lf 8560262138234951729288) (lf 1071979318270083114) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547845) (lf 846766900637040676) (lf 16443547845) (lf 16443547845)) (node (lf 3424585) (lf 129754989428796) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 90119) (lf 3490125) (lf 9003083069142965534782) (lf 90119)) (node (lf 57727112241161) (lf 1117004865827602460) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893214411) (lf 122607894986800) (lf 13893214411) (lf 13893214411)) (node (lf 7047274535) (lf 1062939682751217700) (lf 7047274535) (lf 7047274535))) (node (node (lf 110512261177481) (lf 105564056190992) (lf 110512261177481) (lf 110512261177481)) (node (lf 130304812884109) (lf 9297933724652820332584) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523155985) (lf 8560036922513145774088) (lf 44535523155985) (lf 44535523155985)) (node (lf 15906480301) (lf 747687701318516772) (lf 15906480301) (lf 15906480301))) (node (node (lf 26939175854093) (lf 136352328081528) (lf 26939175854093) (lf 26939175854093)) (node (lf 104465954128038) (lf 1008922877649223764) (lf 104465954128038) (lf 104465954128038)) (node (lf 103367511432038938879508502) (lf 6789149493632830849036) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2040055) (lf 8560172046994641551398) (lf 2040055) (lf 2040055))) (node (node (lf 33537050976269) (lf 1116998270368808976) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115624272032) (lf 1099000914021089292) (lf 106115624272032) (lf 106115624272032)) (node (lf 14832804045) (lf 9529851918) (lf 14832804045) (lf 14832804045)) (node (lf 1148555360443547838) (lf 936856480001851440) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128105521160359) (lf 6346436652957855711262) (lf 128105521160359) (lf 128105521160359)) (node (lf 100344237589254090412032012) (lf 1062965522885083192) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13282196222757233557544) (lf 828755800662409258) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 7453250302387237781643) (lf 12886237212) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7449485327) (lf 900825490133680172) (lf 7449485327) (lf 7449485327)) (node (lf 114912858284177) (lf 7674692286165279014920) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203773452495) (lf 846766893926055972) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 114908697059469) (lf 954876383787122766) (lf 114908697059469) (lf 114908697059469)) (node (lf 16711622825) (lf 9298276015816687157320) (lf 16711622825) (lf 16711622825)) (node (lf 8120967257) (lf 1044912086343614476) (lf 8120967257) (lf 8120967257)) (node (lf 136905641107641) (lf 8707664936990316838954) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 999887088878043278) (lf 9298113855443775946768) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 117111478853765) (lf 116009215361044) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457315920) (lf 1044923084413141012) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326221) (lf 6936804531906789441586) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221601413) (lf 3342697) (lf 13221601413) (lf 13221601413)) (node (lf 1053936882281627786) (lf 1116998271308333086) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130306960629957) (lf 15973736558) (lf 130306960629957) (lf 130306960629957)) (node (lf 9150634525732254580904) (lf 134151156957232) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 95117487743109) (lf 927848736225869854) (lf 95117487743109) (lf 95117487743109)) (node (lf 1369121227708629008) (lf 9150503889449974857772) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1745107) (lf 8781289767206029213708) (lf 1745107) (lf 1745107)) (node (lf 16443662515) (lf 9002839860469435924516) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013707411) (lf 774698303697944592) (lf 12013707411) (lf 12013707411)) (node (lf 1126004373065187498) (lf 9371954912317672259668) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 614427) (lf 7674692288364302270476) (lf 614427) (lf 614427)) (node (lf 17114816747) (lf 107763548586026) (lf 17114816747) (lf 17114816747))) (node (node (lf 319523) (lf 1144001175226662940) (lf 319523) (lf 319523)) (node (lf 8486430125394151096454) (lf 129756533358700) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925351) (lf 828743699055116308) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 130853829984306) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740061023700435124228) (lf 3375485) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 59927477755949) (lf 9150539910550412492830) (lf 59927477755949) (lf 59927477755949)) (node (lf 100949364644900102929432590) (lf 765699906710355976) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 59930162339885) (lf 12617777212) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 5301854223) (lf 1008900885470511148) (lf 5301854223) (lf 5301854223)) (node (lf 7852236857) (lf 954873085050912840) (lf 7852236857) (lf 7852236857)) (node (lf 9003002018649834406084) (lf 828750301762093068) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664461525) (lf 134151425392676) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14563942537) (lf 6346436645261274316816) (lf 14563942537) (lf 14563942537)) (node (lf 8523341855) (lf 950340894631034892) (lf 8523341855) (lf 8523341855)) (node (lf 2056347) (lf 765699907113009166) (lf 2056347) (lf 2056347)) (node (lf 139104664527037) (lf 846777889042399280) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1026915284114751620) (lf 1144008871808172060) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107132035269) (lf 1071972720797663268) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693637) (lf 103364025614356) (lf 7315693637) (lf 7315693637)) (node (lf 3424565) (lf 134152767569976) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 130855037943876) (lf 1204357)) (node (lf 31338833158153) (lf 1117005965339246620) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893197963) (lf 127558314950704) (lf 13893197963) (lf 13893197963)) (node (lf 15638257831) (lf 91270202916902) (lf 15638257831) (lf 15638257831))) (node (node (lf 1006739467) (lf 918813493921603600) (lf 1006739467) (lf 1006739467)) (node (lf 1062952877763674252) (lf 927847087629516840) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750395977) (lf 7674611221371986198536) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127393965) (lf 91270471270436) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44533509398543) (lf 139650862964862) (lf 44533509398543) (lf 44533509398543)) (node (lf 135252682358950) (lf 1117015865776078944) (lf 135252682358950) (lf 135252682358950)) (node (lf 2023641) (lf 765688905688498188) (lf 2023641) (lf 2023641)) (node (lf 2089207) (lf 127554489745446) (lf 2089207) (lf 2089207))) (node (node (lf 10478164998020038606860) (lf 7600959357463881646096) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1630403) (lf 950340894765252622) (lf 1630403) (lf 1630403)) (node (lf 794719) (lf 104463134605326) (lf 794719) (lf 794719)) (node (lf 3252619) (lf 1044949469739221040) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483101701) (lf 3473761) (lf 2483101701) (lf 2483101701)) (node (lf 128104447385737) (lf 864785697058684958) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912724082885) (lf 12617146428) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835915977) (lf 1062942981286101034) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 42333143965709) (lf 113262784528412) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228210703) (lf 1008911881190768684) (lf 4228210703) (lf 4228210703)) (node (lf 123709085556937) (lf 107761266884616) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040927441) (lf 1062939679261065252) (lf 16040927441) (lf 16040927441))) (node (node (lf 88520417976457) (lf 1144027568137027662) (lf 88520417976457) (lf 88520417976457)) (node (lf 16845889725) (lf 9298113888429124780108) (lf 16845889725) (lf 16845889725)) (node (lf 16711885013) (lf 6789203536828359393292) (lf 16711885013) (lf 16711885013)) (node (lf 9187586568371679461560) (lf 8707691958588081111082) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10805829777) (lf 9371954874934276915216) (lf 10805829777) (lf 10805829777)) (node (lf 7822338331541218279556) (lf 14966489108) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8302034753247350751392) (lf 738671705970737172) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3490065) (lf 101167015591986) (lf 3490065) (lf 3490065)))) (node (node (node (lf 7231862348606289805445) (lf 3342701) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055131661) (lf 7600959365160463040542) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132676) (lf 720652915320127496) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449960491) (lf 11946688562) (lf 7449960491) (lf 7449960491))) (node (node (lf 774698310208405636) (lf 1116999920575774750) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4094107699) (lf 9298086849239174463532) (lf 4094107699) (lf 4094107699)) (node (lf 1744981) (lf 666609713886167052) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 8707709969688055742500) (lf 2007157) (lf 2007157))) (node (node (lf 5704491029) (lf 927820693310242832) (lf 5704491029) (lf 5704491029)) (node (lf 1126004372394033306) (lf 9298276029010826690656) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1810643) (lf 7674701295563557027852) (lf 1810643) (lf 1810643)) (node (lf 2072701) (lf 8781695107665167712298) (lf 2072701) (lf 2072701))) (node (node (lf 1400995) (lf 918826688060915740) (lf 1400995) (lf 1400995)) (node (lf 57729259970569) (lf 1728672) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990891) (lf 9932505108) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 103366441533496) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740205152083120300036) (lf 3506557) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 59926403915789) (lf 9298167906335885885470) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405666967695) (lf 846764700003172360) (lf 131405666967695) (lf 131405666967695)) (node (lf 13429788191944442740780) (lf 1062957274937262148) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 113809185431687) (lf 109964049014856) (lf 113809185431687) (lf 113809185431687)) (node (lf 4093943829) (lf 1144024269400817736) (lf 4093943829) (lf 4093943829)) (node (lf 9003002017000365523092) (lf 1044923083876270092) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1117027414004498644) (lf 846767993437683750) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 118757994430600) (lf 7379472327789397770256) (lf 118757994430600) (lf 118757994430600)) (node (lf 12953575583) (lf 1004392886252634124) (lf 12953575583) (lf 12953575583)) (node (lf 6510321741) (lf 936836692953399310) (lf 6510321741) (lf 6510321741)) (node (lf 1139548161054703804) (lf 1062950674377408560) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 15503515783) (lf 116561118134300) (lf 15503515783) (lf 15503515783)) (node (lf 128106595131529) (lf 122606686961702) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906709733) (lf 129752305074196) (lf 15906709733) (lf 15906709733)) (node (lf 3178821) (lf 8707746011679214305340) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 130855843250256) (lf 1204359)) (node (lf 57728186064937) (lf 1135023662652096540) (lf 57728186064937) (lf 57728186064937)) (node (lf 44535388921869) (lf 134154579509296) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577781927) (lf 936839992696242214) (lf 16577781927) (lf 16577781927))) (node (node (lf 10403029131) (lf 1008913528579162128) (lf 10403029131) (lf 10403029131)) (node (lf 4228259883) (lf 1135012670488936488) (lf 4228259883) (lf 4228259883)) (node (lf 12396576851988690042896) (lf 846751500763267080) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523735143) (lf 6936741473815424745508) (lf 8523735143) (lf 8523735143))) (node (node (lf 44533509398537) (lf 954873085252239432) (lf 44533509398537) (lf 44533509398537)) (node (lf 1581241) (lf 1144050657679884408) (lf 1581241) (lf 1581241)) (node (lf 2023647) (lf 8707628891700623392780) (lf 2023647) (lf 2023647)) (node (lf 13872496543863466164312) (lf 828755793683021866) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 34636696870935) (lf 8265060158517142978576) (lf 34636696870935) (lf 34636696870935)) (node (lf 55530505183301) (lf 122605076348942) (lf 55530505183301) (lf 55530505183301)) (node (lf 1843423) (lf 134149948997646) (lf 1843423) (lf 1843423)) (node (lf 3178761) (lf 13959299120) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630683653) (lf 3162467) (lf 4630683653) (lf 4630683653)) (node (lf 1044928033423917192) (lf 9150359766565317345310) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 112713566560397) (lf 14966833214) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638241481) (lf 101165807632432) (lf 15638241481) (lf 15638241481))) (node (node (lf 81000833945388945089052676) (lf 123158389325852) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449600039) (lf 7527172396562072010796) (lf 7449600039) (lf 7449600039)) (node (lf 123709085556881) (lf 130851011411976) (lf 123709085556881) (lf 123709085556881)) (node (lf 130857723298000) (lf 6936777502612443775012) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 720655664502898824) (lf 1135030262339436640) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12684976283) (lf 9371954907919625748556) (lf 12684976283) (lf 12684976283)) (node (lf 1843417) (lf 97865930522636) (lf 1843417) (lf 1843417)) (node (lf 8523849851) (lf 8707709972986590625834) (lf 8523849851) (lf 8523849851))) (node (node (lf 123705863954577) (lf 774706000279355420) (lf 123705863954577) (lf 123705863954577)) (node (lf 1630279) (lf 122607493185586) (lf 1630279) (lf 1630279)) (node (lf 843877) (lf 8781388850795878055956) (lf 843877) (lf 843877)) (node (lf 3391773) (lf 107764085456946) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208302727) (lf 3408249) (lf 11208302727) (lf 11208302727)) (node (lf 59926403964965) (lf 7822338308443889827870) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854107422429315212) (lf 720654014831771656) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726059) (lf 1071957877122252856) (lf 15906726059) (lf 15906726059))) (node (node (lf 918828891447050372) (lf 105564391890984) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4094058533) (lf 9371900847131911159852) (lf 4094058533) (lf 4094058533)) (node (lf 102762974726248130400632852) (lf 8707529812508821061644) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566549) (lf 104464611000356) (lf 8389566549) (lf 8389566549))) (node (node (lf 2080563219) (lf 1134986279256293392) (lf 2080563219) (lf 2080563219)) (node (lf 8389107741) (lf 1004380791356112904) (lf 8389107741) (lf 8389107741)) (node (lf 1827019) (lf 107761535320076) (lf 1827019) (lf 1827019)) (node (lf 14020088513050675347516) (lf 9003083058147849257002) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88255274378863047984037892) (lf 1144006672784883740) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99135754527523827993837576) (lf 116009482977316) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1990819) (lf 9002812830075578630164) (lf 1990819) (lf 1990819)) (node (lf 3227943) (lf 107764488110136) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13490004103) (lf 3408255) (lf 13490004103) (lf 13490004103)) (node (lf 95119232770189) (lf 9372080983420424912926) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125297862) (lf 1098966279136378888) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127639757) (lf 13959954512) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 711647915559436422) (lf 113262583898190) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11363716799950965997588) (lf 1117004870659801164) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 680007) (lf 6272631652368769122316) (lf 680007) (lf 680007)) (node (lf 8121147507) (lf 8560090982201348735014) (lf 8121147507) (lf 8121147507))) (node (node (lf 1269787) (lf 9150359758868735950864) (lf 1269787) (lf 1269787)) (node (lf 17114325151) (lf 122604942131212) (lf 17114325151) (lf 17114325151)) (node (lf 8389369941) (lf 10738581518) (lf 8389369941) (lf 8389369941)) (node (lf 1139544861982818492) (lf 936852081955274800) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 31338833174565) (lf 139650862661660) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443769540) (lf 116009885630506) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443613413) (lf 90170691289124) (lf 16443613413) (lf 16443613413)) (node (lf 3342661) (lf 114361826410556) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335435) (lf 3539285) (lf 134155988795496) (lf 1335435)) (node (lf 101716168335525) (lf 1144037459110920220) (lf 101716168335525) (lf 101716168335525)) (node (lf 51132727140365) (lf 1044957721042681906) (lf 51132727140365) (lf 51132727140365)) (node (lf 66527500509225) (lf 1098969579281874982) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11476787339) (lf 1144021517400522768) (lf 11476787339) (lf 11476787339)) (node (lf 3288653839) (lf 9150593959243499175976) (lf 3288653839) (lf 3288653839)) (node (lf 14027448525) (lf 9127198728) (lf 14027448525) (lf 14027448525)) (node (lf 17114718439) (lf 9002776810074652622884) (lf 17114718439) (lf 17114718439))) (node (node (lf 10035389090457605750792) (lf 954875282128011340) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 2039993) (lf 8265096218100487585864) (lf 2039993) (lf 2039993)) (node (lf 6510288981) (lf 828739301008605196) (lf 6510288981) (lf 6510288981)) (node (lf 13872496542763149099064) (lf 1062942977795948586) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10551960982613777367054) (lf 7822347307946563190800) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681115941660810297348) (lf 1044957718626762766) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843297) (lf 87970862727188) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 15838576688) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074084997) (lf 3178857) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 918839887703670814) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 15570985064) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712016073) (lf 114359947362352) (lf 16712016073) (lf 16712016073))) (node (node (lf 81000834017453136398098436) (lf 105564056305694) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 3288703017) (lf 9298059827641410191404) (lf 3288703017) (lf 3288703017)) (node (lf 14027399313) (lf 639588116121894924) (lf 14027399313) (lf 14027399313)) (node (lf 1990771) (lf 6936804524210208047140) (lf 1990771) (lf 1990771))) (node (node (lf 936836693155233928) (lf 1144050657881211000) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 16845889707) (lf 9371954909019137376334) (lf 16845889707) (lf 16845889707)) (node (lf 761931) (lf 9002839847275296391180) (lf 761931) (lf 761931)) (node (lf 16980599027) (lf 9002866885365735079978) (lf 16980599027) (lf 16980599027))) (node (node (lf 15101075617) (lf 927828389891653660) (lf 15101075617) (lf 15101075617)) (node (lf 13490512007) (lf 116011631378500) (lf 13490512007) (lf 13490512007)) (node (lf 1925349) (lf 6789167512429386874900) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 9003056040948131495986) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13356032135) (lf 3506553) (lf 13356032135) (lf 13356032135)) (node (lf 33538393350181) (lf 9371864810638310735902) (lf 33538393350181) (lf 33538393350181)) (node (lf 61028197556295) (lf 78074452492296) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846250155) (lf 936852087324147772) (lf 16846250155) (lf 16846250155))) (node (node (lf 43432789811215) (lf 105564660326444) (lf 43432789811215) (lf 43432789811215)) (node (lf 7852154917) (lf 9298276000423524368428) (lf 7852154917) (lf 7852154917)) (node (lf 134705007206597) (lf 738678309214519308) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664576213) (lf 127554355527716) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12416360585) (lf 7379409277394614468624) (lf 12416360585) (lf 12416360585)) (node (lf 16980091053) (lf 1004403881100640264) (lf 16980091053) (lf 16980091053)) (node (lf 2056403) (lf 129751768203276) (lf 2056403) (lf 2056403)) (node (lf 14020088509751603462204) (lf 1044932977064558640) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 774711505958748292) (lf 927836086473162780) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 128106595147973) (lf 1004406082002976804) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852597349) (lf 9002839851673342902292) (lf 7852597349) (lf 7852597349)) (node (lf 3457327) (lf 9003056044246666379320) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11342520453) (lf 79169333723152) (lf 11342520453) (lf 11342520453)) (node (lf 130303739125901) (lf 7600833269868454576168) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092016033906830) (lf 738665108900970504) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906676941) (lf 15570567272) (lf 15906676941) (lf 15906676941))) (node (node (lf 927828394321764486) (lf 123158187999267) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12819308711) (lf 1008919579114340430) (lf 12819308711) (lf 12819308711)) (node (lf 778263) (lf 6936714439023520940044) (lf 778263) (lf 778263)) (node (lf 8523800679) (lf 101166210285606) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302683) (lf 918839886764146704) (lf 1302683) (lf 1302683)) (node (lf 869299194305118368) (lf 950363984375562252) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8389369885) (lf 8560054940210190172174) (lf 8389369885) (lf 8389369885)) (node (lf 14093884496544365527102) (lf 12616958000) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 26940786663433) (lf 1144024264971190300) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262142083443769480) (lf 14161362986) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547813) (lf 855774099891798052) (lf 16443547813) (lf 16443547813)) (node (lf 3457353) (lf 130854501072956) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539277) (lf 134153170223166) (lf 77978150488493595035746308)) (node (lf 31339370061861) (lf 1144026463994478620) (lf 31339370061861) (lf 31339370061861)) (node (lf 15772262603) (lf 116011093688368) (lf 15772262603) (lf 15772262603)) (node (lf 16040927463) (lf 1098968479770247204) (lf 16040927463) (lf 16040927463))) (node (node (lf 13490266249) (lf 105562780491792) (lf 13490266249) (lf 13490266249)) (node (lf 846771849111306380) (lf 9371720700947792756776) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750412361) (lf 91268592222216) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127590605) (lf 6789149506826970382372) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 44531361898509) (lf 136352529645688) (lf 44531361898509) (lf 44531361898509)) (node (lf 135252682408114) (lf 1117009268706312276) (lf 135252682408114) (lf 135252682408114)) (node (lf 1777875) (lf 7674593209172499939340) (lf 1777875) (lf 1777875)) (node (lf 17114783987) (lf 8560226090190170095654) (lf 17114783987) (lf 17114783987))) (node (node (lf 10478020865789331144716) (lf 1135012668878323728) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115490054304) (lf 9395920908) (lf 106115490054304) (lf 106115490054304)) (node (lf 16980353237) (lf 7674692289463813898254) (lf 16980353237) (lf 16980353237)) (node (lf 1148555359906676926) (lf 1044942872669356080) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1089541) (lf 3375457) (lf 1089541) (lf 1089541)) (node (lf 128104447402121) (lf 864783498035396638) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827939109294114947084) (lf 1062972119954849848) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16712016103) (lf 882798996190953514) (lf 16712016103) (lf 16712016103))) (node (node (lf 1155085) (lf 13087801372) (lf 1155085) (lf 1155085)) (node (lf 4228210727) (lf 918839888643194924) (lf 4228210727) (lf 4228210727)) (node (lf 15101206735) (lf 8560136001704948105224) (lf 15101206735) (lf 15101206735)) (node (lf 1144045712696983758) (lf 855774093315014692) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 88520417992841) (lf 1008919579315667022) (lf 88520417992841) (lf 88520417992841)) (node (lf 12819341491) (lf 7822347340931912024140) (lf 12819341491) (lf 12819341491)) (node (lf 8120901705) (lf 1062926485121531916) (lf 8120901705) (lf 8120901705)) (node (lf 1121531563521933528) (lf 97867943788586) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 999903581619609754) (lf 9371900831738748370960) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 125908377247941) (lf 116008409235476) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709890896033) (lf 1098966279941685268) (lf 123709890896033) (lf 123709890896033)) (node (lf 3375377) (lf 8560118010396182773810) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11074183301) (lf 3195245) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 1135012669817847838) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 16376291444) (lf 121509793800333) (lf 121509793800333)) (node (lf 1925227) (lf 1310768) (lf 1925227) (lf 1925227))) (node (node (lf 112709673787525) (lf 954870333990141982) (lf 112709673787525) (lf 112709673787525)) (node (lf 1466515) (lf 9298077842039919706156) (lf 1466515) (lf 1466515)) (node (lf 1728707) (lf 78074720927756) (lf 1728707) (lf 1728707)) (node (lf 16577880243) (lf 101166076067876) (lf 16577880243) (lf 16577880243))) (node (node (lf 945853788618653843) (lf 105562780172304) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1126004373065187482) (lf 9298276022413756923988) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1007643) (lf 8707709956493916209164) (lf 1007643) (lf 1007643)) (node (lf 2089211) (lf 8560226092389193351210) (lf 2089211) (lf 2089211))) (node (node (lf 417827) (lf 774711497837576220) (lf 417827) (lf 417827)) (node (lf 1646665) (lf 134151156957267) (lf 1646665) (lf 1646665)) (node (lf 1990887) (lf 846758097833033748) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 134152364916786) (lf 3522847) (lf 3522847)))) (node (node (node (lf 79791760605864921497911300) (lf 3391869) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926672416781) (lf 9298113863140357341214) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644899552838074382) (lf 87970057420808) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68726792233005) (lf 1044939577892864062) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 87420906365067) (lf 1008913530458210348) (lf 87420906365067) (lf 87420906365067)) (node (lf 3825508373) (lf 1008916280579457096) (lf 3825508373) (lf 3825508373)) (node (lf 8117540287063797563540) (lf 846764700271607820) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9298276040563618513108) (lf 6936741474914936373286) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14564139169) (lf 864783497095872528) (lf 14564139169) (lf 14564139169)) (node (lf 1581247) (lf 116009215295500) (lf 1581247) (lf 1581247)) (node (lf 9224371956932425629850) (lf 87970460073998) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 139104664395965) (lf 855785088431358000) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10847144904496058220550) (lf 109964048269340) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912455598217) (lf 14161313828) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693605) (lf 104463537258516) (lf 7315693605) (lf 7315693605)) (node (lf 3522869) (lf 104466221613116) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335429) (lf 3539279) (lf 134153572876356) (lf 1335429)) (node (lf 57728185999397) (lf 1144027563506122780) (lf 57728185999397) (lf 57728185999397)) (node (lf 15772246155) (lf 129756532932656) (lf 15772246155) (lf 15772246155)) (node (lf 16577847527) (lf 801732003874881574) (lf 16577847527) (lf 16577847527))) (node (node (lf 1812045835) (lf 918841536031588368) (lf 1812045835) (lf 1812045835)) (node (lf 8707709974640019669132) (lf 954868685393788968) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388905489) (lf 8560054936911655288840) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298226494919463764140) (lf 765702099828031524) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 26939175837705) (lf 139651064529022) (lf 26939175837705) (lf 26939175837705)) (node (lf 1515577) (lf 1135030264285593696) (lf 1515577) (lf 1515577)) (node (lf 1728711) (lf 6567806579146423091212) (lf 1728711) (lf 1728711)) (node (lf 2023655) (lf 129753513033766) (lf 2023655) (lf 2023655))) (node (node (lf 85837127663780156267462668) (lf 9298059812248247402512) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1663171) (lf 122606285078542) (lf 1663171) (lf 1663171)) (node (lf 778319) (lf 7674728318260832927758) (lf 778319) (lf 778319)) (node (lf 3293443) (lf 1062963868517138480) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3490145) (lf 4630585349) (lf 4630585349)) (node (lf 128105521160329) (lf 7600833264370896437278) (lf 128105521160329) (lf 128105521160329)) (node (lf 130306155323595) (lf 14161510460) (lf 130306155323595) (lf 130306155323595)) (node (lf 136904835915945) (lf 1098971778305130538) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 42334217707533) (lf 116559171977244) (lf 42334217707533) (lf 42334217707533)) (node (lf 7449600043) (lf 1116998272247857196) (lf 7449600043) (lf 7449600043)) (node (lf 14027432137) (lf 114358336749576) (lf 14027432137) (lf 14027432137)) (node (lf 15906709713) (lf 1098968476816900132) (lf 15906709713) (lf 15906709713))) (node (node (lf 114908697043081) (lf 1008922877850550356) (lf 114908697043081) (lf 114908697043081)) (node (lf 12685041835) (lf 9371900864724097204300) (lf 12685041835) (lf 12685041835)) (node (lf 1777877) (lf 8560090967907697573900) (lf 1777877) (lf 1777877)) (node (lf 1121531562716496056) (lf 101166478721066) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12953329823) (lf 9298275985030361579536) (lf 12953329823) (lf 12953329823)) (node (lf 8412634141899923931268) (lf 122606553661476) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013431976714764448) (lf 6567779561946705330196) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3522833) (lf 9002857882564526833714) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1006706695) (lf 3482023) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416811) (lf 8265042151815214858270) (lf 59926672416811) (lf 59926672416811)) (node (lf 8117504253868195217548) (lf 630578717843881992) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960235) (lf 846777895753318456) (lf 16040960235) (lf 16040960235))) (node (node (lf 918813498284261508) (lf 1134996726899245086) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3825623077) (lf 8265096202707324796972) (lf 3825623077) (lf 3825623077)) (node (lf 64327135043605) (lf 6567707499954620760076) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867093) (lf 9002857874867945439268) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14295408787) (lf 954842291477118992) (lf 14295408787) (lf 14295408787)) (node (lf 1548349) (lf 9372063005305799114848) (lf 1548349) (lf 1548349)) (node (lf 1810635) (lf 104463000387596) (lf 1810635) (lf 1810635)) (node (lf 68727732019261) (lf 9003056036550084984874) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1466531) (lf 1008898681950502940) (lf 1466531) (lf 1466531)) (node (lf 57729796874249) (lf 1826976) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925315) (lf 6789203541226405904404) (lf 1925315) (lf 1925315)) (node (lf 3309861) (lf 8560145035292481929272) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9731907719) (lf 3539325) (lf 9731907719) (lf 9731907719)) (node (lf 59927477723149) (lf 9371954882630858309662) (lf 59927477723149) (lf 59927477723149)) (node (lf 113813078204559) (lf 936836692550746120) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980484331) (lf 13154648132) (lf 16980484331) (lf 16980484331))) (node (node (lf 113810124972175) (lf 109964250579016) (lf 113810124972175) (lf 113810124972175)) (node (lf 7852236837) (lf 927853686309896268) (lf 7852236837) (lf 7852236837)) (node (lf 729159) (lf 1062937482385784844) (lf 729159) (lf 729159)) (node (lf 1135041812513980628) (lf 936839987327270950) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 118759605141652) (lf 7600833256674315042832) (lf 118759605141652) (lf 118759605141652)) (node (lf 17114341567) (lf 950350790235832332) (lf 17114341567) (lf 17114341567)) (node (lf 8389402717) (lf 1044923084010487822) (lf 8389402717) (lf 8389402717)) (node (lf 1139548161054572732) (lf 1098979471933243440) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1035920284480454790) (lf 123158187999260) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128107668971721) (lf 1004403883113906214) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443580645) (lf 134150351650836) (lf 16443580645) (lf 16443580645)) (node (lf 3195205) (lf 107764756545596) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335431) (lf 3424597) (lf 134154378182736) (lf 1335431)) (node (lf 57727649128457) (lf 1144030862041055260) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928551710789) (lf 1728560) (lf 59928551710789) (lf 59928551710789)) (node (lf 15503777959) (lf 1044926383753330726) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476770955) (lf 1116999919636250640) (lf 11476770955) (lf 11476770955)) (node (lf 3288686607) (lf 1144019869743693864) (lf 3288686607) (lf 3288686607)) (node (lf 12396644407632502259728) (lf 882780298319101960) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523735119) (lf 7674611236765148987428) (lf 8523735119) (lf 8523735119))) (node (node (lf 10035244958226898321416) (lf 1008916280780783688) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 16711688377) (lf 1144052856703139964) (lf 16711688377) (lf 16711688377)) (node (lf 2023623) (lf 9002776796880513089548) (lf 2023623) (lf 2023623)) (node (lf 13872496543863466164280) (lf 846770192460939306) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10551960965571011592206) (lf 9150503874056812068880) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 42336097181701) (lf 1004403881503293454) (lf 42336097181701) (lf 42336097181701)) (node (lf 1827023) (lf 738678309751390228) (lf 1827023) (lf 1827023)) (node (lf 3211529) (lf 1099005860212703280) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630814725) (lf 3195235) (lf 4630814725) (lf 4630814725)) (node (lf 8560118005452542083208) (lf 9297933719155262193694) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130305886871693) (lf 14161674320) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638241449) (lf 103364830920752) (lf 15638241449) (lf 15638241449))) (node (node (lf 81000834017446539126980612) (lf 136352529055772) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449403407) (lf 7600959372857044434988) (lf 7449403407) (lf 7449403407)) (node (lf 14027432081) (lf 134149546344456) (lf 14027432081) (lf 14027432081)) (node (lf 15973843152) (lf 8707664933691781955620) (lf 15973843152) (lf 15973843152))) (node (node (lf 7674566190327676371080) (lf 1135030264486920288) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16845873323) (lf 9298276018015710412876) (lf 16845873323) (lf 16845873323)) (node (lf 16711885001) (lf 6936804511016068513804) (lf 16711885001) (lf 16711885001)) (node (lf 8523833459) (lf 9002857878166480322602) (lf 8523833459) (lf 8523833459))) (node (node (lf 123708011454623) (lf 105563719712796) (lf 123708011454623) (lf 123708011454623)) (node (lf 5302198343) (lf 116010826072120) (lf 5302198343) (lf 5302198343)) (node (lf 876647) (lf 9002749779680795328532) (lf 876647) (lf 876647)) (node (lf 3440925) (lf 8560226096787239862322) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355786375) (lf 3424633) (lf 13355786375) (lf 13355786375)) (node (lf 33538124898317) (lf 8265060166213724373022) (lf 33538124898317) (lf 33538124898317)) (node (lf 8707854109071898083468) (lf 639585917098639368) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16846282987) (lf 1098979474886524984) (lf 16846282987) (lf 16846282987))) (node (node (lf 918828891648401540) (lf 107215269986344) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4094058517) (lf 9150593961442522431532) (lf 4094058517) (lf 4094058517)) (node (lf 102762974726246480931749908) (lf 8781316788803793485836) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7852564565) (lf 107763145932836) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805747849) (lf 1143993478645252112) (lf 10805747849) (lf 10805747849)) (node (lf 68723570745373) (lf 1004392885984198664) (lf 68723570745373) (lf 68723570745373)) (node (lf 2056415) (lf 114358605185036) (lf 2056415) (lf 2056415)) (node (lf 14020088513050675216444) (lf 134151828045866) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 95119098552453) (lf 105564659351580) (lf 95119098552453) (lf 95119098552453)) (node (lf 99135754527527676485877768) (lf 122606552743972) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8929278100447367282850) (lf 97866467393556) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408169) (lf 8560226100085774745656) (lf 3408169) (lf 3408169)))) (node (node (node (lf 110512261111943) (lf 3473791) (lf 110512261111943) (lf 110512261111943)) (node (lf 130303739125925) (lf 864785697729773608) (lf 130303739125925) (lf 130303739125925)) (node (lf 8191291231262545068174) (lf 10738532360) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127639725) (lf 1062977066146562152) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7600770206283894702214) (lf 113262785462350) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12819308723) (lf 1135019269169315916) (lf 12819308723) (lf 12819308723)) (node (lf 974931) (lf 738667307924226060) (lf 974931) (lf 974931)) (node (lf 8523817079) (lf 97867675353126) (lf 8523817079) (lf 8523817079))) (node (node (lf 2080612379) (lf 9297933711458680799248) (lf 2080612379) (lf 2080612379)) (node (lf 17114325151) (lf 950360685840629772) (lf 17114325151) (lf 17114325151)) (node (lf 6241820701) (lf 6936723447322287325198) (lf 6241820701) (lf 6241820701)) (node (lf 2089087) (lf 1044938474622779440) (lf 2089087) (lf 2089087))) (node (node (lf 22542605918217) (lf 918844280247222300) (lf 22542605918217) (lf 22542605918217)) (node (lf 7969930299079227113608) (lf 122606955397162) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676933) (lf 801730904363253796) (lf 15906676933) (lf 15906676933)) (node (lf 3375433) (lf 127555966140476) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1597579) (lf 3359063) (lf 134156257230956) (lf 1597579)) (node (lf 92919941079177) (lf 1135043453861691420) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928820162573) (lf 1062972119552196658) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282196222757368004648) (lf 11141382182) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 13624270987) (lf 107212987154460) (lf 13624270987) (lf 13624270987)) (node (lf 7449485351) (lf 9298167911833444024360) (lf 7449485351) (lf 7449485351)) (node (lf 114912858316945) (lf 8560117987306438590472) (lf 114912858316945) (lf 114912858316945)) (node (lf 16040911055) (lf 93469494558756) (lf 16040911055) (lf 16040911055))) (node (node (lf 10035389090457605734408) (lf 954875284275494988) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12953526441) (lf 9150539933640156676168) (lf 12953526441) (lf 12953526441)) (node (lf 5973385289) (lf 846753699786522636) (lf 5973385289) (lf 5973385289)) (node (lf 136905775554793) (lf 1098971775351783466) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 88521357615247) (lf 9298086833846011674640) (lf 88521357615247) (lf 88521357615247)) (node (lf 97926681115943859833552900) (lf 1071979316391034894) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 12986944728738600517712) (lf 801728704534691860) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195149) (lf 1099009158747635760) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221568645) (lf 3211625) (lf 13221568645) (lf 13221568645)) (node (lf 11611234443) (lf 927847086958428190) (lf 11611234443) (lf 11611234443)) (node (lf 130306960662733) (lf 15571083368) (lf 130306960662733) (lf 130306960662733)) (node (lf 16712016041) (lf 127554087092272) (lf 16712016041) (lf 16712016041))) (node (node (lf 95117487743115) (lf 107215269904414) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288702993) (lf 7600977387255553949740) (lf 3288702993) (lf 3288702993)) (node (lf 15101206673) (lf 6936615359831718608908) (lf 15101206673) (lf 15101206673)) (node (lf 7852679219) (lf 7010591500505180471332) (lf 7852679219) (lf 7852679219))) (node (node (lf 936836693155217544) (lf 1144052856904466556) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12013887643) (lf 9298276019115222040654) (lf 12013887643) (lf 12013887643)) (node (lf 1007709) (lf 101164465455116) (lf 1007709) (lf 1007709)) (node (lf 16980599019) (lf 104465013653546) (lf 16980599019) (lf 16980599019))) (node (node (lf 123708011454609) (lf 954849988058529820) (lf 123708011454609) (lf 123708011454609)) (node (lf 15503843527) (lf 116012436684880) (lf 15503843527) (lf 15503843527)) (node (lf 1990885) (lf 8707628896098669903892) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 127555295051826) (lf 3359007) (lf 3359007)))) (node (node (node (lf 891803995215036551) (lf 3539321) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 26941055082509) (lf 8265069173412979130398) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465414) (lf 81372987424776) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15772246187) (lf 1044938478381236284) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301739535) (lf 105564659540012) (lf 5301739535) (lf 5301739535)) (node (lf 7852154901) (lf 9372080991117006307372) (lf 7852154901) (lf 7852154901)) (node (lf 121510330671253) (lf 765699906978791436) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104933028069) (lf 9003074047650059616292) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14563844233) (lf 7822131135164449013776) (lf 14563844233) (lf 14563844233)) (node (lf 139101174472877) (lf 1044957718224109576) (lf 139101174472877) (lf 139101174472877)) (node (lf 1728667) (lf 130851279847436) (lf 1728667) (lf 1728667)) (node (lf 139105067245805) (lf 1062947375842476080) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1026915284316102818) (lf 1008900880973791260) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 110514274869385) (lf 1044957720103157796) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258181) (lf 101165002326036) (lf 7047258181) (lf 7047258181)) (node (lf 3211569) (lf 9003074058645175894072) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13490004101) (lf 107212047613968) (lf 13490004101) (lf 13490004101)) (node (lf 103915460010125) (lf 7822194198753371848744) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 8560027915313891016712) (lf 1712209) (lf 1712209)) (node (lf 15906676909) (lf 15839002732) (lf 15906676909) (lf 15906676909))) (node (node (lf 927828394254614662) (lf 123158188548192) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16577405095) (lf 1117005970171428942) (lf 16577405095) (lf 16577405095)) (node (lf 974919) (lf 8707601870102859120652) (lf 974919) (lf 974919)) (node (lf 16712130803) (lf 8560136018197622521894) (lf 16712130803) (lf 16712130803))) (node (node (lf 1269907) (lf 927847086018904080) (lf 1269907) (lf 1269907)) (node (lf 106115624304824) (lf 1004407179904008204) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101305045) (lf 93468018163726) (lf 15101305045) (lf 15101305045)) (node (lf 14093884494345342271550) (lf 936853181466918960) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 57727649128487) (lf 927853678659469340) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443753096) (lf 14966669354) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15369543845) (lf 882795697656070180) (lf 15369543845) (lf 15369543845)) (node (lf 3375437) (lf 134153036005436) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 1106053) (lf 3359055) (lf 114362363281476) (lf 1106053)) (node (lf 26940786647049) (lf 954876376337989660) (lf 26940786647049) (lf 26940786647049)) (node (lf 13758980235) (lf 122608163455024) (lf 13758980235) (lf 13758980235)) (node (lf 16577798375) (lf 11007164452) (lf 16577798375) (lf 16577798375))) (node (node (lf 7379454313395251101828) (lf 107215269789712) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1062952877763674276) (lf 900825489865244712) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535523123217) (lf 765686706665242632) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104127590573) (lf 7674593222366639472676) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 26939175854089) (lf 138551351337084) (lf 26939175854089) (lf 26939175854089)) (node (lf 135252279705766) (lf 1135023667215827028) (lf 135252279705766) (lf 135252279705766)) (node (lf 1827033) (lf 8560036924712169029644) (lf 1827033) (lf 1827033)) (node (lf 2023667) (lf 114360350015526) (lf 2023667) (lf 2023667))) (node (node (lf 10478164980977407000588) (lf 1144019868133081104) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 565315) (lf 14161117196) (lf 565315) (lf 565315)) (node (lf 16980353229) (lf 103363622961166) (lf 16980353229) (lf 16980353229)) (node (lf 1148553160883421374) (lf 1062957271447273520) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 872488965) (lf 3408225) (lf 872488965) (lf 872488965)) (node (lf 101716168319113) (lf 8264898036627138740254) (lf 101716168319113) (lf 101716168319113)) (node (lf 100344827939107644646129676) (lf 14966784056) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638257865) (lf 936842191719497770) (lf 15638257865) (lf 15638257865))) (node (node (lf 42333143932939) (lf 109964249595932) (lf 42333143932939) (lf 42333143932939)) (node (lf 2886000655) (lf 927847087897952300) (lf 2886000655) (lf 2886000655)) (node (lf 123709085573265) (lf 103363220307976) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040960233) (lf 936838887815643172) (lf 16040960233) (lf 16040960233))) (node (node (lf 114908697059465) (lf 1117005970372755534) (lf 114908697059465) (lf 114908697059465)) (node (lf 12819341483) (lf 8265096220299510841420) (lf 12819341483) (lf 12819341483)) (node (lf 15101272277) (lf 1098955282677366796) (lf 15101272277) (lf 15101272277)) (node (lf 1121531563521933496) (lf 6936804527508742930474) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 999903581619609742) (lf 9150593946049359642640) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 117111747289221) (lf 1062965520469164052) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709622460577) (lf 10738630676) (lf 123709622460577) (lf 123709622460577)) (node (lf 3408145) (lf 8707691962986127622194) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221666949) (lf 3244397) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 1144019869072605214) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886822541) (lf 16376389748) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976939) (lf 1044932980823097394) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552868493) (lf 1008895937332641822) (lf 112711552868493) (lf 112711552868493)) (node (lf 1990835) (lf 9371864818334892130348) (lf 1990835) (lf 1990835)) (node (lf 1990867) (lf 6051198665889813790732) (lf 1990867) (lf 1990867)) (node (lf 16846315699) (lf 7674692301558441803812) (lf 16846315699) (lf 16846315699))) (node (node (lf 1220629) (lf 900799095143366672) (lf 1220629) (lf 1220629)) (node (lf 1126004373065121946) (lf 9372062998708729348180) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 104576584825608356753915930) (lf 9002857861673805905932) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056435) (lf 8707800044979138199594) (lf 2056435) (lf 2056435))) (node (node (lf 1351843) (lf 105564390883356) (lf 1351843) (lf 1351843)) (node (lf 57729796874309) (lf 134154579869812) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892547) (lf 1062930883168043028) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 8560136028093227171896) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740205152082650513412) (lf 3416479) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 33538124849165) (lf 9371900839435329765406) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405666967755) (lf 801728703729385480) (lf 131405666967755) (lf 131405666967755)) (node (lf 13429788191944845590572) (lf 12751994942) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 113809185431691) (lf 1135001675037114412) (lf 113809185431691) (lf 113809185431691)) (node (lf 7852204069) (lf 1117002671636545608) (lf 7852204069) (lf 7852204069)) (node (lf 9003002018649834406036) (lf 882793497290637324) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1135043461982863588) (lf 93469628776486) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14564139145) (lf 8264898028930557345808) (lf 14564139145) (lf 14564139145)) (node (lf 12953575583) (lf 122606285062156) (lf 12953575583) (lf 12953575583)) (node (lf 1810525) (lf 828750301896310798) (lf 1810525) (lf 1810525)) (node (lf 139104127525053) (lf 936849882931986480) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 11342766215) (lf 112163071557660) (lf 11342766215) (lf 11342766215)) (node (lf 128107668906181) (lf 14966620196) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852564517) (lf 107762072190996) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 7674728343549600366652) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3211601) (lf 127557308317776) (lf 1597573)) (node (lf 57727112224777) (lf 1008922871206674460) (lf 57727112224777) (lf 57727112224777)) (node (lf 8634004080183119200394) (lf 130856044576816) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911047) (lf 828753601639153702) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885787659) (lf 1008895936393117712) (lf 2885787659) (lf 2885787659)) (node (lf 1062952877763625100) (lf 1008911880922333224) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750395921) (lf 93467615510536) (lf 53331750395921) (lf 53331750395921)) (node (lf 1957999) (lf 6567806592340562624548) (lf 1957999) (lf 1957999))) (node (node (lf 44531361882121) (lf 918844288233209928) (lf 44531361882121) (lf 44531361882121)) (node (lf 8120639529) (lf 1144037463540351072) (lf 8120639529) (lf 8120639529)) (node (lf 2023635) (lf 6789167508031340363788) (lf 2023635) (lf 2023635)) (node (lf 2039929) (lf 134151559610406) (lf 2039929) (lf 2039929))) (node (node (lf 10478164998020038557708) (lf 9371846788543219826704) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1613893) (lf 1004392886386851854) (lf 1613893) (lf 1613893)) (node (lf 1040479) (lf 114358739402766) (lf 1040479) (lf 1040479)) (node (lf 3326211) (lf 1071971067906097200) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 2483134469) (lf 2483134469)) (node (lf 828755251310133384) (lf 7822194193255813709854) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 114912724082829) (lf 12617244732) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108608430249) (lf 11409817642) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 42334217805837) (lf 116561319460892) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449436175) (lf 1135012670757371948) (lf 7449436175) (lf 7449436175)) (node (lf 114912724066449) (lf 9003056017858387312648) (lf 114912724066449) (lf 114912724066449)) (node (lf 130857723298000) (lf 11006246948) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 114909770817677) (lf 1144030866671910996) (lf 114909770817677) (lf 114909770817677)) (node (lf 12685041819) (lf 9150593979034708475980) (lf 12685041819) (lf 12685041819)) (node (lf 15101272265) (lf 8707664920497642422284) (lf 15101272265) (lf 15101272265)) (node (lf 1121530463204868280) (lf 7674692304856976687146) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 15100813471) (lf 9372062961325334003728) (lf 15100813471) (lf 15100813471)) (node (lf 8412670170696942895236) (lf 14161281072) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1013431976714698912) (lf 6789140490831622602772) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3358995) (lf 103366038880306) (lf 3358995) (lf 3358995)))) (node (node (node (lf 2617319431) (lf 3252619) (lf 2617319431) (lf 2617319431)) (node (lf 33538124898341) (lf 9150485867354883948574) (lf 33538124898341) (lf 33538124898341)) (node (lf 8707800064226900869260) (lf 6936606350433440595976) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16846266603) (lf 936849888300892216) (lf 16846266603) (lf 16846266603))) (node (node (lf 7527046280383705464964) (lf 1135014319085289502) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3825623061) (lf 9150539918246993887276) (lf 3825623061) (lf 3825623061)) (node (lf 102762974726248130400632900) (lf 6789068428839538032652) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389599349) (lf 103365099356196) (lf 8389599349) (lf 8389599349))) (node (node (lf 14295408773) (lf 1008885487810871312) (lf 14295408773) (lf 14295408773)) (node (lf 4094009373) (lf 9372081019704308629600) (lf 4094009373) (lf 4094009373)) (node (lf 2056413) (lf 7674728317161321299980) (lf 2056413) (lf 2056413)) (node (lf 68727329366077) (lf 127554758180906) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1351717) (lf 1116985074618007580) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485877828) (lf 1004393987374891044) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925283) (lf 6936777493816350752788) (lf 1925283) (lf 1925283)) (node (lf 3326245) (lf 104465953177656) (lf 3326245) (lf 3326245)))) (node (node (node (lf 92918464454791) (lf 3359103) (lf 92918464454791) (lf 92918464454791)) (node (lf 90673421238059478307651596) (lf 9298275992726942973982) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 131405532717199) (lf 1044923083607834632) (lf 131405532717199) (lf 131405532717199)) (node (lf 15906726093) (lf 1062963872007028816) (lf 15906726093) (lf 15906726093))) (node (node (lf 113810124955787) (lf 112163072270412) (lf 113810124955787) (lf 113810124955787)) (node (lf 7852236821) (lf 954875284074168396) (lf 7852236821) (lf 7852236821)) (node (lf 974937) (lf 1098966279404814348) (lf 974937) (lf 974937)) (node (lf 1135043461982748884) (lf 1044926379994775590) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 118759605043336) (lf 7822194185559232315408) (lf 118759605043336) (lf 118759605043336)) (node (lf 1564831) (lf 1004393985764278284) (lf 1564831) (lf 1564831)) (node (lf 6510321693) (lf 1071944681774759950) (lf 6510321693) (lf 6510321693)) (node (lf 1139548160517701820) (lf 12348489776) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1384489) (lf 136352327729180) (lf 1384489) (lf 1384489)) (node (lf 119311039013001) (lf 1044957720237375526) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638241477) (lf 747687708834709540) (lf 15638241477) (lf 15638241477)) (node (lf 3227973) (lf 8560226102284798001212) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597575) (lf 3473749) (lf 129757942218856) (lf 1597575)) (node (lf 57728185999369) (lf 1117015860944044060) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928820162629) (lf 1826864) (lf 59928820162629) (lf 59928820162629)) (node (lf 9076870068535266164902) (lf 1062940782262845478) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624254603) (lf 1134986279256612880) (lf 13624254603) (lf 13624254603)) (node (lf 7449485355) (lf 7822338313941447966760) (lf 7449485355) (lf 7449485355)) (node (lf 114912858317001) (lf 936823494652854280) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114718443) (lf 8560054952304818077732) (lf 17114718443) (lf 17114718443))) (node (node (lf 10035389073414974177288) (lf 1144024269602144328) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1515689) (lf 7822338331533634011208) (lf 1515689) (lf 1515689)) (node (lf 1108007568621060294) (lf 93467883945996) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 13872496543863466033208) (lf 936842186350526506) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10551960982613777399830) (lf 9298077826646756917264) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 55531042054213) (lf 950362884998135822) (lf 55531042054213) (lf 55531042054213)) (node (lf 2089183) (lf 747685509006147604) (lf 2089183) (lf 2089183)) (node (lf 3227913) (lf 15570108464) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9463472261) (lf 3309923) (lf 9463472261) (lf 9463472261)) (node (lf 1044936279962468488) (lf 9371720695450234617886) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 121510062301381) (lf 1099005866588143720) (lf 121510062301381) (lf 121510062301381)) (node (lf 136904835899561) (lf 104464342564912) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 81000834017453136398098442) (lf 138551552344092) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449600015) (lf 8265042159511796252716) (lf 7449600015) (lf 7449600015)) (node (lf 15101206729) (lf 720654015100207116) (lf 15101206729) (lf 15101206729)) (node (lf 15973810384) (lf 9002812838871671652388) (lf 15973810384) (lf 15973810384))) (node (node (lf 936828446616682632) (lf 1144037461594194016) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12819259563) (lf 9372062994310682837068) (lf 12819259563) (lf 12819259563)) (node (lf 1777865) (lf 8560117989505461846028) (lf 1777865) (lf 1777865)) (node (lf 8523833451) (lf 103365502009386) (lf 8523833451) (lf 8523833451))) (node (node (lf 12953329809) (lf 900806791724777500) (lf 12953329809) (lf 12953329809)) (node (lf 13893181639) (lf 122607895838776) (lf 13893181639) (lf 13893181639)) (node (lf 106994141370981130044981282) (lf 90169885884436) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473693) (lf 114361155321906) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208351879) (lf 3449251) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723179) (lf 9150503881753393463326) (lf 59927477723179) (lf 59927477723179)) (node (lf 1695823) (lf 6936615357632695353352) (lf 1695823) (lf 1695823)) (node (lf 16040943819) (lf 12349341752) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 1008913530189774888) (lf 1171471) (lf 1171471)) (node (lf 7852236851) (lf 9298167914032467279916) (lf 7852236851) (lf 7852236851)) (node (lf 134704738771141) (lf 9002677717688710758412) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104933028083) (lf 8560226089090658467876) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12416458901) (lf 6346391609265000529936) (lf 12416458901) (lf 12416458901)) (node (lf 12953559213) (lf 1004393985495842824) (lf 12953559213) (lf 12953559213)) (node (lf 1826971) (lf 127552744914956) (lf 1826971) (lf 1826971)) (node (lf 14020088513050138345532) (lf 828760191729549360) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 125905692598437) (lf 900814488306286620) (lf 125905692598437) (lf 125905692598437)) (node (lf 99135754527527676485861384) (lf 1004403882979688484) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1876069) (lf 6936804515414115024916) (lf 1876069) (lf 1876069)) (node (lf 3457321) (lf 114361557975096) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9731907717) (lf 3506559) (lf 9731907717) (lf 9731907717)) (node (lf 103915460059277) (lf 7379472340983537303592) (lf 103915460059277) (lf 103915460059277)) (node (lf 8781650092566125297806) (lf 6125057697579801018376) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 130307900154029) (lf 1071984265401319528) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 927820697673220230) (lf 116561118781524) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12416606375) (lf 1144026468424073292) (lf 12416606375) (lf 12416606375)) (node (lf 679959) (lf 6567779557548658819084) (lf 679959) (lf 679959)) (node (lf 8121147495) (lf 6936804525309719674918) (lf 8121147495) (lf 8121147495))) (node (node (lf 10671579283) (lf 9371720687753653223440) (lf 10671579283) (lf 10671579283)) (node (lf 106115691421857) (lf 950362884863918092) (lf 106115691421857) (lf 106115691421857)) (node (lf 8389369933) (lf 91268994875406) (lf 8389369933) (lf 8389369933)) (node (lf 14093884496544902529118) (lf 1062952873400696880) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 57727112241189) (lf 927851479636181020) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560226109437932765320) (lf 1004406082405629994) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676901) (lf 828752502127525924) (lf 15906676901) (lf 15906676901)) (node (lf 3408201) (lf 9003074060844199149628) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1335443) (lf 3359067) (lf 134156391448686) (lf 1335443)) (node (lf 128104447402149) (lf 1144050653250650140) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551661581) (lf 14966734898) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282128667113555558440) (lf 93469226172458) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11476885643) (lf 107213658325020) (lf 11476885643) (lf 11476885643)) (node (lf 4228259855) (lf 9371954888128416448552) (lf 4228259855) (lf 4228259855)) (node (lf 123709085573321) (lf 101164197019656) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114718415) (lf 801730896981262372) (lf 17114718415) (lf 17114718415))) (node (node (lf 79724190736521) (lf 1008918479804039244) (lf 79724190736521) (lf 79724190736521)) (node (lf 136902151184553) (lf 9298113886230101524552) (lf 136902151184553) (lf 136902151184553)) (node (lf 8120901717) (lf 882782497342357516) (lf 8120901717) (lf 8120901717)) (node (lf 136905775554745) (lf 11408900138) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 105014166282395) (lf 8265096187314162008080) (lf 105014166282395) (lf 105014166282395)) (node (lf 117111747322053) (lf 1098994317085540366) (lf 117111747322053) (lf 117111747322053)) (node (lf 1585320401457348696) (lf 828750302298963988) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3244301) (lf 15972810800) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000375941) (lf 3228009) (lf 10000375941) (lf 10000375941)) (node (lf 15772000427) (lf 954868684722700318) (lf 15772000427) (lf 15772000427)) (node (lf 121510062301325) (lf 1099008065611399276) (lf 121510062301325) (lf 121510062301325)) (node (lf 15638012073) (lf 129753110380592) (lf 15638012073) (lf 15638012073))) (node (node (lf 112709673787531) (lf 900827138461597726) (lf 112709673787531) (lf 112709673787531)) (node (lf 3288670225) (lf 7822338316140471222316) (lf 3288670225) (lf 3288670225)) (node (lf 8265082710607389065360) (lf 7674485122781442850828) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16577896691) (lf 8560118002699601379364) (lf 16577896691) (lf 16577896691))) (node (node (lf 82814444134824463330082835) (lf 711647907975233552) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16845791403) (lf 9150593983432754987092) (lf 16845791403) (lf 16845791403)) (node (lf 761883) (lf 7010609501709550452748) (lf 761883) (lf 761883)) (node (lf 2072827) (lf 7674728333653995716650) (lf 2072827) (lf 2072827))) (node (node (lf 1008911880453079184) (lf 1008893184392282140) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13893165191) (lf 127557510103144) (lf 13893165191) (lf 13893165191)) (node (lf 1876163) (lf 93468420816916) (lf 1876163) (lf 1876163)) (node (lf 3408159) (lf 9003074055346641010738) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 59926672416805) (lf 9150512888952648220702) (lf 59926672416805) (lf 59926672416805)) (node (lf 100948774286038799349235726) (lf 738678308946083848) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9224444023324234301610) (lf 1062952876890751036) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2080497675) (lf 107215270019116) (lf 2080497675) (lf 2080497675)) (node (lf 4094107685) (lf 918844288031883336) (lf 4094107685) (lf 4094107685)) (node (lf 134705007206549) (lf 87970325856268) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104933028053) (lf 129753378816036) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14564139157) (lf 8264852992934283558928) (lf 14564139157) (lf 14564139157)) (node (lf 138551351550124) (lf 14161084424) (lf 138551351550124) (lf 138551351550124)) (node (lf 2056395) (lf 134149814779916) (lf 2056395) (lf 2056395)) (node (lf 139105067245757) (lf 1098976173398310960) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8412490009117514285188) (lf 1116987273641295900) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107132035271) (lf 1062965521542905892) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047258149) (lf 8707709960891962720276) (lf 7047258149) (lf 7047258149)) (node (lf 3244337) (lf 129754720993336) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11342585993) (lf 878288798419763216) (lf 11342585993) (lf 11342585993)) (node (lf 130304812884133) (lf 8264916056523206393896) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523156041) (lf 90169080578056) (lf 44535523156041) (lf 44535523156041)) (node (lf 16980484301) (lf 15973220462) (lf 16980484301) (lf 16980484301))) (node (node (lf 1187857) (lf 123158187999299) (lf 1187857) (lf 1187857)) (node (lf 12819259559) (lf 1135020368680943694) (lf 12819259559) (lf 12819259559)) (node (lf 581655) (lf 9002749775282748817420) (lf 581655) (lf 581655)) (node (lf 17114800375) (lf 103365233573926) (lf 17114800375) (lf 17114800375))) (node (node (lf 1269899) (lf 954868683783176208) (lf 1269899) (lf 1269899)) (node (lf 869299194305118368) (lf 950373879980359692) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15101305037) (lf 846754799298150414) (lf 15101305037) (lf 15101305037)) (node (lf 115457101795695841518534718) (lf 1098982770468175920) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 31338833174537) (lf 954875276826345500) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663051) (lf 122607492284464) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 936838893184614436) (lf 1892455) (lf 1892455)) (node (lf 3391821) (lf 9003056047545201262654) (lf 3391821) (lf 3391821)))))))
set_option maxRecDepth 524288 in
private def p37637 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x393473082e71bf112ce2bf84b30b5544e61af8e62836b0c6c0da91378a72437a89ac2ed1d7144ce38086fd0ba944c639f876ca2431a7c2394743a2421ef23a0c7430e821752897c4c70e821b22896c4c30b06139a895c4c309cd44a61cf84e2a24f1274201844ca24b130c2715123905e20b2879c5810ed9439e31890e6a1db164406c819a836b06d48798a848d37130487646978d2e1a6c2ea50f58b1e43d2890c8711049443e2cc910ea1eb167c41288710f7a21bc87a511b8a7205b288cc593223143f643590f7905e1ee40c4417982f203940d141b594ea06d44e250eb8a6a18ec3964bb9a1ee204a0dacbb9144606d453e86cb223643f453f859321de43ac1a98a82a1fb06d453e814b21f9447e412911d90e221ba87ec1b521fa29f288dc1b514fa1b2c0dd8a7b14fd43f62ba84c10d9643f2881c73f2203161c33f876e977329e488081b514fa1b2c4e28a7b8296440a53cc36f14ef166481941b594ee1b7c541911b14fe15b439981b50d9627141a9875510ca219c3df882710e62ee453d4a7794ea1b7c541911b14fe1ccc295858f0d9629dc1a989c494ef15b4261875510ca21ac433882f104e1ee42d0859f0a4229dc0db81ad138a258c511848f02ea29e40c481472195446e53a8593037644620dac1b514fa1b7c88d911d14fe06ec1af511d836a29f436f8a83069a1b2c2c5856d06be43c454287330eaa2194433882710e616842cf847d09de14843bb8a770d1e18ec35b511b979a06d453e86df15060d3436589c506be15ec8788a850e66446453f875510ca219c3df882710e629ee2c785a10b3e11f427884ef0a421de43bb8a7706c21a3c8198a2302ea065406b845920c629ea88cc52b0afa16b288bc59321dd44561db83faa09341243aa510790ce2192882c869102a134a0dac34d0d9629d4882910714fe14c48758a23036a16b42a8910ea2272064417886b0ea9443e1b381a4a1d7271488785310aea13040ba90eb09a6147453b81bb222312dc2d8510f8a62051c190910d837605b2885c8130fef219c3fb5107938a15d426086cb0a36441c884c14b09a5441e28d90f3150a27142ba881310ce209c2c7859ea20b27142ba84c1069a1b2c2cc8593144629fc0ba851b220a43b240ac857102944160a589c4a20715d487f5101835e29fa87fc4c121fb146c26990fba0a640b287cc58f0e66434c3bc886521ef219c43950f5832e14043bc50f38e8a1bfc2cb83710f0543c63a286ff0b2e0da43c150ef8a62436a876c4d321d7205442b87b5031143a63aa859f2093412443250e78dfe165c31285d50e861a5c3c050e58a8a1d52871c6cb0ea9438636b86dd0ba91f0e41787c2a1bf1c0c39450dd90ce1eca86dc5810b59436638b90d7905a20bc42d50d58b2e1bfc3c150d38e661d52868c7bd10e21ec283ac59320e9433e2958728a19b05e40d241d3806a074a865c583073e1392864c09520ed184e30a86130a2d431e3a290c58e161e0a85ac1c905fa145c30a90b4a187173c2e1805303d9430601f80d2a17f025406550bd8bf21384377509d85064272425c84b0f9103563b185f30d190346068800901a942ee2fc86e68b4f142428585a6a17315f427350b78a6a190439550b580b607b2859c09b0485427601f80d3213a0d7a3f8c8230fe142c63e887c6a15f10d42248564a15b1d8c1af50ab888a1592854c3bb0045429e1c384cd0735429604581030161416e29485168e5f011c82d47278e4e142c397483f909e20fa851c17f02fa008a3cec8610f394286300861ca13f213c423509d8ece1d8481443b18712111c1d85025838e409284dc443086215923b9c55f08a11dae3b5854f0ee542661c483b0a12f016c28b5095838e010413e81daa127015c0f6484b90c21f723c8c79110951f4642f87d08fa7071c02485fd03c11e2e3c587d2907316dc3c88838a1230e2c02c84710c1e0f0a847c64f0ca21592846c5d5004607ac2ea870d0611422e36186e6a113194c1215087871201242fe83ac88ab0e2402485fd075d113e22a854d089d42162038450a10702e4840c8490f43208c3d0507f8f3e41f642787eea0f7071c02485fd03bd41e642387cb909e1f2a83bc659048541d62be85270b5541ce3d2907190e21ef207dc5f50ed103e607c801101f541be36186ea935b268436989aca0db02842b2506b8d8617b437250698c22193435245a78b26169c3c0855f08e51fee42c884d0ff5419e2c9852f097216aa63ec1fd03e231f2832c5930a6216b2831c595208541861f383db0a2d196e32d8242a0bf0d2482ec7490e8e1752342c68503520ff60bc802287ef0ff428483f6a0b70e2427085f90761416632b86550ac9415e29b816ea0ab14dc0b85053904e188e43388128c43188c2d98620a0a315d42688187209f205442b87b4a09b15bc0c3859d20971ecc824c867104d411e2008422a08b06ec4da44fb8a0213ec3bc5043876e11e2820c7450f0912ae2c984ab0afe16a281fc73f0ee140f6201844aa0770c6c29c8170a0731de481bc7c3105e21da81ac70d0ba91a1e32e856486871fb4430880e86830d0c2b183408d0b05dc0d446738ce61a142ea46758cea1a1c2ea503382f60692818c5150a1640be04283f8a05b162c28d85690b3d40ae2b5848f084540a604980970ac9409e2e785bb204b01140f150238382074a810c03f0199) (ReplayFast.packedGroup 6 0xff28e1c34d238319843b750c58b320dd486247f5a3521fd28dfc0c50045134626084d0a2cb459442a51bd8156062a877c5590a2d431e280871894fb0ed41ea44e389c616042c98a7d036a14cc86390ef0b5206e44b4847d0b22459c25284b115462a9c552806101b60ed420080ab022e117c8dcd1a90f49431e55681b514fa431c27151ab8a66130c27381472252419c55289690f7b15e43de50c78a6616042c985ad0b5206e44b4847d0b22459c25284b1218e2a8c5538aa50fea036c1da840110e246aa863d167094a2a8c8638aa6a0cf06e483351b38a562fca8d8c72d0c12145a34dc14b0311138e271853914fa2aac0ba873f0e060c6c34d51098b0e1614552839115511a6e2b7872d0e5218ec36586df22122a8c55485210296122c34d8aa5069a44023c6c00510461e3283bc1cb20ed45b6261858522d946b604084bb027520b60a3818889c729f40c88aab09c620b40df5043a3262ac2416caad0a4615bc53e81750b2206d4821919315621bd42cf8827105a219c41787b31026216c8c286190c362a8c04084bb0a6e0fec1fb850d20f646b4106821718fd46b639f87170d961db48d6834d155206240a384e6a30b0c3c38c50438a4615bc8d84807a0862a9a271caab155a201c0da8bcd12d21cfc8c28ab12366138c88051b3a36625a2271c34d09c546ce8ae8aa4900f2aac40391b3155a148c53e81750e7e46e48ddc0810a6e05aa8dcc0810a6e12ec2b788db11be051c8da91010cfe0d343b486cb0d362aa41cf814d029e113c1fa80bf215146d625d91ae900f2ab453e91b30a4615bc2c88aa3236a11f425484b50b3a2a9c5528825076a1004438880701c6117a8dbc0a5030d46d639f8e73154612142458aa7154a19fc201844b0ed217e435c86b50d3a190a8d9caad0a4615bc53e91b18b22161455491b1104e219c40991ad8982052c8d651b18a46167a890c3b7224146be29b8081027a04ec04880d3007e05aa53eca7d234a28aa40cc82f103146b636884d28f5b1fa43d651ab900e117a8d4c871100d469e01b80caa113072c84451a58b0245fe2c981af22fd29f653e8a2aa073151429e818897e7130c81c4a7d97e629f28d1c4c10a3e052c368857509a544a62619128a34302ac2418118a33f130c86550c78c36149403083b5090e0f52604c5991811303e02180ca97e716645f98c0986e6431a5f9caab156229e41b789630b320d340da81ab12d2138c55685390e060c6c1828309065a25a446d81b521260afc309861118122fcc1568c0e89c715bc2c58523061e1bd486c859f1552209c41684c30b0a14b4433882f0f66216c38c87170c361b2c55184e309ce0e7c0a38aa50156063a8cec5870cfe1da266ac0ab029633528cac7010c4a1c92884c56f0b161b7c55484c10a364424829859ca27b161c3b451098d961b7c8848aa894fb464c53e50e98742138a81cc6df227929f653e8a2b155a05ec39f836f068e258c04d870311b6090c2e1909306360c2253ecab114fa06d2542c4a120c51f6e42687da94fb2aac515817b0b3215bc29188db11be1bd42c7873f0b3e20b4417885b06de0d1481983470352026c16382c5061e436438c87171552186c36584c30b0a14b427384e3154615940ab814f074219748464a758e2e465443241b5836a29f40dd8a749503163c81c4a7fa2ea1c5a0daca75036a2a14511c36d0b2e431a4e2c73310dd258e2cc817b035121be1a986cf21d106d64e281b514ea29f40d6836314451ef60558186836b06d45408a7f0b16148c2b7859f104a21c43de919d14451ef60da8a810dea29fc2c58a7510de1de42a287bd14fa066406c81b712c5467653a81ad14f9466e2018564a32f158422951938b2e46128c4c14d004545e636d85d4a1b3148c81686d121b1455e2c5856d0e66455a53eca7d13892a0e0a585750da21a6a53eca7d14ea06d45408a79144605d48c48a830af6464c1a686cf232e466454287330eaa21ac41787b90312051c8bc519986ca164c8635197862629d28cac86710a5464e8c38a74a3231ee4417886aa31f164c29990daa07340e40cb515f8e16457a53eca7d13894636296816ca2bf165c8af4a7d94fe06d454085230b1615bc2cf882710ce204c3d9918914fa2a0a8a3c54f0aa20d1253eca79144605d453a81b515020c4c8a3816d0a5a29f426086cd2211451e0a39146a317130436684d2a31329d41ac918786ca0c4c1bf518586e2431a8c1c59322fd460623580f8a2ff14cc2d6517d8a5a44b28bdc14b0d3545e60b6852d029629f28bbc08120a945562c99154a2eb188c429517380ee01b40115171862605c40b68039219943e637a90f8a1d3162c291856d21d1207688e88508a0721c440e8502a2df1c1438485d4a2db14b4273516b8d961c5a8b4c8550ad6459642b9164a2cf164c25b852f0b514596414859ea2c721d4405c84d1015458633f84b508a1457e39c8782a2bb03440558cf0a2b7100c23951598a4615bc2cf51578ef2447c2cf5155897a16ba8a9c59906e640ca8a8c4c70ac9453e8148022a29b12a423c514b8afe12c42d451498c6245142ea513186b244c28a3c35303114516336873d0ed1450e2f881dca27f166489f50cd8b320dac8668051034d43362cc836b221e43340bb8022a2831484248859ca27f0d9c819513d8b0a139a85cc4c321711f163f487c4a277)) (q (ReplayFast.packedGroup 6 0x66a91ac5310b51436637a90d8a46715a4366902d20a7414c26752318ec21592917c56f0f6605d44129071032948b631188270f6548ae1c884d1084248a64008816a44f035c230522588c6458c3bd522389a2188c910c8270b3945962b8839122ca134290fc6f5243b1ccc3bc521b82f6068a90cd0390ea947e629a864123f20fe290bc5f9075948568ba84ce8ddf100c23946e98dde16f437452138a6216c2425d02310960b0a908c40108bd483e2a1845ea41b167482984d2a41719843b5481f8e721e123c6c78d103d48262f783aca40f209c31191a2a40b025406951ffa3fe1c4a901c57d0a4e16a2900c0490bfa078a8ffc4fd079d47f68738780a3f7100422e51f98a2a1caa8fbd12523eb011c1d651e9880611d28acc39f22b110b62168564a3c315fc2d451598c820fda8a6c5ef075145063e687a1017544861db83f290cf14ac43350ff8afa16b2828c039007a1392826c0550a2d41161d2912498fb051c27448718a2a0fca433c57d0b51219602284e890c346a43fe485f8b1a47a242bc52d23c11a162cc868490ab1304828484f8b164132426c56921fd211617788649087128489048378b2a453241ac58b2281074e2f481d29067162c8ac482f83f631f23f4c1af208906662c881988b47162c2d14399870e0e621cdc38707350e761c3839c88bf163422f44d38982134a267c4c1099d135626084d48b43162c2d047798b1e1de20cac5910329066e2c8819a8ef7163c3bd47778b1e1dda3bfc58f0efd11962c6846488c71634231445d8b1a1172230c58d08c11f963f487e48f5720bc3d547b9905e1ee23cbc84f0f2d1ebe43087ae8fdb21843f647c990c21f22411c8611089200642688008fb321343ec47a9909a1ea23ebc84d0fad208642b88548fc7215c3f1478f90ce1e3a3ffc8670ffd151e4388546827f21c409f47e78fce210a3f9c7e70fe51e6641187988b6f217c41985b6903f20dc2db47af906a16da2a3c81f0a8d1e3e4108546827f1ebc09f40058f1e00120f2c6030387070c0f241978b22065a2cec58b0b3944a6294858322511df62c7877ca197161486544b38b2612ca8e2c5392389473629b91cca3e706f48aa51f18636446a86dc59721b542ce0e590b2a127072484950c983964322837c5fb20dd196e0e5865aa083165c82041e3838e078a0f0c1c703c10ea61c483a8875f0e241d746c9898e1b220a2c4c9028907760e381dc83bf071c0ef41db838e076a2d7c5930b5d16b62c985ac8b57164c2d545a98b2616a20f6c1c903d913ae26184ea89cb130c27244e9898613a2207c38d081d0eae1c483aa875b0e241d644758b2a11d22d8c5930b610f0e1c583c28487072c12144778b2a11da239c59508e511e62ca847888f7165423d47898b2e1e223c0c5970f011e162cb8784834f16640d341a38b32068a0d2c59903491e0e2cb87828f0f165c3c351ef86de258a86ac73921a9457e1b6915ea25f1c1489744ab8a5e12aa8f6c00901e945263948727232a1bf48a441a98b3206a28f5c3b90a2d47a60ca854308bd45a61db84a307f543a620184508e4b14d431d8724903b207438b50cb89861b8c87444e78dea130c2c590cb09ce1b2c55291690e2d439e37186db0d2d431639c90c48b3f19b48b745198a32410c873859ea3cf16541db8516a1cf14ac31d91c48b3f167c555486585d20bc475d459f95464794290858b09c62abc2bd859f104e219c4328519208614ac2718aaf0af6236c46f83530e06471439486cb0db21d5487387331561479618d8518a3c70d4c89c51e182da05c40a6917282f316640bc51df86de0c12821c51923b6410a882c6d3220944462c985352221427e33487efa13e1fba8edc63b0a6a47128ecc0d70156045a821c5190a72410a8bdc17510271b4c4095043955206d4271851920862a8c557917b155147564358803905e200a882c4c10af60d4c88251ab903221aa8bdc51d098215ec8bd81af037228ac4b4817522962a941c880ab029641428a5c593229545ee2c9851d20ca16c42bf847d097a12945528969154e0e4403080ab0fef0ed482383d10fee1ffa821d04309c62abc55186d322f5456e381872a87af14741ea83d7076613f41da83910eee2a9c552868f0936456a8bdc4e3155e1ccc555851d0af6162c2cf882710ce21948ed51058eaa052c8825165a2160f3a833c0e501d2008a409c57b06a645ea3d9c58b0b3d14668c98aad15621bd42718aaf0b1e15ec0da87b30a3214cc296853715562aa455186cd0c36459438947b3956247545558aad036a0c3c3d94807835e29e23d9c4e3155e164c37a87330af6204c554857d23b213c42928aa3096e419c2d58969035e28ac0ba880710ce1ecc43291ab23bb1b2c8edc3530ea9201e2c787bf10e606543bb80d701b61a3c40351d989c6475c55750338b2606bc81951d78dea1ccc2bd83530d9e29d43aa48138dea1ccc2c7857b0982147c366871710a2214c4388867103e204c43284d3099e1d543a88181071e19842a383ff082a2a942bf84b1089547565588aad09c627145575143838e450a8e9c14702d9474639e873b0ba91fe642b87f8a39f19e48e747bb8fd21eea8e7c66d0ba947360d5808102d5472e2c09166a39311fc56051c78b26436a87ad0d70e312a0687a84f109de2a028e2c70306361cb25f9c14702962fcc55443fd82ee) (q (ReplayFast.packedGroup 6 0x19fc1e883b3076a2a9c24d840308a211d48eec0910195139e8ac89d509c602149688aab22b20e5c8d98aad0a461614296912b0d96236c46f919f09ce2a94558856b0e72439c3d9878110521bc44108716a2b32aac557856d22b22a8c29087b3104e43748ee8aad13aa4afc0a38353207221ba95fcaaf0a3245645518aab0a4215b43d988291042477455692bf13aa20c43d687f9072e14b40b7805f00fe25a40df84910b3205ec8f780d7022e02ac552858325be0e9427252df955614841cb852d0986236c46f858309ca0e3c1e883b3076a145c553849b080611cc2b2860d20b94afe36783d6a3bb2aac2b69159154614843d98827220e14641cb852d064618f495f8ab10e6627548ee8726a2b31464555856d072e14b40429159155a148c3d9882721ba27541a9886f062e40e496ec14702dd456628c80850c7e2aac2b683970a5a0c8c8ac89d5154a4a940a3835325b6437441385a121d611f428a83faa5b74b340c78a2b015606ac4b452d980be05c296bc3b708e54b568e88768a5a701c40b552d1861a415a90cd0dd220e4862967c541084947fe41087f923fd4b360ba8188a59701c4952459f8cf2167a964c4010a8d4b1e285816aa58b19fc25a86b8a587010c1d552b78ac21142958c5390646452293fc0430bf20eba935c3b523f547e629c86f98c7a0c8c3964397a3f22a8c5558aa90ad2146c1cb81470df22abc9358aad24462a9433f858724fe134c3118853104e0f5c2ce8491090a25a4553903d008e0ebc4ea85ef0bfa410c03f8238a4ff1b4455452238ad2146c2458391244549c60758022a4d7051c5518aa90ad2146c93586cb0dba134c31188270b3a12142458aa7154a19fc2c3903d008e0eba935c9d5208618f419187268df3051c55485690a361be4916d22d09a547661d785f508a11be63698aa8872f47e45518aab155215a428d86f9154a122c1c8859d104e188c26783970da22ab21cbc39722360c8c28c46f9872e47e45518aab0df212444b489d520862fce03f831702d11be637c85870cfe0e5c8fc8aa315562aa42b4851b0b3a20944138829106246a431188210f5a476426784d3071e40f455383b517e62ab41eb816900be4adc4b4927f014a4b042294bf38a722fca8ecc6f90d9644262c3867f24f91be6557839723f22a8c5558aa90df211f4248848512d22a9c4ea9043257a01fc51580ed02751be61cb8aab155215a428d859d104e188c8f886f915590e5e8fc8aa315562aa42b4851b205a20944138829106246a431187f90f5a4ac44b48491072e476455692710da206fc41083d7071e44241c88aa50cfe40f455383b52582114c052927f00be0f2c0b787130a161bd49358ab0a5830ffc06e845ea4e32aa4555851b0ad247e4551902d104e188c41487f9256225a4248839723b22ab436884cea3b349c48ec838f07224424552867f207a2a9c1da83d500be018495281b4a07b126c81e52718a7218648ec83cb24e22fcc26952718d961334393816118b9476629c84d117e72fcc4ea439795562aa48168aaf072e2ab441386230df3468c4ea43d7861a1c6c30d831703690e5e55591f915464ac44b48491155240b441887ad10521fe44138623104a44742b4851b0b16236c46f870f0a720c6c28c81ef0c7a27540df8599254a017c038807b257e2ac4399839707ae133c93885db0df22a948ec8684a57f1bfc39643978b32124481688290ff2209488e858b0e660f5c39983970a721c3c248902d10621eb4412911d104e15a428d88db11be1be434280d7022e4afc365915aa57f441c31184d303061d52938c539099e0f4436583b309fa0ed43958aa70dfe126c201847315621a3c93852b1955240b4413862313aa4ac48d18aaca3d313fc1da8195154e035c8f452bd82ea4aee28d8812a5730f2c65652b780fe146628c89d48e871d0c2ce52b580fe05a2959c6ff0f014ac682192af80fe4a92956c07f02e11b2616386c8a55702ac6a752a98a1205ba953c6370ba94a9629c832302dd4a8e2fe9098a543202c415529f89fe117a94ec48123f547e65558aa90ad2146c4ea904323f22ab490387b2a3f302142b4851b06461ecc413862320ae051c26984d10d960e3c8fc529b834628aa94cc54303294a5e29390fea52b14bc25b85b0a5270e3c3659124a52315fc83252658a52161433f84ad233e0e7c932528f8156499a946c63d0e4d4a2e1c78422a51329fc269528780860eb292ad25510e945662569158a50b0244067524589424912941c7f907a14a062af845286eb1c2c1ba8788a4ff037408b527d8e7e1da293dc37324ed49e63999104a4ef1d143c1527590161f02939c73f0ac949c63998776a4df140438b526d807a00dc227526b8e720dcc3c14c0f8122303a934c5810b51499e2bc90dd0ffe061c2a18422a4cb112c227840724c700fc0655261880a175292fd1a30da229fa92ec5410eed496e2ea925988121a6423952578c8e176430f8669104620f292ac80b08c1494e39986f50eed494619f8564a49f03641b1819b206e1de2885d10b099d493604d9076a49745bc3c052498dea1de2923c6950ef911be82c846f081d49161db8474a4870e449195241880e113291fc6f522ad1bee1da845e8df31ccc46e88d906c2455c3bd86fb0df21a443d7c61d0f5e20f291ec03d075548ee2028564a473024406952378f86) (ReplayFast.packedGroup 6 0x15a4269531b8ffe1092981c24f04b63c7a89ad303263644d47d7531b85ae0b6c76753039dc64c0c7fe53198da24a2298bc5f70502078a98ac0ed03454a262b49288a6271b442b89288a6230e4426851aba356434a987c6cf103b1ccc40e8778a61b1c5c86bd0d70b394c2e1a2865b06814c260048242a60f12942d7530584f64222981c2d31f894c0611f85d490bb1f9442e52ff896216ba97ec3cb1cd94bee65b8c53021a359297cc3b709420fea97bc56f25eb148c27352f38ade20cc82592cca5e347941f952ef86b24afa976c67f20794bae18a870321d54ba62c3867f08954b9e1ac91c2a5cb123c055884ea5c714d431d83f2a5c30b1c37652db8a62437e18a90dea4171b2c905522b8a3a48aa96cd20720594b4602080caa583026c01152bf86ca0df2958c6cb0296134a94dc6010b6d4a66399926186c62a02914c54d0b5147fe04a8242a3db126c23b51e988fa1ae28f2c03d2131478e1c68564a3870c441be50ed86c643b28e0c5690b3946de34f8472a2b341c44128834a1ff1d043c050438cba028412150318082078a31cc6f50e2d18be31786390ba92e1683f83989563036c94c8460955f19043964aad81b6045a555c2071edd2aa63f987ce8d473e242668dca8d431a8c35085d4954b44ac8928769029e19162fa83ac827f0e440a58854800b0014299813f21fe1912551c175032d27561e185168c8b04fc0028533155216b48e3857f155e2754552904315560d7c36983531ffa1ba439786451fda0e44551864120621cb2555c005027e14cc4ea91c7155e2aa41af8353154f052c6f14a2b81b61bea214c4cf245210a24b4c4cf11bf45d438948d98722339a37bc30d25b11bce369814b06a6378209fc005037206bc4b48a2b13aa16440ba813f0b021bcc901847d0dee2a94068857901562e1446c8aa3094a2a9c06d83b50802117c40490dd0ffe1e3c0c584250e62470a46cc005037225a44ea86f7154a02ac2bc80d10de6480c23e813f0b0206bc51581750a66432c24f8aa701b6100446c8147030e23763d890712352236e94f819491b315e42728cd9071e0e8c21181e3100a34043dd82eb03151bde37980050962480a379c005027e16044ea81af145606e44b485331552472c551914b0b522a9406884a501560e445538d5301b60eac662800723d904fe002813f0afa2754557857b035e28ac0ba8591037225a429992032296459c23e84a5154a03445518aa70156100406d83b5170a117c40490dd0ffe1e3c0c5874d0849191619191e48a33171437343d78722354c2fc83a8872b18fc25b83fa827f04fc5578395000a27548218aa9035e28ac0ba83d715621ccc4098005035e28ac0dc896909e213bc92743d7800a27540d78a2b02ea14cc37f872d0c820f5a09fcaad000a275455781af145605d409f8aa887af2a8c1cbc51d10250e5600289d520862aa40d78a2b02ea0c8c556813f8a3e204a002c3970a5a2aac46d88df000a19142c2851925622ab42918395154627542b7813f028e05340a783d702e2017c03f807112d2008c24887b310621eb437986f7109e045c0b9817501ae4a6a37bc0a501562a9433f840708a51bce55589d50ade237c46d83970c8a14649588aad0a46001429683d702e201fc4b487b310521fe441383951546124409f8147071e4a3c55283a5257d0f5e18b8518827f0e545518aab11be236c1cb86450a324ac455685230b0a0014296912b0d9604fc1eb918c827f0e5c3228aab13aa15bc46f88db0a324ac45568523027d19160028aaf23c6275227ad2cd09cf412c3d943958a3200141c9c085062e415209fc85b22461eca053c6c10dcd00161cb8aab11b6237c8ac858513aa138c273814f02aa055c9688aa3236e1b6c37184e103c60014248848b12d22a9433f91e8800b0e5c8ac84e7029e46dc37181e30db61b2c46f88db13aa138c9588aad155615bc9688aa30a421ecc41488270ffe4374412815702aa051c2c29261154a4b6c1a6873f000a25a4055884f0a86470421240058ff2208483888dd11b6236446f81ab047228ac30c862902ea47fc38d87130baa061c1c983950596140427e84f50dee1bcc32280a7032a04fc1ea8839009a0012930c39722b2139c0a791b70dc6078c27086db155627542b792d1154614843d988252352055c0aa84e30b0a130c46d88df0cfe40f455383b523d225a40df92c10b32114c065873f205147a625a8239089618a493051b7955627542b792d1154614843d9882721ba0e5c273814f028e45642c2852d224a4b7c8f4847d092212142458969154e2a940d58403145611440ba91b6a3d30e5c29691590b0a44944ea92d109ce055c0aa814f09c647a41d690870bde08e28f4d159072e139c0a792d10a5a161489292df071e237c46d89d509c62aac2b78aa30a421ecc41487f9104a41c40ab8155074a078c8f481bf25c218a496a52e18b320e5c8ac84e7029e14b42c29125074a078c96892df13aa055c0aa84e30986236c46f82350c264b528f4c1ab096a08e4515861902ea0f3c1d991e8a5bf19fc33c83aca563161436f92b0a5a3139c0ab8155072e053c8ac89d509c614b4865863f03c608e2273caab13aa15bc8ac84e3072e161429691b309ca44ac55685f90a461ecc41487f9062e139c0b792bf95460e3c4ea84e3072e1614555805f00fe01ec4b483ad0922)))) (q (q (ReplayFast.packedGroup 6 0x2f5a5cdc5570aaa0d125cac21516a92e3e58a869515fd2d4e0f78b95171e08341058b9b285a2d4a5abcb5717d62d640fa8bd496af2d5c0f881fb16a92d5e5ab8207179d50ce3238668a86300e4043542f984250cca188c0303e6082ca175433984207bc5ea8bd703f208445e7942d16a950c60f781f1040a081c5f6942d16b550be0f78c2117d650b45ac4bf980a607b25c8cb9117f150b6029942b8c1607b25f7d42b285a2f3c1048beea85b07f40f88bdca8572f5460581f717d550a6080804d00c5509e9f3877aa84b148457154238b2616640df54218f4202c2a0fc733150150760298b7d8c2207b25b7cb6f05322df2a0dc04f038550661e6861e97f32fe414a8b9ca82f03fc07c541580a203f25f4c6010c3d2e462ca8599052e0a741518be91722015c04880fca82703fc066541189c24c82a07c659281d061e0ba856f030d470628d91c0a81f18443525003951e2a2c2408a889fff18448494f7f8136015c07e4c219efe3084601820917ad3f6e29c872c9f3b0b841728ecc9eff3dfc605820d17a93dfe102821317b93cee79d8f7f1e3a0ab47ce4f539d863f6c1048f6c9da33b441738ffe9e773d4c80182971e753d4e14982a11ea53246104820f19215036018839920fe02caa05c02b2045502602d805708e9501e2f2940520f341e433453678c02177c9b39405805e408aa01c3e5210d16d62d985b50cd150063f9879a9b9b50046e682eb1d61500616a82d31b5d12ce29981b909654ffe34a877aa7fb0ed4242845ea21b14cc886539d806e047c9ce53fb9b4e381c1728e56a7f314ac2c286df22494fde34e83bd08e54fd62c18403093619ec1d2844aa7e70fac2f7803d075d2ab62418aaca7e3134c82787bc8853147421453ef8a4212142ce40998282026401153ed85460ad477653eb8a42168a9f4c4a90d654f9e43a88771016448c22e84ed0b394f962968077029e05aa751cd1d1d4609ac7bb46378c6e1caa9ddc03d0bde0fac1d6522184e601040694f3184ea4eca78cc5850b0e4262640c48b244131de640820903fa085463b4c819e62083c0fb8c809d933b2478c8f7a9e634eec63d4f199d5e099c6944ec99d923b3c12e8d489d93096c1308d009d2f3a5c7988ec9048e3dd274bcf190492096c74b4f199d52093c78c53e3878a0e629f0cc6f1c2a07d47004e93a7c23a4c688825319f53a4e12c8e92a7c3351476582511e654f7e9ef825504ce3a629efcd13049e33f29eec15102dd4f6e00e800f01a54f662fb81dea41b146c90653d78f5a20c29eac1ad03490476055811ca7a706ec8e353d18bf607729e7c1d10fcb1b443f24e9384d63a4a9e6c04103b51d0e3a18194a79740a493153c99ec23dbc16882cf059a3e846e593251d5d03ee2c286e301f644929e3d0dd03094f16825818a8fcb468c0a5881b0fca0bca76eccff1dba099475653c385b637b29e0ceaf1a02099476f53bf859a381a9decf3d1f02091c126824b1da6400498b8d4ca1af435c38c53bb84063a0a87ad0f50f653a3e74793bb1eba091c75a53bb849a094c74f53b980320542747cf231e22097c74753b7a0524d7406553b5a76a4edc75b82e91b594ede17382e51ba54ed67d48dcd05e23ac2541c51f15054ece2fb81dca76300fc0a853338af202bc0c6418fa666408a0c2c1850a7e063a9d7c5230f654eb62c286790dc61da29d5c461275314ec2ce53a78f0a1e1c3848740a5f318fc97c53a58ad616729d1c0f101de008a9d0c0d119e14e7e021939d812203329cdc09501994e6635c846b0d614e5e02284eaa72b011402484e4a1cf0e7c997459fa1ce167c35a53938ede167c3b65391895a19fc35c531ba636209a9c7c35503154e3629492f8a71707340e58340a7131b0c9c3c5f30dcd4e1633a876ea7071b9c2fc84e4a703153c2a88346a6ff12ec31f83faa6fb001c066537b8156123408b537983521a142b083bf08e94dde2058022a33f14a48cf46518ca2103a9bac52907f54dce12186590ca61ad270cc29b1c314dc68b584e8a6bb00fc02184e4a0cf4d74833459f8e72167c8fe5067a0ce069a9b7c07900de008a98bc041262d4db604880f6a6d7128434f86b6a6d3480411953678c3e1f9c3e75221872215a482387ff24414d9625783f6a6c70efc0758474a6c31b44740535f8b961baa997c083265d4a2637a9288a6bb05dc0d2535b8ad248b29accaa907314d5e25d813ca6ab05dc0a253538b0e1a2c3b7520b8a3615d424780ab0b3a213c41385430ffe188c212920b09a54d4630f80650f3221029a7c1770ac94d3604a934b806e03329a4c481268f1004230525f8a3e497a9a2c6810edd4d0e0a58de09a7f0d3c69f43958a5e0e529a0c73f06894cfe34a8d6e94ff1b3453f52ff8afe4bfa25cc52f097216c299ec6810ed54cee1c8900c94ff29fc26744298ae20e4421453398dd23a026b8c1071ae1444e88984d2a66f349c1288f1ca66b40547db82db1db14cce3e5879ea66319943ab532f8c7e12ec1fb532d8d020a3a993d327265e4cb478a82671a154cbe123825d04b63442996c24f04a23472993d3271d4633d412a8e8ca64f4c9c67982611d254cae123825f04b63cca994c24f04a63dda993c24b049233ea68ac24704ba3452992c045264717ec0f15321808e426298fc53d0f65447e88f859c87db0fb41ef85168c1318243038516a63b) (q (ReplayFast.packedGroup 6 0x4c1c2d385a8aa730e3c365948aaa6f18fc3595535894e41d2a99c2471d9d54c63668754aa5f0d8c90f552d8dc644aaa95c6e30cf21dc2831c4a320c554a63b7876d0db619d2a93c80b102d549634f94e6aa471704a90c5d30dcd547e02094ea8a3316e428c551d9f920bac7614dcd9b9a3aec7d182d91bad546e2df85d10dcd535e0e394d69f9b2fe40b84ed19da23f32a8cc0912a2f0144079535781024d5aa8acbe717560b6460f52a380924a8aa89c04503c1544602294f0aa1f0244079550d8e1a1c1c33a550b8a4e42e490b92a6a0b70eec82d550984b63b7a037c06f03ce08baa83c1c703960a12846c1cd058a4232904c3e32411462e28f918aaa0b17dc0f055038a160c12a80c5bb0b961b9aa7fc0db08bd523e399948f243d53f62838564a9f71b0ca634b1b8a3e149458d54f98802120434a93e70ef953de34a80dd268d53d62a692d6a9e71b2c90653a589024e92a78c5f703c549c604a80ce81cf039c93854ef847a0d1aa76c66506a21d4aa75c5fb03c153a620a8872a61f1bd498754e7895211da925c69f2495539679b8f1f04b63a72a71c59529c30edc82d536b9fc60de474052158c3615c41c89214a497210c9b5855f081218cc92554df86d24102a6ec30f0e2d536e291856b0da2414aa6cc1d11d9d535e0e58286a9ab19c42ea54d38a160c22a68c0d9057a0462a67cff31e92095c80854cd849238baa65c665015a1092a64c5f52641442e0298086882b441c31185770a3e1b3426784152215414e245839120a61672a63c5fb0dcd105620a8750a6bf16ec9af54c58da2134aa61c1e7046d53062a28198a97f41440b554bd800e002407954bb8a5e127c88a52cf8eae14f496754b9a0e244740cc8545249125a6292857107221b444b453299d564ca478d54b78d9e1b4458354b58716131428b54b3817a030c01154b18a5a05340b554af88fe122c50452158a3e4852a56cf970d5a3e6aa55c22907c6012a693cd27099a332aa54d3b303ba17ec3b44f71839a07241834dc59ee23de42668dc4a94f14240b5549387760172a40c08129265202a52c051006e021a885c4c10ae21e3a035c8ad115e008a034d10b079d0006034800100d51c5638a84ef0e35528e3be9163268d485690a871aa94301fc18b8170919b23344678022a93f01cc0b5549d894e16ac28484750ac2068a988c5712621501e1359406a513148c94451bd8af246f2921c5212485459628e916499230834648520d8ad248327cec2e91f394ca61239328a467146c91952cd8ade4b3286dc5f921b5488604a92209087165c42141d38382074a953c527254d4f4e29993d2a937160491a50cb8a52432a886c3132219526628f88129fe3052c7f8537788f211dc1df9376a27f06ec94b4785835a44fa3a0c7090e0a1d0434b8784a0b7130c82d445d890a0ed422e446f8aca02742374a758dea29d4869510580aa0f741e1486190c21082409c8130a8a4412a4bc17b0b321cfc2c38564a92b06ac0b8817922e53fc62b4851b09e93e3620093fc9e8f3d1c7c682491fe1524e2e385bf18ee190aa48c5130ac9444e3699112a91f21cc8838750a91b21cc88390d2a917149c2be9124a91302bc446548786421bfc7ed5485895e519aa41c3890ba216fc29686e72249517e9da8ddb059a36d2641c5630edd31de25d9466905f31dca2f882f1d12081c641548187120e2c29b83f8a8ff14040cb547d801e007406580d328f712d4974547981b232eaa3bc1cf1d2609a49ef433986721592a3ad4731e56097c7895473848e094c7b554718e7e1dba817c53707120e2c31f902ea8df165c262838b28db1c2c28b546b89364ba2a34c389028e246629684e492232464240848b1221246648c8485121d4ba61c4838d25d14c6e2b5848108024c6c8e0546787120e2c040853707e95196254946088a70e241c685870cfe114aa31cd1b1a7209346875461871a0e2c8db545f98ee326475481f51ddd4b8e1c4838b25c54f162b493c52381517629584e4a8b714e46cec4c507161c0c28b4d959b3a0b6c6ca545991e20e4447c54579242245c1c8892ea8ab039c2058474a8a7128489054518d1e186435852a78afa139286dc4e1075d1d6e31692a68ea71d4c29e875a945b14cc86d49578b2a1664a288a2d01ba255aa28c0e301b225b2923c1751501301e0ba941e97eb1f1443c924697232e445fa8c11055e2e4a5fbcb73260a2f6e6038bdb17ee096c5e84bdb84922f6a603cc0717aa093c5fa544fa89e06d21d8c0430bea0ec2a27cbe71862096c60b544d800e002407e544b96261a5457e4b9d81c61a545ce5449839a072c1a45305812a4c125f6c65f0ba92d665ac8beca88f155c2aa82fb06892f6e1238bdaa88b003406953d980824f62a21c5bb03bd51062f8943f8082077aa1ec12b037d50ee5f38bfd048e305aa1bcbfd04a22e225bccc0304ca30925b9d43716e62de412d8b6aa86f50dc5ea826117b550e60088242a86f09741338c06990309ac6204bdd982e2e241258bfc97af14946404b958be208ac5aec03b03bd2d6e3cc87cc96b32d645ae820717b92d661048b9496ab2d6c5aa8bd504162d625aac211040a2d525adcc0317ae081c5ad543587e2021a605c1bf025605ba5f6cbd516b2083c6054beb947e0e4451c4bcf979e300c5ea81f317d52f3ea1a8bcf040a2fb2a1ac1f903e2) (ReplayFast.packedGroup 6 0x12ec38d85852b6a0e4c387948122ee0204a5884c30a6e27cc45186f50e7e0d8ca7c89e90b2a46bc85a80eb292553e62b594f8a25f2bac89786f515be148c38d807700fe559caf686f515be15ac29185850a5a27943d9882710521cfc86e88210e2e1b2c892912b2bdf0eb40a3952b245b0d34966512f95be57bc57186d10ad6148c897830d02d2051c916512f8da244bc94455ef8dea2b7c2b585230e36161429693e5294205ac4f29567028e1ecc41388290e7e437441092cd0e2e0d34365952b075a4492af6cae3262644be0a589e48d2f44bc34b55eb8e321c4c17182e9031157a61a78004abcf40a406955e58e724eb43a055e3a25613ac29490868e831d043c155e18bea4262aefce0703e23872aeec52d25a613941d38022abb7050caecc04502a1575e1c8891eabab011c86d55d384d638faae8c237045e18d40f155cf80fe56c4099847d01ae4faca5c8824ab3f142423a485190a2567c42d55cd8bfa0eba2d9c5b32835572e2648564a42f139490b912aa53b0ed49f5882523524a72863c825105241c441090c7032d07ae38683c103d62d5c28b55978b0e031c3459596ab9301140ed550d98ea381c0fa8e1ca35f008c85190290aca027409a51ad897614dc040816b0b0a56d4a5884c30e7e4d5c8d68091004642a402b83f507f62d5c1cf84e120c246bca86835b0ee156d629b814f0095567e88e91232b3d56ce1318424aaff19fc25a86b4a2ab16048aa55578db61b22a90c1e729251e2639c919c8e3755cc38d8789160e2c3496c89f08f131e2425e90748f131c6c586871b13e215bc29187b31052208441390dd104a41c40ba852d29422a4c18794dd15d2186c38c85010dea06540cb8b1506c21e22a6ec08102d6051c99cc187014a4d5a38dc70f0e361b3426593388e37537438d84b3160627ac291957b02ea15b441390dd2b6a4d5c5718829104252dc1a9958b259a555c54654dd8e3612d4387852d096652849f295c90af65484a6e85250d9e55fc5478353061e29d4ad9557f8e3614b4a5095c90e1e12d49f2952129ba1494367857b2af6209c41491071042464cab5861b152a0d4c869556b8e2a1c4c37a956aaa4344a49b2957f0bda5482a6ed5c90a5a528438d84b315ca559c291919329b957269f2852d29421c6c25a870f0b06520c26184b313da228c4e3856d0d9e55fc4f2958b10b6448c9f789e92b8f165420193f527ee41742b295a7a6c6428aabfc52d0b06130c8cf839f010255fc0a683f50a2242a481484072b4d57161b181988e3755cc38d55c3861e475a1e8c3b508fe0f42ad9d193161d1c6e38d870f0dd252dc7405557828e2fca3c3c5f50be6449238dc71b0f0e14b418794a1151d1e1e38d830d0f0e148cabd882721ba46340a3835325991c6e3c3857b0e3614b41a986cf29424f945479193161e3a0486994eb10d2381c41095571c891c6e3c385232af620a4410852d2942464c38d86192b66186ca6e84bb010231d41fb820f0fa6381aad9d1d715291c6e367871aa9bb475c575478793da279c291957b104a20a48d488210a5a148c36794a1138e5374ad984fd0de20dc43c3868f0d3e4a744f455c1901a1f140ca55bf8af60d54332959d23221d5a3c4c7450e161e2434f80e315fd56d605280c72b6956f61b18aeaab7712ec1fd55b98902038c9a355b78d9613a2adac18b06aa0012ad9c6f513e54a2e200928a86db0db41c155b180fe04f2ac5c30f2b152ee690f8bb9231556be03781e703c618d411b51138ae6444aad6d12327dd56ae330946304b2099478955a9874e1132ad3c4af073e1132ad2c0590a2d568e0288022ab4312d409e485581560e4442a498d934626341c88996ab3f4c7c92451d9a3b21132acec579015e062aa21c041012a09cca218242a0e741cc0cc559b896a113aaccc3a509d5565e201849d08a154f6a9e8826aae714ccab955958afe12c42d5559381b6564607c8d72ab1f015c07955278722549c93543a3a6ba0332025c3a320a24d749ca804a8b4f169c34f84a50a9a153c23985150f014b3e3db87bb100221b4967526b88fe49aaac6c5232af5462e2b9918aab17186c38a5365873e02049b25589828e017c0b555878a1a1592ac2c39f07ed560e1139094ab03428c2b25283a50620a2abec6e90abe153c05383a52af955fe2af854f22520e7c053957d8be6112aabdc56d0f654c36291930ca4df13c493750bb89ca42ec895557981c63e32210c5770eae1504210557789761ae2abace4518ea081c70348dd81b6100446e818aaae712f42d853618dd24d82ab8c6e90d9e3a02ab7c481242155b634f955aaad70c3c54a5567861e2a1aa93d5272acd55a61c89566aa871004aa155678a3e15c426755659a52326c0808d82aac7021497c55618e1a47aaaafc27324e15576828816eaab71c2caacc3710f0d555e1048714aaab17d41d45553862e05baaa8c401076a11fc071845eaa9f021418b9056aa9b1b3c3688b40aa971294901553ba10e54ec1d6465d8cba103aaa4c483208d551e82e8564aa8b475421355438906117aa9cd539084d28ae2468401145542e629390b8aa8313f48fd553f8a5e0edc24f83f4a1530e2c854553da20e1d4aa9dc5f5050d54a6293935d2a154c1e8e89528a5e3127c1db852f25e252ea949c79d0f290f3e41087f90e364a4c1e75073a0e604622d3c69f094a))) (q (ReplayFast.packedGroup 6 0x1f04838880b104a4ea422f47db8b2a4fdc87a42b983320ae43ed87c08f031e043c1868f06c21e240cc853f0a8616749508460a2c312242b5859d104a41c48d488d4a2a34fd4aa350f58baa41748a850db8a7e167246ac4010fcb036c46d47898f8241c4405882527551c6e201849b236d1c2e31f907a87a7100c42143a5895246da0f5c12f0d7104d61de883681d71c6c07584b30b0e07ac09a805f00fe0e9448088fd151e186c187870b07a6056c4f6878910ae101c5f943d389662a3c187861b13da0f4c3c4cb030e331b448d191750e290f4e2598a8f0c36161c296912d09ca1b2c1c783d3076a2bec2018bf28e1701fc2598a8f061e186c47e890100be031c05f812d023e27b40029173069e07443f28b030a5a053489684e50d960e3c21983d307660ed438543a5874a04d403f807703d61c6c07588d521ea051c29283c50b0e12cc25a867f17e6113c2af90db0f121dc41a6871909eb15bc27a4719938e0c3c38c50f591aa0e9409a81eb078a1c6c0758077096a19fc5f992e9089e158420383af0b8245cc46fc2c502890e9609a807f03d6149438d80eb11be051c0ad90f5078a1c3c25a867f17e64ba42278403080e215c1d285c911a623cc321861b061e12147ea50f5814a02fc27388a51146215a46fc71b01d607ac09a807f0a5a017c2c3918d225a139418686cb11be23545f9c58722c1237e1c785250806237c1e9861b138e2a2c2b787fb890a4a0c9f743d38a4a1c543fd83d291bf101420185530712130c1d983b511e6237a46ac13500fe07ac29280eb014a031c46a916b000904d607584b321ea07ac38d8191026a2c0c36891852b162fcc547518581d612cc58188530c46468c4f6413581d612cc87a88fd120214b438d867f096a07ac2c394a102d62a3c0a3918527ca52c4261813508a2113c2a98407080a008c02c88dea30b27b429280a5018e00148c9834f161e1bd486393c710a545ae0ba856f0f66455641390dd225f0d3c0c550f583221c6c07590f517e712d4ad880c5017e031c09d92e90b0e528418b8bf30a0a141c28595af1ee2026407e840324e543d638d80eb0cfe12d40f585250b0e43d40ba856f0f662094414907123522084897813508a2035c1ff8403032a4ff428090c7151544be87a856f03d614943d9882721ba05d407580a5018e57a40c550f58e3603ac25a92e90cfe07ac1e285870322235409a844f08a21f4c2ac85530806101c20280fd000e005402c805711be0ebc2f789c70c364f8246fc52d074a145c383903491ab1c6c07584b525d207ac2c380c7017e031445189c7000a076c0e8873f11aa27a42ca840326c6008c85195ca91ab12146ff470b88ea2bea273c56f09ce061a1e7c8df09a507ae0f580eb09660f3c0408537072645dc0b5830d028e1c2c00291930e320d3c46a8a8f279e2c0a46ac5370a464ce238cd28913d91c2e0639356879f03ac2598ae503d62b8c96c89e483d714b4a5081eb061a45dcab341eb81d61c6c2c384b50cfe4f948c981eb0dea14b425983cf0c324d94572852313ca15bc3d9882710521cfc86e882122d623521e7c0eb0e36161c25a867f27ca14b425983cf010244a41cf94b10d960fd42258715080e214c85490dd11fa537445143cf81d61c6c2c384b50cfe4f948c981eb0dea12cc57285230e3227920f5c52d12162bac040839f29620fd42258407215103ae38d83cf0e160f3c07581eb0e3645544f68b030296468c0ba8811103644743dd8a2d000a1a048c98b0f0dea0d8c4b4877d0c321a3c34a93e915f507ae38d83cf03d61c2e8aa8af08def0ef428b41eb8dee1c6c2c2852d27ca03ac1e29217029a051c29294a1079e130c8aa890111fa2a3c4f68b0f02ea1bd486388530e7e4374385952b03c20eb489286db145a0014340932d050e02f4a59823f22e607ac2ea4a2d869e4cca385c34d06b64ccc00246f78e3614b407583c5079e28b4385946f11fa1ce429685850ded03ae38d915501d50f3e1e790f515de4b644f350f58b3603ac1e78523091615aca6d859d104e20a486e882113d6464c58486f5218e2a345f98147030e0d8c05295cea18f186c8c248d58b0a4494895804725be051c9168770879f14b438d859b01d6148ca5090c7079e2bdc54489e70dea186c18787198ade43d21e7c56b0a46166c075871b0b0a14b4a5090c7079e1bd4245859d104e43749f28719061a0c3c0b688d311aa271c0a388570e7e061c96680a5015e0d34002952b047a078414247198a4616744148821104e43742c283c50e324c3430d86cb138e4494895873f2bdd0f3e291856b091616744148821104e43744f98a9502ea186caf584fd079d431e2c2852d0986148c2cb870b28de145c1d9912f079e23bc54489e7061e05d42b787b3218e0d84af243cf8a46122c2b5859d079e20a2897c7390a5a16141e2861b11a61bde8fe8aa4879f1fe429683cf0dee0f52075d19301d62bc45728b0f13da020429b86f5225e2c0c28f814b26260c340b8512f81d62b9438d90cb0b0a56d41c981e1151e23f448091ac81d7464c89780eb0a6e0204291917702d60c340a391af15ee2bbc37a9318a35f03ac2b580810a6e05ac0a39177061a148c8d7928993d627cc368928881d714dc29180eb13ce4ce62b787b3104e4374a6e40eb8ad6020429b816b028e148c07591af8f66209c86e933881d7) (q (ReplayFast.packedGroup 6 0x324011566f85220a5c14a8e0f1ca63ffc6b34da18c16424a5f6c4c5098e15642ad8bec9b3f367c6d08e6105d239326cfd66f1b3e0b8c6d2566f85c20bbc72a566d8bde0ebab35c41707920e627d6c3e307513b3629985b09d6f0b6416e8e049c831a0c2274e1987d659926b0cd611c8238646b74d619ac20a8c15a8e0a9ac3359414e8d609ba70044004808685ab09d45ca42d385aa3eb4b3582ed05a6374a16ad66d05aa3b3416e8eb285ab0b541778eb6acdb36b46d882d71b6959ae7d68dcf05b637827d6c2f105d60b647d65669820a337a9efce451ae6040c6784e939d264f7c136825719e52d6e0168b5b00c9599e9cf939d07e943fe34f916f21fd59962f78642acc706e48c156618a6e42a4011807307e9597e028936cacbb06ec8c148d5a35241c40ba88d4acb706ac07481a2895f020429b8583073e467c25795b507ea053485480bf24815966b2c82e505b23eaab2ccddd059a3752b2bc1f5040e3bc2b2acda705b2392ab29d6532caa36dc16a8eb8acab0bac1698dd4aca73b3c6f182d91f5d594665383cb1fd91c762f6871d0dcd593e009801901ed59362b4856b0ade27fa9a1c6d326852d6e5ad81d2ac971a0481f5649836e5802b23c5790af62cc286bc52321ad59162b781872c87437441385a0ac831f4c0f085f107f11d0e0ba85230ade1d0a917c523245d0ae60ba8363057158fe24780ad2c3f586c9ebd3d70231438e87190b89d97587c76554018bba0f2c0009401073158f6a82828b03b558ee29c8321013305c40b6805100720262b1cc03b2c6f17c40f056358992130c0a852318ece48c2b19c2971e9d52fe296814f297d45e62c293ad22f21da2b18c04d004e0404032560589125812b17d1a30296206c3dd81849d47002407b4cfb9d4633ea7e4c48d1959012e294804a9f533f2475b8fad05be3ea27e4d62f1d9a0b347e4562f85960b4c761562da3524474b0853838a5a160c9c1912ca9bb1c0437e85d521c25372a62d11d23521a54a628776ac5711cc23b83bf01e558a683b801103d9589e29c8728a8bb1bb4a2e86e6ac4b0824a025623811602d2b10cea11d7e07f47424ecb9be637dc1098e009b5f36bc16e8ec29d473b2c751825b04ba3512751cecb1a4a099c7514ecb84d209ac12f8d1c99f73b2c67d8cf504da3a8a67dc26319f53b2e7558cfd04c23b2ab0fd61f04120814728561f9c7a08347194d6d854635b2b0ec61313a9448624b9120ac3715ac24785a0ac3316342b592c8a373100424180dd08c246e48d056178b0a1ce43b456159bda3f8c1728ee2ac27130c26386ec89e706bc90d445b89e6116c3c7561188c6118427e925ca93b03b4a4e81b30aa2068ab00c31322ed458e3be916308c914ee2448789104a580429d477f8336066427f85010a86151423291630efd583e24495fb0b462ac64128ab0ac1b1c842f685190c85582e1e583989bb709d4a784dd79bae376c1768daeac1312f490956078ca642caae0c1b7294141560d6831320aa01f486650db8ade1eca7b8c70306363dc2357c67f0d5d2ac60cd819909e2436a3c4d1a920e22ac22d1c7c10f12202c27684628a7716842d1853b2b8158162b685a0a4eb1224907d20f104a49d2822c6e10a564112a4ec1b32939580e1ac9102a63b146c98e417d82fa237a941c51b25051b2638386c89637148c58d53118a3a4c42a52c11f2949527e29b949ea7e315d49f853b789864eda552c585154904fe28e813e8fef11fc3fb55f78d6e10e4358516b8a4245aaaa3c4fd0efd45ae24880db22d553fe36f91289b1f14ac6c754c1904a13ee1b184fa9b1f1b7c86f47db81f2363a3b8c4030e7e512433f849b2a8e46bc3b885f90fb513ee83894c109f549d606d84892bee168c29f853b09da066493a94feab1f026cac755c189e25702a60c0d92981580629f85a0ab83036cae08460957355ec2908ab8a2d70ed48b555ff8c621caaafed3f3007a0ebc2fc872aabf7122490755f989224faaafbc4890b42483c41255f58d0612b422855f387720fca3c0c0e30f01217e24480db0a4220d41da882522d646a442f55f1a0e244743bd877d0a8a51fa876c5fb0dd913ee88e907106c613ec8764cfb84ca33eaaf7c8250b4157b62f89024abd717cc3765599a64656640f155e9858a0c123adc7470e921d6c82e87010e554236163908cab9f1ccc3ab4cbf997e04346c055cb86c61ccc9ff923710ee13c4891957aa46f4ffc43b80e3246d56be31d83f6ab0f1cccab3c36327fd551e3a4869929b5550600b801d071603cc23a54dd8c621c9a907d1a920e2036c0cd819909fe483aa6dc5950806126cac386eea513148c94454c589025502428c52310a14f8631993e0a9270104aaf5481857e046a9f0c6270ba9478e26291e2a79f095478f53c782aa08da7bcc97909122b8279acff71e6a09347bc53ab892212144be53a98ada434a99cc67f095a112a98cc4c70dd541368268086a627100c23b52df8d161dc2944c56929894a0e2b484cea4e7100c24d8450a45b126c8a8838b0ddd47b620191eca2a3130c2ca840309364fdc8a8519b8b2a466a8fec48901b6236e8d490710a8a150446d43a7874e13928dbc2650ea546be2ca840309364fdc81e867b0cde43d24cec0e3133940467f9874f202146b63f6883c9563036c55884ff08c54616201849725ad45d63689568a2d7) (ReplayFast.packedGroup 6 0x58228a8c58322a147269d993d10ed546e62bc88dc8e73161439c9392a14f429c24291c8a14f2adc2408ab29c5b1a548dc432b86520cac8574e09ac5603e26f8c43b241136662f7928683870914b9b4029805209347224067ae4a20ea014d5cd1c464e5c71285e300ce5cac6f88661048a5ca40e182270452318cb888e2900525c3c7049734838738b42f183c503b60774022803b0be236646318e29214e1fac3e881c2ab9b5cac6f88661048a5734b948e2d03b601141748d989c1320f46cc80411c115736b958df1272e38942f18067078a07bc33082452e225c3c02093231c5a40c42f88e290e22188441e87ed214e3664ae6808518c5429e01990a6a72f5cac6f88e21848a4802704c7ed2b99070e16e8e2105ee382402786030406070a70fc583272d019eb958df10cc20914b88970f0082076c122972b1be21984b88970f00824c8c71685e11c3e318c0f78067204a17c42fe8e291c4a0f2cae687f110825cd4b8d8620ab9b00b41e5839b2c16132c208815100324302033c2452e5637c433097112e1e010470f8c631b3200a471290872b9a1114acc4029805207bc122972b1be21984b88970f00825ccc3f9879b00ce0f2c71497378be240c2b9ac1ef043608a47048e290c060f2c30f573380520914b958df10cc25c44b878041264638b42f090a7079638a42f881e29c3f5cac6f88661048a00ecb888e1f2e1e5cc410e8e090536358c08f91dcae630914b97c03b03b55cb600880ca80cf019c000804d01fe47746b1572b84a638bab94c2450bf640c4b93d7112e1d5c963e8941aae4700f432257218832043c4c4571f8ec654043464995932a02a40568a02ae3b14b4892571b8e22388a4cac995015e254266ed71b19ba091c66d571b84ba092c6f85719ae265c5e6788e45049638bab8ac5cb0d19135e81293230dda517426b9394ae2709140685711ae22099412c8e1eae2338ac1258e3eae1f337c676824d19b95c3603f96f4ae1706e40755709a0f613a2b83c1b314f15c160d79296ae0714bc24f922925ad5c0618981bb07052abe29a8703155d5bfe2f4839b15532aa40e956fd80ae03dab76d6ed26214e5e0249396adf70d749a256f992c606fab7ac5392de95bde1da848708c5489634a9224a9971004a6556f5864605c2b79c3ff27f9497637a925cade31eb408c481d8a3e1b3437a881caddf15ec1aa9330a4bb4fbc34a88252352447492e845ca6b71b349ad56ed902246a493556eb8dfe49da8eac1bd252d1d5e8ea8756aa731edc3dd880110da1d5c3a985412a71494619e9250add315140c556e7815623543d28aacadcb004406656e38afe126422656e185421ddab6fc4870df55b762bc80ab2a915b6e2c28564a5ab14cc2c085a90dbe4fe48d9814f2d72589c3938701241217bc21c92d4adb31a5473f56d78372445ab6ac17b03560692b69c1ab24355b462c3868b2ce95b3e0dc8ecc9cd30f141c8848d19d24b0c73451d7861a475ab66c07b02dd5b2e06c95c4ad93051c3de53d7a7ae168246ec1750156120c46e56c791aa1ec29c7c0a9271d5b1629a91e6a84f15ac2409426ad8714d41fd56c188764e7a15cc0d905715afe2fd9512ad7b07340e48302ac171774b054f3f82f61d141b9834699173cfc1e58c8aad77160c1cf844aad734a5c0ab90b8ad2f1c0c18d8539238a5a5c39456b7a64e0a1400256b5859a3efa00ac015003603dab59c1cd03960d2aa18c30902e205b40299430ad63027407b56afad5e29bc3698a62ad5f1b3c3688a64ad5b337c0808c64ad5741fc05c546d8b2e51b2b53d6a71be55aa612c8e8cad4f387c1288cde935b26b4b52c6d10eb152dea5b8b110da62c12233d05908ce103a826d03b0636446c01c87030a66164cb04906523f244442a5904c8c0f14ac2c28606aa3b3f2c76781f31dfd375e7fe87111fe921166eb88452a395a8e1768eb0ad430b5c7d44fa39f460b441738eb29f473aec16d8fa2a9df008c85194eead131a6496b469b8aea1a6a8a9c1ab22a552360d78ecc955f0c8c557525582ca145a858c02b283642c481149a38bca09aca0249a18d2a037492a877692ff46a488e91fb09fa1dda4aec315129b1c0c1824759ad121d644d0897f291a0d341ac89a3129a1ccc367857b0eaa218c3c2911d2a5e2572a46c759134252344bf969f86264bbab4ac34f2b3952364d186e90d9e3ff41a9894ca5331b3c7f149a5a91a54ba4cfc363247d1d664bf969521e226943c2895d0eb2267c4a6856f02ea4a644d1569da3e240ecb4dc03902a15a66381836506420c1429c90df238a5a5e2f692e0ad2b25fc4cdc32125dd26462dc860b12df1bb4395475992fe06ec4bf831512fe253429885ad0afe264488b89a306a643c44d2873313360d5c3ac896ead270d54ace499b870a25fa3acc0d10cca02bc676896f129a14c42d6857f132202bc33285b108fa15ec25286ad13361c9c20086cb084a47543ac569186c24922b47d63b034d5a361ae837ca84f1a542009426a1ab0dcc86a568b8e0647e291fc523247d5a268c989a4ad0f06bc8a95685a4761752b41c05b03d95a0637f927aacff1bfcaac50b7864642da861c2252185181e3b687270e52181c8e8567d9ff23b3cb3dc2531e6d59e62c096778d0259d639f835b0edd59ce33d85d48ff714841da87faa0a3414490b550b8afa4144a8556718182))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac41b08703061247e40f65765adee22ac34a853aadef166c5c89601171a5d8c45596f711a15d8e87881beadef5d8445f85210912037434a96f7235220948e0957b11992e3600b8b91003a580407a88ab01ba2e34a2d56018a725802bb0c4ad25c52e468ae919328b6171c2e686a5003a005c07e854907120e3425a844d08964c145c8575f81c65712b8dc3632be1225644a8905267f06dc49dc36506260e0a465c4bd24052256455975d267e232c4988895116a5c6c347955b0d2a24eab8dc56f02ea122406d85a30f125c6a99fc8952eba232c00b801d01ea4cfc0dd8904a67f22ac06d85cd0b8e5d7c49d86a5267d5d7e299946eaebb007400b975b81ee47babacc6cd12595d5e24088a886db06dc189836caeab1a043584e959e5e3c5c12d8e94aea7100448f5177835645daaebd5d712595d2e76f8d5b04a23d42b9cc0db1b25520679b8f7b049a3fe2720c4b5018e3902a2cc58329054ed625686832d75476695393252915353e1c4920328b2353a255c389001e0e3400e857f229612ac258852723b2112c34180caa0a70374a404ec38a36414a6d7cec3276a0b4416d8daea8ef20949d24e93a8ee3a4ab51cfa92e725a8c7d157399f520b8c7d148cd8712003c010801d002e23149fc88cc88a751f422954b583565c3297ec53122954ba625d92e29b3b4bf473d492b8712003c010801d002e01ac9fc88b69253160446149278e0652d2461c73f118524962958d9c924712c497448f5803a005c53c91ef035603da455c8ab11e9230e2cc817b23c522ae455969f125122ae461892711565d2c4138623124a468c4914925ae96209c88388ab2e7224942b688c3124e13141c586cf06a6434c296946d12555d2e45588c3124e5ce44198924a6b7148c9ad57398e96230cb99d45f2c73003c01081512219517e2be94829d874ed4a2f82cf05b23b0a461c99b118552d62c9853129694b6e11596389187230c49189290b7e174437692db124a146c40988aaac031c0cb9948c38a561c0cb9988c307124fe4494913f2c0149860ba9260ae671664a5a563b828e47c2b00c9250ada43c449588ab180f0d8c60355f9837e33c2a33c47d28ce2442a6ac55b0aaa145a641c55119054df62c29145224a0e242ea52898b0a4492920c12f01a1481e05780a9133146be33e94d4a21f17ec970505586fa0e140928fd98342545a751c22729d5346e21d80cc9a1f040c6254add81224df49b64adb82a2001c75147f59a3633e41238d0e87a30ed41c8840107a21fd422f48019002108a56bc38927f12b46abd84ef24392b2e31e86b095770a5c7ec4a7d8b0e466a51ac63d0d71278643a880b24d5236679c88d892eb07cc7b448e98b02598a473d0372d9520d61ea93d300091be629885ad8e061be21eac00514fa28d42d68ad707aa15a4944897511d2239c0d6905506d6443c0d389e1157658ec41a920715b52b1638382c7060929f61ea85ad15ae2b7481643d5a51225d42d68ad72e9a28d453e8ac5091e586c41283d5159623544f043d58b5a2b5c944897514fa2b14b0d882721ba123c2b58ad107aa2aec29684c323ce1bc43818adb235e27848de87bd05de0b8498651afae9a28d40ba89e094fb5d3451a8ad107aa2aec4f085ad15ae467c0a6814f028e160c1cf88e911ce46bc53e9644a35f4a244ba85ad15ae23a4473847d09125984565817f235d412eb9c961a94fb029425692412cc11fe6055961b209606121ead28912ea16b456b95f907aa06d418b8add146a14b453e96010ff205b2b00ca3502aa29e253ec3170a5a05c43fcc1ad00090f562d68ad7251225d441487f910421244290852d09860184b0083d514fa13f438190c715b5580630c861b238a2b6a53ec3d514fa0eccb998aca95bb4a244ba882523262b72944c5ad15ae5d4c568902d2ea62b44002974b0626580455d88271052188c4109289028e446c95a8adb036a1b44ac55289aea62b44002974b06ca16b456b928915b65a74162895caea70014ba58365062616b456b9601157614848ae8a35231a27840a390db2ea3209c86e92cd069a0deab00c0052e965802ba7c31302e15d363c28004ae9706dc00245ad8b5a0012ba4c35f1a915d1e2bf8533096216a22d6c1bb2ae614cc2d65745854657c2ba1c4892c5945760d58a7895bb13ec56e45ad93c225d42d6857f22ba2b12ba0c0d723dd5b9e24196e692d74a544b555958ffa10924b5c5331d9a12f44b54ab38afe12642d7496b92d6275caca915d15655b1e25285b0a72f06ccb04523d82ea5b1c3de51e58a62459c25b863b21d615f4393851523c93ce69cb923d02d136262bf965c9af735ec14a829f1e7135ee6c482931af55cfe25396ceae7b4e5499151e587e65b0c2fc91e4ac3b145437e925aa90f425cb0e40698a3a0e4423f83b500d14ace0dd9213290e59742a786ab25655cee90190b92916011c2589208a1a305d496690d1032d4d3e264934eacdb0314b365739a09646f2343c68706955cde112942ca5db161c976516b9c2a08346f74ab181b645acafd8ab0ae6b1c04312872cae67165428b54f3892253cab95c5850a561b7c8a45729836e0e12b05c02d2c154ab60db92acae4b01fc0df4ee99df20824774571b832a2094b88c4f10b395c3e7758d7f054e3c523fbc3910fed58ae6f782091c2957361038deea72f011c1d553938372) (ReplayFast.packedGroup 6 0x213e189852d25591e060db8175109e20cc41290710f025d7c49e478182ea06dc427870f2a3620cc41390dd07124b6443783530e6640e43c0892e909f1c3ca8d858d126a24e42bd83530e665264367892d21a62f14a2c88632ea6151a402c6ff0e1e114ca8d9193095601ac44e81911156007400b80f5100a24d444980db0d9e364a402c833104a24ac49e889b23fa21ba3c0c52d18f91d0e1b1923689ef5d6449a44ab8ba2114c2df86ff0e1e12aca2f86e489570e24a45963880d7229437f845300d622cc387973280d71bfc29188ab00d622a49d288252352227425580e3119d12ae22988ab113a14dc45b946f2b9622e2035c453116e12ac459856d0dfe227438788ab001e1744010801d0b7e005ca2c86e500d61b3427b9485114e12149f78825104e46a488380e3114e0ed41c4845f0a821d543a88e41096a22841318f9089ef1bfc22988b7002e0074010800f00d61b342e8870f0b7e1b9444e8191115603d4b9c887c895712ac4524453913a22ac46e8453114a22ccb01915f11725d5c2d1445388a6237439f889d0dfe22ac2e685c70f0251ec402835922be13dc48f893911ca1a04b7d876b0b0a1b2c49686a50d6a1a5425d9527122913de45586ff113a23743c0880528f6519c2b7852322be51ec0ba859d104a038c2d1874311b6248427b9618900b51ec48088f10a46100424093a5104a46a4071929f0e851e0644e817508a6237437f88ab0f02213cb6880048f0322740ba86ff1156457cb0187810a4615bc446859d104a20148b095fb06c62482402d603111a457c2d1889a8f03003c00e9603019a457c00b889d032203d446e88ab0b9a171c48f88931272036c05586a50d2a330a229c8dd113a064437f88ab003a005c122878101ea20142298aad1226247c44980db0906235444487a5205e046416088d692272ab40ba85230ade22348aa859c909f240447888870a464582402c805114a580c45448058f020914007801d0822033c43e80db015a33123c0c805109e22948af88b30f0222e2427d47b11512016a3d88052d3e23c2402cc77100a120423f8914900b02bc122947d02ea51ec1c4884f100a161458d89131246575c0db8ce6924702bc2bc8401274a209c86e87ff2b3a248c2124913815e245448993c52636248e1318d28900b0d64057857908021cfc3b78661084a20143dd9694909f05d448088ed0a462f5c42788f90b0a51a246ec74b1156160449191cb2cf220d4a3e88dd23e612f445288f111da02bc23f8d4e91bb22740c888ab003a005c07a88dd27a6229246ed67928fa1d2c41a8923155a2e4406d8cc49113036c20085791112235446e87a50ffa56cc8d04b91a7a6221a556c0a9291125fe29992689257148c0ba90db104a41c4baf492781ba361a47ac30d23a5238634a962c911b1224240888c91a3133466c489d91ea2272467c8a71f1a22a2462c585118522feb7c81a6822f017c08b489d917e232437f919311a22314467873310de2272462c8e10712227441988270c46249c8d1971d1189249e2c291a311892386470969f11792386387951a91831a5492948bf917a24ac45f88c50dfe1c3c3a5945e917f22fc255c57f23e612aa45fc6ff11562304470897f124e22fa4bfd5270d9a24ae9e988ce91c31a3ca6f88e0924f06ec94a4895837a5822444c48308fe222237fc895124e1bfa48bc17503311bfe37f891712720dc437f8895122e5bac49c49178dfe245c4648775112a22ac2e6801d0b8e005ca2d80fd0d4a2e7248bd601112924460148e3e8dff2254b0086fe921f58b4af74899904a47bc06b962c90ff06c453c47898102415a3c0c4810b451bfe3c48899112a22ac97489110f021bfc43f967f11c31a54468487f9156225444c878925d224443c0967f25d22384290887f274a20948d4957890ff168c49046ff90fe243c290929d0b461bfa487d2e92cfe23862d1891690ff4ba443f4781a5d22444455868f0f0221fe460929d117d1e06974887f121e148448888ab0b9a171c37f87750d491bfe49086ff0e8a1e0243fd2e9122222ac2e685c710fe43c4352487f8d1e4a7497488ec90bf148493591a928ed1e2644c8895115621fcbae878901ba217c34788ab0912238437f927706c2583c46088cf268e4a84b0248e18d1e22ac244853b1182233c46887331199217e244885f119e59fc2d1893c90bf238442f967f11a1217e2b684892cfe2484486920f25d6245c290885f03264582470c4890b461ccc24488c10d2a23362b5840127ce25fc3bb882509de16723c4c017003a03d443f859b11560e241c58b91097e14d431d83f900be03743a584890f122304466856b0a3622742ce80ab10621eb408b478987124fe43a58489125647045568825106222a43c487ad0d1e045c054975511c124ae49596e712392ab6b7384892382209441887890f5a1a3c55680ad2eaa22825c8c38909124b8c5c880db1b1a35ac1c493f90b3606fc87885a328ad2e463a58389001e007446088cd117e0e4406692ab11392ac690580ab069a061243fc8870f0a223444388ab090243c444d887f0b47038c34a83630b461dfa44cc89515622e44b7b88992c06221ab7bc01717220074b0080f510fe166c45580e32b96226cbb18d72971b22743c288a4956322ac44a8b910b3658045c697632dee06fcbb283210912171c00b9761122e)) (q (ReplayFast.packedGroup 6 0x62ab47cd011d5e092c74e4c0184ca3002b44c62521c159ae1328ec09b53092c6d44dbb85e2370c1238dbaac2b5854b3582e705d236dab35cddd05e23b12b23c5fb2061590e10f9142a8e751cc7895639815258bab12c113020e32fab10d3c104be09746ad516b9cea39ac1e38e6e9bef37dc8b58e0e9bef37dc72881f31c0137de0fb82011bed587e3098bf8ac3305ec1a3513ba276586417682e31bed586672a82df1c094b7e39f858725bd583e43587b903092a865148363154158263698e80a3834f542a8917e9d7f160c29591249d533afc10582111d513afe7b482071d7d45a60d6968f03491d063a2874095b714dc8b44ab1ac9e2b6a415c48f2382052c41390dd156106563d287a920e220acb888194ac0b4e540ed4ad1a23a448c5685601a90e0c1aafdcd331d72094479255ef859a0b44771417f8486410c0bf8564abc305040a850c1a0524302aeed5dd2bc23d7c1668eacabc30b9c1688e9eabbb3db475082db1ead54b62c2952cabb31b4442652198af64862a45d48b23ea42e2aebc4a5242556ce8279310ab57014423581272b31568e2f180310731566604d80f698a7314c6568d6b020e38ea629d5990216044c629559998ca04246b255799c7631b40868ce8a047177c1079022aad3161c22855578a560ebaaa0c02919da38ac1288e02aa57160c8cd55298a56145a874c58321d1549e3b785870199548610f8ffeaa3717dc13f90248eaf15bcb218184884b150c2a28757084954669ce8ca6aa170a5c71754fd87963f6aa6fc0351095532e14d8efea9571a0ca44c0c708a1521676282cf1d7151fe0f48308a8fb521c185547ba96e51829fec0dd27f93a0e1c5806b1d0647cc34f847aa8ef0a9470e546fac7a5ada9b5d36b1ff9519618a946521bd4f169e2830aa8d717bc2f69124a8d3148c28d8b44a8cf553c22a54658bda1cb2a31c2cf1bc551863748ffca8bf45cc0b554578c1e0f0aa14c72b02de4b6c422540b8a5a42eaa00c1af034918de3708636a7cf0114b1b53d982ca055c85d53c5862e42d29e1d47f24394ee60d08129037d4e3e08680ba9f5b17bc7d6537f8ad24c329bac647083e19a29acc5590986152c951845507c611429a3c231111a06d29a2c5d90cd14ce610e8bf897c70a5c5f14b8b852a2e2a98dc4c70986143c28285fb1d121cb437552eb8fe2212442085b50c3d4ba626184c90a0a4f72971c2292c6d4ab6261850d0a0a0fe41fd843b25454aae26184c92bb14a7e01e95e0a53b177c0fb86030c3d49ae026810700c948ae01f96349eef1d8c9154f1b89861324b4d4f15806e131426480912b45124e28294fc86870e641a184929a4b09246a24cc9848a09348128cc884ab09546928d0b04ae3472692c26d04b23c5212acd251e3609547bb4f2bab56518c1258f2a9ed756ac7b54cfd99fa0974132824b1d3133f66798cfd048e344a679c24d04be33ca91bd0872d7e4492916c2e72d6948ae2f99612a3e7005c00e80f29e1f3d541548f0e8e13530481647058e121c148d751d38a9a11ca7cec3c92e4111b62ca850d08da15926f0c09b01e532a62468ca8908b21148e98f9d1b620b9c6f04fa995d20e445834fa3a3e63e8c7d4520f92fe06fa905c013003203ca8f9d6a12d45474e4228f9d05be0b8c6da516180124ee219cc33b06714556013810f00c9447e1e388b69a4f349c68f47f58fea447c750824b1d21447e12e82511e25337666e96a6933b03644ce50e38ada148c88f9252a18f02bc6a950678d9a55a21cdc3cb073513e6048812308d65bf222dc4f908b5411601694008ee3161c3b84a7f8ae629fa45bc035116d40be01394288dff15dc37f4fd981363f62034c57100d13f6e01a96fe9f23149ca854f8d8bc659aa782c25d2c493b0e2b58ec2873b17a41ce4eef82465b02774c11f2a313b5e20496888e3b1afc38e4ea38ade591a5cec38d17392c6e3a38b1a9d1300ec751465d85024f62050c0a10cb93a1e2c190449d0b51840354e83a8ca01aa6c6d46b00d5353e15e800499cf424c2e190b299af160caee4771a8d61dc2667c58324590f3e28f83ce999b08b4a554a7f8a3e29fa552c52d1549330e2c1959898fb14948634bd78ae248aa5e2c58726712e76aa0806a9723020c9bf4b1b8e0e555a03ac0752a412ab62c0934492eb15f4a94493d8b0a54aa1cec035073924be1188161046524b6380860b1fb524ae7228e5703f23872491c48f2c3d2486055857721ba441c8de81850a8a051c871491f82ea4e3a48ad3e520cd244e01b91dc8d931d1c36448dd806e025409680ca91af08a4a7548cfa7a25c2245bc5e926b2074a455c0430762111c9ba86449153179481148a7865e4162450c25f04ca336a44ec2d905ba3b8a1d3c583074d1a8e3518fa09137226c44e8ea703fa3b5a44ec1f703e23e2a44dcf051dda0824743488d91362234b1081f904023aa244dc89b1dd208141068eee91373a1474182131d1122360f881f712e9222664f81f51d89035632980d490fb4f0c6db4805999e335c1688ccc8f031794a0546ff8906532a255ce451c3a0a7473f4453837255ca07ac85702a101ae229806b121222ac44e806b01ea464cae5890c81eb01ac48088ab0dfe2274229806b03221c3c2e8801d0b7e005ca2f86e52e1603d448488f9110e1b34b9c406b913a01ac22986ff115612ac8c987811009) (q (ReplayFast.packedGroup 6 0x44de18d9136980f0c1c603801303d92d1e7b88d8d168d44beb3286b897e7173c0114461894e11845f989ea968f0c6c38190eb290a2d1c8e24bf38f0a580c4de8a131652464c508899f14292ce6a6093ae94cb4564b654461894e299459c8460965b19bcb394461a25e2fcc51f8a7923de06ac06b87590ade2c1429187b3104e441c41291a9160e52dc596886f27521504584955b0d1e1a7c57c848908c12fce8c9873f0b0e15bc51f8b05161205ec53c91ef0a461bd40d580d70f661d644128827223a43745f987770a8a246c002835b0ee25d0c57c512f86361c0c51f836f23be0c241628c078a725cd48fc8c06a21b094c7cd50cd86b64b7a5f9c68f0d2a536c57c4b3994ca2ce42534b2b8a7243748838b2a968f10145f94b3996722c148c98833104a41c40ba8b0906c613ecaf894b92ebe1d6434780d715f212d49894b39a3262d1c18d87031ee206442cd88f916720d6c8758005238a52148fc9143080a2a340e882bb17e606fc6f94bf38cfe161c25a8bf32cda112a603c1ed17f2001c9ee4b47a326440c59ccb09157e2c1a596c353160d2bbe7648a99a60a3aaa533c2e105de18e2532c4a716522a64577878514c72994531886f0e66299a577d603094d2a665948aef2c060db454c875895a702a49eb4a9982ea15bc8c98b47169220cc367886f01b20d4c4128827105248648fe922f21ba441c4108147167249bc48f818b0ea6126c1878ad3014a198454c8357089e519c147436d836e1ba40ba831306ca15bc1b68b4716920dfc41986cf06a60d5c4138e4315a6437488391b703152bbe1b29603157e2d144198aef06c606dc7334b2b8312434c0a386cb28512ca61b2895d2c065a5a593c4ad2a6d2c961909728962f209c86d4a67a326299a577c82509f61d6255fc56f180d2a5e05f91be94a710ec14749ff8152061248dc0a9225d12e61b283150705129e57784b91656129c59389ff23262cb439983652c9a4984529817b27a912e6189836513fe0d6475387592d1a2afc06880a9069e3522253c4a71236294a253c19115de06ec253875909721294ac98b2489732bbc0dd8ecc894f2bbc25391991659129e4ff84a716522bbc0dd8533219a2caca509649152e2c5c29295c2894f2bbc0dd90cd1656484c95984b908fa129c5968b172d822c92866d3d315dd2b6e0408ada923b102423b491b923a246c57781af0a665d3c8668039221957a6af4969cab5b56b443b56db81420ce2b60c3b50e665ade1b180e324495ac619980a10ac948de9ca923729d6578ab3ec533035e05aaaf7c57f23352aa602c850d0aca11b4b58439d95520e72af3d2a70876480a916d327050a06d209ac69d0269478e0209636a1c3122c9f54f57a1c21daa6e1cdc31eda0b747ab4fab89521ad2797c1ab01da486a763c06b0b2a478a75ad6a927613a9e1ac83132e512fde5fb81b49d3f14b40ad90509d2b130c9ae95e6849f3a5474f824f1e5d3a7e7538ec699ef3a7c67b825f24593a7e16682d11db936aeaf78fab1d7236a61738fc4998f331c6d48daa99ef33dc74f82651d694ad60db831d2569518eb3e82cb28c559f67d782e11ba9369e74082f11b4d57beaf78ec505b63f8a392c6790cfe4fe489980470e4a1912a99d4f126461daaa72c8ab07ed5116003801101a54d46027860326a1321e649824f190d4f3e5558edb18fe0854757532b86921584a2290a2a65334447bd93cf1a513cf61c694449e0315342a880a29a23344479b82611a2d3b9e79e8f0105263b9a79ec29105323cf2981caab1d8a3abc1088c7e95572aac64f820519352aae1058aaa9d4f3a541248ea69e5f3cbc1238f729d57539475595331ef53aae98182491d5d3a661c5838d08e601aa746d67d26523a3412482631d313a3675582571d194ca6b3e932b04d24ca2a6ec22928814c2632c86a49e4f11cc789d24d208611d275dd30903bd3a8655e85d49d233a4475d8f27048e3d8a748cea11e26096c7484ea1849e092475050a78d6a181435c4abd8b0a1cec36d876c956b429c5648abd09162ad2a22c38b29ba01aa799c35928e134961b18b429a27006ca224d11849609246a4425584aa3444689824b1a49344e6888f3304c2344a688c26304ca09346885659a62e5964a7856b59c5e391414a8d72ad53006400580d29dcb0a6c77256a789865b6aaefd5df1c895a8e84a81db2cb300ec09956279e3e097c7a855d39d3a33fc75754dd895211d2827c00d003e0542715c14b2346413c5164b7996f238aaa42c5392e6a4384a6e9626a8e7004c00381509d633d5c758825f1f4d38aea398ea099fb14b47b54ced805238aa450ccfd1142380c12e8cec99fb37ccae98cde984b33f4612547588064fda97ac03b172a4c8c3934f6b8b0a4804b9e928889d716142754f2b807608740ed4f1184ca3c4276fc2e91a79332e665824b04b2371a665cccb049a334a760cf2b1ed53a6eb9e91249a1715bc97a4cff848e093476f4cf5848e097468b425184a23aba612d74b184a09acb544c2599ea094c6854b79a8ea2de260ec2931da52ffe67f824b1d352de6748824d1d812dae5bc8bff16d5300eb2c94851b6d2ffe5ff825f183a0b346124bff98060b345ff4b7996f25a8c5f0826517a95a8e166826b1839437e36590dead431824321569b8032002c06542519e3e094469456959f3609ac69452f5a5ea) (ReplayFast.packedGroup 6 0x3522b90c51f0d9a549ab8fd54f290d59f60a3805f2cf94a2e94592a6ad631cfc6a48d010ec6356c12996b11a2d4dde9808346922b06ac48a48cd8902233291ec4832479346e0218d1aa16307d485844678ab2119a74cce9926ed5ab605f972099071cfc641561d8bb250ca679c26519e551963819464873717741cd48cfab92233a46ac48311a949863a29260a04700ac81155a3883e568a489c11f1225035613c80d49fb304947ec51e5a5fa47927c6c02d1f193c162ef8f0493d70db44f543a78a5a0e9a6f8c0431be13b5e2508ed69f9b0c4c7e655398aee54e2734c4cb1cd126462e289908c0f1b7c30352cf8aee4b3a82ac09b20a93a16380961c88cf1534233459f9d0a167a84ed22b2139135e2fd84d6a5f717ccb8f52578c02495a48fc57b123d343e97d96ad020e343aba9c57d0a4e0a3c143974b812a0e8a92dc70d24b55d0e361940aae7b40a41d1525b8a2a1c1c92d4c5b8206316ab9dd20123b1297e06c80dd14bd51f6261919f28161b0ca3e5739829a05f2af7d5ef077e428ab99c67f2e5312b4b5dd6ff2d755c969aa945eae4312d4842465f8d3208fc32f46f78b2a1c3437b53c5858e4f12b88c4890d2a243a950c69525415c2637894e2ae034d749ca8288adff101c8cf839f095a0534b3055e582f61d141b996b3118a5792382c69f0952556438286b4adfb0eccb7e46fb88021beab7ec68f08c95bee290957aadf3361cb7bc2951e6d517e0d5817928bd4f169e28304add70b347b04d8b9e3e0a9477847258dbe1c924cec0f9133a362ab5cd73b2d721c9ab73d05d0d0e1752b72d0a32cf154d60dc9534905b20b48f8546b8dbe44da8a2d3f90dbe0e24392c52b232a16148a291b30e4a1cfc8bc503f9c62390c16d8df28c5714ac2c286df0e060c6c395946b1ee24fe41c491b316360d6c866903f23ea18ac33a5173924a0c6c7b8852b23e256dc0b7817d00ee01b4095812522e6428c11e8f010146101c90b56c380d612a474c51f7a3ee44aa492c06b0b2a2492affc52b0dc257fab3fc14f02dd52ae25a94aaace71f4c27446fb88fe1beaadbc0810c764aa4b3955458cca02bcadf96ef0a865512868c69f2cfd0e9e0a783a6962f4b3486890dd09e22c5a872d0dd220e43948de502bac361fe4825902b104e051c2a2838f220e56dc3aa502b8156586c82588270a861ffc81556c1a7761caa98ac17b0b321c0c98a447180b211c4acc56858c2659e62618e870b0652a682e9684a69312b4a54523b8e0244cc82e923aa54312049509348acb71c0c18c90ce93c31a544f093fe97e706ac0bc859902f61cfc797965b0aca2fcc20748579ee2516c18d8856a5434a842d05585829a0512ab1c47500d521969008864a95318ecac252c9815604fa1e8c51d08fe0f422c6c58d2591301e29b95628e7b526c8e286ad0b023dc4252806b0636521439e876f0df21d2c9c992fd2cf2301c196883501a252a461256938df25a5c6035683ae4a554a603c31b0a725cd43818c06ace7020425d96c2acdb0c9c1968304accb0c1cb099572ac9b01fcaa956458e021bf48d75601aae60c22af4c0ab292956ce0578992823b1234030811caae3147493c5495ab66061298ac66d23dd05de18d85990a7206aca4a957102ee4c52acac1530f1945663819158ab2755cc183512780da05c2377c587224d126624c86eeaae7145c3099682aae314e4381831b23e25a748bb84c902865802a9bc31b0e0657a2a93d1ab09a5536e0f48230a983298c42654a18e060c6cb4b8304a67b0d6c99e5211876a11fc8d49210a8d318fcabb54678da62d2a42ac51d10a92c7e58f881ea2cb0ed423f9164a85320bc91653eb9a223dea9eec37320814f5e1b98962a4c30dcc0bd834aa093120c9304e839c1638f41018c649a7f00dc6e980cc9907320ca244d25885e10fc2b24b4982c2398a5a2c28723c60a2a59cc2872a3e0a2a594c38d1d052c7e34f806a963b4124abd43ed87da521a566c03f2a4d298e365913688df16242374a158a36204a509c67d0c6a1ae2508c74b2cf220d2457c0e900b922b61b988be8cdb2aa428b436d86da19b43c289bc8cdb0db445688af14260d645088321290a19b479985490a96298a508c36d1426457c50a93d3141e3a9c3ac8b29094e15ac59c8a108cbf102432f4a1386da284cb4c8a112ae20db4b4c8a1123262854509836315992b3e0db9572959b0db40dd923f141d0dfe0dd837e94c70c8429c973506ca1c0c8e185172d060c221b6d69f2d320db24d2c35706f90db63c2836d14c626921b6d69f1652129c4d281752d32464c1b687590156123cb0d9645104e20a486e8821237a0d4c17782e1169251a431c8b4486db5a641b2831302ea06dcb24837f06da0d341ab8acd09164fac41390dd2b3a0f544e28ace959b2c744e28b1e934b26949e98b29094e3a9c3ac80ab0f0a29848af835906260d94b468d2501a234fc56649a5934a4f561b29700934b5a644d28b3ea7374e6c1435169a8b645a296fd4c12c354ace8db8758a4df001cb725261815615e420088d52b29248e0558922a45f48fc1509252a37f157c2b083449687441c86e96930a8a5bba5a0c7270dfa1bb2594cb2925fe06ec594c41108c2283cb0189a516522cfa4d2cb412a9a0d4c2bd878514c2464c4d28b42a36f05d48ccd6cb206e54ba8acc53906361cac0b797370611)))) (q (q (ReplayFast.packedGroup 6 0x6343dd886d29da28da4bfcb150afa25fc8324a5b815202bc4c384b315ed25fe0dc89870152247c4bf8a37a5fa2bda4bfc6652a7112c658984b116265c2c299898722c625fa258c1752e16261c5418b090afa02a4299890d1216164c1228b1506be15ec367891f0f7621b43aa875329da1cc43308af728fa0e9c25892731a865aec580848715d50626025818914da1e145874971835a45c204cc099034d06260c493d3146e15ec4b8913f06da052c0dd87851b12484c52d847d015e19949678a71884a4cca4b8c18927a628dc4b8836d029614cc3c28a710a3e444c2a28e2b2296296a51bc78514e525c689f8189900e291a025c04b1f22062455b8a3715b20d9429c897123e254dc0a38d8f07aa2b0486f82b6958315ec0ba90fc92e31c0c1908365060a0b1c18488e302ea06dc4b896cb09f61f143d888790d3646f41b68ac11b1e24941ea9587159124962ca85390e06130c49283a70dee425cb724ab783123e440258a3715b22b541b28313166206dcb248ab70a4a46c4ae0852d06f60db41ac927907a946c629281b52b863a9c1ea4b3186260d9456a817512e22a0c1b68b3106b246c2598cad507aa1b3c15b90f710d6160c3dc91bd158128de1ab8188927b0d8c0ba90f913525b2c27d87c50f6221e48de9249166240e42c181470f4d20b62969743225506267c8804b000a062449e8a3710592d4627d8980927b18ac41641899f22012c0ba8b0b16a2012c7c88005105a2c3cb688af10af20d6c47e89010e7e05d434081890f6241c4baf893d15f506262c2852d02ea06440c4818b028e0294b4184e50fa64cb2416cb0f02ea2c344168acda1762c0a416cb0d159a2c2c587857b226e1b2c15b886b0f7205d44168175032206fc0c4814722e52b365668b0e9f2328447c8532183722a0c4c152d589865cf256bcad725a946c61b18fe49f23012c7c8913f06da06ec0ba977107aa0e5c4b550e583764a5497f8acf131e3ce499d89989f2343948d88f9126422c1c0a5831b0e064bf49c990eb15ea2614af48ae8a64315f42989393246a4c844c24f9186361c0c29881750af64bf487591370d960adc43587b90312051c0b78f912d2546c687291b10a662c44b85898502ea2a0c58392032643452c2528af523722bfa8d8c5332296114c8d894b7056e21ac3dc881926424f148d18982a64305d499051b18a66452c0ba857d24064ddc8b384a523624644a51caf323722bf2a32c4fb0f614f16582970b0eb14dde4658acd13054c868de869b094d475e26185330b2615f487c90f706c2055ca0590b90d7e4f128d8cae715be1b3c83091bca32343dc29291d6a2d30ca41978304a1ef15ec87c86cf06c20adc3d3886b028e43da872cb1522d20c6c87251698a662c54589970b130e5264584920322c7452c2528af723722c02872c17525fa47949c98af715d6261c8dc8b01072e12949018b08a1771b4c34d9061a3220ada566c36321f1298614a8d86946341749bb49a586120d741efc4c32d090d7638382c723bd012e0258a1114622b344d283210a720d746168c3120c2231c46487031b1e471489b94650a2e46c453086d723a2052c33a93531bc63fe452a872f1fda0e4420b8a4d07be3fca830c321035a0e12566ca3100962844002862b146f2c0c0a5835b0e7e1a048818ff90ed6378c57886dd22c24c847f68391082e107c5728ff31a9212ec5664a318096284451b878514620c4c1b2968c946f012c5088005146e29025a8ca83160528de5858a37160645744c0962f01565b445784a3782f61cfc2cc8901098614b42c291ef22ba0dbc58d8aa90a2e1c34bab4a2f8d2a120c06e94a292431a548b1404b8096001449089a58f0a28c2490c04b07aa00140dd913f12d61e1451b9571145d1eae89f80048f4f14b4a05912b0e0e1b0c1824499861e497a1d9c6d30da22d421bfc6d3056f15ec869404b856e012a1b5c31306d65af42cc91688097012c1abc36506262692025cb0d14822c3c2cc915d06de47bc0bd898101ae012c58585390e060c6c1848305058e52843818b0d0af6240447e84c30a2e55cc30983b32cb659e436586e115e2175482e90e51012550c8d7865f15f5012e8f780d722ba26040bd857b120223f436790f92932434c581886310d65ce488e87ab24a6230434782a115f6333c07880ef15e2008c055814f023211f42468ae529ea012a15bc2b706ca0c4c1ab837e856f201c52382b714860c6c4038a4525fa4e4c37c969323ca28ec4ac8a25124228e415f87a702390ade4038a450af622ec45e85330b261c3c36790f921a6218c435911d0f721eac40c92531182468c34782b7054228f451f9535094a130c2be8959093228ec0558185022a04640a3805f091a4a9c85d90611471126626183a722a212642b195eea0c31c1c8309114a1f31b3c87c5773a5b6329a87cc57b21f15dc61ab81bb1cc551fe386947eaedf1a3c2548e98ad070c5c2969683231924f632f873f098614b458d893d2edb1bdc2ea42d99ec20b6475755bb810256eab25c35b2c955dae03580ed1e795da664981011afd5d9e9e881db0a5a2192ad9c0a92b6551f60688583276d4f1e0ab93c6a25b160c896919b27061c1ca3e46af896a1ababb2c0c72b41239e4739248aec715d42bc84a6aec312944bf575d896225fabacd00725863552babc35b2cea4e2c33a575581a2) (q (ReplayFast.packedGroup 6 0xdec025818909a629044c0849d10b314b4429c0a909f60af406c87a50f620454ac48184893b0dec2698429037e12745a3837b093a10a43ebd1b302ae1d5647e89012e551276269837b037e29040ba842903122c2c5418b0311fa0e9c2618b0b0dea05d42c389010e7e1d5424e84032b4e466a3aacafb0e7b0d8c5fa975e8b1b0d8c071892089a710a41bd804b0b1a29e4581814b03562604054962f030a2c2c3da88150aea1cfc8ce86cb09a6147457287298c764e422c6ca7900960dec0d582450a5a10a47b5867f130202a42618599048a1cfca4b947d080e10146808d5b04a6090c68b442986f606245868429148205d4566837b11fa16342578ae50b0610a45208175161a15ec025824506be0624394831b0e062cac3df887306c64f0a394cb0d23222c2a2c6c37b0852012c12281bf227110a60c4837b161a1ccc2148b0324f20dfc277851d10c62b9488e87770d1e461434a8afa88530dec025824506be2c3448088fd031214b42c18429035624541b090f916165c34547960529b110a61bd804b031226040548583074e14b42618599048a0d7c586890111fa3524a3e80cb23ba158c04a81a91e6e0d8487c8b0b1d0e078c76781d104a62a3c7fc908f226647e21bdc18900960dec9e984290e5206ec88c836d20ca159c9488321159e25fc0ba824501a2575c94a8f390b1a265c4c690c68b1b1304399927906fe147443189890b1a262a394c1bb2e8e44fc567836d0296091406897630dd225fc4d68d5f015e2654b9089968c0f1b3c3944429a7a610a2258c3591a9110a6ba3913f06da06ec122842909620c843c28a59112a4a5405780d111b22942258c2450dd21e14b578a59159e02bc0688d5e885344fc1b6814b2e8e15d40dd873324f20dfcb9084ef0a3a218c435911d10061de41b084292382225494a95d712b6292437f8a4a885306ec8e09295149d0dee0c4804b048a10a4258837b0e7a445cb9d8ad723661b7c0e681571b550dee258860706f61604bb091830eaa05d49908a8329451d569e284a723722be21bdc2452e764a5c90188cb248212e41bd461ba8ca062a303d75d096309141af861b096112ce0a193b0896309141af84b101fe5c2c25981b916222bcc94b80af296e1ba49e28d471d6a4d0a258c24506be181c122835f28f614cc8f0857f230609141af973b074e12c476780a91a9211040658ff9012a59ea394d061123d12c60ba898323ae2612214c04b085212c439491172dae06bc4ac8a3f0296472c97e8a392bd228ea30dd3930c351ca69c9824506be186e12292fd0c0f034425c8d48896312c456b9117035e22ea258c24506be12c488c82450372256405492fd2ea912c62be81af20c910a60258189096210a48c781af0372290c4ac9639147d12c6214824506be52dc37484b11cc112e605480af12f512c60d78a43148a526451f4429a52e09140d781b912b202a4214975d048a14cc7b589590152164c39f947d06f510a6521857d06be29142bd873321f21b3c3aa836110d61ee40c2818b028e05cc416940b21721b041a2437b8a4e1cfc07d84c30b02164c8e5954b2d62522a0c4c04b031210a4587837b064212c425c8359070912e65878321127224dc0258245036e0d644d580a91a920344b4d84b906da4ec455344b99d0e181a258c4b106f612e458744d586ca0e0a258cb4f0af62c3c1bd83210a7205d402581b71356247c3da88150c362ccc258836d02961b4c1cb84d516420e3c875863b095a21c230dc91f0f7621b40548939126e46e433294ed16764b3c365847d091a1ca43938b210c663a12258cb4f00962c3c0db89ab123e1eec43680a906f60c8429c8939126e3a1c1d39735048a078c82e84b101960254a1d947c8963340469e8d2905ce097c3a9437b80960dec2588b0f1d4e26acb01897e8963012c58781b713562d341bd824502ea2a0c1b6852d0b0a02a41ac8c311a921cfc9db437b969a2c3c0ba804b048a2d3c2bd86cf09620dec4d5861b06da1ba40a58e2b23462ccc40d88150f7621a40c68753014a1984135959b24023b7230dc52d169a2d3c3678b0f0096091430d8b33236a53b4590886910421f5a30dcb0f0a5a2d345a786cf0af624dc02584af0b0612d4590861b0fae214c86e9107031a1d4c0a386612816139495a85c5225d1f5eac595c1153d186e25a86cf014a5684ad8805f153e0744187958b0c36214c42c91070fae1d4c132821886f71b3c2bd8939126e2c3c0ba891b15061ed43dd836d104221b4261852d29da1d4c3aa8b330cc200a43988583074e1ea4590958b153e0c74b9c974f06ca0dec038832d0666008c1828407292112c65a68b4f0d9e15ec49c8937161e05d40258245036e2a0c4d5836d12361ec43da87bb2352208443694ed0ea61d5459986610a821cc42c187a91642562c54f831d06ca1e9c0aa84b08f530e9cb9444b1874e160c2618b4d169e1b3c49c89372b162a7cae881e7214603648cd96df167510a625881bb0f524a444bf81bb27a6484c23e911906da4a4444a91111362481c4cc898f0da61994214497f848a03fc05493a08f534f4c89f86e906da06ec0a583b30f524f4c1b683b3062643923d4c24501fe02a46d28cef2d364ec2258c175121612c452d897f15ae526cb6b8b0908fa261c2ba818b0f6e1ea4a68497f94b612c40ba8b150af625fc584814b0da6) (ReplayFast.packedGroup 6 0x566479b828b0d521272297cf7b194e14bc0688d49021a25244a193eb1d9209947fc85f70ca61a348e5894710b2421c3dd452f9ef614bc6a488c122ce12dc2a785511fe612c44a488191e6e4e041a4829105fe3bfa40cc23d04f603347fc8043103123067bd8893094a23046c38f7b185a30c414a829f1cc63cdc7f285a52db523067bd8893094a2b72449d2031fe64b0c2588fed1292251c1c887588a5f329c7bd810d129221cc2979167096e15f47f9881b08323fe47f6867125463b3c1038941072a18fc97c851507721adc348927b0d4921ce4a4888f10b2129435486911ff64f74439488f814a3fe4147841f100521ce4a5869512a921c620e841f1fe621b61f28fec90b3480c2c88ff29037107440d48539ff656ac6c3482d81160404058481b821e252240cc4171fd9200e8438fec8fcb56f451c47d981064cbc31f93688b23107420c85908faf279c4f289e113d11f5606680952ded1eee356878e8f730a7477f47b781ba27a23c7d6511fe91e3614b8f368eab1d5406c80e312f91d564ac80dd14791a6e252869089630444085811309611a4634d86908dff07f40f881fb1fea5dcc767469b81f2361c06c80e312951a464dd893f01f2249a331c9b9136e0e444de461b940a0e444fd4607928a036c4f445bd93ba28044a780d1015a35222c8cff92aaa3fb2269c5772b9d0e4e20083928963361ca8c8d48893b0a5c7fd40af815202bc4cb44298af215ec57a442597d628ea0c6c5752316206c40a87bb10d206342a29530872716443c787bf10121f921bfc2cd1f5d0dee0148e5e86d709746fc426f815e35120d6c1fb1d15065e12e966a83135cbc0ed804502d1054e0db84d4809750bcab94025804a4cfc025409d8b7a5c52025c09d004a0dec025824502a60344ad984b082a70094b01809d804a0dec0c4804b013a054cad98197035a10944d441ad82ea56cc39981ad084a264cb7791f110d6051c3dc8a2c835b1ccc0ba826f134e264cb778e2b10d60db43dc8313231a051c999419786f600940cb878514d5065e1bd81530096027401281890e66065c29c832106d640ec8f8870312be295401c83652dde58d4184886b10061bfc52e86f70b5a3f320cbc1890e660dec0a98ea3009656cc12280d1013a00943c2895f062609145348a550d9e1994b77819710d60c3c3dc8819144e468c1c9836d149a4634246814714e1065e69d8d3525f634e20a9c09d004a0dec0c4804b02a614e40cb89a90f0a214c5354197804a054c04e837b0312012c0d6819720761c0c190824506ca0c24795837e832f065c0d6c02506f606b43c2895e835b054c04e802506f6012c190853906d63dc481d91f100720d94a9b88c90e060d944ae8309058e014c85183df0b2a29742ca82bd01ba03e45c9415386f606240a989a7135243e41b181ac856f074418782f2835b00941bd8153134e06244d486cf056e21ac40c91a306da14b4449888f12e2257a0a9c09d004a0dec0c4804b02a62d2c3c28a6b02ea2a0c42c836c82a7012c04e818902a615ec025802506f606240d6836d02965c843c28a68835b0c4c8c681470af602a43c28a690d9e0adc431886b223a1ee40c6817324a61a3c46388c1199e297204ec02506f60624025809d02ea06b4ad98ea303161eec43684251352264c3999330884b3a8c0ba861a84df05d439995bf0c0e2cba0d6c04b03120dec012809d02ea091413781ad135242ec1b6858304320dfe0ba90bb06da130c190853906ca1c0c18485ad084a259a0d6c26f004a5a64025802504de06241bd837f013a0d944ae82c706421c0c1848933035a24941b1899c884b07445f3957286ff012c012818906f6054c04e426f809606241bd8025013a05d413789a713522a0c189836d0b0643da137c04b03120dec012809d02ea02a4137836d217658bc5a5426f809606241bd8025013a065c5a5831306ca24f210cc52d24023a6a0cbc04b0312054ea32891e813b06b44af8a6b015215ec399809d06da14b40a98a550cca56fcaa28b43084a0e3c3ea847d091a120c5268a5d076e514c31f83f50c3218ec513805f14d2074418782c10431054e0d6895f14d6091405481531d0e0c8429c88c9118e1c0c1b291c5226e0c2430586cb0db2175415b886b0f7206140a390c302dd054e0d68a6b0af629a487c86cf2c5e0d8415b836d10d60e9c2c187b9031606140b98147105a502c6618747068a0de4601409d8296583c1bf402586f60624025842915e202748ae8a4102a62c0c0a5817526661ed440a931115ca00948ed8b0a82a72bc40128b0b0a72127458693f90dbe1f5c81d831b0e065b02012c175015e2a0cace8b030f621edc3ec9739223a41c447d88fd11fe0d8cae2975f032e57c492480d701c2037c1578afb02a61a3c15186930d221cd413784a91d32198c012878c893b1cccb77886b0f72457452081752b390276025837b08522bc4057824501a257e4025842906f60274581814b15e202bcb1794951616476c572409d86f6012c0c48429093a2bc439f859902f65a9c8f7809d2e722c6c2c2852d0986260448088fd15520af428b8e2d0e1a2bec20480f10baa008c0a7952c893b012c122842901a20dec57880af2e9110a61bd842909a6290424e869b0eaa03ac5a38b0a8eab03ac585831b0ea91a6e1bd84d3148205d40c4887116061a6c5a887b090e3))) (q (ReplayFast.packedGroup 6 0x566224ac495103212549ce8d87006e1f547bd44959ef61a4491080411e6e125449e498faa42263224ec49d1ef524f64c780cc8d23329c7bd8ff91d9e00ac103825f0f021f343f8879913261a447bd893d078a117e935845e9327329c7fc8f7b1d9e097c10387810f9e1f9c3e687990fe200ac0688287012a033401f80431bc63fb47c68ff313263fec3558ff52ca24a749358eff09f2361a4c9cca704be081c3c087cf0fce179414e82a31dfe361c4c98ff52ca22fa24c9cda104460b947e5498d85223bfa067cf7b006e04b44c69271019e3cdc4c7c09114c1263613d87ba9317193435b49899d9e177c653804d1ef6081c0158fed2ca249ac5ad879b1d561f9c5f4897fa1923fea4bacf37052625c617d8fe492cf081c353863f1ff606d448fc27b0f1921062ef8207123d20f676785df194e3dec103802b0d523fec4078fed2ca22fa441e88410f921e640e9926b048a3aac4afd6071b0d0bf617e851680670e640198de292b73dec01b812d2abe3cdc4ad8a6092bb00dc0969434882f105c45b495b9ef601040488123019e09cc79b82911dfe13e424e493d9ff23fcc7c68fed1b321ae249cc2971ff6249e14a82911b0e3bfc10e8ffe8827009c3d08799082602c2458c027105a4a4c93540038f3202c40018064811b3dec6a48ff3022222c412293eb172a3fd435b808d249a022c6c348b1926617744588ff4924b0f1443885e32b46099446487f11266249c08188491fe6023c6c389251e6d24de7828209123f1f3c3f3891e926700c40888419170a02ea493c0312d560e62492c3f12b563fd4b0e8ffa9243085441f891f97d2246e3548ffa91ff0f14653810d11923fe41c783f711f63cdc31f8f3091f70a4477f82950c16087c46cd0931b0d23260188265083e568c83f80ba918f35247bd810d00623b3c764820703a62d6c3e6800328412306093808690e700c42c888730f3e41f44588ff50bba0f1c1cc48b18d4e0b5434d48939d9e074c78281ef040a07c47fa8fcb1dfe17ac305864305ee1c8489a48738222164405d48619ff2178c7bd8265006201542cd84bf10c2361c85287a30f224dd47fd869d2672532a430c03b00a24e6411580868cc704c47314645843a50720c7cd49004e3dec0868ecf1d92081c2f4818f017516f67f98027021a09942f1841f01761e7c3d1907d0f22582c9ba8ff509e71aac7fd4413800645521ddc215052e3cdc32983cb0bba2fa441e88410f921e6478296311d9e361c13a90b2811b0f1c046413581764204a19408d88321774a06405589e616f4500808d1ef6015409a8083139a0eec32e8ecf041207c47fa8eff0c4e2fe21ddc4bb1fe63fe4abb841727763fb209ac4f300aa12ec7bd808d0b7a22c44598ca7026a104c31f932f0d6e0ec42fa8043115619341dc83bb0baa41748518abd0d1a09eca5982c90691104e4e6865d040e3b3a09acca709e6015425d8ff31ef602342de8a011ff251a4abb8417139a3fb4103804307ce0f6cb208ece80ab02342de88b1140222cc27989f9082604b408f80371fe652bc09a86630c8a3fb41e38ff50bd61a9c82e88371d320154b54827b235e0b2499546639fe63fe435c84170cc5203e2fa92868827329c279808d0b7a27e42098705879a0f247fa86639b323fb224ac29508bf361c20dc1211cc5104e3488ff2811b16f450084f31a92117c0468083139a3dec25d8ff308323fb49dd8ff504121f4c767408d88be35242de8a0109e603fc25d8137011a277443993ea811b3fcc20e8ff91ef6329c0138c2b185e09143408a19011a104c13a8f37052e0a447fd919320d23bfa209cf7b194e3b3c10389cd0c7e1adc119919320d1023620d8413083a0f1445888b308ae492c24a8a1b101e1ccc269879d10c602c4046854688bf35242de845f1ef61c1433189dc8e0b13cc2de8a010b223fcc0938d871ef6223c35482a31ff5164620e84191ff25c8c7f6445f8b7a27e46a48ca708be27747bd8ec904ca421c7fc8fed2ca20f247fa86ad1fe5117e6a48ca70b7a27e450084f31ef6223c3308681143215dc2c8847d09521ab43548a091fea3fec20083b507960a8c430845e8b2316f45008d4909e6223c33e8ca71ef627e445888b31fe604dc2c88419295e03b47f68705137e421c8fa8a1b1d9e0d8c1038fe5139a0d94b41487381364dca42cd2db051d16f627984bd0b7920660958e628d2304bc73145bdad9e13ce7bd84f30b7a1a446a48819273a00dc6c380cd047a5bda40cc6911a923dec279894f09623fcc5008ca7020e361c048939f019a3fb4003803f00823b3c10389cd103227e425080f690330e44507852d2aa51a467bd84f3129e12c47f98a01021a040c6538d8700a21a4443884a11ff256643ddc6a90d37127479b46919ef613cc4a781031b0e398c0868ca7140212c47f985bd111e1aa47fd878d0b4b3f64297c2a11fc913ce7bd852f09e603446a485a51286198e9f58ec904ca00ec6ed8ff88b4b3dec2588ff31cc61694252917f0d2113ce2978f7b0cc625242799167096e15f47f9869b1a924e7440c96f88d3721c420c8ff9253e3fb2279c52f1ef61eec6a4939d112613cc34d47bb90e6198e2978f7b09623fcc25b84a50f7635249ce80371b0e0334279823d1cc654ec0aa8fed12ea198c06d89fd140e0e444fb47bb9ef612c47f984a50a5e02940818d8700a2) (q (ReplayFast.packedGroup 6 0x582c7f6842b086e125477f81238532048a24ac46b205e361a235c6110cb211ac8c986a4831f50cc14e961d0bc6178477f8ff51fda3ff410f804929d5033e7fc80551ef6033c122948121923fec9008fed0bc6329c0018411031e3fd410a96512c1646b45f4418fa882087c3dc40cf819e063c35a86b900aa12547bd418f9ef6033c02a82731e6e1ad435c8a6100aa263c7bd40cf9ff201546538f7b0006104421d8fed0bc6063c0678ff5042a5944975960a819f3dec7fc80cf1ff61256a20821f1dfe117e864841385223cda1f3c37d0009063e001843b1fda178c02a8ca7082209cc79b8649031e3fd484f960a831f01541398f370006031c7bd8ca7019e3fec0c783e703de478a1f3c0551ef6250410f898c831f3dec02a8ca7020e263c6c340cf88763fb42f184112866211c83e829d2c163bfc7fa860b043e51041398f37052a236202acca71ef6000c2088ecf005601540678d491d92063c0868fed0176110c218879f0f963c147fa85e7052e3cdc6168c310542048e19c8fe4819f3dec76782070056104422084471fe63fb42f483c9116e0e641228eab0fe61e6c935895e80ab329c7bd8ecf040e00ac00184111ff2097c45487cd0f4201549c78d4880ab3dec7fc8ecf0bca097c653802b040e0154058cff30226212a02ac055194d02364c68f3680ab000c2088f7b1ff23b3c2f2825f0056081c45487cf0f221f343f8843b1fda582c7fa86ab0cd2191c7fd40038006125402a8f7b016217dc01d812307ce3fcc25880cf08260f140468fed07ba117c0ef80831286252468884810d6e3c4c4a5445f8162000c24a8f7b04ea24e479b4413819e35241f38ff302463fd40588003210e16447f683c713e90f9e00180b1007612542fb8f7b08261aa40ef83e71ff5104e058849508263dea210c1df07cf08743dc412381623dec0018495172a4eec12282811fda35242de8ff3011a0f1443940b19ef6000c24a8c2d18623b3c0588ff3019e352476481231fda0e249dd85f5253e5c8c7fa8529078a0f742ef8f0504124d9c3e78ffb0fce193494e861f1dfe17fc0e485d50e0e145a091cecf005e12c424a85e9083224cc05d83c50f3e1f2c44940cf9ef6000c9ce8d87092a4c14b7b40b19d9e3dec0018495019e352405883c507e23fd42ef893681633b3c0018495019e35240178ec91ef65c8c7f688930f9a1aa43d08ffb214a361c14b804d9e6e16947314003994e125402a8f7b000601346a484211fe6117c3318ff507ee08541c492a30a5244541fd83b901620f9c09186531a2102c622f83c5021a009c24a80b10f3e1c163cb80008cc710847f98f7b0cc6329c001804d1a92117c47f870b1fd9198e0018f7b092a09d479b82970bcf1a9c7fd445fa10e3fb420c83c913e910866538f7b000601346a485bd1fea125421086a91ff60eec9008fec88431254209c2750f7502c612282750162023c79b43e78bee071c750868c8247276424089da809b3dec00192211e6e1254140804124722982001cf7b194e30b46188ecf040e108407f804d078a000c7f981231a923b2446384131fda1f3478294051fea179c1f383db1ffa1cbc6f1965305ca3f2c17c85168247329c210804d00060f147678f7b08be3fd41fb8043024609149028eaa8247081c01581232045117e7bd84951532259c76741238f9a1e6422f4003878a03fc7bd8ecf040e00ac24a81231a923b244638fed07c63fd42ef8f0512421f343cf800282473dec76782070056048c6c3926b0f2a1e6c3e487e70d5a3fd42ef902317d209144bf8eaa809b1084653804d1fe6198c7648d4901fe3dec76782070faa104c38247d581fe081c0158055091602ec3d087058fc20b0a331c04d1fe6329c7bd8ecf040e125438289c90cc608cc11c930512e9198e0268ff3194e1c147bd84950d4e3fec54c8495123e275a026c421194e3dec767802b092a01346a48ec90b7a3fd440c8f048b7b1ab424a404d81fe329c7bd8ecf040e203c0918fed1b0e01343568ff52ca226241228b5a8843329c7bd8ecf040e12542de8d491d9204344a1894108420f144638fed0cc63fcc20987cd1e0a18fc7fa4663878a0f8c331442180aa25242b584950cc2251c24585211fe6167441386ad0d021ffc8838ff512a60f2c21045bd9d9e3dec653849500aa034412285bd078a1f547f984b1129212044a583b712ce53923eacecf1ef61ab4331cff51082408a2decf7b194e12542de8ff309621c144a345bd8d5a20f47fa4495892a35247fc8f7b04ca16f47f9841d13b21ae414792db0cc51a4614d8d868cc712546a48ff91ef609942de8ff3083a276414786b90be21ad434880ff194e04dc013952101763bfc3cf81fb20fa272c7c681d50c7e0eb47f645bd8d2216f43318ca68b7b11f434880ff092a35247fc8f7b04ca206c2de83c511923fb41f18ff5042a1f544588d868b7b12546a48ff90b7a200a40dcd49004e3fe47bd82651d9e081c4d188198f9a1e844168d870fab04a473146919ef612546a48ff90d223fcc258841d12911a463488ca71ef612546a48ff90faa0a3ca018fed124a21823eac691194e12546a48ff91ef6099402a859b12862764081841f10e2361c7f684bf27764e62348c4951a923fe47bd8265004e043440d894912863fcc20f888f05163fb41e283e31fea176410a935111623bfc2508d8700ae) (ReplayFast.packedGroup 6 0x33e7bd80351fea07f47fc85d90c061ae465380cf03ca03fcabb84b5210e3fb4b2887a083cb00d47fa86b90c063dec0fe80cf194e013c7fc83bb1a92043413282c30fbe1e2c0f243bb80823dec14d8d870f924772067cca71ff217647bd8ecf04be00ac81181b510961f3c14781070fce361c30f8eef2ca100d67bd8ff90f7200d465380cf0536361c7fc8f7b0f761aac7f986051c323fb496d81b51ff23b3c1478417078a5292067cff91ef61eec0da86b507e20a6c6c380cf294a00ec14740358f7606d4027829d1ff61aac7f9811305861f7c3e587811d9e0eec01a8d490f9309cc20947bb848a099412f8d4928823b3a3dcc6ff1ef5117e22f970e8f4700eca7547a1805a4d423cfc24501951e6e4c2806115d11dce2a787728f33153c94047958aa24ada3c9d1010abe55a2137c66504dd1c2e21990aa8d8b1b147f483cd19411b161e383c9194919ae3318eb3059e36c2331c2cd05ca373a322c4c32a51183629392368bcf15fc81e45bd9a4a03322d9d7691a3916960848d7e8b23058c28b44f3a10e43a422a44218db2433a1cec421073912c64e382bf128912562cc851688e31834352445f88be35e41488d7488bf0a547724421822604346a143bb8c0a17c43214135826a328c0858c56873b313c0888cac87330e64627810318ad0e66083810d1979063e2f290790f01059e1e283ac826b044c0838d84817304841c240b781fe03ca059c1cb20b9022e083884a809b19a4840808f04b202e201ac3c520fa1e5cad191551fda0f8c7f940038fde0e62000cf7b0006022c01a8001009a17dc01d8275249a02ca026c9271e6d000e01a8aef1d9e3dec09a8ff5041201347f980350006104405b4135806a1a9c04540bba146426a045c03500023dec7fd808b048a2bbc01d85f70841022e026808b026a1ada045c04d1fe600d47bd800308223b3c0458ff5041202de05d8d49088e447c7f6408b9ef6022c6c3818f2995022e7bd8ffb0f72022c000404d806a013448d40b383be361c10e94ca809b00d402685f7000200ec7bd82971e6e09d4210404d806a000c2208d4908723fb40188f7b08223b3c76485e9009a1e7c3e5907d27c6224a026c04d1ff600d400184411d92352421c8fed006200047bd8411214a02e46c3808f2b563cda026c035000611047648ecf1a9210e47f6803100023dec20880b31fea013478240b3806a000c2208ec91a9210e47f6803100023dec20883f1112601363e687a1214a02e46c3808f0099022e1128da0806b059c35c8f7b006a00040458ffb0c8a02cc77f408b9ff2000c000803502ce00cc6a4839d1ef609947fa84112c3a21243d087b90076000c2088053043a033c0438d8701fe022c05b439d80023dec492886c8067104421d80331ef6191477f82911e6e0dfe13990c880673fb47fa8f7b1ff61ee4096803b1ff23dec029821d010e0f14019824511ba5202019c5d924ae587410988471f9641f40ad803282cf00d409ad2db0001033e02888c08177044401791411e0900d605d80350d7102ee7fc8f7b006a3fcc767825f0bca00040018411019e3524147844f022200bc9f980bb026a160c3d18ffb08a21e4420386690c9241dc79b40cf9ef600d4000800324da3b3c0c78eff053a3fec14d8d870826493400180c70cb202540e58f7b03e200046168c3100a211c477480891f9608b40b3889f294a145c01193e102b61b149aa408985323f9419b837e806b3fe47bd8ecf04be000c20880351a920a3c01780cf1dfe063c7fa82091e0a501c3e686470c921e847fd8f370172022483b40cf805e3dec12f85e50002000c20881f111521f343e787a10f220a44067418fae6e0002067d0a52866214c79b40359ff23dec767825f0bca0004001841108763fb401a80cf1fea0824454839d0f9e132c3c887e70b6a19ac30e874b0e1e1b34a3040cf9d9e00d47fc8f7b04be179402a8eff03e222a43e7879128663fec059c41300cb56ac348405580a608944ae40019ef6000c2088ca700aa033c0008245031e3fcc08980651a92344432983bb1fea08541e680b32166361a059c027011658c494980b28777329c0018f7b00aa033c0008245031e3fcc0328d1107763bfc22cc29d1ff6493434843bb8ca617dc10f8eba80cb044c20884470cba3fb40f783c900ca41147fa4065805a07bc10f8eff009e01943c987950fa21fb42d98398831f09140018411087211047f68d491a2200b4086818f1ff649346c3808b01661e7c83e960b0d4e3fd20c7c0030882352421c8fed07763fd4b2187b88003033c02a8ca71ef6000c208818f1fe6044c22f8d49004e02ec3cf879708b23fd410a83cd00011166067800300aa3dec653818f08be1a9c7bd8ffb0f1a3fec7bd8ca71fe6044c13a96071b0e04dc989845912d9117e653818f1fe6000c22382810cba3fb41e4845f07ee275a22fc21f1dfe0a7422f8ffa831f000c208843908823fb46a4802d021a02ec3cf907d2c163fd40c78eff053a13ca0c7c21f11f63cc479b40cf80aa329c7bd800308223fe40678d49004e099408680bb0f3e1e8c41f907d0f2e1e4424a8f37031e3fcc22785b509623fd42ec8215283112c66a48265004e000c208810d01761e8c3c8879f0f1616d42588eff03f6506a258c21f0fa51256132864911f64d147fa418f882209940c78ffb185a30c43558ff5042a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x279c4f889eb0ae246ac05c45b3a73a33c2161c5330b360d3401289f113d600ac161830f0b651e2eb78880c8e0b00944f746ff8e060c6c18346c59b26040c7d0469b804a27ca348c59b0ae70d3401243698ae60da22dad1050b2116ce04289c68b4b2a5c227452f952203ac51244f99d6e39241788df489e7319471e820f1be51276b52898288d7410c2b24459aab647bc3479226883b0c6c0b7441b85920d2a161c02513d600ac161830d25b90e062b887f686d315dc25342c38a3e1b342b995268537042c0888c488253043c65d40b993ce419c4f2408b8ae654c2027c98315ce12345794035947a1a54523402b8ae61b3428f8a748003000401a808b1b0e0e047ff8ffb1ef6368435b8129005602e4297402b8f1a3dea000cf7b194e00041618ffb005603fc08681131a923fcc220891f01a100ae1618ffb053607bc7bd8ca70002013c0158ff485870a6c0f78f7b006a329c00086a90d4e3fcc7fa83112386044c1e68239070a106c1b48d1105861c143ef429b9b0e022e7bd829f011500ae14b8f372c0e106c122802b1d9d013e01a8223257d00d677f8f7b006a3bfc6538f7b08d63fd40fd804f00021aa47f98113079a0a6c6c3845905860a443ef8f370f2e4c1420e446b80021a9c01a4459848a493475593171a2110768aa8d4887030e1417d838087cf1b141f3441b84ea581a02acaf100aa122c2408ae0873700b41cd4417823e597a1f3cfef19460f2c7f3402b8bbe00ac425439d87160e34ab141358ca604d21cccbd9180a09745bb41358e7e05fa091c73f2d4d033e6688d41099a351a05ac1f903fa3f1a032c39d192634740878f7280ab2b9423f8afa8067123c544400180663fe400080551ef601940f7821f043a086c65380b506fe3524132810d05861f7c3ee87970f3a048c6c380cf000a0d941f3412388d61ae2067c0271ef604347fc82652c62588c1e285b2816b01540198065043e1ac2032c033000201540328365024501967bd80650c223ffc99c8d8706fe329c1cc813512ca084414f89711f9501967bd8ffb0d6236841518d8680ab015403283652385022e1b28fe480cb01547678ff91ef6097c0008033000a0a3c05a81ef1ff23dec12f85e500ca1ae42358d870116025401b812d019a464c06740b59d9e3fe47bd825f000a0a3c0198ffb05420a8c7f28d8706d2398a02acecf1ff23dec12f85e5006602d47fd8055082e06d414782a105463f946c3836905f60e12045c08b194d105e02a8ecf1ef608141898fca80ab3b3c7fc85e51ef6097c05a800500aa0a3a05ac6111ffe361c5fc8ca7040e022e015808a80ab3fe47bd825f0bca02d435886b51b4237c402a8d871fda329c08394de816b3dec1038209082d000679b8ff90066116420d81ef0002087410d8f7b2902329c1c2837d0b4a361c0d083691a92023c0868027052e0b0c7fd87dd0f3a02d420e8ff3025246021b4c12106d1000620d845900663b3c000849d04424afa000c0011e6e07bc7fc82530bca3dec3248223044a0e141be8ca7005616940c7884b1b0e02ac07f83691a911276188823880cb07bc11286ab00ca329a22ccf370066106c22c821f290200142d2828b1b0e127427c86b888b33fe479b8ecf04a60a1c002441b9e6e00cc7bd841b1ffe298220dc69b1ef5105e7fa942d194d0fc635f94c686d3015c0d0950e826b3ffc8c981370952503a091c31306f9033e24d940e81730684ac740b1826a033c649408d8c2258a2044c5b90b7650e40f64063800e5cb2019c03303de3fe477f80631ef602340588d4901723fd42ec829b1b0e02241f8812281733fe47bd8d4904ca07bc14d8d87011208ac1148ca706fa0a740868ffb0c0a19641b486a50c7e1aac1618ff309e61f7c7f6907d0792568a044cf7b051e0222058cf7b1dfe02e414d8d8708363dec77f80b1046502e605c8ff88827091412140b99ef607bc14d8d8701723b3c20b8ca7045a415205cc1e5045202e2046c08d1ef5018e77f8ff9006607bc0318ff50bb23dec2098d4904ca0a6c0028d87051e0a2c2da8123986230b4653810d004e4d441e29651079a11548438ff30b0610ac09144139ef63bfc22c86ff082609cc48986908dff11640318033169208c22dac6b92b561ac222cc0631ef63bfc0198233082609cc22c45b38822223a2d2d6f71ef5106e1398089a49a00d2031cff9006607bc7bd80891a920994002828f0456329c08680630fbe0b0a031cf7b1dfe3fe40448d4904ca00cc0f78005051e08ac6538027021a013c3cb8062811300cc7bd8eff0536361c044841308360792209c4131ef502267fc8eff1ef607bc767825f000a0a1c20b8ca7045a02247e544178bca097c015829d10963fec08986ab1fe50fc6113905487770e642d941e5812a09cc96840cf8b4a3dca019c0331dfd02c614c829b1fca361c1b38ee880cb00ac0584035853a3fea019cf7b1ff200cc38780351fea1ae435886030bb207f414d861d1b0e20ec3e880652b56104a032cf7b03fa180ca0d8ca6806b3dec7fc863b0f761bfc0da8035194e21647bd94a50d2100d631d86ff0f760a747fd86ab1fe6044c16187df0fba1f2c3c5907d10461e047c68ecf1fda421c20885b5283500ce7bd8ff9006a3fd435c86b103fa033c0f280331a9209940da8065051500ce019895a83cb3dec0fe8ff91d9e097c0da8065050d) (ReplayFast.packedGroup 6 0x52603587850ade05243ac897d12f2052c9f788270c46248498e41498a7206aca5a96d32daa5c94a2f816b064a0cdc005811f28dd000e3c28599044a249c0018b15162605ecac6882721ba0524261852d06a621bc81c882d0e620dbc0a3912d15ed05263c28003162a089458994991611000e00189270f0a08940a48b1102f61e14ba0883310522084412911d0ade215c57f86f50a4624248a88af512461de453392e50a8a5b8492441498006249c11289c50f0a15bc42b8afd120a14b48f7973901e203bc01183a715e6022e1a9882c800708944938785108e000c58892d9160d000e1e280ff0f0a15bc2cd858b0e66245437a958d247e20944138361223a441c45f925301ae24cc919935b0d9a022c0a481810ea2208c20a85e3000524563c289151609211e11289270f0a15bc3ea87b3104e188c08a8b1123462c1a08ac56f0b361e143ea87b310621eb44148821104e441c412911d01fe162c399892d0dea48fc9298361117e035c499923326b6022c3668823030606043898847082a41f4b05922f022924ce230922f124524b63c287d524f22c12493c785124a1e14112915d130627144c24925a2ba261a416c56f20550896112882c92431b2c1b79158844b03fc3c282249237215c57c482d8f0a20b40bb8986905b1e1442c882d12363cbc3ac891f8a7216648f7831b0e060dbcb9c80f101de0c2401187b9029e5b3248dc7850a363cbc93c8984905b1e1442c891b14f206ac4c2897d0eb21ccc34a88cd12f616640bd85831d0e20b429c831b06de269248dc78514f206ac50a8984922b146c93c48ff80c2414a42bc0dd2e21089629c870f0b32215c18d8703226e47141b783090bda52843dc8225125a584c952905d09be4c5247dd6ed28a2459240cc537100212b42c1839f22522064226957d276a51f208ec2bf023921769d58f7890af516c48242b7892239ca0bcd1cd02f2051c040870f0356439c9b291292eca234c30c86cb2a460014862956b10ba0ada0bcd1cd029a02048bb8c7703564f940bc891505f6215a457d39b051d215e01190a9115d05de0d581790b32215ca2d817691b34efc72548c9800e004c07a48c7a62e547c3b548c38e0247aa460cc751c8a043467848b783ae1752458c34f13fd22a6261952a8ef302ac412911d0ade412c3bc85452dc1227e29584212e6a59e2449c7b90611223e34e86991ead21ce5708af924462bb2436c3b710da4912438c63b2aed21b629a90ee8f271a04063879290c32bf4a628af290b35dac44347119aae34f43888d5e90a7375c7e54849a2a20db2411c3552b1a20a44108827220e148c2b7858b0d9a4d6c3a8871303021054b0e45718a5a15c240cc38d104520066c688188e930994400439d873a4de2306c57d0c19198e16f86628cbf1d2432f48418a6e56ea233c55308cd20fe1b68a3e8dfb0c6c4a644218dfa108241ec02b1559203e223880e9077230c5f9482d8a1e48ea411c3a72dfd206e2b592a090330e9cb9941779ee205da40bc20326a11a1e3a4868690070b9c6dd4801999233ca3fbc4111cd11fce38089908fdf144455447ed9a2a2ffa3f4c987091e2bda3bcc825104e447486e96e90ef1026604c81a48fc35884b4a93c084a3094467a968e8fbf218c568886a8fbb15448cb47db957e290a3ebcdc71f0e13347cc47d58a3650923e8c4cd1c711f2e0e681cb24c11f260e592c10d091eee2b68b1c8f73130c29595728f4312442478ade8f3b084c0fc8e148f2f09747024029805239f23c6c29f05563c7a3c5c24b1ea11c1669e8f6f04ca3f7a28ec51d22f51a4690a81b48c0f38741488e448057464c0154069a4221ff2015c02b209a06ec0344381902e150c400413f89720012034c69108a601a205cc51d070101a6015813f293612948e580b913ca27a42b3806913d5159e36f96b8827f02e4015834d0ace254c4aa86071296129424f920312f204fc3ac460792a61cccba3860708fa12dc4bc83b50e0a5adc4ac4069a38a44dc30c86cb00d11c164bc903306c22782303d2030c0e1a6e18d91e48c0f1d644bc847f0722401c8a691c48acf02e4015834d13e227cc2b384a5093e480c4f2813f13d5159e4f88577069a27a42418567096e279430389b5145620248838a6321a5181e4f887332e8e40cc1b087d68acf484ca4687e90c0e1f6a24fc4a52bae14c48f2863b02c244521ebc4a5291904fe2bb813e8587316c62840b9ae8e279a015c691017200ac2298950827f0e4428e86d32356133a015c13f06b204fc89f813f01720db422989550056254a09fc0b908a6251205cc0b9227e04fc3a580b903760db43749608827f0b0c05c9747069a0f5c1b693d303762cd4766813f0f0a29ba09fc0ab237205d409f8b3d093e2c8a1ebc359143900ae366965d0ace06ec1a6802b21a60c34431911d243e0d841c142c3817206ec1b693d326c102e62cd834d0e0a02e42cd834d0d3502e605c83d7058515c60aa905087af166c1a680252e8e279c1ad8005015a14cc7b585930b021cfc74a91c70fd249a423e80ff2396552c4f28aa513d2181c3b18a2b2c421e2a161c0b90b360d3401289eb0da20d6c4f5974713ce03fc00280d1015a357c8e583d713c902e6ba3834d0172480c94b859b004a279c4f887e90aee1b3c8698863235212dc4f28a2b094a27a205cd747069a0b0c2cd94b7004a)) (q (ReplayFast.packedGroup 6 0x1761b6814b062606dc1b2836d00ba5d44816405d86da000c02e8ea72d5e29ea02ec05d06b22c9208ed6bf0f4605a202ec3210a7206dc89395c12d3a1c0c8f88143060e1fcc0f64003829255b4001401fa35e197c45b40038f0a007c02e811d02923cbc0bd852d09861664486890b1626000c8a888330e7e5a9c57b87e9104e102409f86e30db65db20a4c56f029205e40c084890b4220948d48459044a060408e81792bca1d140bd84c30f0a16642a083ff080215942c1886f15e908962b78149030212242d0882523521e142cd80ff02f222b406b811d2bca1d143e5817b0a5a130c02e85991622022c579858310321594b798ae683031e142cd814901fe05e4456811d2bca1f2c29684c300ba166457f808b15da556ca368819212105e60a480ff02f60474296805d003e1e142cc890b1626000c58088330b0a1cfcb538489104a209c1ff91a90ffe4ff4575881915ee028405596dd071e13940a3836f0eae0d341a34149823a14b4261805d003e1e142cd89252bca454c4568985130625f406b958d10de20942a091a92ab65bf4a36411d823a431402e801f0f0a2c4c96c8b08823b000cab68003029220cc41291a90f0a047496c846115f2123c2008458829301743c28b05142a2c4208ec00322a601740c04003803e1e14485800280bb007c3c2805d2d02243448580030e7e1c94584814b10562bdc394919d29e62baa08ac8a9077e0ff202ec01f0f0a017486a892480bb5a040a4401f8f0a16642b7817b00ba14dc00f811501fe047439f88c50b0a432cb5383ff02f20894b0d848f01562094413813f21ba1ffc36f8423071e13940a387f90f7a0d342a294490816447405088612d220d1a112c17b00ba007c08a80ff023a05e486588c50f0a15bc477885708162bb20bcc73f100249941ad9448823b045407f801f00ba1dd43c280030036003408e88ef019a123c05584690942355208ec1c70392467c8949523269218ec0ad8155010a37dc4694115803e01743c28225118a432c08a8411023a220c39289830a4605e44be840ba9c6128492d4179a74a120434a8898822b04540bc811d12f505e639f817b1002220ca248903069a148c0bc42258eea05263c2892722ba220a08ec5852b6a130c0d58081296220ea08ac5852b6a130c8d994ff029a20ec4bd401f80ba007c08e8149076e045423084a1180e02ac24780ff0a6e16648f7836f01ae599c4918b7f1a96558414c90931a09045611281151056007a112d02d104e188c02e811d0f0a476c2364149803e1e142b7891b022a047400f87850ade215c4158aec822b1dd43c28003022a23da08ec01f082211848168827022a161c86e87852cee00140a588b0822b146c3ba8785000649e4483401f80ba1dd43c28149001a007c4418151239901760bd87850b3215bc20a8495022a130c296811d0f42168441387ff0b161cfc46285852d4e0ffc204840b093a02ac11284230dc61b6c1c784e5028e05340a787f9069a51242ea802327460ef4309921b0ae2017224ec1150b1616144628775082a125408e87850f4212742b785a110522084477872515e61bd463e8a890a5a29e48f79739062e15c4b3f93a28b171dd420a8495022a04743c2852d0006241c477882d069a0dbc9c5449d8ade1e143d085a1104e14b4261817b0b3223b44758adf000602ac112873f0dc61b6cb5384092ed90476261817b0eea100c4548583292e1d1c00181cd03923dc453c836f27b20c0a08ad1ef0f0a105424e87a1092a04542b787d50f6620c43d688291042209c31180d7108e04742c5937b1246178c58286f50ef2299c94783cb21ae0b8c389458b894e11b68d18af2823b1e142c5868106b6197c99e8c830d9611b425388f9023a208c546484781ae1e143d0856f0faa1ecc413862315c623b44758adf0b16248c340865f057e2a1c41191a315cd208e19194848bc7052c911449d882a125408a873f01fe05ec2c384032336143497687710cfe126c1ad9273181e11d208ac7850eea000c4838f710229125620a856f092a215c2cc849d082a03fc3c2885d08d21cfc2c2852d25aa166c25f817b2d4e0ffc2b785a11052208441387ff00d62b844798aed0a421c94055813f08462bf467486cb0dea15c495c8712892b10542b78857082a1e1407f885d08d212748f7878511e605ec39f85992d4e10142c2852d098601ac07f80d70fde12542c590cd0dc61b6c81a458b8ade00146a78ad2893b105424e856f10ad12763c2856f082a246c24e814b10e5127620a84690cfe1cfc3c280ff10ba44f4365846d82964832234c56f0eea1e14001885711e510563ba8785082a3cbc42c8883000605248f7856f0f0a3cbc4bc852102f6220c8a8897b09161674413873f0b325a9c2c2852d098611b42348517027e1b8c92d413f8b0a0894b25813e882b1e142b7841511e623ac441848527de5b4c41280d711c1105620a806b0eea1e142b781490e4a45744c1897924ba25f220ac7750f0a249c47988eb1106241c24283b52daa5b4c399836101ae4892112c52d22da4a240a3838f24cd05260a4915d03031e143ac849d14f50526001878502923cbc42c87590296060429c91ef06361c0c1b7830901e2213436590b728561caa0c0c14b1e5e1e144bc92231e5e1e144bd8587029614e418d884d0d9645220a4d1db02924584a3981772eb5) (q (ReplayFast.packedGroup 6 0xd5c188947f158a5af4b9c84c329061e9c0b981550472574431a81e720ba1754851802304821034a1d856482db01740448153069a14b41898357119e05b41888313000601741b287a7028e05549818a2915422c5a188c3570a92153c2c1947d015e09443f08d011a7a0cb497d82cd1b5105b61ab8153062605b406880af19e10c1666f8ce504b6336a0b9c52d1229054e18983650e060c2429683572cda4714b21943b0609022699f878506ae1d2c044817902a626cc4a18173030b464c4f1417381121c220a9c1850626288c044836d0e9605e48168173104e1ba43698623220e21349418147071e553c18883510da615b40a98dc50cc209944228f3503ca351a188d02d104e188c9419107104a146c1a693a90f7625544e189fb0c3647f42488a0d093640520c2c313144602241b6874b02f240b44138623220e05cc37486d3109a4a0c0a3838f0da615b40c2873327521d44134826d04c6095c6938ead03ca3c720c2ca1f12aa274c18782c11ed905ce044874b2d31022e39988cc811306144278365030a0c44b5e8315144602243c28357011626cc4f181731285022e0c28311062a288c044878506ca0d5cb5e8ac506a614b43a5808b27060cf4235418586ae5d9c0c246fd9c660854634408b811627144b9882d158511ae0a386fd21ba209cac68ab8830b0c4c1b2808906ae06d418a84c30e9614b4562893b260605543d385492c2a1b9c2f6961f268d02263c2808882a7573c3a986cf143d02260a9835708d648040c2836501120c4451183150e9614b4ae08219158a15242a794c728fa219427494f103c6055431a87e90d721ac48c082c288d706141b2808906225af4511831509861d2c1ab852d2b822b14a3f8153238611ac3f080d100c6543c3f48583074e51649c190a302aa454411c88bf0c6a2e84a5447f9a40212d4acd86b90c6a40c2203c4c30b060314ac0418586aa0224188836514460c543a583570a5a5704562818504324804a63858309d2051ca8890250c6a1ae423e84070ead06160a9836501120c44a3f8ac50a5a57041aa96bd14460c54261874b06ae470c23587e1014a0344031950f0b060e9ca2c93832146051c0aa9151030a08e486e8635104e52a44198ba114be1fe2235cac50e96246c9c380d1031209420a9c36501120c441c140898626054c044437d84b23c7a044c365062a0d5c2968089119e0d5c068837d0fc2094497d8189865a36aa044c08906ca0c545628189062a1d2c2c187a702aa5af419e889914460d5c235834d2606273c490c9d311e7148c36788f2880f481c4e289948113101c1ab852d119e0d94068874b06fa1f84128832d0ca60c0c044868c880f0d5418a83652d7a1d2c5628407067b516419e44078b060d943d38147158a0e9c44c835708d6246c3f080a501961d5c203847d214e44bc225491b958a516429696bd165a4e1c38688e12cda0c142238bdc88d70e9c23587a999f642fc746446ba8b214b4b5e84c3165a4e1c38686f711c20c24a43844716e506263a5816d8b060d94b5e84c306ae14b40c494bf28b22b140b6833d8f524e1c894416d86ca2b140b8816d2d7a0d5ca18910b1ba6144c386830324c62cb4aa0833f067a11aa37ed2cd207221bc51945ad85ce3a02182c3052cda0cc4a3e8250862b4cfc1ab891b0e060c54867852b0b5a4f44b9a83650df9246e1a881b681172b1c04589768dfb1c0c18481b50302424c4ab8b52836f0c541b28703219e0d5c29585ad27a25cd437e83091f9a06dc0c081ed18622f9c031832d286d0f7e2cc852b02f60f7a48ac14f2ab923ce39987ba91df0d4c87c48c985223bea00bc017119123862c1971c91871b6436446638ade491a170cdcd0cc60b841658dac915b230c45a88ac9187161c34594d7115922fe06c80dd137522de2c29306916b006c00680cd2a0d22c60a587bc915b47449c248a983ae075484648998a5a1f4c9ca94eb2e39224e28f86d102964fc2439c5852ced2186180957290b314ac2d642c3aaca0b0c083810d1989212677d8c8504163a2a423d54d28ce2cfa384c70906d91c062e2862d0e0225ba41dcb410e5920ae1708dec903341748518023068a0b24518480180e205c23fcc9af157e25823f4c93f12aa267c4a847cb8a6a230a3d0d07106c65d14ae2477983e631fa0b9c56d06c6572c27d92df283e48fc5058825140605cc45a902d10911caea39816e8e530c3c98747258402382a279c50902e111b60f78e451c3a577c0fd87a318e90896279822518be085470044699b2e07f46d141ad88da11a4b2b81ac8b17166c1ff449d86c63e0224accb51956133462e446d88d231fc0f88c8488d3326cb2b8eae88b310e45294423a2de49da20acd5b0e9e357a205c2b11c150ffe1a9802487fb2a6c00189ce827f007409f43b383fa318209fc0110012006409f422589e608241038c6e83031c0c449413fa71653ba02ec36d0a3615bc02e87b3104e188c0bc813f044a0604b0191a30a3615bc3d9882509f620ac59b422586da146c2b7805d0f66209c3118179027e580c8d180031056295a0c0d15f02f3000c1b6805d02965a640bc91930296146c2b787b3109a209427d83b282f35abc42641498a721caa02ec36d00ba04fc0a4817925b23fc41a7836506265a344b9417980064b644b04149827e01741b689ad14f504fe1b6814b2981) (ReplayFast.packedGroup 6 0x3c2e6801d01960dea3abc743116600044524743aec201aa384cf1f1f3e0ab47c046c58d8a357a1b3c70906ae00742e683590e7e0d9a384c70912522402384c00311491abe5948373163d0dee121837a86cf090c1b3961886f701ac1c6838b06f51a4648688a51212000c55f88bc88f709a4757437b973a47cc23d86a906f506d634681b486f70d5c002800f0b7e078c612415382a60dea30dc5bf06ae17343468005001e078c3f0453b893611320dac5cd003a090c0da428b8a7205ba12ac25505160012205c06b07120e34b7143e987d2520478f82571f350f561ea8e4d05ae39521eac2cb05a239821c2c06b0b2a516a15ccd65081638da146ce0f1c1a0b346f741b7888247820dac28d1d2600120c2d6551c0d00160db82b9036a00144cd83d507fe061215cc00521e206d60c281b7036a0f548c983fe836b00148af81b70e9620d456a8ad90dea061400283650572186c24c92e703690ae60db874b106a2c6c2c288e311ca001405d91cf1e6506f615f82b8830b001429d81851d4e0f5401591d5037a225497f861b12d6277c1c289d90d9a0c3418e86908a7700044ee41858eae1e9c4ef86af12d614ec4f186f50e1220d401581850e8600141c88a7f061a0e123d3c6af2bae06123a1cab313b114ee2d38185830a276c4a186950e86277429d87a68e87250c3a184870d5e25aa3ddd5670f5740dc3bf4743906a1ccc3d5896b035e26ccb5b84ff0e851eae1da96b70f4f5d344d94757836e2772384c7ab0c351abe0dd80048c370db400243e9a90209241318f5087bb0f741f485168b8f0c3c54744e391fa127600188a288d7016c17e440f83964c021e0c2df1cad091e5e6815707d502ee29684c30e1a16e42c282472ac2182428b860f017645b4b8e95f723e902ee261852d0e1a091c28b860f0c120f0405d42478b0a091c18b8899017617fc207876308d612743028c1717e20a74621449d9882305c5f38bf1187a176412f90b116c205845e6446b8c22182c358440f848e45b40ab8bcc881b09dc8ff4247817614b42c284c3048e184c30881e90c1622641e083eb984e311c1738be687831d8c358424781761c340f9c309064a0c1a05dc70d02da14b4261824719fa02ec0f98309060e0facab086090a2e4d1c1e083370b92171c296858509864c9c746880f2e3a13943ae814d229d0fae38684c30a5a07cc1838309179e0fac0da8629268d0fae19b8bda83e71c3430981e90096513a05dc52d098602ec30982fb05ee2e6a05dc317048e33f429685850176103c0f9840d16ae2fbc0ad83eb09c910362c2824719fa0c5c05d8bf7081d07ce67e944f0b0a2d5c33f8e9e81770c5c1238cfd0e1a05b429685850986558430485170c1e0f0405d81f319f606d441780870d5e3a7a0f9c73f02da130c296870d0a2e0f042e485c70b0a40a420640bb82da091c18b84c30a5a5584304870d0a2e0f0423585c90b8e16143ae80bb101e40a48c484e4817705b41238317098614b4ab086090e1a145c1e0846b0eba33f42c280bb03e63a7ca1440bb99fa17242e3852d0b0a130c24e80bb09c912760ad882f1d9206d2235ccfd0b721614261916d2e3a05340ad91f5105e06d42358447026a48b2235c5c90b8e33ec54b87a8848f1a042c28247081f15543b7424782da130c296870d0a2e0f0434085c90b8e091c1478287012a1036b9c8022848f130c296870d0a2e0f0430986090b92171c2c28899062e08dc03f8247081a0534b38873f25a91036261852d0e1a145c1e095610b92171c0b68585242e5ce4b3842478a5a130c30983170e1a0c1ca3f8681066e0a2a0f9c52d09861bdc050870d0b92171cab085170aca485c1e0809f231105b62c2967702d9015642e805482db16140b98313000a16140b6852d272a4d74764416d83e616140b9814f001a05b41b7817b048d05b62c2817306260d6c8c9852d00564d741d3816d0ae627b219ec003004907ce0a7916d0d9616140b9831706260c348d9852d272a4d74ada83a7081a1d8c1ad81f3067910360a7916d0d9646cc2c2852d272a4d74ada83a7081a30c45f38b8904ce0cf2206c6810aaa16143b7433d8b2a165c2c984e3156a27644ef89e313ba15ac37a930c848f1614ada83a70012001c29684e5071254b458d873f09865a9c12385d52dce102417c89d4848f170c37b840e82db06dc67e816d064e09420b6c0010b3605b40df81b716361cfc2c282471d8e5acc19e8cfd0b0a130c612904303e6159219ec763239e2a9431383b910810c5697b959c862327cc1b189b4848f0ccc0b681b719fa0c440ab824722d90c46296873f01f60ccc0db8b1b19fa45a4b5e870d26fa091e3b18c2483e72f9c6408b88836f0004002416d8002001467e8e0719e2097472241539222092467640d19c0e39141238e2e815f02bc12d82691c7d02be6f982631c0502261368f9a80034cfc511969f00020224510808912a61e144e0808906ae0f541b282bd0939000604483570626000497783d480030c4c977836502a6470c0a9808900060d941898ac500ba14b42618357119e461c0b680010f4e4e0c0b7854901a202bcb0f8d011a7a353468481f3154100060aa834f000105b61a781b682a702241b28313158a01742968357069a054c0b6893b06224804a6388e110ca13a405794f1028e57b48f487568623054c296831306ca)))) (q (q (ReplayFast.packedGroup 6 0xa3c002428985120012344c6890009075e0eb80048cfb19f400241d983b20012142c28500090d7e122835e817b02f400240c38186001211ec23d00091a2e3458004818f031c00240db91aa41248dc80db0f4a098c8d0426da4c648ac8b08583205107760f181dd0076554a067c0cf04da09841318d511ab21334669426d8fae09b469348a98126068a067cdc5019e09946ef8feb099a3fda057c0af1cbe37e412f8e34914b19642ea44078e060c22007c00f080d0f7e00783de9147003c454489f801e22da207c00f081d20660078818803f003c00f4115801e045244ec00f123d22560079670911f003c9d14423801e108a411c00f10452226007888e8f93003c3e44099801e0262443c00f113d21f600793a68167003c0594877801e28c2439c00f29512196007925a90bb003cb72484f801e517a424c00f2c89211e0078a969087003cb444697801e1a5a420c00f165920d60079484905b003c8994741801e1d0207ac00f01e9205600791ae9007003c8e747f5801e4dba39cc00f0e71039e00780e68fdb003cb3047e9801e45e23e1c00f21fd1e9e00793e08eb7003c3ad4779801e43d23bbc00f19ad1d7600791508eaf003ca594749801e428a317c00f0c5d1a8600786a08e87003c8e8471b801e45ba372c00f20b91a1600786848d5f003c82f4673801e19ca33ac00f0ce9175600785d48047003c0114691801e12d42c184c32b8d1a0600e8a168cd708340fb8d028c37092463c45a5801e16921bdc35706f5174e1ab8ec9000917461a889f08a7700ac29d8a8f151a178c54345cd8be64b8229dc02b069a14ec54745bf837e16fc72b45c99d5e5bac7b745bf837e23622d6ce9d052e3b8229dc4611fe22892293cb17144913de6138be7059a307a262ceaf1ede0b9c7d0449d9cae16b4703440b8056211a1d2ca1b06c626fa1c6cbe71712097460b438b9abe23446a9438997f630541258b86870b51dc733437b99ba00120ffc849111207fc3bc4367801e5cd48d7418d984a1fd43b1818d10060ba4663436586ca0d9c16787491b710d9e7888d0c86cb332c1268259059e3462170cec106ca0b3c17042d385a60d9c7d382dd1fb90d9e16982e9059e3efa1b2cf5d1a5e092c79142e1999636f2169cde91ba20b446ec42b589be1622146c357184a0012143cbd117c209345ea426b86f222820cbd5dd19ee3ac40cb8d3b05b633e211ac02b21e506363f693371d5900360c6800d1ee2240a0dbc681000900360c6800d093a063445d81b7120e00340e381cd11464b6441988f7104e437413586cb232608d2135d16d028e4b341a69134846b063445d800d0b36242c37a88a3106620a4410882520e24b6447b8523038e07240e686390e260c3418786192d7a234c1b09683046a245caf88155056a0a320dbc18d001a228c8c989c5121505e67038e4b05b63a0200dc89d10f90036135818d0ba6072c0e385c1039a23f401581b504860b841b282d302f200343758723293606dc09788b5248100360158243001a006caf3828685c30b841b2c157252e413a170c02b0486174c0e3800d003617040e682d30dda579c143929684d709ac0e681c7062600ac7d18f712a4509ae189802b0486071c0e581b50b2607342c083651f461d74170904f0a4e598c135947c85c3071c0e682e10cd50d9601581c703963a44002858104d50c4e0c688fc850f480c069812f116909ae00785d30b921704b3188ac8487072c0e39507264e00120dac2871d1a00120c6c36506265af20bcc5d30b82445c94b86ea8247433400240cb801e072c960406b9ede3cb41268fde80434ecc0ed804104a900761a78024801f00840bc80cb00d616541c684c50716552c0078ea7074a5b0c480868f0a4600742b581230f6614b4412911d0a2e1bc40c6854502ea1ddc45c418d80d605e4010954b001e3a9c48080cb0a4600742b581230f6620948388f3d01ae0e2c1c683a52b8a2432091c00f2ed605e475388bc803b05e40078ea71b1a23c2007c123031a05e4135800f003a3634066806b0042552c2df81b5000a078c4628359037e55020dac18d06b605e2091c18d02f200840358595071a0ccc091418d803a17340c68243004221cc0bc418d801e00740bc8d8d019a06343408254831b003c00e81791b1a0334994800482f306340bc8901036a06440018b8c836b05e40c68367110e003c00e81b5019a06fc67888f1015622921b3cf3d01ae5b0c347838b00d60e341d2976b031a032c484890d117a494c1b188770f86245c45241b5870a5164010418d86ae00841c2818d28b24f6a0c6c02100d60e241c6861b0b0614ea065c38501960d9c49840cb831a0d5c1bd80210712003c2e6801d0b7e00ac8ea91d90196102c0da437b870a0d9c49893d303190d9e000818c84d700842c283890ec65c720bcc0212a9601aa010c02100d65cfc010806b094a52345ce402186ce0e14035838d004205e41358909120a23e447886cd1d8623b4421869084d701ac1c5871b02f200841b38690831b0e144824179920200860108001116500861ab800506ce05e449a8355070a24c427b836d0ba216fc372800f004205440f191a3029620546da818d10d209ac3a94367870a1d0c3ab83671262017448243678eae1d0c1b386af06f6240445e890d106605d4412907109f6571444380d71e790dee1b38ea706ae) (q (ReplayFast.packedGroup 6 0xa4479082db109d0426088802f0bd2212a074c2831aad039e07386ad1e0e1a9c356827920260aa47a440e78cc2039ca568f8a81cf3c2c13c8291053a3d143548f4a81cb27240db80e52bd61b040738279021103960be80e726aa16644e48f770cfa1a0c338800d00561b6440a862501d203943e5860f077a12fc35b408b93e627c44f389ed011627a20bec0e7139219f40db8279014e04260bd836f0695039e13f818506ae09fc4e480e7036e1a0c4e940e781ce1ab48e2410582160414626410182120402094ccbf022604a2073c9c91eee1a0c0db827f050600341ab817d139a039c4e9884906364abc29c95b712e2564ca17853a93a73ddc365866100564e1c37486bf2d0614b4a8a95732b260c2c0b0836106e206b44e3842907872a4c548948f1529039e34181b7001a04f409c935723e201b403b80e70a324e1c37483c30d7e14b482885490a2d1d5601581bf0eaa400c6b549cd805606fc0c249cb867a12c24e4c27f0035270e3b1801a93830cbc19281a4937f3abc6e582f11f4126f617a82f71dce362c47d453b8a76271a27cc4f91b2a36924ddce2f052639124dcc27f02f126de7578fa105b63d824d9c9b31e1e0b6c79282a91de926ce7e182db203d133635f938688c30d5c2668461160526be60f8be705b6311a4d5c2cd1fad26a67388e4f05ce37fa216c43d0859269e361945c932b06fc4ca42d985b2372a4d2c50702d5268e372834a932b542c73f49759cfe38bc1548e1c9237055c0bc484f9e8250447a6401b80363ae44278fc491f7401476982f11bc921fe6d38e06909f0bc46ea48479c7633a40818d6a8ff300ac5474701869a3fc42304687850604da32bc98920dd09765d68bb104ba2d9a30fc31b0e0614e42cb83712ab60c24308818117f21cac5be4617a8e650aa2ecc14d004516962fc95fd2c260f722b0c5b90e01157e2008bd70cc223ea101c5d90c06080c30f4101ac4a32fc0808d2082a71a1c0bf40e98a72213a072c82d0c89002e8f780e501d21a0c4b5800b0b0e054c0d8835f08924ca20a9c0e90d06002c22485f7096a269c09e40ed8c2e1752074c00b0b0603a42c380ed02a60484acd8255115a11544678b2682a712d4005858701d203b435a88cf02a5077e0018b0c81db21fc1af40e98016160c48d845528d203a2005c0ed001603a63e9891a801703b4074800b083612d40ef85f10d71106e2fb81df0d0503a607680e501d212d40e38023108e012448d88b9089d03b607280e9096a071c4d280ed004601242d240ed838e269425a80ed0d6618a42f88995080a17542b0855f04560394074800b03c625d40d0841a81db12d44d290a7134a12d432b87f903ae03b40e386a50d721d0496d81a112e9106e40c82710835265625a89951c42112a32bc0e501d2195c32a89a2934b1a0c2fb89a5134f00ec0f149a581d2269407286830cde104c25a867f1352268c21a89a693530394341866f082612d433f8449134f04f40d8835f2651268e2cc934f038e008c42389a2934b1a0c2fb84b503c6157c2a7804113470124226499f9cc6533472248178bba0f2c40b499d9a66336416e8d5e9337372c7b082dd1f411e1e3c3868c8d2301fc09b4367a1f64a0a007c58327ea12a4201936327ee16543728691001e56a2136d02d0da654f2122c24504d9077612281dc813b091404e400586ce0012010c24500412666a4480049147228c002489f913e0012207c40f00091fe612287f88f5309143d44997abea001240cc8190009007e00f8004912b22540024995a9560012457c8af0009116622c8004827f04fc002435786ae00124c9c24525091e4e3c98004932309148d3408d848a0232031c24500c504d61228134931f09145ae498d848a50fa3ecc2450fb1086612282189313091467e497f848a4f324bec24524c5197e32f800492ef0914b9d487790ee00124bad765000925ceb25800492e345cc002496faea600124b6d701000918ae315800490932124002496b848a42224b3cb450009258659c800492bf284c002495da6a600124adc2452471255e122953292ab091475a4953848a5aa24a8c2451a252536122944492970914a6e4949848a59624a3c2451e25250e1228f2692830914b51493f848a430249ec245279524ee12291d892730914af64937848a591a49ac24525a105fe122817e922709144894933848a4bd2498d597000924b61228f6a9253091467348dd848a237240ac8150009249e12295c8924b09148a14923848a490248fc2452c0d246e720800489af091426b4915848a4722488c2452159243612292fa921359dc0024907848a4f42482c24520612406b3a800491fb091482148f9848a330a47bc245264523c6122930a907b20f400248ed848a53c2472c2452a211d5e3ab800491c709145ca48d1848a5102467c245249923161229076917b09149e448b9848a4eca45bc245264922d699680049167091486448ad848a41ea32dc2450cb519d633a80048cef19dc00247d7848a409a13fc27f00090a06140800483ab075400241e3848a078a141c283000909f613e800486b70d6c002427384e6001213bc277000909ee13d800481930324002427984f2001213ac275000909c61388004847f08fc00240c1818200120efc24503bd076e12281da8ce319c400246838d060012346c2450d19034e12280d2851f) (ReplayFast.packedGroup 6 0x1561ab81b7001a19f407387410d061984015834d00aa0c444f889ed13ce1f7c2694055804e09fc00282f706ae06dc006867d01ce1d04019882f005e226c0098683069a009402a8a3b0916020451c4055957e2bd4245816102b646ec5744033938e1fe45498a25157e2a52017c00505ee09e407386a901c9004e002827904fe00ac1ab81bf00261aa424e82f712e9004e0158357037e009c341827f00263b2c4d487f900662592009c00505f200ac1ab81bf01ce06dc141801309862d945d78bc7177a54dc08889ac8027003433e80e70e82001417b802b06ae06fc01386830ce209fc141802f0a6e004c8f38055253e03e41f983b90d4a358202ac15b0a6e01542a4912a80274454417801280ab14dc0ad83dd09d100be33e80e7000a0bdc015835706620cbc0138683036e09e413f81d3040a081c2a6802f0eaa015444d42078a5a47da017c00d005d081629680050cfa1a0c00680f9297a0eb4892854d005f4fdc01741d38056074c10286b683a700ac0df81d2840b11bc2ca80f883a73b9c15c41099da20424109820d1d49042675e82091ec9039e192800481cb3b9c3844027800a0034013802f858e2052013c0050cfa06dc13c827f0b8a182c31286e7064a009c77384c4804f001413f81b70b8a189433e86e70c161a9c13c89bd02ae12aa002d19301ce074c30886a7050609fc00281090d5219c4352845701ca1a0c0138dab0e5e3b6c6808ed91daa04441e380310bba0812013c0e704f200bc14e8026805f0424073800504f209fc00684c717f620543088be2804f039c072828304fe19c4341867d000a0424017802704f216b2013c00d0d4e1aa430886970d4a340499a8ee31db604442ed802704422fe2013c4571db631fc01383cd040a3b54a64938d23e9081620c8342805f0c34073800501ca051c34181b704fe0a0c330834d0d961cbc15482f3005e42d43f1822310d2074c35483f71a023b6c63f8ed50ea63b641e684191631074e084800504f209fc2d641c18eb225e41c8897a8213001413f8eae81d31c6caac40e7800a09e413f8e8b1d3a0a44757401392ca03e46874005802603940ab8005137100be11090b4802709fc6d5800581ce001407286830e5e004c2ef81c1036e09e4141802f02121f1c3e787e701d24e1c35d81d31e3e3e247cf864b070e4a6a0e9c1b70bbe0a0c341872f02121f3c3f380e90dd2132c354817d1fb63e220becf89078e3e4a074c6190ce21c3c30e85ff0c0203a41038c110b2a1a92074c4cd1eee09fc2cb8204805f03a400280e50d061cbc0098279050605f480586a90bbe354c803802f0222212a0bec2971e8503a607380050026177c0e081b704f20e1c0e987cf0fce03a430090a117d21c3c1e58519270e1aec41c864b191e3c945fc82cd04423cb2074c00503a61f343f880e701ca1a0c3978f770026186433881b704fe0a0c289870f0a321ba41e184cb02fa3f6c1cd850b078e03a2289c00503a61f3c3f380e701ca1a0c3978f770026177c30c867104fe0a0c30e86210bfe0f2c1e383c302fa142c074c6a901d20884656450b9f8632cc16682211fc10f0e2cb85950d4a310a103c4cd1eee186413f8205a3f205f60db81ed0a1611ac28940e781ce1334183415f867a457425840e781ca09fc009861901ce056c11940e7800a039a084c1d3280a347a073c4cd0d961a0c0db866106ae0c6c4e3830b08520d841b883c2800b03947bb801304f208240fb8ef103de06dc0be81ef000a3242009c0e5036e09e413f80e7002604240f7815f1eee05f40028ea9193a081464c4005836e00345fc85c50a3214e4002417d853a0aa485a415f83de05f410382db1f4a306c60c815e840f07bc61b8f951ea630e410390b502ba32ba084c0e70026042429d82db203514ee07380131f7905f616682e71f750426073801301ca1a0c13c82830e5e05f408482cd1eb63c8429d86a9052e3ee2084cf691fa234dc79481091faa1aa455d453b9f6a34b47d881091eb513360db800d10921332289c1b7001a014c11c850b0c2655cc35f88148a17136429c86e885531c8c26c86e882fb039c00980e5062e05f214ec5550aae0bec1a5417d9eee06dc154817d03da171428c8615053a57aa154c50b0a2642d214ecc3d0c8905f602980570d061cbc13c866105f605f435494ad2c6640620bec68304f20a0c3438d7b07ee3e2c6918f851f3a3262009c1b704fe182c0098c170b9226dc39082232c1a1c74374905b03d9004e006860b102a1ab40728683036e05f40f78bf903da001c00880130d921cbc555800d0fda58320bec00d0c16205426380e504fe05f46d589af0446057e0af90b482fb06dc30586ad01ca1a0c141800d0e5e03a439082230dd258340ab8bf903da137cada94b100221fb2074c53b13563eda073c0e50d0609e414180e708fa03a4353817d053a26cc39782a90a7714ec1668d3302123eca29dcfd3021234f2154c1b70e3a3ddc1ab86a701ca19f413c82830e42029c37484df09b20aa401581572b6226542cc921b02f619b2154c1b70e3a0d5c35380e504f20a0c015960d02ae4d5c185836f13290a760be80e504fe07c410281ad02b63bea0bec6a704f23c7c77882a91f3d03a67cb80e701ca1a0c13f828301d23bcc68382db059a3c2477c872f1e0604240ad882e81d3039c072867d0d0609e40f880e90212))) (q (ReplayFast.packedGroup 6 0x22bc004828f269612941db804312de169c12c8395072e06f457b8aeb16122a5406c839100c231620dec4a5003e00acbb08059020225bc14788af00860edc1a1868f00124d2c12c8395072e08ec1b289eb037a2a321cbca3b14721094512848d057e3e0a1b2c01f00565d8402c810112de0edc1a1868f094a22bc004828f2696010c12c839504760d944f281bd150d0d9600f802b2ec20164080896f076e12944578009051e4d2c0218259072a14744f384b106c90e564ac894512f214743ac429b93ca0a6c57342b9809e12344f28a39053746dc575425995d22bd47d4898515261e6c65441c1aaa6190a080c4a50d4e0a6202cc29b0571007ebb084a50056524c00f88fd11c6250c1df83b7210e24ec6f0847701e61a9c4bd8985128a070433283551fd5007e00f94932ec212942d3859b00b24b6ca499761094a03cc4ac894502ea26143e9953f0c1a25e41cb875880b318fc1158059020a03ce08080f2820b0ffc4c240f3995a0964082405993ce27944a281011f91007ebb081cb013603cca8b8059074e0e54314863d0452007c29984c701e60164a8b85f10b26145c1f8948b0e550e9ea5e9636860b0c147044145859205121b5c57f05f104160828c5486cb03642468d808687129414c433388ea0c162a682f98a6616a20c9c81d11ea2ee2094c5250dea1ccc2c785770982419c408911d0a8e140c0c9921e8203040409442e185c20c14130836a85c30c1471a82671be50ae60158cfb0f525c4c02185e68537194c2f5868c853311e423b850924510a2e04d88f08507000c4e3427f8122015c011425985365894656415383ba054c18688f7007622dc14541dd83ba054c49b88f7116e0964a7d86e92a0209fc1d3890c84ff0c34004841305c109660ee8153061a24dc45b876304b209fc17042598eca1d7c3b18153061a23dc00489070bf6071c361832f064a41bc261892d0a0e534c249947f043e21cc14141dd82a624dc48388b70bf6071c330825906ca0774361821f03d2175414c835f05f21d9483784c3057224b217cc2990bf619840a988b7126e09641b286c3038e077448381e90baa087c180830d06be1d9439685050573141c45386b0853309642fd866102a622dc49b8365120e0d64a7d885925c109fe47b8009065a0c341939503082624b49af41dd8cc2054c49b88b70bf60d9445b85fb064a054c18694d303b909e64f78003161509661968153126e22dc13c826504b109e618688bc84b334cc1678cd882a70be41af827f126e241c13c82b904361d7c3b281531f3624dc13f890704f20ae410d875f0eca054c69482591e3e24dc483827904fe0ae410d875f0eca054c60b8c1511fa15920a9c333065a0ccc193815320020a6478641538686054c1328b6d05322dea1a1c26516dd0cce18f82650f150c7e68b824d1ab50be615c8379126e09fc179ccf11cfa099472242b9926e09fc38242a996ea3004611429d8a0a05ba141c6b908ce1ac213fc2790ec609fc483829d05050a6eb12829a853b1d8c483802b06be0ddc14e890d10b2162214ec54f0ec623dc00489070b0610f488786e9069618f446286b685071d8c14185830dd20d7c18f84d485071d8c486809d10b257aa13cc55104f21d8c13fc4d70d7e241c10c91f90dd109e613c8333126e3b041bc972684f309e42a88219120e24dc1998ec104521ac447b85fb0dd61afc13f85570aba001c10d87d90d7212a4a2b92552e4d09fe0bd802b037e5c9a13cc907064624dc1998ec0848b18144524223844e5cc2110c31b0e0614e4b00411d823a24fa106c2452e25081e4c0800312890816199815282931da489e811d8b0a2552073c02b069a0d5c8c980e70006285408e85950292148c4e2958d0d9e2c244138829243220840a39683152a0c3cac5871715d61bc4a70414986ae464c0738003029104761ab919301ce000c08e81498fb62c4a08eca1500060014015834d06ae148c4e2958d0d9e21bc5238b09160220944138829243247f44108147130e5a0c54a956b2b161864abb8aea81cf0d344f788f313e5012e89b8039ad1614e418d81d30e0607cc08e817123e2012c01c963501ce55ca08ec00506361c0cb36968b0a72074c1ab802b037e047430f835b02922d5401941d3ad7e1e8c0b7414983e659b4002811d02de0a249159572823b04ac1444109800a00343ab828880970c94381831b03e60d5cb45861f06b614e40b891f1023a3c6c02580532d1607b2073cbad176e0b345d940e5847a008a013c8d91cad004e3c68d7d0526360a002c027001a19f407381b7000a004c9c487410d8620542e6852b099a3ddc13f83570095009e0db800500261b0c00680e7271220542e6802704fe1664072831b0301039618c94da80970c6c184947f009600ca02ac3230291004e00680e700260014163831728fe2052017c82f02c22232009c3570cc206dc341800d0cfa039c3a08013069a0cf401589f313e227b44f3856d0e66573c431886b298a448c4f48f2f2c362512009c00d0cfa039c3a08027000a06dc13c827f06ae00cc009888d18420c0416388150c220424188802f162a3cec36986cf16121ee4589402f82123084446802b1e760d8c5228a41142a1b3c51f87b91485004e013827f000a0bdc1ab81b7001a19f40738741006620bc017889b00261a0c015805515ee2c3c245808115d5) (q (ReplayFast.packedGroup 6 0x9f4a498bfb038e3c54a8f82e104fa547c226846105de2e2a230c295172d113614a8b9e874b130c5dd8bc708c22e8a10fc4ad043d0dee0018b0d0de62c0a170cba518260bbc602421f8ab214342a58505089611341fa83f311c60a02016c10d005906c61bd839881ab087c1ab80d50a7600ac00084c081ab0354285835704a20b8429d837701aa0d5c0d8800d0bee1d049de8001074913a645c815325191306ad98a01015a253a10fc0d50a160d5c28f821f0c9a1a341ac9328843f13041ab851f0a760b841bc853d02a64a341bb85250056142c10f871100021a0210fc4c10a7a087c170853b06f214f41ab84c102a64a3428f83590d1a3884a8d83770056142c00094d3060613a4197840b0b122e045c1908e8a7714ec1ab453d86ae22e4260453b81aa142c9944525903e21f42e7868c8a3f17dc260c0d50a1609441ab40d58ca60b84285835709820de41ac80d50d1a17dc0c4451d94d20af4a3c44c18a3a130426b451397ca2f9c2b2437b96e2096c5b4418983123b221b2c84502863e8a170c37b0ca60d5c1b2868d0be617dc170832d02f10b6e6778cdb05b63382170c37b0ca60d5c1b2868d0bee142c170436586f6194c1b28359001219e4289851d8a16174a289c1e306ad0dee289850b06f5144e285835711da00ec53c9719027a2524254944c8a174c141ab93170a163aaa14dc29b04b6186c63d450b8a16001204ec5f3270e029c857809c874b00ac2b983a48a174cfcb89450380561604a3844ff91fa0ce2278c6530bee1a3226bc65306c9135607f879e8927124c75544cf88825c4a266c96b098300246ed44ab8be6111c4d340899ef60224694449f8d5a0a3a23cc36308f10d0e2bc8175209246e43a6834289270fa498b9328860b170c182448d841e2f9223cc4fb104a4ebc29f853d11cd11be365897288cf025420943058b960c12050c0a10ca206d2213d7472e2510960db8aca86eb1d1434f837488330e7c8948bc521961b6c20285d487bb00343ad43d7890e23fa1e8c59510d90f0e25a8792877b58f4142402d805a205a1d6c34f0ba10e9e84a88c68743088c4994397a67e5c2a1cac911000909fe0e4827e848b072c12243938ce2197a1b5cc2505110da6486800486cb104c1ab41cd839a1b0c2ea434389060e4a07ac00d01e9040e9c5887680d3120c1c88103021a041c0349046850b4ca4142433381c61a543dd42358a6200ac11a876b232a1cec401430590061d0c3b7410387a2040c05c428f99f60a3a0c9c533035e40cc1b08192857317040e385cf0d1a3a3214dcc8718f509a6456841b089d09661b186950f561df211dc23b17a62f7c1318bd8847708ec12d8269181908ee614825f180907066538cb50e9e32c20b9c9e506a62ba2094c3d7003d0416082894480b311cc23c81a1237d013e4f283ff15d1007e252836b0b4e0164bb08129009e007c4f58a3f16124acc583401f8b4e0164bb081c1009e08ec00f81cb0afa09644f989f1136a251418886f509f61ccc431924f09e25ce498786cf0e520c34a7689c702e608f460380230ae2530a12cc5a700b25d842cd825907fe291212cc0592ec2169c0278259130e26141b188ee84b30164bb084290a6615f4ba585a7009e08ec387801f094a00ac0558259162a0a6c15c83531a850a6e252801f098614cc0e59453074221948f34259815605d437a84fb2d960d8c3d887fd0f8a1ef443c814724921df495385410d1e0e3c21386610d6108ee51d89e715ea2bdc8db897a809f04a402c84a50476013c5798867094d08ee4f7886713d5013e00f8059038204a411d85a7238a14cc58989831486013c58280ab02ea03641b190730afa15c4b6582bf0f7e2a4486e96c92aa508ee29984a50396127ca298b0507422194a714129838214cc02c801f099604a411d94bb25e2301c24f945302c24d3403985b9152207b44c18a4315e627bc9518de10156036465c866b198108ee0948059003e08ec8e28af2847701642d3823b148e27cc4c38aeb02ea4b2211dc12900b2007c11d91c5130508ee0948059003e08ec8e28a42847704a402c801f047647144f7423b86c603640ba89170f7e4374458412980b25d840948a4513e22bd414d89848253147c2998059003e169c0948a4722f627ca094c23b0252147c12c41298e661bd436684cb06d2147c27d9199249e20442a1817509fe133c4f38129071e514c4f2423b8e66163c4bd8959128a54bc0ba94e8838314cc02c9761094a169caeb90750382261c4c289590eb2260c1b181928383129483a80592ec2169c0e0823b13d628fc58491b7160d08ee0e080592ec208ec52289f115ea0a6e0ba88928477070402c85a7047628ec4f391b715ed08ee0e0851f094a14cc2d5854d2bae01642d3823b04b3204c4da423b8d9a147c11d89f30622064a11dc17501564fc43fb81470536527c6f092448383129429985ab0a9a41d4aeb80592ec2007c2d38b1116262c145218af313de1ccc0ba80ab2b7e1fdc573823d2976545c92241bd8a9a567a0ddc847037632dc0888d648377042cb3441018a1216c202cc4a500b1007e252801f00b30d5c47e89430a1206ecb63401faec21294015801f00b2040404d94bd115e1a9c1824101894a0cccbb0801f00b200ac08088af00120a3c9a5803f0a120edc1de81bd0c6a18f40e041bdaec2007c02c802b0202) (ReplayFast.packedGroup 6 0xd5c26f8287048208144be8b6a850f0dac7478b79127a0b3414345d1908203522e7c5392e6a44dcb4585cf06be1bfc84991ef0071173e89b968b0a7217240b797350dbe51cc0f686fe8b9314e4b9a968b17f21bfa2e1c91b1b550ae60e582b88b83089c4c745b78db61b8c2ea42579e2e095c7b945ad93a2000c54e45ab91c245822cbc5430a5a20022c7c749134509b61af827080970d34137804b04da26c2076c50d098e03b22bbc00d211e22e42fb85768b1347bc1b78703063614e40bd8599098619140c087ef113a137cb8f457f8fe6424a017c92f005e273a2bbd47f0ba9156e18a831f863e27ba18ac34d003a076c18a855a896312c420944d9ae3a5782262d71d096512c64c49160883314e40e9439b8a5210641cf86272be509fe261931880b70d6c02d414fa76205048108a7d15610426015844c80b70e6c00284d91b560cb402d84b30511016e8c984d91b560e6c02d83010212457424e835702aa07fc117803282130d5c015834d021229e419e8155098a08bc258405b9b560c94196839b028600141ab802b00b604248f78309029e09fc1444109837e127202dcdab064a0cb41cd814307d6130c29683090a2e016c08444d980560d5c1cd85ed2c26029c374871d2116137c26c84f723be16fc002800d013e150c183806f2ae5150e0a785d8873758542f680051806422c3b2890085bb0b743e943158e0205d418a431f805627ac18f89f283b727bc0ed8b04813f40a404f43878b320e1a04fc09f05110e1e01581bf17922eb41738bb6863f43644f642dd8c821152169c02b13da088e07389f0843700ac58580e71621080e169820304ca15dc6e1420385ba20120edc02b069a09e42a18a4280cf180c1e5806704050716b10802d063e356c0e282631aba35244678327198a0a7c6a6402d84ca09841258ff91ea2054c80e802d008a0cb41cc402d84ca09847fc8e212012054c80e824b1ea2078c0ed85f1065a405c7e082d11fbe088c10d8cb1005a3c320e2d621063e356c32382631a92054c7108d5f1aa617841c3858903de15fc0f185f1065a355c6998601038a0b4435e8d3d0f5e16dc11386d10fd60e6c628457f808a15fa2c4c9270aff0cb44ce44078636101a29dc4830a7515f604a933f12f915de2bb82e9059e3d7a2bbcdc905a23702205c8e100bb0db420586d30da2017450e42dd85ba34c41678d3a85bb0ba416e8d2a845308a449245698aca144c1788ba88ab700ac5208a43136a4b6441f4555813602441b5409f813e41b22a3c6e30db602ec2ea45439fe22c2a29fcc41182e097c5f3453d8266343c15444d19c0e39b4aba8c7529fa39ea1c0c73f040b0c9c1968204840f02ac2bc885526220e441c0418792ba1a2c3cc4105838e072c0da40e1ae6a175206fd0410f06193438d40a381461d640828981130e0aa44418945040e06fc2b7895901be260c9d785230a5a209c41490dd10425ce44e289850b0a1cfc0b680bb16361db43658639061a0c3c8c68965028e2004966818700460d3c052823d0cea095206fc105130225144c3820712b206fc05187590552037c55f898481bf0c6c9fc86df0c56388489d40a3820a260481688270c46146c2b489871102028c4a2820702962564273884d09a200c436a8175205a2094838856906c6571454095f11546038406f87370e6a1a4caca41058b3604144a2859b003a2842199c3630665081e40382068a7715e4055923d11aa051c3fe928a8a171244247848913ca279c89089e8897312e428545258082264a28fc0bb0dd5142e4a280ad13cd141638185310e59118625b95ae84cf099c5c3444d85062a3a1fcc33d13da58fc4f343a58dea4dfa1cccfc105ba37aa170cf251b7e0b747aa42a98096261a137c02b04dd06c60d8839904c2099c5e9429d90161192025c29d0552012c001856f001a00ac1a6800112b206fc4c281751fe20d6c3ac80bb13122c6ca3589831066209c86e818b014a12e433988a080970a7415480030e9600041af804b01cd0aa614e800112890a76015877504df15cc4a7421f8cb21ac2051c0a300022212051c885112200ac9e988971b1221ec1ab835501aa5c4c137888a80eb028c26192a300ea388413e85590a96265a03ac29d0552152c10f84c301464a8c0e3855909920f942288f15112a01d43e9429d853a152c10f84c301464a8c2ac92ad132d0aa62868505053a028c26192a308720fec04287d301450a7605183e309864a8c0e38559098e152c2828e210fa60d5c14e862f0a1619dc8f08999037e2f2a14ec27304ea4d6210fce210147087c95582e10076028c47b88ed04460aa422683a516c60ba45c040a3838e087c170803b25b60fe4138931b255615742ac84c90a1e02140f085b900e6008c051829d02c2424c0f9429d8056001414e43f985c200ec1fc80852a090fe610f82e10076071c264825500e60392170c2e10a0a14341fc85f107ea4aac10f84608a1715742ad836f068d0b86282850d07ea0fe435685050a1a0fe4170821f04aa131c2f88627081d0b86282850d07f217c41fa92ab043e071c285800504e20b82285c5f108c3078c4928ccd20ad11361548ba705d230fa1d2c66104ca0aa45d282e918250b86355862717d90a765b28bc31776107c1d2421fa45601042868505043e0fe4971829c843f0214286850525b60fcc096821f2e26))))) (q (q (q (ReplayFast.packedGroup 6 0x33c2070c00104a20902047c35702120c3c10d404da7120384970403183b6300c0709388802f005c052800104a2005c05280010481005e01c8203009a1924018808f0076005c0f085d70fa60294125835702c207fc0ee404d814a00ec125803102aa005ca758005203a37ac174816103b900c610180a50076092c00280170fa607842eb82291cfa39b43248031083e0132114c2030076005c0f082290b722fe43034229802e029401d824b06ae0d340aa8161008a0772101c0010076005ca758f55014a38bc0aa81611b7e0ba40ee4017814a00ec125800525b6000411381dd04062fec5fe8e2f02aa36fc17482cf1eaa3c94361832f002e08a435c401782aa00e40b1808504ba41bc00b94fa84bb00e40b1906f0b061392114d40307ca10dc21584550aca00e43af93828407029410e803b049608a477882a71b060a947c082031c89092e476809c84530a44125821d00020a547738d771c3a080e1ab802b034204940df41ff80760d34a7581ff02aa080c018841f210619a2101d00d05d2379a0eec0011ede3cb41258005051200ec0ee81e10b720a445fc8efa83bb087446441979dbe33620afc0012ba633fc886409d800207147cd837d1a5101be170899d0496266a019c7631eee0272016c6a3092a04341c540178b0a4142000c00106b600041ab802d064e00e4374823d065a09c413b800d2326057c2a1819700de005c18b815b006614f402b81ac802f01bc196832702be00340008357005a00e4374823d0a86065c138802b002e16fa037c32d064e057c006800106ae00b401c86e9047a150c0cb919304e200ac0aa8157037e4c0c0378032832f47bc53c805702ae0c0a0afd19300020cb41388357069a300c16c831702be00041ab802d064e0cb401c86e9098609c4a8a8c030a5a0c5c85a830b0e3a464c019882f02c206120c4c6310e424b84b324177988e144c1788baa8003062400089110312054c0bb87e0831300040164177800200b40bb803926be10320bbc4c303121b8c36d876502ee4d74283838082ef025406981770f3d0626000835e82ef55fc12292c480030004982800103ba06240bb834d065a080c1148153032e01746f6936b059e3f12114c17703120cb4601420380020cb42748c0281c300340704189840600e40c440e1884214ac0704203800207763b3876322610626000818911ca0e340ee4189800223940bb86e9031105de000837902ee2394101832106b20cb4374805d207e1e5c16d4203800205dc472837904ba077600080d50b06130c19a865302fd05de18e8176832f000406a81531c3e376a0bbc32d000222e41bc8184800300e400081dd0fc200041ac950108190006000832d02ee09ac0cb417780020cb42be8daf06f213e2000c02d06ae000411486b1119e00b4000837906ae080c4a08176840700b418e800082ef0d5c0f282f2800300b41ab8e2100720cb4193802b070605dc10189390d62233c99f8785118a464c2d5800104de1304388851c82ef05dc0f2420ba58e49da016c20b04e200b43eb84b106bd00b61058271099a09b4196802d133509b61058335065a09b4143913d262e2672136c26d04150a1e105832d2442267211ac9e713de45d44f5420b865a006e2e1801a83e7196421141db98064b84b0a4045861a011401c830d008a076c0ff852d03a6300c10584e50eca0d7c0f9420b8a5a05bc8c6802b001a17e426d908b0ec6151c8c9833d037e1e2409581310ae21f84202899883ff01140ed852d03fe59ccb0a41db83b608d4187828683ff01140158147041636ac1f5823509860c14548849d02aa21840ff4305861e171c291844d09ea289211ac02b03b60c3c2e395d91519082e022892706b607ce8c985730436039c1878a92808b3f2c0f9820b0fa608d47fe82d105d23ebc6f193e72bb601147fa88530a5a4a24a828a911622085c0e081551cc508d60e996bf0a5a41bca31420b83e63f2c76782e50416378a0f9c5391f9644dc0e98ecf05ca07ca105cecf1f96082c10fd1930049082e0018e6302aa329c1058a9125e628920f9c70323260cf40128c2d186214e4b00957306c254742934021805600840f9821f050a003411a86dd0b0224541828822843f07cc01580210b02164c281821f036204d210fc021099a140a0f9c02129365d1c2988923238d0086010802b1d925d1c2299712819f5d1c4a94021a7aa00ac4bb8e21074207cc4928927117225fc48384530d62008406788cf0eb20eec1a88b0683e714c44bb832303e5081610f825483e718f441d85fb251902260e2808883873f8c1778ddc82ef4c5c0e181ea8073081420c85392d1644dc18d81d3238a1c0c0bb86c3001a00e40f9832d06be182c99f85d106d6018ca1544198a725a2c89b831b03a605dc102802b0dbe1d8c1ac832d064a0daca9b84b31815063614485bd0d7105de0c681770b32081489b8539001a1c0c8e2831b2d2e17b426186090dca16240f9418d82ee5a2c89b87630dbe081420c85390e06471418d81f306b647bc30b832d0aaa05bc4c8818c88330c6c20c40679cfa39ec736846d18ea019c70e420586360812143c14b151909060028288840b081499f91372d1614e438191c502ee0c1c01c860b06be2fe4a1586df0e5508162e783592d3244dcb4585cf06ae241c2e485392e6a003436c86e10baa1b942e8816f0986) (ReplayFast.packedGroup 6 0x8e432485e50f022a3c3e780e70f22199a009c00b06ae005c015834d061a016c9e78239008a2a440a383048017004c005803f11ca0382005c02f00620c9401c832f0026002c1af873f005a0004006803f0ece1d8c1c48bdd04a24ef4918824b0bee578c00480df0ca23cbc18a8310807f004c04e4031802600bc1af809d0ec600c2009c013007e012c49b804d00ba266c0ff824d0731017601f802f06be012c49b8e2109d6002c020895b00020c9401c91ef23260c5418893bc809b00fc017835f009624dc71084eb001601044ad80011eaa36fc174803923de464c2ad404b8026057a01fc01300162534017835f0e7e0004006922b007e04744aa87490a92154c5fe8c410432094c2894013801600bc1af93170ec6004c123909c802700bc1af8763262e00b400089c3064a23ec02581210025012e017835f262e1d8c43f400b805e0d7c39f85870016012c98b84350ec601344e1832f02ee42bc2b48c44809b002c0258447005e0d7c3b19317005a03142c3873f2456131426c89af215d012e005802f06be1cfc89e893702bd002e017835f0002002c33f8c24806723840a8400b805a00bc1af8e210dde1cfc00b8001013a0e245ee815304962394018832f085a04dc005944c80630004037402fa67e00b600b8001001a00bc018803306ae0ddc1ac8251049602740a98e2111ca17dc33080d50e82387c1b6802d009500ce018802f000200ac1a681bf284600e4019833d009a0d7c0bd873f00ba0c7c4c4852d2d4e30943b1916d2512055c21884b91a790176018802b037e00e413c804d06be1cfc0bd834d00660aa4a11802f00020c34187836f23de0d74084834b01ae51fc02e84b907f22e1c0e282510ece15da02ec039000200342c38673184a195c3b4404d86b60d34018802b037e00cc19e89ed069a00c401581bf00660cf401c8222806700c40158c09037d00c6017801719e231d40188033021a3912019d193055100c6000971706ad00be02e8411009a00c4019802f0072005c5e58bcd00c64b1c0b494a7030a0c344e083250a2e082c29686e90ab60d6a031ce07002e31d40008e2f00c60014aba808f1cf9018e5e6800100d600a202ec04d006200cc0178039002e5c4c1ad86e9099601740c280630e5e029c2f684d080c700e4374852d006200cc017802b179a061415a92d480bb013401c971306b61ba42968369006200cc0178017211605c417b85ed0bf2019a026c031006600bc000804d064a26ec733404d806200cc0178178806709f449b931706be5c4c39f913c805f00cc018802b037e00e400b802f02ae016c9818239021100be0188033005e0304026802b037e508c01c805d0986160c48c8d1b08660d6c0bd957d0ac900be0268033007200bc02ec35b0dd100be018802b037e302400b8031005606fc02e852d02de49bc0268033007200041a6833d00c602440ce81a10746153c3b295010a320d2c0e685ed2aa60bdc41785ad005e248454740638a5a018c29680050002003434281a90aa225b2031c34d067a00ac4f6801702de554c17d81ad050501760198031005606fc01c801702ae016c9818239089901360198031005606fc01c804d00ba055c4df831700c5023e324818e80c70d3460489ca80bb005c015805b260608e404785ad25320ff2026c35b006700c41af97130e7e46740189423005606fc0bd80390066057a018c039000200341ab971300c600c41bb837906b202640af805d0892111c33d803f009a422c28c858e81330d5c01c8937262e388420581fe80bb057cb0a8c03089212aa018c357000200a498b81dc802f065c0aa805d03b612740a4805d03b600e402d80f50062005c0cb81552456001401b8001005602642df8bcd065e12cc19884df013e063204cc017032e055404c8091115102660cb8155001a05740ed80990652005c0cb8155001a00e407a922b034601442a186e90ebe053a07ac017032e05540a4805d006e076c05e80f5004f050c013419780ba076c601819703b63dbc0008f2d064a0a4c7e7419780ba076c6018001032e3a7475783251839065e1728dcb000236fc02e81db18060c941498de4829301740af805d002e052409581dc8293017400b803103b605241af806b0ec60e1a0a4c05d0062076c1ca961480d70d7c3b0820c80bb005c0ed800104fa4c5c035801704fa4c5c49b81ff05d2065c02e8017262e09f449b803103b6372c0a488bc832f005c13e9317126e07fc17482d1006237ac7e0814986be0cc40a4405d802e09f498b893703fe0ba416889050b7616e40188001001a09346df8f2506be0cc43f495da802f076c00b80011a2e080c01d8d290522342410e94eb1abe01740cb4203802e076c69e8d0105ca336402ec15519e100c60ed8017000200341ab8031171234f402e8d01051a0b9c16680d51abe57ec3b1832f2712221c2e6405d80620d5c01d824a80630d5c01b8031126e4c5c1d08e2103fe080c49a97130b5623e41ac805c840700c41ab9317000204ac01441ff80023d5480e824d1f4100c6018815f06ad00c60ed80d50892111c018804dac2a13146d5403181aa11041ab81db001a17cc7bb87630cde00c402684f7065607fc106897d0ac655f4443916083ff04ac1c1415f8002574c0af962683bb000406841db83b60584ac1815b000238bc0c282f705ea0e120edc01702c2)) (q (ReplayFast.packedGroup 6 0x13c4bc97070149013e01c8173021228e4052859b234a013a0b9c039021228e4b4380a4821300e406c89e50322042448b91930fc9042601c810902e627940ba80a50f7e43748de974715bd042601c80a503262b8c475856715ce04241498aea832700e44f28175014a464c57596cb0f7e4374ba388b115bd042601c89e502ea1bd48cc8ae901b2029412c97610325029601c81b913ca042451c856f065a2b9c8c98aeb275e20a4410852311d6271496c8ae915c61cfc2c280bb16364eb412588030d9618e41878a872d06051c27a84e7069e02942078254865b00e48c98aeb037227940848a39007223ac55f8ae9228a1f54571856f205a209c89b862325610cae25481b705a21ad2194c0e304b106e601c8ae4832700e457040dba32600e44e380db089a289454788d3152a064c01c83630cc6150455f8a9302ea15bc18d87030372209481687b3151a13b427785210b1a2a1ca718a8a837300e41b1907109f657c4baf95c512ca1a3c54580d70952247441a41938072036c2268a25151e271c54a81930072036c5478a91138e20cc41386230372468c54641b98072036c2268a25151e271c54a873f152220cc412907102ea234c2c280bb049616dcbaf836309f6571454595f112ca035c204868f29cd064e55f8a9281b700e4194819312ca14ccba38a8903722a4c2c085a922fe12945128a8b01b628420dcc32906561dd42c5419391d20cac25e88cb0372484c01c8a8d15262a440c9852e865700e48c98a94865300e44e3429b9c861f446cd426d8d5a091a0efc03903be27c2084c0390211093e127826d079a0a6c0004325839a094a178c039287908a6178822885d70bac19342f185e2057a0b9c03902e50bb601c832485c701ac0868184848f091c03783c902ed070e0e182e310550bae17682eb1bd90c9e771806705de36da192c1bf029d0c8601c89e700062bc218fc039171d07ce01c83ac82a74f741b981f301d900e699f80388113035408e403981120d5c022808906ae0474044930500720d5a08ec31f023a054c033411d823a542218fc06b023a3e6a0f2c1cb04a1052632e8028811302240f28149262e022218ec1750e79000600083e68573000415c42578002095a102c001040904160008104862b00041b2429b80020a6a0d8c001036108ee000823a830f00040c3430b80020dea182c001093d070600081c081430004050405980020162058c00101610a2e000828a860700044ab42f580021e3a174c00126810b9e00088b485cb00041ea42438002090a170c001113d0b6e00087a885b3000440c42d38002116209fc001027d0b460008888859f000442942cd80020f0a05ac0010169019600080648207000408142b5800246fa154c00126510a9e0008966854b00044b0429580020ef212ac00104a9093e000824e8527000439c428f8002367a146c0012ca50a260009102850f00043b8428580024042141c001271509f6000944884ef0004a67427180023d1a137c001288d09b60008e9684d700049c0425f80020a1212ec001228d094e00086ae849b000477e424b80021db2123c0011fd909060008e58836b00040da42298002378a111c0011859087e0008346843700041a2421980023dd2107c0011f8d08360008eea841700047b942038002313a0ffc0011c21078e0008ef683bb000471a41db800231aa0e2c0011c9906b60008c92832f00041a4418f80020d020c6c0011ad1062e0008f62830b00046a4417780023fca0b8c0011f95057e0008ffc82bb00046c3408980020d5c04488ed0012135c249415384be01320a7c0011cc50226000808906ad052600083e906ad0476131847a82132b9400189e481eb000472d40ed80023cfa073c5b90b8a147a070c0012201037e00087210ed503560008aee818b00045778682813f027404f83c9191e092464d40af813a027c1e38f9704923d3a04fcf8904923d0a04ecf9304923d2204cc00108bd023e000808906fe0fa2037c001194d01ae0008f7a80cf0004767406380020a3a02ec3c52ba9016e4688272809b00047fc404bae8e13c2022c0011d9100fe10e850f01d900e60008eaa8063000474688b319f500be0008e5c805b000402081e30b76119c4cf402b80020fa200bc0010ed5004e45986b280170004057400581120006016915d0072002c1ab800106b60b4a000c001069a087a000c00b06ae039c000835b148900060028833104e188c8d188291042002c073852300020d5c015834d09ea051c1ad8b070a5a464c58a96830dea1f4c0229370800b002c1ab80048003002c1ab8001000b0d6c10d40018026002c0028357000200ac00b861906d600bc520803f01ce2912017c02d0016031c052871906ae0d340758175025e00bc685800506ae0034015834d004a2c0c2cf9616805f00ac1a6842903161ed486e8821104e1c5441986cf1619005e00580050002005c1b5802d0016031c002835700561ae4a3481eb0d6212a4075868f147a290451d885f1471005e017801300160d5c00b8031007e012c37494b7196a3b8c107901a8097005c5ac84c30a5a5ce40058005005a005c000800d06d606b42358756807f002c1ad403180160d5c016802b151e14bc41992d901ce148c0ab8829151a2a4c8b6882123261b2c31c8a94805f004c005800506ae005c000802b1fbe327c7968ec5279e) (q (ReplayFast.packedGroup 6 0xe40df4251807222ea127c03915ed08ee01c8af0846700e44f4422380722be20f2c0391601074601c8a3c839b00e457d41bd80722c220d8c0391605062601c8b0c82ff00e4583414d80722bd20a2c03913d904d601c89e6823f00e44f84101807227ca070c0391215012e01c89b4806f00e4520402180722c3a00fc021003e129401b86a700960a640d09703240617ac2c984530a660be490594bd0a9603840a895532d4100862528037240648d4a4d854f0aa209f438185310c4a18f42c9802103121b2440a401f88a6129406785510a9e523400f821e81c300dc35384a50b02012c90180e102aa02ce115822d01665852070c4a5006e1a9c14c9747273a012c092854d08e60efcb8180870076523400f825e816718f4116822b20d6300a025c5b10b5e14248e94037806e129435b804b019e153405980a328122df417d82388167033c2a8854f0a9600dc07084a50d6e1a7432685f70166029605285d481c307240e380a28097129435b869d0c9a5d1c01b94bb24065554070804b0b52142414188150baa251c2fb824e809716042a8854f01c2129435b869d04fa09ac40a804b01a9038606782c704b9033e25282f8814b0b1c0cb40a3905e08cc06d4037814a129401b80a3038e0a0432e8427019e1fd4095810128a900de01b84a52e8e19f4213812b0b62034c2849454814b0294338867d01c212942998ecd0b5205840aa854d2c2a300c9fb81cc81c3029433e9747094a480c9788593038e09d435b869d102a131c2998ecd0b52055407090910e0e1642070c5510a9a00ec0e38f0108ea0efc0a28022814b1294ba3811f014a00ec35b864d01c21a32052c11f2e8e04d4326825f0362029209ac4a50d6d047e2fb80d48033194c209891f0012006474c40e1860606da059d74704ea02963468593036e160409a40a3894a028c08f812b0b6206f42d740a3894a480cba392f1084e06dc76681611a7e05540528c030a0a4e22047c2852029019e01c80a2803705342c18543112a4212009c013000a006c0da843b11661ad200dc43b011e1ad2009c013088e19bc71085570aba158c2a8817f04a1004e71080e10036004c059401b81c219bc2fa80670026388400d81e5105a47e200dc0e1002610e4710867f04a20cfcabe801a81c3388400987e080cf004c45680670872018a059c38d08620742033c0b301c222b403380da83a31f84221909b0a26099c111406783e6074403340b3915a004c12880130ee619fc2fa88ad039625ac00486e50e8e0cfc05987730cfe17d445680a7003502ce0599195051a138437640b38a6a555a009c445088e08ec16d96ad002622b41984013888e10ec05985fd0bde004c0da43318cb606d2059c447047610ec35c8629016600aa16dce21088e010c16d423b888e0cc411d8075898601d422a4331888e10cc22285651c4214fa016c00b005a0bca102c205036e0dac29c81b7002e1b7436b831b2e6a103a102c539036e005c10296bf0f461072102c00d036e18f41028822865f56b49ff432d8072138a14ec03913e6000c58740818102013a127c24f05270fdc02742799cf639cc1e38e6c810b0214027425981760b820dcc77d0ef613bc98f4195866615140ca411986de087a034c03900d2260c08c8a432e0e09e208cc0390232464ca258b13065a27bc0ba819581c60cccbaf873d0a821f0427e829c823300e403489832e7e00e414981b9032a290c4f7851b00d2260c2548119065e013c2f18258837300e40ca8a4300d2260c0dc804f094604620dcc039160a464c01c8069130654d41498521037227bc2b7859d104a41c40ca8a4302ea240c5898363157e571458880d702da5ce4bb795f0837306e423e803900d25b3c4c141b98372013c23e82930916148412c832f807227bc0ca8a4302ea01a44c190db104a41c419780d72b8a55b4589432f8072100c98995250d1e5c6c58941b9807211f40ca81191485065601c80691306527413c41198072046414980692e7e260a08cc0391dae01a44c1890302322b6c31986270f85046601c8b13007227bc55f8b111dae0edc0348983120614dc0408adb07ea189c3d3838f0d9200e448186cb0b6e0d9c5824069807227bc4818069052609e45218175065e046423e848f0922096402783d316262afcb658b1120e20e6c412902d1609046601c806904f2290c4f78175052615bc08c804f14ca06e208cc039065e01a413c80ff037e046412c84971ce5046601c89ef00d209e45218175052615bc06c8195065e02ac08c82bf180e036a197c039065a01a413c8a43052612242d181b9a3262c4a034c03900d203fc4f7974704b20cbc52181750372483c588833109060cd4196433180720cbc07f806913de290c0dc920f162203640ba974704b20cc419ac5a716265b2c3df90dd06a646f2198c0ff065a03e45cc8342865f06bc034c32f00d20cb2197c32f15660962197c03913de02ac2529075160a1fdc94a804e80d301a497f825880d300e44f79297160a15d494a804f232601a47168b12865b00e457e429380722c2a12cc03915e506e601c974715e615e425284b715fa013c29d81091609064e20192d7009d05ce44680da821302ac46a83910ffa5522075c03901d5029611c81552c29013e0848039009e25e40528a3902e62ba4b6b839715cd05ce01c919313ca162c05241098072) (ReplayFast.packedGroup 6 0x32220bbcf451e820f24646406587ee013c0bb817f00ca325a0bfc3c7079a32520bbc3f7009e3e2c64c83c91f0905ce12d8dfc829b380412d8e3c824b37fc12d8e3a823f025c0344117a01e0f2c8034109833a067c34240d9826a123c0a2409d813a05da05cc25704e1003e05c8191009e02acb7d882520e246a4007919303ca04040718485076a1bec2318917049e0a8415682b3096a360478b8f7f1dd902660a3964d01b5003e05580b901b2003c03490d10a72026450a81bc8133130c3818595009e148418d86450dee0efc1a984f5028e4abc8f8816f03da0884ac98125066e0262007c0d90156013c05c956d01c212a496c81bd06a605dc007848b049d036605c956d020102e602780ab157e15b43998363065e08cc29091570f661404412907109f657c40cd80670d1e035c15782a3095247b409a848b1efa4fb478b820b066e0bec7ac82cb1ecd02ae08f919305f202e4055818903be0a140ba80d900ce0d8c29c87030212013c29090db104a41c43d095f12b8a1a3c18f80d7055e1654254883723da14340a6848b27da3c5cab98691260a1ad2084c11f015606240ef828523260be405c870306c605d408490db104a41c4af895c5063e035c1e84109823e02ac0c481df050a464c17c80b90e0605d4277851b0e7a05cc0bf40d9823e02ac0ef828502ea06242b7919305f2299442b92df06c613ecb65804f051a053441287c5230a21e434781b8815702e48c982f9023e007cba3828d04d6053406c804f022e019c08480ab0509045eba3814d009e11fc25e9203031605dc0bf81830abd042629d810902fd036634d80b881575d1c0a6939700ce120c05580dd29ee202440687ff0f5a5b741c780d92e0a0a0206cc11708c102e608f919305f201a437a80d90312007c14680b9063a0a1205cc0d903125c1c033811f01b206248c99747029a007c1468483015609ac17c80b9071e078caa440b9823e464c17c80d90312007c1469747029a019c05c81af09064a9c0a387bd03321ec20d7c0d90312464cba3814d003e0a34200806709060be403486f5040102e603381eb01b206248c99747029a007c14682f900d21bd40bf80b9009e12dc0d742018a8a26820d7c1af0aa250041b08a2e83d7047c06c81892e8e053400f828d00d20a1446a853b1022468c0bf41e38ffa06668d494f68173047c06c81892e8e053400f828d090602ac05c967d040d062e0a6920305025d6206cd19305f201a437a811f000615bc14293af02ea209406c83630f423e0206cd11d20e2047c8c982f900060a140ba83610efa0664347831f0546035c06c806720c647b4254804f029a122c7c94173a9c60a3205ac18b03c602d410c415d811213c400240e998e635c472140df864e0bac1144097812e05cc0ae81ad0e3e076c00691f901d20a9204bc17302ba037c35c81db040a06b436f887103d604b4027927f012d05760ed820502e606b436f820110e2013c93f815d0c7a28d40f5812d012d0576102815d054908060ed820502e606b4100858704060a94a8f80db012a4d2c98142038402161c0ed8173001a18f421286b905a22abc25f42019212076e0b981ad011224dc00241ad802e05ce0db8089262e1334154415d820a0cac8c980170dae1b74144823f2442103c42190a70d6204b4a0780a281d30a240db80170dae1b74102823f047a488420788432696028c30886b0816314dc02740a98ca625ac33e80e8812f367463a409384724f3c06d4091846205ca037c1f3000101967c183cb1f1501360ee81db042a00ba000c04d02ba00040218447101e17d41d8852912a2034c049809700de024428883b907b60194b5380a8812301340ae8001088e5c4c40783b10a5201bc5c888ab11a20352037c04d02ba00044078447097601ba000c09102ba0134136804f09760004044409182ba013403381ad0162024449a80d4835b0574267804c82bb057403382bd00d505760d6804d02ba004c1238089009e0006000932f11a106b625a815d809a02b604492210055013602680048153262c34640658a9e193c3a18786809b0aa4032804d015212ec0ae804f0112421c13640a9826e233c35b4065809a247c3568136809b019c1718065040606b405480ad009a04d40aec4390d5a0802083c4ad009d01be033806b00de0224083852502b9080625682f5009d06b60d68265040506ee0ed8c6705ae31ca09cc1390376019a099c1331a1e019a0a4c14901a102d605a824c83c7084c100820c8317083c0c581fd03c5090607a8241078e00ba136c26d05e900061fb8001009d0cce25d804e86630edc02742d980261a0a033d19300cd08d62c2824a83c3014401e82d88253015c0d440eb904a209c067d1a90902038cadc956f11b6116a052c03b267216e40f0401f819e029400f81b4819f114c09440a588a6029400f812904a9029606785810b4e166c11a949d014a0484aeb806901d60a141ff804a814b5d1c91084a5019e153423b8699014908d60679747244201042a684a5019a024423b8699094a033c2a680a5a7ee15442a781c7003e1ae42f880a4835f06bc2d74039807208d2188c0390a150c2e01c830a860700e43db42f980722c52045c03901150b6e01c8a3a858f00e418842998072291a146c03915fd0a1601c8a44850300e47d44035807200d2135c0390851099e01c93b8837f)))) (q (q (ReplayFast.packedGroup 6 0x4ec03341a98666019a041c08300cd02060408066818f031c03341a5896a019a0d0c4a900cd04be097806682430484033419d897a019a093c12700cd04c60988066825b04b4033407980f2019a0ccc1b300cd02f605e80668187030c03340bf817e019a095c12b00cd01b60368066832306ac033407780ee019a054c1cb015105760ed815c829b05340174125824a03d2052c21d014900660e58018830f0a0c3a041859ee222720bac415030905260a4971682e3152c0cc416d89e209d20b2c1db030d052e0ed82e6827f076c346406f83b601ba094c1db03e5048e0ed82b8810f0f14043411f878a0ea208bc3c5075d03ee1e283aa809f0fec02740f987e6013a075c4a1009d039e1f1804e81c30f9402740dd873e013a067c3d9009d033631f804e817718ec02740838106013a04cc627009d01f6319804e80f70f84027407387de013a01bc073009d00d603e804e804b0ee4027401d8a6a013a00ac00d0ba900460e483de801f045c6564003803a003c0018035118614ac381802501560d4c261801103a2165412881e3006e0c6cb62804f0a4201ec1b880150c6e088203dc0ab2af6209c883829914c64ea201ac00f0006009405581e3006e01a48c989c50531009600e800f00060944010401d801e000c41f800f0006052c0f18037142a213405586d1023d0056350955a801f078c00780eb002a1dd400781e3004a0d4c04b80aa802b1dd400781eb03c6003c0348313002a204401091a3036100560ed81b700d21bd40f18363001e0c4c00a84fb2be252e4033868f01ae00844988a8527d206c411d804f0c3225a2007c015001e2afc1b180ab03b60074034883308f2209403395f10d1e06dc7d5401d801e2afc00e80aa801f464c03d8703006a02ac00a817503c6000c1a992bb0432538c027800f0a4206fcb1d84f480f700d4055801503c601a429188331052208403d830d062e036c36788132b161c5c10c9709009d01ee01a80ab03c6000c03d835305d901ee01a80690156003c29b807a801f00d4007407b8a460d4c0b884f5061e026201ac01d006a01a2010c1db0e7e008201ac833104e188c8c980e103b61cfc8d181bd004314b405d80fb05c100760f18096802b00440f181cd003a02ac55f8014803b00440f181cd03b6464c04b81b700d224042c28190802b464c0f24003900e000c00881cd06ea00540088003039a0a7404b80690dea076c196800323de0dbc0bd873f027e0e4c17480f1050e0b14011823b02da15e40d8814b0da2126492f83cf01b60c3430c88a300f608e200ac0ab0022000c0e6837507fd004622b80cf006a033c03380dd03c6004410691ef00230084067845701f205940ce80112b32087a008c1650252033c22b80f9033a078c105829d0d2a000c00a964f0042019c003801100ae101c03486f50436087c012801d06a608fc05580e7046a048c0d881510476033466a40e786a602ac03480e70b6e06c40a8906f24be052c16f8db282cb033c22b8a7901f104a6067845701f2082c0ce816520d204a4a07936d04a90596067845701f206740f1820b00420594984821e82cb000c2cc85b90e1a183c184831b02ae49542a584c304fe00744b9830a8043082c067806701ba078c22b85630042195435284710c22183c0d081a901f20694184816529a9068622b80cf006b019c06e81e306de0812010c5630416033c0f18457006a0d8401080f903425b6414e40218416033c03380dd03c636440108695053a06fa01ac563019e019c06e81e3006a06a60d4820d837e35ca01ac20b019e115c07c80030e7e07aa010c1a30416033c03380dd03c6115c6b78695006a49d4010420b819e019c06e81e308ae302410241958c82013a075d1930041033e8c980eb032a000c10580cf001e0a62105c1950ade03ac02781e327de209488e91a9090a0ed422b86952c2211748fd80e30a82083c19784b5041906560f1802122ba08a2075c1e301d602ac067820b032a00dc0d5820b03c603ac05580cf032a29e401b420b83c603ac055809700d2033c37a84bb041615bc34a8457090253e4487820d853e0aac1588f8f1e2e503c776420b8006082c0ed82cc819f078c04b806903b60a7401082990ade148c0ba90db104a209c06782cd049d03ae0f1857b041a0864111829d0042038414c8175095e093c24080eb0b41088e0f1820d0432088c1ff4229832a00da111c7330d2a078c0018abf119a0944257820e843306c40de8003157e20fa106c20d24f2146c1ff420f86420b6a106c1e3053a008495e829883c7078c8c9858b0155082e0ca82da840f12dc0274205837e564203fc07f00cd080e39887330156076c41e4201890653da0f5c3ff0155078e0ed8a10832b1a540ca41df8e9e02aa0c8c1db036e148c0c881df13d6040416381b90da240b437a885108f21c4c41280670c3257c434793e883bf076c0db8523106605d496c8825105206f4838882106c611e4baf95c50dea57c4033822301ae1a3c25493e908ee18642a6846f0e2506e608082330dea0ca2079c0f3026f04dc03341ad833e012495190870bfa3c640d685292aa622620d7ce3103ba0b5c72141ad809217f478c872f0311067e01e81ad0bf242640ed800d04b1066e6329579021e337a0ccc55900ea112a0c5c91f2e2d062639f824a83074c1404fc09f000105fe64583c7079a) (q (ReplayFast.packedGroup 6 0x4f1c35982552326503a0d7d747034d06b68538451080a00520d3c7d30bfa01240b380850222071c18b95530e5e1b2408180cd046d040e0f381e90e92103c12982ff0205067e14481ac833717f402487d3071e017c0428167051202ac0cd80570ada1fec24d814c833701fc04282b700ad063e0c5804a831b5614011417f84aa026c0794177812a135206cc29302fe05da039c05b01b2120c00f814c8007000c039418b800606e206cc00301b100e6001803882eb000c188417380060c0a045c0030115053e00188be829b000c1194149800627aa080c0030201012e001804a821f34a40878c9a828b075c03141398be20c12086c175038204347d041358156030c0474127827a39ca061c48701850496a588776822302c429681168217000c0a289eb074a040207fc083009903f644780fe81eb065402a40d38bee263a061c491039901e621c816680cf21fc0a1817880af000c0a2402d86aa0512005c0571ce6002c00b8e4501b6257c06680671c0e034c73e868300f200b473685e929bd00b60b380c30059019e7228e730456075463a81130792019c73680c702cd034e330810500ae005c06d80cd0c52002c4af8e45029e39cc0e781b500c6034c73683c918ea08b41e040d3812a2f345e58e730086045c0b38583018e10cc089810b18ea35cc19c81e080af015c052800b80163912052c6830d7101ce09a847f0465015e73980171c8a1ae406d800b0cfa01e402b8067005a09e404140579ce6391403c86b9001619f400b80db04f6030c05e8e2f014a0a440418e1d00e60a4c45580570662034653c80fc814b059c13c40798226042c0888c750b6635ca02dc003026900b6033808300f2059a005c00b009a00b402d9717014a020c48980d1049203d4085818c81a3389c0858d62814b5334000405ba60a247c09c402d801601341798029012a231406686b28017013405280d3005a03440058653027e18d402d402d805a029406981db02da17dcb8b804102ce04941248126824b38941e383c91c52238c63140d383b603d40928263049239bc0b68e26814b029407a8263049209847378e27260a33a2052c053014a004c0698263024f0904471800081a745ac73588e3079231c2052c0a5031604e2052c053088e0294120824901a64c1471240d3878e4c1471440a591c631d41e48e6c80b717d40a68241078e05ca026c0db002f07bc026805b024e017c052801701a607ec709811323c6019a069c017009a049c052805f03de478c069412783de016c026801701ca54348f1812681cb016caef92db0099005e0f780170292013435682a6802f005c0728c74824f312c6328067022231b2072c05b1c3a07ec72240d38336019a052c0a503ea07ec6f940a580b65734705408d812a504a00bc01700b6577a00bc01700b624aa00bc03b009a235c16a80170156053c73e874f1d01016e02680a5009a182c0f79093009a04cc04681ef00b65ad2052c60b03de2fe2046c1ef009a182c5fc957480e7314c09d405381aa002a026c1af005e014cb15804d005e06bc029962b00e60bec01781af00a658ac052818e80a707f40f88e00809b00bc112807303de014c05282fb009a3ffc04d9093056a29e430a9415016e049c239404d83de00bc1128053033e069c0f1402f80e607bc0e8802f009a19742fb808d029224a42e08132811b09d4069404d811a00bc0e88073009a09cc069c2fb031d0136026808d005e07bc12a80530076071c07280530076071c3a48bf911be16e4a89404d805e07440d781ef009a034c12a8133013629e40e240d383de0104a7581bb042a39e416b8e46811b00bc0d781ef0582052404682f3012a1acc02081a501a500be03981af03d6077474481e5005e07dc0fe81f31c2d07de73a81f38e9e005c05541eb83ba00ec0f7950483a306bc03982f703ba3a240e881e59c3607f473c41d180e606bc0e882f703bb077410a83b283bb38540fd8c6e83a306bc039815b05ee11a4177802f83fe07f401741af80e638f40e88e831c1607dc6f9803b03de54140fb8df303de06bc12a8e891c86077471f874f074e02aa0d7cf312886337c7448e4303ba38fc3a780ab24fa44242c292a31c72107c253829b2bb606ba0e8c07303de029417d818f1c6e29dc12e81d1044a014c0f1cb7d2ab6077e00182c683a3077479894431c7e0bcc11e81c502663a24721927d03bd071602b8fff1efe02dc0d086b2814b0bdc039c1d100e638f47198217014a3192039c1d11d9607bc0e280730cba078c109821119d631bc130805304ea38a45be82971ced078e0f78ecb00e6071432e8ce304c209d4b378e2283a307443ce8e5103fa383a0e8ce3d0e4a38ca052c0a51d9501ce0f78073042607f437e8e0f00a607445be86b31ca6049c1518d6683a33b2c0f7807304261bf401d81fd1c1e014c5da8bb7010e02c430981ef00e6084c0fe8e0f17f21bf2039cecb1ca208440fc8c6f1c2a014c0f6803b0c221acc73b8073024e35b2039c6110d66014c5df8bc1010e01cc30941c5838a084c017419f9cca37ec1048e3681f303e40cf804e81ff100c07f41b1817606c20e4c1a9052506fe29685432aa506f629c841c836f067490941b38bf2045a0d8c0eb066203e2012c02501f106ae00e8331009d03fe1988474810f03fc04340f781fe03da09ec0ff037d019e09e80668277) (ReplayFast.packedGroup 6 0x1e013802f0052126c144843f0192001c000813d0b32004401e8239045e4ba431e802b02b200ec1f6871d2e3900f6191815712321ba406f4011805e00a4000813d051202ac21f800708fa09cc008830d0646055c03489190d9e03b40854011805200bc0eb80c9088204140608001027a009c144843f000e00f431e8539107608dc0038ebf0db2004201ed2e9027a1664015815900765c742a183f129f6425c183403b815601a436784b30dd23f140af82cb1fc500ae05580690d9e2464374802a804f00bc0148441020a0a24217843f01920304003800100e2008c264802702c204f40aa8163019624649aa80b3067e1b1c0da90ed03ae0f7403481c3059d009e0178029018211040648289087e001c0828071004602ac013822703ae09cc01d80690d9e00f448c86e9051d00f62cb81430dd20b94724403b820a008c29c911b0b2e050c2b0804e804f019c01d802727f500ee191815b12321ba2003c029000d005e1788016805f0004083802900761a240a280db00c204e424d802f0b72424c01f85fb03b20a24055803d038100fe1b58075105d00be014803b0d12018c01782890002126cba3813d01564f5c01f402f807600a40eb80db0be200ba01dc49b008a00ec0009417029e35ca022c49b007600a400380010d061f7412a88c100ea068a01dc03b2e8e0004014800709360594055803f827a015c0a6829d0ada215a01dc0012e8e04f401d82670506054a01dc0012e8e4f5c09e402b8386057a014c02b00760104154803b008200a4002403b823a1104022402b805600a40008177000900a601480010882247c1614029811200ec0e38029007e00ae1548441005500fe000808911c65d1c09e804d087a034c32985f70d5200fc024404d91ba0012024c8fd0b3213fc928817b05160232014c0010052126cb8b807527bd00a600084d5012a11040144001834a0004021808905520014024891f026d012603f88e300b9010e34180428003000402480c7019a01f44c68088809301247398049018e02fc095801303061ad446282768093031c05f804d02560484ba38013009247b4462809e809b0004063804d0276238c029404d818e244c0374001818e004c05f8083000204ac03d804d015e01e2000c00100ca092406c4083a60a2314359404d81b6013415d806480f7031c00981c9025603fa03cc2410105017635c80d30111010e021844e809b04ac026405182fa3e5a023c6830d69010e00d8062807b01440434009866e06d2003c01b000e0384073800901b60c5c0494009800e039c070801b105e006c003807b01c2033c07393cf16b20bf461d848d16bd001e00d805d007a04bc03180790012097c16985f5023e001c35480a9026204bc18280a30126130c0c8852d05f6077c61980a0807b037400d82d30086001c023803d00363eb408f85b90cfa05140534047807a026c02e813d0b32006c261852d01ba001c021804702de028618280a30c260c5c053408d8b320ce44b1403d807a006c02e815502c258542fc8167003600f403c843b06d610ac21b809b00ba05840aa813d0b32585460181b30986494202ec01b05a6028402e8007008600f404681a101a204ca046c05d008600f400380a114f202dc099405d81ea028402e801b00f2023407d84c3241201e40e58063025a028c29689a5258e52c484b802281eb006c07a804304bd03d603c81b4814f029c06d40a1801203d202ec0a100ba011c07ac0790036037405e806281bb01e404640a783da20ba050c047086e137407d405d808e01e40468047014e482403c801b0342018c09680930146017417b826e80bb006c02381b5014203ec261805d24a205e2053c01b05a5023600d82d3011901e62fa80788137067400f97470036023433e8167000e0024021803d01ee0b0a046c063036a010c04640758136014407b404f8e92094a024c057090a053200dc0a70fa6013c0d3801b085610dc21d8439035e17f40248075038e06940838255022e017496580dd027a032c084833f067656143e440dd814e006c0d3810700ba06bc2fe80490222066c0b540cb827a16640848564814f1f4c0278323034e006c21d84390bfa1c9c31682dd04aa1084207404f833e069c00d842b086e10ec21c81af0bfa01243e98075038e0694083811701ba095405580690d9e04f42cc80cb00e2013c2b280a70219032e2cc81090aca0cfc053958501961b1206ec1a7003610ec0d7819b1181013e03881511181006e3e981a70bfa012407a8117038e045406e917d003601c40cf804f0b0602ac03486cf202a3e8465a8113018e1b240d640f58fa6033408a86b8809f03742fe804902221f4c0928085032a03d428a804e824b1f4c06e85fd0092596c08b41158d06069a06ec1a70d0617f40cf80dd217a1ba405383f129f6069c85381150b0606bc2fe804902221f4c03a812525a60504ad280f3018e1c2c0a8c17b027905062cc8553027a031c2284115835e1f4c03f819b022a166409e4125838e050406380c1112a04949aa813c8283071c3ca817f031904560d781a70fa6012403a81c700fe066c2c885b5022a04f206ec1a7214e06bc3e980490bfa071c19180dd022e01742c186d9259606b4063911b027a166442e40dd8fa60c8c0d385fd009204440cf807501ba02140ca90ed0356013c360851109e64aa40a881410e16))) (q (ReplayFast.packedGroup 5 0xc002863d0632024c11b801b03ae075408181c90d92230c00ec6cb1d86052200cc01501b6006418d8539226e074c98140198002001402d856b002a01a429187b3104a46a400c813723de06840d4804b2aa2053200cc001000a016c2b580690a461ecc41280d70322012c8c9810103be52e200bc371030d0056121800300fe01b40aa80770e92237c0118009847a0a52001c009000202b4000812303b603540b685f7027e1934154812f024201044a9865d013a1adc74c80030199004e18d85390e06130c46195ff0dee0052003c0810176001c00d8092801300040ae82a8800b0014025800900ad004600e81b08013000400f919300b6077c080814d04061a5420080e30efe1f043e2880b10f2551c232400781760722002c19900ad00060038005014a001400380012e8e004c0048011052600d400b8085016200dc06d8025003205840f68091016a106c1349443005a05d405c40198022001c00980050526021407280da802f0af4000401180020af40038013000a0142004c289015500160028007001205840054009800a0c3430c8289002e01a4004801100321b2c38a885b22465d1c055958d00ad006600082890156001c04781131f4201ac3a78f9a8023004406d8005000e000434180c505823e4c4a5810e8013004406d80091935005e00880db051202ac00280010e4202ec00b806f00c21a0c0e04017800a056c39092db01bd004618b800480130afc0004005800a5d1c00380110001001600b80070012001435382d90d06064c00c88e3013d001600386b502f6005c00481c7000e51d42f886e502e21d742cc86990baa0014020870b06fe065c19295db05924b6c07e81c3048d00160038005008500260038017018a06d403180270062032400485ed06ba0912004c1051b560c54004888f0739009e0628028802f00340158027002e05ec2cc8007005e00cc35a80890cde238c04f803b089210d432e86290ef100ee003891f01e500ce0138007008d00be0038013008d00ae00b97470512001c00085ed0bd604d2014c0070d69009e3538017004e17c42f685ef00c6022418a9615019200ca013c6a70c0a5d1c082815302f61664144800700024c243528253036a172c0b888730156030c2c1910f011d005e0bd809900fa005c2a7827d004e054c9848118802f005c013c0cd000e1ad402388b90189005e03e809902f6166400386a7020a054c98486a5036a05c482c4011827a002a003c001000e036c0838061057e326c017800701b6126cba38017082e47ba003d747005e00a414484410182000424d8105004e001c18b80ab02d2165ca3996f500d21ba436780f701d1) (q (ReplayFast.packedGroup 4 0x188c00680210071002e000810100d21bd402b805b21c2209488e921d21c60a847c94009803e0cc492c800b015602c4001812700ae16548c98101001229e4034923f21c630d4159868f0a2e3c1c180805880170004058805b00ae15ac001812723260404006809701f201a430c807d01321bd486b85d5061a0d72004c3310b2a025c05d801103561c0c18d915b0c8a1692003c7030b3247bc1b78181061214e42bf400586c240cc0ef4003800629e48c980050006005c0d0800a800b000400181b7012e02ac02b805b232604040028665207602048708827220e04a42694005800606dc02b8001001a016c81d807f00da020403b91f1028e488c0a48543017a0022001c001000a166c00180150256048402d91ef232604040078097063606f40558007028e1ccc0ef9223284e05240a683930025003e0008003002a00148c9810100b615ac03493af1052208437a85230256003c011801b0c721c4c18686190125005e0c78068802b000400a8003000a016c2b5801900d2148c3d98827220e008c007801b0296018c05586610cfa1d4400b87330201003e03480232326003a011c6cb0d9e1b4405581490b0a0622007c00100d2040437a800500b615ac29187b310522084389861903220724025848b0316068400740198002006402d80150486) (ReplayFast.packedGroup 3 0x100b6001c0a68401001200148c98101000605cc34a962d0f4a206c02b8203040e26841eb86f501b61be403440078002000c8c98101003e015c02d92df0096002400280eb000e01a487088310f5a209488e800d23de003c06b80f101de02ac921922f0292046c02f8061037e036a004c00100e6000a002c0012326040402d8003001205340b986952c5a2094002805701164e9404b852300d10016000805b232604040018201101621d4101800527fd0026001801f024e002400580078002007c02b805b012e1c0c18d8007030a18f400e80548017007c0049193001602ac007c001003e015c02d90e1104e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37637 : (runProg 6 (evenMask 217) (s37637,get4 s37637 0) p37637).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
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
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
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
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h26 h27 h32 h64 h76 h78 h87 h88 h90 h91 h93 h120 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u75 := (R u107 (R u91 (R u76 Z548 76) 91) 107)
  have good : Claims4 f s37637 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3675,(R (R Z7814 u64 64) u128 128),(R u1 Z3 1)⟩,⟨Z998,(R Z5167 u78 78),Z998,Z998⟩,⟨(R u45 Z1892 45),(R Z6454 u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2576 49),(R Z7302 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u76 Z185 76),(R Z4009 u32 32),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1140,Z5324,Z1140,Z1140⟩,⟨Z2051,(R Z6794 u88 88),Z2051,Z2051⟩,⟨(R u120 Z2775 120),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z354,(R Z4572 u32 32),Z354,Z354⟩,⟨(R u91 Z1401 91),(R Z5773 u32 32),(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u43 Z2224 43),(R (R Z6945 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3033 107),(R (R Z7545 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z677,(R Z4863 u32 32),Z677,Z677⟩,⟨(R (R Z1675 u88 88) u128 128),Z6094,(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u109 Z2358 109),(R Z7112 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3258 u128 128),(R (R (R Z7666 u64 64) u88 88) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R Z5192 u78 78),Z1023,Z1023⟩,⟨Z1964,Z6552,Z1964,Z1964⟩,⟨(R Z2653 u56 56),(R Z7321 u16 16),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4132 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1157 23),Z5417,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u120 Z2081 120),Z6849,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2827,(R Z7424 u88 88),Z2827,Z2827⟩⟩,⟨⟨Z381,Z4648,Z381,Z381⟩,⟨(R u76 Z1458 76),Z5810,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u43 Z2247 43),(R Z6976 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3093,Z7583,Z3093,Z3093⟩⟩,⟨⟨Z758,Z4891,Z758,Z758⟩,⟨Z1771,(R (R Z6168 u64 64) u128 128),Z1771,Z1771⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7179 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3378,(R (R (R Z7687 u64 64) u88 88) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3799,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1088 93),(R Z5272 u32 32),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1985,(R (R Z6700 u64 64) u128 128),Z1985,Z1985⟩,⟨Z2674,(R (R Z7340 u16 16) u88 88),Z2674,Z2674⟩⟩,⟨⟨Z283,Z4224,Z283,Z283⟩,⟨Z1213,Z5483,Z1213,Z1213⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6896,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2924 113),Z7449,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4752 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1513 93),Z5855,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 Z2309 45),Z7002,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3143 109),Z7613,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5071 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1830 107),(R Z6276 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2510 113),(R Z7227 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3464,(R (R Z7729 u64 64) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z160,Z3868,Z160,Z160⟩,⟨Z1109,Z5298,Z1109,Z1109⟩,⟨Z2020,(R Z6765 u16 16),Z2020,Z2020⟩,⟨Z2734,(R Z7368 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u23 Z317 23),Z4340,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u26 Z1319 26),(R Z5754 u32 32),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2201,(R Z6921 u16 16),Z2201,Z2201⟩,⟨Z2986,(R (R Z7487 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R u76 Z608 76),Z4781,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1572,(R (R Z6028 u64 64) u128 128),Z1572,Z1572⟩,⟨(R u109 Z2326 109),(R Z7054 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3193,(R (R (R Z7642 u64 64) u88 88) u128 128),Z3193,Z3193⟩⟩,⟨⟨(R Z933 u90 90),(R Z5100 u78 78),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1874,Z6336,Z1874,Z1874⟩,⟨(R u49 Z2527 49),Z7263,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3550,(R (R Z7767 u64 64) u128 128),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3682,(R (R Z7829 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1002,(R Z5173 u78 78),Z1002,Z1002⟩,⟨(R u109 Z1930 109),(R Z6462 u88 88),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2604 113),(R Z7307 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z194,Z4016,Z194,Z194⟩,⟨(R Z1144 u88 88),(R Z5374 u32 32),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2058,Z6811,Z2058,Z2058⟩,⟨Z2779,Z7406,Z2779,Z2779⟩⟩,⟨⟨Z360,(R Z4584 u32 32),Z360,Z360⟩,⟨(R u91 (R Z1411 u75 75) 91),(R Z5778 u32 32),(R u91 (R Z1411 u75 75) 91),(R u91 (R Z1411 u75 75) 91)⟩,⟨(R u107 Z2228 107),(R (R Z6958 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3042 107),Z7559,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z694 u16 16),Z4868,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6100 u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2381 u78 78),Z7147,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3263,(R (R (R Z7672 u64 64) u88 88) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1030,Z5206,Z1030,Z1030⟩,⟨Z1969,Z6586,Z1969,Z1969⟩,⟨(R u120 Z2661 120),(R Z7327 u16 16),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z261,(R Z4160 u78 78),Z261,Z261⟩,⟨(R u23 Z1161 23),(R Z5467 u32 32),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u120 Z2085 120),Z6863,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u120 Z2869 120),(R Z7429 u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z388,Z4668,Z388,Z388⟩,⟨(R u93 Z1495 93),Z5825,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u107 Z2270 107),(R (R (R Z6981 u64 64) u88 88) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3101 u128 128),Z7592,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z776 u75 75),Z4896,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1778,(R (R Z6230 u64 64) u128 128),Z1778,Z1778⟩,⟨(R Z2482 u128 128),Z7189,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3395,Z7695,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3816,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1097,Z5277,Z1097,Z1097⟩,⟨Z1989,Z6713,Z1989,Z1989⟩,⟨(R u49 Z2688 49),(R Z7351 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z292,Z4236,Z292,Z292⟩,⟨(R u93 Z1299 93),Z5489,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6904,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2942,Z7456,Z2942,Z2942⟩⟩,⟨⟨Z477,(R Z4760 u78 78),Z477,Z477⟩,⟨(R u93 Z1517 93),Z5862,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2313 109),(R (R Z7008 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7622 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5079 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1850,(R Z6288 u16 16),Z1850,Z1850⟩,⟨(R u113 Z2514 113),(R Z7236 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3489,Z7739,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3876,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1113,Z5304,Z1113,Z1113⟩,⟨Z2026,(R Z6769 u16 16),Z2026,Z2026⟩,⟨(R Z2757 u56 56),(R Z7377 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z331,Z4364,Z331,Z331⟩,⟨(R u26 Z1323 26),(R Z5759 u32 32),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2205,(R Z6926 u16 16),Z2205,Z2205⟩,⟨(R Z2995 u90 90),(R Z7502 u88 88),(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨(R u76 (R Z612 u75 75) 76),(R Z4803 u32 32),(R u76 (R Z612 u75 75) 76),(R u76 (R Z612 u75 75) 76)⟩,⟨(R u93 Z1602 93),Z6042,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u45 Z2330 45),(R Z7059 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3205 u128 128),(R Z7647 u88 88),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u91 Z971 91),(R (R Z5150 u32 32) u78 78),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1878,Z6352,Z1878,Z1878⟩,⟨(R u49 Z2532 49),Z7288,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3620,Z7777,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,(R (R Z7839 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1006,(R Z5180 u78 78),Z1006,Z1006⟩,⟨Z1943,(R Z6484 u88 88),Z1943,Z1943⟩,⟨(R u113 Z2614 113),(R Z7311 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4031,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1149 23),(R Z5379 u32 32),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2067,(R Z6819 u88 88),Z2067,Z2067⟩,⟨(R u23 Z2802 23),Z7413,(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨Z369,Z4596,Z369,Z369⟩,⟨(R u91 Z1444 91),(R Z5786 u32 32),(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u107 Z2235 107),Z6962,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3067,(R Z7567 u88 88),Z3067,Z3067⟩⟩,⟨⟨Z724,Z4877,Z724,Z724⟩,⟨Z1742,Z6120,Z1742,Z1742⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7171 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3328,(R Z7676 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3764,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1037 u88 88),Z5217,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1975,(R (R Z6600 u64 64) u128 128),Z1975,Z1975⟩,⟨(R u120 Z2665 120),(R (R Z7332 u16 16) u88 88),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z268,(R Z4170 u78 78),Z268,Z268⟩,⟨(R u23 Z1165 23),(R Z5472 u32 32),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u120 Z2089 120),(R (R Z6880 u64 64) u128 128),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z7434,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z397,Z4700,Z397,Z397⟩,⟨(R u93 Z1499 93),Z5830,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u107 Z2274 107),Z6990,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3105,Z7600,Z3105,Z3105⟩⟩,⟨⟨Z811,Z4903,Z811,Z811⟩,⟨Z1782,(R (R Z6248 u16 16) u88 88),Z1782,Z1782⟩,⟨(R Z2486 u128 128),Z7193,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3451,Z7713,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3858,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1101,Z5283,Z1101,Z1101⟩,⟨Z1993,(R (R Z6730 u64 64) u128 128),Z1993,Z1993⟩,⟨(R u113 Z2713 113),(R Z7357 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4252,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u26 Z1311 26),Z5497,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2177,Z6908,Z2177,Z2177⟩,⟨(R u26 Z2962 26),Z7463,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4765 u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u26 Z1537 26),Z5872,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u109 Z2317 109),Z7018,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3179 u64 64),(R (R Z7629 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u26 Z894 26),(R Z5086 u78 78),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1859,Z6300,Z1859,Z1859⟩,⟨(R u113 Z2518 113),Z7244,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3498,Z7749,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3881,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1126,Z5311,Z1126,Z1126⟩,⟨Z2041,(R Z6775 u16 16),Z2041,Z2041⟩,⟨(R u120 Z2764 120),(R Z7386 u16 16),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z344,(R Z4560 u32 32),Z344,Z344⟩,⟨(R u26 Z1327 26),(R Z5763 u32 32),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2214 43),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2999,(R (R (R Z7511 u64 64) u88 88) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u76 (R Z616 u75 75) 76),Z4808,(R u76 (R Z616 u75 75) 76),(R u76 (R Z616 u75 75) 76)⟩,⟨(R u93 (R u91 Z1611 91) 93),(R Z6054 u88 88),(R u93 (R u91 Z1611 91) 93),(R u93 (R u91 Z1611 91) 93)⟩,⟨(R u45 Z2334 45),(R Z7066 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3209,(R Z7653 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z990,(R (R Z5155 u32 32) u78 78),Z990,Z990⟩,⟨Z1882,(R (R Z6400 u64 64) u128 128),Z1882,Z1882⟩,⟨(R u113 Z2552 113),(R Z7294 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3639,Z7783,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3713,(R (R Z7847 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1015,(R Z5185 u78 78),Z1015,Z1015⟩,⟨Z1956,Z6514,Z1956,Z1956⟩,⟨Z2628,(R Z7317 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z231 65),Z4044,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1153 23),Z5407,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2077,(R Z6824 u88 88),Z2077,Z2077⟩,⟨(R u120 Z2816 120),Z7419,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R Z377 u16 16),Z4624,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u91 Z1448 91),Z5794,(R u91 Z1448 91),(R u91 Z1448 91)⟩,⟨Z2242,(R Z6971 u88 88),Z2242,Z2242⟩,⟨(R Z3077 u64 64),(R Z7573 u88 88),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4882,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1754,Z6145,Z1754,Z1754⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7175 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3357,(R Z7683 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3774,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1041 u88 88),(R Z5268 u32 32),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1981,Z6684,Z1981,Z1981⟩,⟨Z2670,(R (R Z7336 u16 16) u88 88),Z2670,Z2670⟩⟩,⟨⟨Z272,(R Z4188 u78 78),Z272,Z272⟩,⟨(R u23 Z1172 23),Z5478,(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2093,Z6886,Z2093,Z2093⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R Z7443 u64 64) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z403 u88 88),Z4708,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u93 Z1506 93),Z5842,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6997,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R u109 Z3134 109),Z7607,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u76 Z821 76),(R Z5065 u78 78),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨(R u107 Z1818 107),(R Z6260 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2506 113),(R Z7215 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3456,Z7724,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3862,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1105,Z5290,Z1105,Z1105⟩,⟨Z2006,Z6741,Z2006,Z2006⟩,⟨(R u113 Z2720 113),(R Z7363 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u23 Z308 23),(R Z4329 u32 32),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u26 Z1315 26),Z5502,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2197,(R (R Z6916 u64 64) u128 128),Z2197,Z2197⟩,⟨Z2975,(R (R Z7478 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u76 Z604 76),(R Z4774 u32 32),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u93 Z1549 93),(R Z5984 u88 88),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u109 Z2322 109),Z7032,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3183,(R Z7637 u88 88),Z3183,Z3183⟩⟩,⟨⟨Z928,(R Z5094 u78 78),Z928,Z928⟩,⟨Z1864,Z6314,Z1864,Z1864⟩,⟨(R u49 Z2523 49),Z7253,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3531,Z7760,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z179,Z3886,Z179,Z179⟩,⟨Z1130,Z5319,Z1130,Z1130⟩,⟨Z2047,Z6780,Z2047,Z2047⟩,⟨(R u120 Z2771 120),(R Z7390 u16 16),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4568 u32 32),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u91 Z1390 91),(R Z5768 u32 32),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u43 Z2219 43),Z6936,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u43 Z3011 43),Z7526,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4859 u32 32),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1663,Z6068,Z1663,Z1663⟩,⟨(R u45 Z2338 45),Z7098,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3234 u64 64),(R Z7658 u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z994,(R Z5160 u78 78),Z994,Z994⟩,⟨Z1887,Z6440,Z1887,Z1887⟩,⟨(R u113 Z2556 113),(R Z7298 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3654,(R (R Z7793 u64 64) u128 128),Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3677,Z7815,(R u1 Z8 1)⟩,⟨Z999,(R Z5169 u78 78),Z999,Z999⟩,⟨(R u109 Z1918 109),(R Z6456 u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2579 49),(R Z7303 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z186,(R Z4010 u32 32),Z186,Z186⟩,⟨Z1141,Z5325,Z1141,Z1141⟩,⟨Z2053,Z6801,Z2053,Z2053⟩,⟨(R u120 Z2776 120),(R Z7399 u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z356,(R Z4578 u32 32),Z356,Z356⟩,⟨(R u91 (R Z1407 u75 75) 91),(R Z5774 u32 32),(R u91 (R Z1407 u75 75) 91),(R u91 (R Z1407 u75 75) 91)⟩,⟨(R u43 Z2225 43),Z6949,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 (R u91 Z3035 91) 107),Z7547,(R u107 (R u91 Z3035 91) 107),(R u107 (R u91 Z3035 91) 107)⟩⟩,⟨⟨Z688,(R Z4865 u32 32),Z688,Z688⟩,⟨(R (R Z1676 u88 88) u128 128),Z6096,(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨(R u109 Z2360 109),(R (R (R Z7117 u64 64) u88 88) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3260 u128 128),(R Z7667 u88 88),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1024,Z5193,Z1024,Z1024⟩,⟨Z1965,Z6554,Z1965,Z1965⟩,⟨(R Z2654 u56 56),(R Z7322 u16 16),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z244,(R (R Z4150 u32 32) u78 78),Z244,Z244⟩,⟨(R u23 Z1158 23),(R Z5464 u32 32),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2082,Z6850,Z2082,Z2082⟩,⟨Z2830,(R Z7425 u88 88),Z2830,Z2830⟩⟩,⟨⟨Z383,Z4652,Z383,Z383⟩,⟨(R u76 Z1459 76),Z5814,(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u43 Z2248 43),(R Z6977 u88 88),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3094,Z7584,Z3094,Z3094⟩⟩,⟨⟨(R Z772 u75 75),Z4892,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1772,(R Z6170 u16 16),Z1772,Z1772⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7183 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3380,Z7688,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3800,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1091 u87 87),(R Z5274 u32 32),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1986,(R (R Z6708 u64 64) u128 128),Z1986,Z1986⟩,⟨Z2678,(R (R Z7341 u16 16) u88 88),Z2678,Z2678⟩⟩,⟨⟨Z285,Z4228,Z285,Z285⟩,⟨(R (R Z1227 u32 32) u56 56),Z5485,(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6898,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2928 113),Z7451,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4753 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1514 93),Z5856,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 Z2310 45),Z7003,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3145 109),(R (R Z7617 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5072 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1833,(R Z6278 u16 16),Z1833,Z1833⟩,⟨(R u113 Z2511 113),(R Z7228 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3465,(R (R Z7731 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3873,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1110,Z5300,Z1110,Z1110⟩,⟨Z2021,(R Z6766 u16 16),Z2021,Z2021⟩,⟨Z2753,(R (R (R Z7369 u16 16) u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u23 Z320 23),Z4350,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u26 Z1320 26),(R Z5755 u32 32),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2202,(R Z6922 u16 16),Z2202,Z2202⟩,⟨Z2989,(R (R Z7488 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R u76 Z609 76),Z4784,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u23 Z1592 23),Z6034,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2327 109),(R Z7055 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3202,(R Z7643 u88 88),Z3202,Z3202⟩⟩,⟨⟨(R Z934 u90 90),(R Z5101 u78 78),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1875,Z6338,Z1875,Z1875⟩,⟨(R u49 Z2528 49),(R (R Z7264 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3566,(R (R Z7768 u64 64) u128 128),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,(R (R Z7831 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1003,(R Z5175 u78 78),Z1003,Z1003⟩,⟨(R u109 Z1931 109),(R Z6476 u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2605 113),(R (R Z7308 u16 16) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4019,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1145 u88 88),(R Z5375 u32 32),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2060,Z6812,Z2060,Z2060⟩,⟨Z2780,(R (R Z7410 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨Z363,(R Z4586 u32 32),Z363,Z363⟩,⟨(R u91 (R Z1412 u75 75) 91),(R Z5780 u32 32),(R u91 (R Z1412 u75 75) 91),(R u91 (R Z1412 u75 75) 91)⟩,⟨(R u107 Z2229 107),(R Z6959 u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 (R u91 Z3044 91) 107),(R (R Z7560 u64 64) u128 128),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨(R Z695 u16 16),Z4869,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6102,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7151 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3322,(R Z7673 u88 88),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3761,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1031,(R Z5212 u32 32),Z1031,Z1031⟩,⟨Z1970,(R (R Z6597 u64 64) u128 128),Z1970,Z1970⟩,⟨Z2662,(R Z7328 u16 16),Z2662,Z2662⟩⟩,⟨⟨Z262,(R Z4164 u78 78),Z262,Z262⟩,⟨(R u23 Z1162 23),(R Z5468 u32 32),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2086,(R (R Z6868 u64 64) u128 128),Z2086,Z2086⟩,⟨(R u120 Z2872 120),(R Z7430 u88 88),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z390,Z4672,Z390,Z390⟩,⟨(R u93 Z1496 93),Z5826,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u107 Z2271 107),Z6982,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3102,Z7593,Z3102,Z3102⟩⟩,⟨⟨(R u76 Z808 76),Z4897,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1779,(R (R Z6232 u64 64) u128 128),Z1779,Z1779⟩,⟨Z2483,(R Z7190 u88 88),Z2483,Z2483⟩,⟨Z3397,(R (R Z7696 u64 64) u128 128),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z87,Z3817,Z87,Z87⟩,⟨Z1098,Z5278,Z1098,Z1098⟩,⟨Z1990,(R Z6715 u16 16),Z1990,Z1990⟩,⟨(R u49 Z2694 49),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z294 u78 78),Z4244,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u26 Z1308 26),Z5492,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2155,(R Z6905 u88 88),Z2155,Z2155⟩,⟨Z2946,Z7457,Z2946,Z2946⟩⟩,⟨⟨(R u26 Z478 26),(R Z4761 u78 78),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u93 Z1518 93),Z5866,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2314 109),Z7010,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3158,Z7624,Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5080 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1853,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1853,Z1853⟩,⟨(R u113 Z2515 113),(R (R (R Z7237 u64 64) u88 88) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3491,(R (R Z7740 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3878,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1114,Z5305,Z1114,Z1114⟩,⟨Z2032,(R Z6770 u16 16),Z2032,Z2032⟩,⟨(R Z2760 u56 56),(R Z7379 u16 16),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z333,(R Z4554 u32 32),Z333,Z333⟩,⟨(R u26 Z1324 26),(R Z5760 u32 32),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2206,(R Z6927 u16 16),Z2206,Z2206⟩,⟨(R Z2996 u90 90),(R Z7503 u88 88),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u76 (R Z613 u75 75) 76),Z4804,(R u76 (R Z613 u75 75) 76),(R u76 (R Z613 u75 75) 76)⟩,⟨(R u91 Z1604 91),Z6044,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u45 Z2331 45),(R Z7062 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3206 u128 128),(R Z7648 u88 88),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u91 Z982 91),(R (R Z5151 u32 32) u78 78),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1879,(R Z6356 u88 88),Z1879,Z1879⟩,⟨(R u113 Z2549 113),(R (R Z7289 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3632,Z7778,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,(R (R Z7841 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1007,(R Z5181 u78 78),Z1007,Z1007⟩,⟨Z1947,(R Z6486 u88 88),Z1947,Z1947⟩,⟨(R u113 Z2616 113),(R Z7314 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4032,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1150 23),(R Z5380 u32 32),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R Z2072 u56 56),(R Z6820 u88 88),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u23 Z2805 23),Z7414,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨Z372,Z4600,Z372,Z372⟩,⟨(R u91 (R u76 Z1445 76) 91),(R Z5787 u32 32),(R u91 (R u76 Z1445 76) 91),(R u91 (R u76 Z1445 76) 91)⟩,⟨(R u107 Z2236 107),Z6967,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3073 u64 64),(R Z7568 u88 88),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z736,Z4878,Z736,Z736⟩,⟨Z1743,(R Z6124 u88 88),Z1743,Z1743⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7172 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3351,(R (R (R Z7677 u64 64) u88 88) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1038 u88 88),Z5219,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1976,(R (R Z6628 u64 64) u128 128),Z1976,Z1976⟩,⟨(R u120 Z2666 120),(R (R Z7333 u16 16) u88 88),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z269,(R Z4172 u78 78),Z269,Z269⟩,⟨(R u23 Z1166 23),Z5473,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2090,(R (R Z6882 u64 64) u128 128),Z2090,Z2090⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7435,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R Z400 u88 88),Z4702,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u93 Z1500 93),Z5831,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (R Z6991 u64 64) u128 128),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R u45 Z3108 45),Z7601,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z812,(R Z5058 u78 78),Z812,Z812⟩,⟨Z1784,(R Z6252 u16 16),Z1784,Z1784⟩,⟨(R u49 Z2490 49),Z7199,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3452,(R (R Z7717 u64 64) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3859,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1102,Z5286,Z1102,Z1102⟩,⟨Z1994,(R Z6732 u16 16),Z1994,Z1994⟩,⟨(R u113 Z2714 113),(R Z7359 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4274 u32 32),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u26 Z1312 26),Z5498,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2178,Z6913,Z2178,Z2178⟩,⟨(R u26 Z2965 26),(R (R Z7467 u64 64) u128 128),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4766 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u26 Z1538 26),Z5960,(R u26 Z1538 26),(R u26 Z1538 26)⟩,⟨(R u109 Z2319 109),(R (R Z7021 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3180 u64 64),Z7630,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z906,(R Z5087 u78 78),Z906,Z906⟩,⟨Z1861,(R Z6302 u88 88),Z1861,Z1861⟩,⟨(R u113 Z2519 113),Z7246,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3501,(R (R Z7753 u64 64) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3882,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1127,Z5312,Z1127,Z1127⟩,⟨Z2043,(R Z6777 u16 16),Z2043,Z2043⟩,⟨Z2768,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R Z347 u87 87),(R Z4562 u32 32),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u26 Z1333 26),(R Z5765 u32 32),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u43 Z2216 43),Z6933,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u43 Z3002 43),Z7517,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z618,Z4810,Z618,Z618⟩,⟨(R u93 Z1614 93),(R Z6056 u88 88),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u45 Z2335 45),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3210 u128 128),(R Z7654 u88 88),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z991,(R (R Z5156 u32 32) u78 78),Z991,Z991⟩,⟨Z1884,(R Z6402 u88 88),Z1884,Z1884⟩,⟨(R u113 Z2553 113),(R (R Z7295 u16 16) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3641,(R (R Z7786 u64 64) u128 128),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3715,(R (R Z7848 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1017,(R Z5186 u78 78),Z1017,Z1017⟩,⟨Z1958,Z6516,Z1958,Z1958⟩,⟨Z2648,(R Z7318 u16 16),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z232 65),Z4048,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1154 23),Z5409,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u120 Z2078 120),(R (R (R Z6828 u64 64) u88 88) u128 128),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 Z2818 120),Z7421,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z378 u16 16),Z4626,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u91 (R u76 Z1449 76) 91),Z5802,(R u91 (R u76 Z1449 76) 91),(R u91 (R u76 Z1449 76) 91)⟩,⟨(R u43 Z2243 43),(R Z6972 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3078 u64 64),(R Z7574 u88 88),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4883,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1755,Z6152,Z1755,Z1755⟩,⟨Z2435,(R (R Z7176 u16 16) u88 88),Z2435,Z2435⟩,⟨Z3359,(R (R (R Z7684 u64 64) u88 88) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3793,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1042,(R Z5269 u32 32),Z1042,Z1042⟩,⟨Z1982,(R (R Z6686 u64 64) u128 128),Z1982,Z1982⟩,⟨(R u120 Z2671 120),(R (R Z7337 u16 16) u88 88),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z273,(R Z4214 u32 32),Z273,Z273⟩,⟨(R u23 Z1202 23),Z5479,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u120 Z2094 120),(R Z6889 u88 88),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨Z2893,Z7444,Z2893,Z2893⟩⟩,⟨⟨(R Z404 u88 88),Z4728,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u93 Z1507 93),Z5846,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2299 45),Z6999,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3137 109),Z7610,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u76 Z822 76),(R Z5066 u78 78),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R u107 Z1819 107),(R Z6266 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2507 113),Z7217,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3458,Z7725,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3863,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1106,Z5291,Z1106,Z1106⟩,⟨Z2008,(R (R Z6747 u64 64) u128 128),Z2008,Z2008⟩,⟨(R u113 Z2725 113),(R Z7364 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z309,(R Z4330 u32 32),Z309,Z309⟩,⟨(R u26 Z1316 26),Z5506,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2198,(R Z6917 u16 16),Z2198,Z2198⟩,⟨Z2978,(R (R Z7482 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R u76 Z605 76),Z4775,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1554 93),Z5992,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u109 Z2323 109),(R (R Z7033 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3184 u64 64),(R Z7638 u88 88),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R Z930 u90 90),(R Z5095 u78 78),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1866,Z6316,Z1866,Z1866⟩,⟨(R u49 Z2524 49),Z7255,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3540,Z7761,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z3979 u78 78),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1131,Z5320,Z1131,Z1131⟩,⟨Z2048,(R Z6781 u88 88),Z2048,Z2048⟩,⟨(R u120 Z2772 120),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4569 u32 32),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u91 Z1391 91),(R Z5769 u32 32),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u43 Z2221 43),Z6937,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u43 Z3016 43),(R (R Z7530 u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4860 u32 32),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1672 u88 88),Z6070,(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u45 Z2339 45),Z7102,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3235 u64 64),(R (R (R Z7659 u64 64) u88 88) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z995,(R Z5164 u78 78),Z995,Z995⟩,⟨Z1888,(R (R Z6446 u64 64) u128 128),Z1888,Z1888⟩,⟨(R u113 Z2557 113),(R Z7299 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3656,(R (R Z7795 u64 64) u128 128),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3679,(R (R Z7817 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1000,(R Z5171 u78 78),Z1000,Z1000⟩,⟨(R u109 Z1924 109),(R Z6458 u88 88),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2602 113),(R Z7305 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u76 Z187 76),(R Z4011 u32 32),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1142 u88 88),Z5326,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2054,(R (R Z6805 u64 64) u128 128),Z2054,Z2054⟩,⟨Z2777,Z7401,Z2777,Z2777⟩⟩,⟨⟨Z357,(R Z4580 u32 32),Z357,Z357⟩,⟨(R u91 (R Z1409 u75 75) 91),(R Z5776 u32 32),(R u91 (R Z1409 u75 75) 91),(R u91 (R Z1409 u75 75) 91)⟩,⟨(R u107 Z2226 107),Z6953,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3037 107),Z7552,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4866 u32 32),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1677 u88 88) u128 128),(R (R Z6097 u64 64) u128 128),(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,⟨(R u109 Z2361 109),Z7139,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3261 u128 128),(R Z7668 u88 88),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3758,Z35,Z35⟩,⟨Z1025,(R Z5198 u32 32),Z1025,Z1025⟩,⟨Z1967,Z6556,Z1967,Z1967⟩,⟨(R u120 Z2659 120),(R Z7325 u16 16),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z247,(R (R Z4152 u32 32) u78 78),Z247,Z247⟩,⟨(R u23 Z1159 23),(R Z5465 u32 32),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u120 Z2083 120),Z6851,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R Z2839 u87 87),(R Z7426 u88 88),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z384,Z4656,Z384,Z384⟩,⟨(R u93 Z1493 93),Z5817,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u43 Z2250 43),(R Z6978 u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3099 u128 128),(R (R Z7587 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z773 u75 75),Z4893,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1774,(R Z6186 u88 88),Z1774,Z1774⟩,⟨Z2476,(R Z7186 u16 16),Z2476,Z2476⟩,⟨Z3392,Z7692,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3811,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1095,(R Z5275 u32 32),Z1095,Z1095⟩,⟨Z1987,(R (R Z6710 u64 64) u128 128),Z1987,Z1987⟩,⟨Z2681,(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),Z2681,Z2681⟩⟩,⟨⟨Z286,Z4232,Z286,Z286⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5486,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6900 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2934 113),(R (R Z7452 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z455 u75 75),(R (R Z4758 u32 32) u78 78),(R Z455 u75 75),(R Z455 u75 75)⟩,⟨(R u93 Z1515 93),Z5860,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 Z2311 45),Z7005,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7618,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5073 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1837,(R Z6285 u16 16),Z1837,Z1837⟩,⟨(R u113 Z2512 113),(R Z7229 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3467,(R (R Z7732 u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z164,Z3874,Z164,Z164⟩,⟨Z1111,Z5301,Z1111,Z1111⟩,⟨Z2022,(R (R Z6767 u16 16) u88 88),Z2022,Z2022⟩,⟨Z2754,(R Z7372 u16 16),Z2754,Z2754⟩⟩,⟨⟨Z328,Z4352,Z328,Z328⟩,⟨(R u26 Z1321 26),(R Z5756 u32 32),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2203,(R Z6923 u16 16),Z2203,Z2203⟩,⟨Z2993,Z7492,Z2993,Z2993⟩⟩,⟨⟨(R u76 Z610 76),(R Z4789 u32 32),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u93 (R u91 Z1599 91) 93),(R Z6038 u16 16),(R u93 (R u91 Z1599 91) 93),(R u93 (R u91 Z1599 91) 93)⟩,⟨(R u109 Z2328 109),(R (R Z7056 u16 16) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3203,(R Z7644 u88 88),Z3203,Z3203⟩⟩,⟨⟨(R Z960 u27 27),(R (R Z5148 u32 32) u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1876,(R (R Z6346 u64 64) u128 128),Z1876,Z1876⟩,⟨(R u49 Z2529 49),(R (R Z7271 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3570,(R (R Z7775 u64 64) u128 128),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3688,(R (R Z7832 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1004,(R Z5177 u78 78),Z1004,Z1004⟩,⟨(R u109 Z1936 109),(R Z6478 u88 88),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2612 113),(R Z7309 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z199 1),Z4020,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1146,(R Z5376 u32 32),Z1146,Z1146⟩,⟨Z2062,Z6813,Z2062,Z2062⟩,⟨Z2785,(R Z7411 u88 88),Z2785,Z2785⟩⟩,⟨⟨Z365,(R Z4588 u32 32),Z365,Z365⟩,⟨Z1413,(R Z5781 u32 32),Z1413,Z1413⟩,⟨(R u107 Z2232 107),Z6960,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 (R u91 Z3045 91) 107),(R (R Z7563 u64 64) u128 128),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨Z696,Z4874,Z696,Z696⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6108 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7152,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3325,(R Z7674 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1035,Z5215,Z1035,Z1035⟩,⟨Z1972,(R (R Z6598 u64 64) u128 128),Z1972,Z1972⟩,⟨Z2663,(R Z7330 u16 16),Z2663,Z2663⟩⟩,⟨⟨Z263,(R Z4166 u78 78),Z263,Z263⟩,⟨(R u23 Z1163 23),(R Z5470 u32 32),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u120 Z2087 120),(R (R Z6873 u64 64) u128 128),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u120 Z2878 120),(R Z7432 u88 88),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z392,Z4676,Z392,Z392⟩,⟨(R u93 Z1497 93),Z5827,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6987,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R Z3103 u128 128),(R (R Z7596 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u76 Z809 76),Z4901,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1780,(R Z6236 u16 16),Z1780,Z1780⟩,⟨(R Z2484 u128 128),Z7191,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3399,Z7703,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3830,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1099,Z5280,Z1099,Z1099⟩,⟨Z1991,(R Z6719 u88 88),Z1991,Z1991⟩,⟨(R u113 Z2708 113),(R Z7353 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4246,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u26 Z1309 26),Z5494,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2175,Z6906,Z2175,Z2175⟩,⟨Z2958,Z7459,Z2958,Z2958⟩⟩,⟨⟨(R u76 Z489 76),(R Z4762 u78 78),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1519,Z5867,Z1519,Z1519⟩,⟨(R u109 Z2315 109),(R (R Z7015 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3167,Z7625,Z3167,Z3167⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5083 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1856,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1856,Z1856⟩,⟨(R u113 Z2516 113),Z7238,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3495,Z7743,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3879,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1115,Z5306,Z1115,Z1115⟩,⟨Z2035,(R Z6773 u16 16),Z2035,Z2035⟩,⟨(R u120 Z2762 120),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z335,(R Z4556 u32 32),Z335,Z335⟩,⟨(R u26 Z1325 26),(R Z5761 u32 32),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2212 43),(R Z6928 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2997 u90 90),(R Z7506 u88 88),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u76 (R Z614 u75 75) 76),Z4806,(R u76 (R Z614 u75 75) 76),(R u76 (R Z614 u75 75) 76)⟩,⟨(R u91 Z1605 91),Z6046,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u45 Z2332 45),(R Z7063 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3207 u128 128),(R Z7650 u88 88),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z985 u87 87),(R (R Z5152 u32 32) u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1880,Z6364,Z1880,Z1880⟩,⟨(R u113 Z2550 113),(R (R Z7292 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3633,(R (R Z7781 u64 64) u128 128),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3710,(R (R Z7842 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1008,(R Z5182 u78 78),Z1008,Z1008⟩,⟨Z1949,(R (R (R Z6490 u64 64) u88 88) u128 128),Z1949,Z1949⟩,⟨(R u113 Z2617 113),(R Z7315 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4040,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1151 23),(R Z5381 u32 32),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R Z2074 u56 56),(R Z6822 u88 88),(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R u23 Z2807 23),Z7417,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R Z374 u16 16),Z4604,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u91 Z1446 91),(R Z5788 u32 32),(R u91 Z1446 91),(R u91 Z1446 91)⟩,⟨(R u107 Z2238 107),Z6969,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3074 u64 64),(R Z7569 u88 88),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4880,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1744,Z6132,Z1744,Z1744⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7173 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3352,(R Z7680 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3767,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1039,Z5220,Z1039,Z1039⟩,⟨Z1979,(R (R Z6670 u64 64) u128 128),Z1979,Z1979⟩,⟨(R u120 Z2667 120),(R (R Z7334 u16 16) u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z270,(R Z4180 u78 78),Z270,Z270⟩,⟨(R u23 Z1167 23),Z5474,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u120 Z2091 120),(R (R Z6883 u64 64) u128 128),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),Z7440,(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z401,Z4704,Z401,Z401⟩,⟨(R u93 Z1501 93),Z5835,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u107 Z2276 107),Z6992,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u45 Z3117 45),Z7603,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z813,(R (R Z5063 u32 32) u78 78),Z813,Z813⟩,⟨(R u43 Z1789 43),(R Z6254 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2495 49),Z7200,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3454,Z7718,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1103,Z5287,Z1103,Z1103⟩,⟨Z1995,(R Z6736 u88 88),Z1995,Z1995⟩,⟨(R u113 Z2718 113),(R Z7360 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4276 u32 32),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u26 Z1313 26),Z5500,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2180,Z6914,Z2180,Z2180⟩,⟨(R u26 Z2966 26),(R (R Z7473 u64 64) u128 128),(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4767 u78 78),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1539,Z5972,Z1539,Z1539⟩,⟨(R u109 Z2320 109),(R (R Z7026 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3181 u64 64),(R (R Z7632 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z921,(R (R Z5092 u32 32) u78 78),Z921,Z921⟩,⟨Z1862,(R Z6304 u88 88),Z1862,Z1862⟩,⟨(R u113 Z2521 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3509,Z7754,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z177,Z3884,Z177,Z177⟩,⟨Z1128,(R Z5317 u32 32),Z1128,Z1128⟩,⟨Z2044,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2044,Z2044⟩,⟨Z2769,(R Z7388 u16 16),Z2769,Z2769⟩⟩,⟨⟨Z348,(R Z4564 u32 32),Z348,Z348⟩,⟨(R u91 Z1387 91),(R Z5766 u32 32),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u43 Z2217 43),(R Z6934 u88 88),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u43 Z3005 43),(R (R Z7521 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u45 Z622 45),Z4811,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u91 Z1617 91),Z6062,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u45 Z2336 45),Z7086,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3211,(R Z7655 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z992,(R Z5157 u78 78),Z992,Z992⟩,⟨Z1885,(R Z6404 u88 88),Z1885,Z1885⟩,⟨(R u113 Z2554 113),(R Z7296 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3652,(R (R Z7790 u64 64) u128 128),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3716,(R (R Z7851 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1018,(R Z5190 u78 78),Z1018,Z1018⟩,⟨Z1959,Z6520,Z1959,Z1959⟩,⟨(R Z2650 u56 56),(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4124 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1155 23),Z5410,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2079,Z6843,Z2079,Z2079⟩,⟨(R u120 Z2819 120),(R (R Z7422 u64 64) u128 128),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R Z379 u16 16),Z4628,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u76 Z1456 76),Z5804,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u43 Z2244 43),(R Z6973 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3080,(R Z7576 u88 88),Z3080,Z3080⟩⟩,⟨⟨Z752,Z4887,Z752,Z752⟩,⟨Z1756,Z6160,Z1756,Z1756⟩,⟨(R Z2457 u16 16),(R Z7177 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3373,(R Z7685 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3794,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1076 93),(R Z5270 u32 32),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1983,(R (R Z6688 u64 64) u128 128),Z1983,Z1983⟩,⟨(R u120 Z2672 120),(R (R Z7338 u16 16) u88 88),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z276,(R Z4216 u32 32),Z276,Z276⟩,⟨(R u23 Z1204 23),Z5481,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u120 Z2095 120),Z6892,(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u49 Z2902 49),Z7445,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z405 u88 88),Z4732,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u93 Z1509 93),Z5850,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 Z2300 45),(R (R Z7000 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3139 109),(R (R Z7611 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z823,(R Z5067 u78 78),Z823,Z823⟩,⟨(R u107 Z1827 107),(R Z6270 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2508 113),Z7223,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3460,(R (R Z7726 u64 64) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3864,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1107,Z5293,Z1107,Z1107⟩,⟨Z2017,(R (R Z6763 u64 64) u128 128),Z2017,Z2017⟩,⟨(R u113 Z2726 113),(R Z7365 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u23 Z310 23),(R Z4331 u32 32),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u26 Z1317 26),Z5508,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2199,(R Z6919 u16 16),Z2199,Z2199⟩,⟨Z2983,Z7484,Z2983,Z2983⟩⟩,⟨⟨(R u76 Z606 76),Z4778,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1560,Z6012,Z1560,Z1560⟩,⟨(R u109 Z2324 109),(R (R Z7035 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3189,(R Z7639 u88 88),Z3189,Z3189⟩⟩,⟨⟨(R Z931 u90 90),(R Z5097 u78 78),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1867,Z6332,Z1867,Z1867⟩,⟨(R u49 Z2525 49),(R (R Z7256 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3546,Z7764,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z3980 u78 78),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1138,Z5321,Z1138,Z1138⟩,⟨Z2049,Z6788,Z2049,Z2049⟩,⟨(R u120 Z2773 120),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4570 u32 32),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u91 Z1395 91),(R Z5771 u32 32),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u43 Z2222 43),Z6942,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3028 107),Z7534,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4861 u32 32),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1673 u88 88) u128 128),Z6072,(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨(R u109 Z2356 109),(R (R Z7106 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3236 u64 64),(R Z7661 u88 88),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z996,(R Z5165 u78 78),Z996,Z996⟩,⟨Z1889,(R (R Z6448 u64 64) u128 128),Z1889,Z1889⟩,⟨(R u113 Z2558 113),(R Z7300 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3671,(R (R Z7796 u64 64) u128 128),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3680,(R (R Z7822 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1001,(R Z5172 u78 78),Z1001,Z1001⟩,⟨(R u109 Z1925 109),(R Z6460 u88 88),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2603 113),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z190,(R Z4012 u32 32),Z190,Z190⟩,⟨(R Z1143 u88 88),(R Z5373 u32 32),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2056,(R Z6806 u88 88),Z2056,Z2056⟩,⟨Z2778,Z7405,Z2778,Z2778⟩⟩,⟨⟨Z359,(R Z4582 u32 32),Z359,Z359⟩,⟨(R u91 (R Z1410 u75 75) 91),(R Z5777 u32 32),(R u91 (R Z1410 u75 75) 91),(R u91 (R Z1410 u75 75) 91)⟩,⟨(R u107 Z2227 107),Z6954,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 (R u91 Z3041 91) 107),(R (R Z7556 u64 64) u128 128),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4867 u32 32),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6098 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2363 109),(R (R Z7144 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3262 u128 128),(R Z7669 u88 88),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1029,Z5203,Z1029,Z1029⟩,⟨Z1968,(R (R Z6568 u64 64) u128 128),Z1968,Z1968⟩,⟨(R u120 Z2660 120),(R Z7326 u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z256,(R Z4156 u78 78),Z256,Z256⟩,⟨(R u23 Z1160 23),(R Z5466 u32 32),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2084,(R (R Z6855 u64 64) u128 128),Z2084,Z2084⟩,⟨(R u120 Z2867 120),(R Z7428 u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z386,Z4664,Z386,Z386⟩,⟨(R u93 Z1494 93),Z5823,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u107 Z2269 107),(R Z6980 u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3100 u128 128),Z7588,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z775 u75 75),Z4895,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1775,Z6218,Z1775,Z1775⟩,⟨Z2479,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2479,Z2479⟩,⟨Z3393,Z7693,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3813,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1096,(R Z5276 u32 32),Z1096,Z1096⟩,⟨Z1988,(R (R Z6712 u64 64) u128 128),Z1988,Z1988⟩,⟨(R u49 Z2682 49),(R Z7348 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z289,Z4234,Z289,Z289⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5487,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6902,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2937 113),Z7455,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z459,(R Z4759 u78 78),Z459,Z459⟩,⟨(R u93 Z1516 93),Z5861,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 Z2312 45),Z7007,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7619,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5078 u32 32) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1849,(R Z6286 u16 16),Z1849,Z1849⟩,⟨(R u113 Z2513 113),(R Z7234 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3488,Z7736,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3875,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1112,Z5302,Z1112,Z1112⟩,⟨Z2025,(R Z6768 u16 16),Z2025,Z2025⟩,⟨(R Z2756 u56 56),(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z330,Z4362,Z330,Z330⟩,⟨(R u26 Z1322 26),(R Z5758 u32 32),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2204,(R Z6925 u16 16),Z2204,Z2204⟩,⟨(R Z2994 u90 90),(R (R Z7500 u64 64) u128 128),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨(R u76 Z611 76),Z4794,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1601 93),(R Z6040 u16 16),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨Z2329,(R Z7058 u16 16),Z2329,Z2329⟩,⟨Z3204,(R Z7646 u88 88),Z3204,Z3204⟩⟩,⟨⟨(R u91 Z970 91),(R (R Z5149 u32 32) u78 78),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1877,(R (R Z6348 u64 64) u128 128),Z1877,Z1877⟩,⟨(R u49 Z2531 49),(R (R Z7277 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3613,Z7776,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3690,(R (R Z7836 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1005,(R Z5178 u78 78),Z1005,Z1005⟩,⟨Z1939,(R Z6482 u88 88),Z1939,Z1939⟩,⟨(R u113 Z2613 113),(R Z7310 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4030,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1147 u88 88),(R Z5377 u32 32),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2064,(R (R Z6817 u64 64) u128 128),Z2064,Z2064⟩,⟨Z2787,Z7412,Z2787,Z2787⟩⟩,⟨⟨Z366,Z4592,Z366,Z366⟩,⟨(R u26 Z1428 26),(R Z5782 u32 32),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u107 Z2233 107),Z6961,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3052,(R (R Z7566 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R Z697 u16 16),Z4875,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1731,Z6112,Z1731,Z1731⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7162 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3327,(R Z7675 u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1036 u88 88),Z5216,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1973,(R (R Z6599 u64 64) u128 128),Z1973,Z1973⟩,⟨Z2664,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2664,Z2664⟩⟩,⟨⟨Z267,(R Z4168 u78 78),Z267,Z267⟩,⟨(R u23 Z1164 23),(R Z5471 u32 32),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2088,Z6876,Z2088,Z2088⟩,⟨(R (R u120 Z2887 120) u128 128),(R (R (R Z7433 u64 64) u88 88) u128 128),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z394,Z4692,Z394,Z394⟩,⟨(R u93 Z1498 93),Z5829,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u107 Z2273 107),Z6988,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3104 u128 128),Z7599,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u76 Z810 76),Z4902,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1781,(R (R Z6246 u16 16) u88 88),Z1781,Z1781⟩,⟨(R Z2485 u128 128),Z7192,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3401,(R (R Z7704 u64 64) u128 128),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1100,Z5282,Z1100,Z1100⟩,⟨Z1992,Z6722,Z1992,Z1992⟩,⟨(R u113 Z2712 113),(R Z7356 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z296,Z4248,Z296,Z296⟩,⟨(R u26 Z1310 26),Z5496,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2176,Z6907,Z2176,Z2176⟩,⟨(R u26 Z2959 26),(R (R Z7460 u64 64) u128 128),(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4763 u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u26 Z1536 26),Z5868,(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨(R u109 Z2316 109),Z7016,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3176,(R (R Z7626 u64 64) u128 128),Z3176,Z3176⟩⟩,⟨⟨Z883,(R Z5085 u78 78),Z883,Z883⟩,⟨Z1858,Z6296,Z1858,Z1858⟩,⟨(R u113 Z2517 113),Z7239,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3496,(R (R Z7747 u64 64) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z173,Z3880,Z173,Z173⟩,⟨Z1119,Z5310,Z1119,Z1119⟩,⟨Z2038,(R Z6774 u16 16),Z2038,Z2038⟩,⟨(R u120 Z2763 120),(R Z7384 u16 16),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z341,(R Z4558 u32 32),Z341,Z341⟩,⟨(R u26 Z1326 26),(R Z5762 u32 32),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2213 43),(R Z6930 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2998 u90 90),(R Z7507 u88 88),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨(R u76 (R Z615 u75 75) 76),Z4807,(R u76 (R Z615 u75 75) 76),(R u76 (R Z615 u75 75) 76)⟩,⟨(R u93 (R u91 Z1610 91) 93),Z6048,(R u93 (R u91 Z1610 91) 93),(R u93 (R u91 Z1610 91) 93)⟩,⟨(R u45 Z2333 45),(R Z7065 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3208 u128 128),(R (R (R Z7651 u64 64) u88 88) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z989,(R (R Z5154 u32 32) u78 78),Z989,Z989⟩,⟨Z1881,Z6384,Z1881,Z1881⟩,⟨(R u113 Z2551 113),(R Z7293 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3635,Z7782,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3712,(R (R Z7845 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1009,(R Z5184 u78 78),Z1009,Z1009⟩,⟨Z1955,(R (R (R Z6492 u64 64) u88 88) u128 128),Z1955,Z1955⟩,⟨Z2626,(R Z7316 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z227 65),Z4043,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1152 23),Z5391,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2076,(R Z6823 u88 88),Z2076,Z2076⟩,⟨(R u120 Z2815 120),Z7418,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z375 u16 16),Z4620,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u91 (R u76 Z1447 76) 91),Z5790,(R u91 (R u76 Z1447 76) 91),(R u91 (R u76 Z1447 76) 91)⟩,⟨(R u107 (R Z2241 u75 75) 107),(R (R Z6970 u64 64) u128 128),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨(R Z3075 u64 64),(R Z7572 u88 88),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4881,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1745,Z6134,Z1745,Z1745⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7174 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3353,(R (R (R Z7681 u64 64) u88 88) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3773,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1040 u88 88),Z5221,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1980,Z6682,Z1980,Z1980⟩,⟨Z2669,(R (R Z7335 u16 16) u88 88),Z2669,Z2669⟩⟩,⟨⟨Z271,(R Z4184 u78 78),Z271,Z271⟩,⟨(R u23 Z1168 23),Z5476,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u120 Z2092 120),(R Z6885 u16 16),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),Z7442,(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z402 u88 88),Z4706,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u93 Z1503 93),Z5836,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z6996,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R u45 Z3119 45),(R (R Z7604 u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u76 Z820 76),(R Z5064 u78 78),(R u76 Z820 76),(R u76 Z820 76)⟩,⟨(R u107 Z1815 107),(R Z6256 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2505 49),(R (R Z7201 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3455,(R (R Z7722 u64 64) u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1104,Z5289,Z1104,Z1104⟩,⟨Z1996,Z6739,Z1996,Z1996⟩,⟨(R u113 Z2719 113),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z300,Z4296,Z300,Z300⟩,⟨(R u26 Z1314 26),Z5501,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2195,Z6915,Z2195,Z2195⟩,⟨Z2973,Z7474,Z2973,Z2973⟩⟩,⟨⟨(R u76 Z603 76),Z4769,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u93 Z1547 93),Z5976,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u109 Z2321 109),(R (R Z7030 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3182 u64 64),(R Z7633 u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z922,(R Z5093 u78 78),Z922,Z922⟩,⟨Z1863,Z6312,Z1863,Z1863⟩,⟨Z2522,Z7248,Z2522,Z2522⟩,⟨Z3512,(R (R Z7758 u64 64) u128 128),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3885,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1129,Z5318,Z1129,Z1129⟩,⟨Z2046,Z6779,Z2046,Z2046⟩,⟨Z2770,(R Z7389 u16 16),Z2770,Z2770⟩⟩,⟨⟨(R Z349 u87 87),(R Z4566 u32 32),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u91 Z1388 91),(R Z5767 u32 32),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u43 Z2218 43),Z6935,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u43 Z3007 43),Z7522,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u109 Z657 109),Z4812,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1654,Z6066,Z1654,Z1654⟩,⟨(R u45 Z2337 45),(R (R Z7094 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3232 u64 64),(R Z7656 u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z993,(R Z5158 u78 78),Z993,Z993⟩,⟨Z1886,Z6416,Z1886,Z1886⟩,⟨(R u113 Z2555 113),(R Z7297 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3653,Z7792,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3733,(R (R Z7852 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1019,(R Z5191 u78 78),Z1019,Z1019⟩,⟨Z1962,(R (R Z6532 u64 64) u128 128),Z1962,Z1962⟩,⟨(R Z2651 u56 56),(R (R Z7320 u16 16) u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4128 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1156 23),Z5411,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2080,(R (R Z6847 u64 64) u128 128),Z2080,Z2080⟩,⟨(R u120 Z2821 120),(R Z7423 u88 88),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z380,Z4632,Z380,Z380⟩,⟨Z1457,Z5805,Z1457,Z1457⟩,⟨(R u43 Z2245 43),(R Z6975 u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3082,(R (R (R Z7577 u64 64) u88 88) u128 128),Z3082,Z3082⟩⟩,⟨⟨Z753,Z4889,Z753,Z753⟩,⟨Z1768,Z6162,Z1768,Z1768⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7178 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3375,(R (R (R Z7686 u64 64) u88 88) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3795,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1077 93),(R Z5271 u32 32),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1984,Z6694,Z1984,Z1984⟩,⟨(R u120 Z2673 120),(R (R Z7339 u16 16) u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z277,Z4220,Z277,Z277⟩,⟨(R u23 Z1207 23),Z5482,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2097,Z6895,Z2097,Z2097⟩,⟨(R u113 Z2921 113),Z7448,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z429,(R Z4751 u78 78),Z429,Z429⟩,⟨(R u93 Z1510 93),Z5854,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2301 45),Z7001,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7612,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z827 u78 78),(R Z5068 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u107 Z1828 107),(R Z6274 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2509 113),(R (R Z7226 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3462,Z7728,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨Z1108,Z5295,Z1108,Z1108⟩,⟨Z2018,(R Z6764 u16 16),Z2018,Z2018⟩,⟨Z2731,(R Z7366 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u23 Z314 23),(R Z4332 u32 32),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u26 Z1318 26),(R Z5753 u32 32),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2200,(R (R Z6920 u16 16) u88 88),Z2200,Z2200⟩,⟨Z2984,(R (R Z7485 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R u76 Z607 76),Z4779,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R (R Z1571 u78 78) u90 90),(R (R Z6026 u64 64) u128 128),(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u109 Z2325 109),(R (R Z7036 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3191,(R Z7641 u88 88),Z3191,Z3191⟩⟩,⟨⟨Z932,(R Z5099 u78 78),Z932,Z932⟩,⟨Z1869,Z6334,Z1869,Z1869⟩,⟨(R u49 Z2526 49),Z7261,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3547,(R (R Z7765 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3984,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1139,Z5322,Z1139,Z1139⟩,⟨Z2050,(R (R Z6792 u64 64) u128 128),Z2050,Z2050⟩,⟨(R u120 Z2774 120),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z353,(R Z4571 u32 32),Z353,Z353⟩,⟨(R u91 Z1397 91),(R Z5772 u32 32),(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u43 Z2223 43),Z6944,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3031 107),(R (R Z7538 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4862 u32 32),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1674 u128 128),Z6078,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u109 Z2357 109),(R Z7109 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3237,(R Z7665 u88 88),Z3237,Z3237⟩⟩,⟨⟨Z997,(R Z5166 u78 78),Z997,Z997⟩,⟨Z1890,(R Z6452 u88 88),Z1890,Z1890⟩,⟨Z2575,(R Z7301 u16 16),Z2575,Z2575⟩,⟨Z3672,Z7810,Z3672,Z3672⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37637 ok37637)
