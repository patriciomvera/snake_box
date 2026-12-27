import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s13207 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 16644473000) (lf 132507057627309) (lf 8264916051025648255006)) (node (lf 918828891648401546) (lf 4058707078016750108686) (lf 8523800631) (lf 9150593961442522431532)) (node (lf 105014166282395) (lf 729161) (lf 3342661) (lf 11006533668)) (node (lf 7449485327) (lf 7047258149) (lf 112163272949836) (lf 114360350015526))) (node (node (lf 4630814725) (lf 565315) (lf 140203907735787) (lf 1134993975838146590)) (node (lf 1187857) (lf 44535388905489) (lf 2056315) (lf 1080962874132299828)) (node (lf 1368227) (lf 2056403) (lf 13086916643) (lf 78074720927756)) (node (lf 62125695672337) (lf 16040927463) (lf 136347495596067) (lf 1556668))) (node (node (lf 1140924423) (lf 1646665) (lf 132507192107217) (lf 7600878308063751618604)) (node (lf 12013707411) (lf 123709085524113) (lf 1139548161054572732) (lf 918844280784126024)) (node (lf 1035927981128999074) (lf 16980353229) (lf 1008913529518686238) (lf 846774596010393614)) (node (lf 133602945179827) (lf 136905372803301) (lf 1144050657881211000) (lf 133602945179827))) (node (node (lf 13624500363) (lf 1679437) (lf 112434528969722038816768052) (lf 918828887621337132)) (node (lf 10671546515) (lf 1827033) (lf 3326211) (lf 1144027563506171982)) (node (lf 368683) (lf 123709622460577) (lf 107214598209590) (lf 11812470832)) (node (lf 531454995955236886) (lf 16040943819) (lf 900799095949033488) (lf 531454995955236886)))) (node (node (node (lf 1597573) (lf 139100905971885) (lf 9298240007368016167116) (lf 9371720695450234617886)) (node (lf 2080514063) (lf 8191291231262545068174) (lf 16712130743) (lf 9298276000423524368428)) (node (lf 8191210140627843104918) (lf 16711885001) (lf 3309923) (lf 1728700)) (node (lf 7449403407) (lf 6778560549) (lf 1144026468625399884) (lf 114360618450986))) (node (node (lf 13221568645) (lf 1630403) (lf 140203773452495) (lf 1008898681950863400)) (node (lf 44531361882121) (lf 114912858317001) (lf 1040507) (lf 9298167918430513791028)) (node (lf 88255274414891845003001860) (lf 9224371956932425629850) (lf 79170474893328) (lf 91268860657676)) (node (lf 132503030833321) (lf 15503777959) (lf 138546787287075) (lf 15973449838))) (node (node (lf 40134926016521) (lf 128107668906181) (lf 132507191877809) (lf 9150404810258172526636)) (node (lf 696341) (lf 1728707) (lf 69827176611934) (lf 1135017065582329928)) (node (lf 57727112241161) (lf 1040479) (lf 107213658685480) (lf 846773496901402644)) (node (lf 64324987297813) (lf 136905372803273) (lf 6715389541134645952528) (lf 64324987297813))) (node (node (lf 5167489035) (lf 59928551661581) (lf 139104664576181) (lf 9371864818334892130348)) (node (lf 5905760276) (lf 2023635) (lf 3293449) (lf 1144037459110920276)) (node (lf 128654404575394) (lf 1013431976714698912) (lf 918844288233209928) (lf 114361961283664)) (node (lf 12819292311) (lf 1941613) (lf 1080943082922999824) (lf 12819292311)))) (node (node (node (lf 1597575) (lf 138551150149804) (lf 1957999) (lf 9297969747952281223198)) (node (lf 5301854223) (lf 44535523156041) (lf 17114783927) (lf 8264961099116549947444)) (node (lf 123705863954577) (lf 549490837760393290) (lf 3342701) (lf 8559919828922833928200)) (node (lf 401453) (lf 16443613413) (lf 123151745450019) (lf 936853187909517360))) (node (node (lf 2617319431) (lf 97926681115943859833552900) (lf 1974385) (lf 9298239969427482083368)) (node (lf 79724190736521) (lf 132506252353743) (lf 17114816755) (lf 918834385179476022)) (node (lf 8412526037914533249156) (lf 794717) (lf 1135014318145765392) (lf 114358605185036)) (node (lf 131953275011240) (lf 66528037642341) (lf 139646433132579) (lf 129755526299716))) (node (node (lf 110512261177481) (lf 8560262142083443769480) (lf 7852679219) (lf 7600959372857044434988)) (node (lf 12080816274) (lf 4280059004650550607892) (lf 140204578824383) (lf 1080976068271833164)) (node (lf 11342766245) (lf 2089183) (lf 94568939421740) (lf 1044938477575929876)) (node (lf 12685058213) (lf 9150666052579048063144) (lf 774698306382430224) (lf 12685058213))) (node (node (lf 5167751181) (lf 8117504253868195217548) (lf 139104664461493) (lf 9150512896649229615148)) (node (lf 10671579275) (lf 1777753) (lf 3260709) (lf 1135043453861691476)) (node (lf 103915728511147) (lf 1925349) (lf 109964249694280) (lf 15570567272)) (node (lf 12282405033) (lf 68727060930637) (lf 9298239956233342550032) (lf 12282405033)))) (node (node (node (lf 2483101701) (lf 139650796011678) (lf 7584211023) (lf 927828390294700062)) (node (lf 113810124955787) (lf 44535523123217) (lf 66528238960728) (lf 918833285667848244)) (node (lf 303139) (lf 2056413) (lf 3309941) (lf 846773496096096264)) (node (lf 925745) (lf 15369543845) (lf 131948912214051) (lf 104466222563378))) (node (node (lf 13355835527) (lf 1630279) (lf 4169459615997977296944) (lf 9297969755648862617644)) (node (lf 114910844690577) (lf 132506252353741) (lf 68727664902236) (lf 1116992771199762486)) (node (lf 3691307015) (lf 761933) (lf 86867056025630) (lf 10738581518)) (node (lf 3691421747) (lf 66527500509225) (lf 1135030264486920288) (lf 3691421747))) (node (node (lf 900812294115631236) (lf 13893214411) (lf 68727597867109) (lf 9150485875051465343020)) (node (lf 253975) (lf 581655) (lf 1148553160883421374) (lf 9298167931624653324364)) (node (lf 15637815465) (lf 436900847076180048) (lf 900827140072210486) (lf 11141382182)) (node (lf 1499191) (lf 7181262891) (lf 9371720687753653223440) (lf 1499191))) (node (node (lf 112711552868493) (lf 4058707078566841499718) (lf 8121147495) (lf 1116987273641623596)) (node (lf 753676) (lf 6510288969) (lf 3309875) (lf 14161510560)) (node (lf 8707655931444491223180) (lf 1925315) (lf 1144024269602144328) (lf 6494019617145101828134)) (node (lf 12215287976) (lf 139104396091627) (lf 7379472335485979164702) (lf 12215287976))))) (node (node (node (node (lf 1106053) (lf 409642) (lf 139104127590605) (lf 8855211861385427648542)) (node (lf 918828891648401540) (lf 131405666967695) (lf 7986798647) (lf 9298167914032467279916)) (node (lf 105014166282391) (lf 991321) (lf 3318163) (lf 11006631972)) (node (lf 2886000655) (lf 7852630117) (lf 1008918479804039244) (lf 96768432144426))) (node (node (lf 9463472261) (lf 581699) (lf 140203907735783) (lf 1144001175227105310)) (node (lf 9346855575561) (lf 53331750363153) (lf 8523849851) (lf 1116991671688134708)) (node (lf 1400995) (lf 2056395) (lf 900827137522073616) (lf 792721504743063564)) (node (lf 3288670225) (lf 16040911047) (lf 136350381572180) (lf 13960183888))) (node (node (lf 1140924421) (lf 3246987285079943315464) (lf 132507192107185) (lf 819749695819005996)) (node (lf 172051) (lf 132505178546321) (lf 1139548160517701820) (lf 1008916274136907848)) (node (lf 1035920284480454790) (lf 138553499295948) (lf 1116999920575774750) (lf 12617629710)) (node (lf 1089971177462849698) (lf 132506789388489) (lf 711647911599128592) (lf 1089971177462849698))) (node (node (lf 1155085) (lf 59928820162629) (lf 112434676543674628493180980) (lf 8855355984270085161004)) (node (lf 10671546503) (lf 1777863) (lf 3350935) (lf 1080987063388209236)) (node (lf 352267) (lf 1013431976714764496) (lf 1008913531129298998) (lf 12752224416)) (node (lf 64874877337622) (lf 16040943787) (lf 918813494458548240) (lf 64874877337622)))) (node (node (node (lf 1138823) (lf 12685050028) (lf 8855504637150434525356) (lf 810734799982854174)) (node (lf 5301739535) (lf 8781650092566125297806) (lf 17114783987) (lf 9372062976718496792620)) (node (lf 8191210140627843104910) (lf 1007709) (lf 3342691) (lf 114361960652880)) (node (lf 60476361097230) (lf 15906709733) (lf 113255335444515) (lf 104466222546992))) (node (node (lf 13221601413) (lf 1663171) (lf 1080995317913796814) (lf 1080956277062533160)) (node (lf 360314359609671692) (lf 123709085573325) (lf 1007723) (lf 9298239976024551850036)) (node (lf 88255274414894044026257412) (lf 1810525) (lf 107212048072720) (lf 96766418878476)) (node (lf 132503030833297) (lf 1908841) (lf 138549404860500) (lf 13960200272))) (node (node (lf 4899282953) (lf 128106595131529) (lf 132506789224625) (lf 9297978762848117375020)) (node (lf 5704687637) (lf 1990867) (lf 69827176546398) (lf 1144024264971288648)) (node (lf 57727649128457) (lf 778271) (lf 1008913530189774888) (lf 96766955749396)) (node (lf 63775231590420) (lf 136905372803241) (lf 7379472327789397770256) (lf 63775231590420))) (node (node (lf 1140957189) (lf 3394561239868911419404) (lf 139104933028069) (lf 927836086876094508)) (node (lf 5905760264) (lf 2023623) (lf 3293453) (lf 1117024657037197396)) (node (lf 128654337392778) (lf 1013431976446263456) (lf 109956800512035) (lf 1556640)) (node (lf 12282290327) (lf 68727060930667) (lf 1116971880478834704) (lf 12282290327)))) (node (node (node (lf 1597579) (lf 140200551833759) (lf 7584211051) (lf 819741999237611550)) (node (lf 87420906365067) (lf 44535523155985) (lf 2039929) (lf 9297978767246163886132)) (node (lf 10805821584) (lf 1827037) (lf 3285391) (lf 76974940848136)) (node (lf 401449) (lf 15906676933) (lf 123156241842260) (lf 12752126000))) (node (node (lf 4764803079) (lf 918844288368394372) (lf 62129856946225) (lf 6715425585324827770924)) (node (lf 88520417992845) (lf 123709085573265) (lf 17114816747) (lf 927841584434233398)) (node (lf 1368103) (lf 6241820749) (lf 1144021517400522768) (lf 127552744914956)) (node (lf 131953275011216) (lf 62129454227529) (lf 139646433132611) (lf 129756331606096))) (node (node (lf 756683911430455428) (lf 1663051) (lf 9224480056519836713138) (lf 900814489111822380)) (node (lf 12080816260) (lf 974937) (lf 1148555360443678942) (lf 1117004865827668044)) (node (lf 11879653543) (lf 1826975) (lf 107213927120940) (lf 12617678868)) (node (lf 12685058197) (lf 8855486620552901755048) (lf 8855211853688846254096) (lf 12685058197))) (node (node (lf 81000834017446539126980612) (lf 8707800064226900869260) (lf 1117027414004498612) (lf 9371873825534146887724)) (node (lf 86871821664394) (lf 6510288981) (lf 3326245) (lf 1144050653250650196)) (node (lf 130304812916909) (lf 1876163) (lf 1008916280780783688) (lf 15839002732)) (node (lf 16711606453) (lf 68727060930605) (lf 756691604454309918) (lf 16711606453)))) (node (node (node (lf 1409392645) (lf 17047216286) (lf 8523735147) (lf 1008893184392724510)) (node (lf 113810124955783) (lf 62128917192783) (lf 16712114409) (lf 9298077846437966217268)) (node (lf 319523) (lf 1810587) (lf 3252619) (lf 96766150443016)) (node (lf 7583703057) (lf 9003074085041038983332) (lf 131952334995540) (lf 1071960077353467954))) (node (node (lf 11208417415) (lf 5302198343) (lf 508967238280806448) (lf 9371756731943835041836)) (node (lf 7674638247921714299016) (lf 123709085556881) (lf 563017031416119388) (lf 1135007169977679926)) (node (lf 6912663591) (lf 1024093) (lf 89620801552414) (lf 6494001589552452780046)) (node (lf 3691405331) (lf 136905372803303) (lf 1144037463741677664) (lf 3691405331))) (node (node (lf 2885787659) (lf 15772262603) (lf 68727597867093) (lf 9298059827641410191404)) (node (lf 188423) (lf 974871) (lf 9408965512754617893054) (lf 1080977167783460942)) (node (lf 128104984289417) (lf 53332622934104) (lf 918841538581725238) (lf 103365502828586)) (node (lf 30239925518358) (lf 4501501009324950503466) (lf 810727103401459728) (lf 30239925518358))) (node (node (lf 112711552835717) (lf 3468348217263261270030) (lf 8121147447) (lf 1135001672419541036)) (node (lf 6308487190) (lf 8120967257) (lf 3326259) (lf 12751994963)) (node (lf 8707709976289488486540) (lf 1990851) (lf 112155823800355) (lf 846773498109362214)) (node (lf 136351657132200) (lf 139104396091621) (lf 7527046288075924013086) (lf 136351657132200))))) (node (node (node (node (lf 1138821) (lf 999474) (lf 130307497500845) (lf 9150359766565317345310)) (node (lf 1171471) (lf 131405532684431) (lf 17114800375) (lf 9371954890327439704108)) (node (lf 105014166282383) (lf 15101272265) (lf 3162467) (lf 116011094638640)) (node (lf 7449436199) (lf 7315693605) (lf 1117004870861127756) (lf 104466222497834))) (node (node (lf 10000343173) (lf 614467) (lf 140203907735759) (lf 774711500521963560)) (node (lf 26939175854093) (lf 62127843385361) (lf 8389615723) (lf 1135006070466052148)) (node (lf 1466531) (lf 1663131) (lf 79170474631184) (lf 10738565132)) (node (lf 7583703081) (lf 16040911015) (lf 136347495596099) (lf 15570796648))) (node (node (lf 2751602697) (lf 3837319128084159971336) (lf 132507192074449) (lf 8264961094718503436332)) (node (lf 172037) (lf 132506252353681) (lf 1139544861982818492) (lf 1080973869248577608)) (node (lf 1035927981061849222) (lf 794719) (lf 1135014319085289502) (lf 114358739402766)) (node (lf 1089970077883973778) (lf 136904835899561) (lf 756683907872915472) (lf 1089970077883973778))) (node (node (lf 1140957195) (lf 44535388872717) (lf 139104933028083) (lf 9150503889449974857772)) (node (lf 12282224791) (lf 2023641) (lf 3178761) (lf 1117015860944044116)) (node (lf 876587) (lf 8302034753247350751392) (lf 1135007172595253302) (lf 130854501482606)) (node (lf 12819292339) (lf 15772246187) (lf 927820693713305616) (lf 12819292339)))) (node (node (node (lf 1204359) (lf 16912982196) (lf 9298240007368015970476) (lf 8855247890182446678046)) (node (lf 5301723147) (lf 8781650092566125265038) (lf 16577880247) (lf 9372080991117006307372)) (node (lf 8191210140627843072142) (lf 1007699) (lf 3178861) (lf 114361960751184)) (node (lf 60476361064462) (lf 16443580645) (lf 113255335444547) (lf 936852088397889584))) (node (node (lf 11074183301) (lf 1613893) (lf 1144046262788374734) (lf 1134999473396285480)) (node (lf 360314359609671688) (lf 132505178595533) (lf 17114833147) (lf 9298276004821570879540)) (node (lf 125906229502117) (lf 6510321749) (lf 1008913528579162128) (lf 12751831052)) (node (lf 132503030800529) (lf 66528037642343) (lf 138546787287107) (lf 15973466222))) (node (node (lf 79791760605864921497911300) (lf 8560262142083443769540) (lf 1085498367919390896) (lf 9371765739143089799212)) (node (lf 5704687637) (lf 1728659) (lf 69826908110942) (lf 927853679062138956)) (node (lf 216195324652584968) (lf 1843423) (lf 900814494413422636) (lf 104466222317588)) (node (lf 12685058227) (lf 132506789159081) (lf 7527046280379342618640) (lf 12685058227))) (node (node (lf 3020038157) (lf 130306155323595) (lf 139104933028021) (lf 8265069181109560524844)) (node (lf 5905743880) (lf 1630359) (lf 3178789) (lf 1135039055815114836)) (node (lf 59926403915789) (lf 106994141370981130044981282) (lf 109962102210632) (lf 13154648132)) (node (lf 16577388711) (lf 68726792478797) (lf 1134986279256752144) (lf 16577388711)))) (node (node (node (lf 1597587) (lf 12819284126) (lf 69826572574799) (lf 900806792530427934)) (node (lf 87420906365063) (lf 53331750412361) (lf 66528373276760) (lf 900818887158333492)) (node (lf 15033704606) (lf 1810643) (lf 3178869) (lf 78074452492296)) (node (lf 3288670225) (lf 15906676901) (lf 123151745450051) (lf 114361021104176))) (node (node (lf 9597689991) (lf 1026930679425286276) (lf 62129856913457) (lf 7379508371979579588652)) (node (lf 97317584773263) (lf 132505178595473) (lf 2072701) (lf 1008906378532257846)) (node (lf 3691323431) (lf 761941) (lf 774708756708950046) (lf 129751768203276)) (node (lf 131953274978448) (lf 66528037642313) (lf 139651063988308) (lf 131953274978448))) (node (node (lf 900799099506311300) (lf 5302231115) (lf 2007157) (lf 8265042159511796252716)) (node (lf 1237015) (lf 729111) (lf 1148555360443547838) (lf 1135019264605585484)) (node (lf 11879653541) (lf 1843297) (lf 1008913530458210348) (lf 11007164452)) (node (lf 16443220149) (lf 7449976939) (lf 9150359758868735950864) (lf 16443220149))) (node (node (lf 112711552835723) (lf 8707854109071898132620) (lf 2023543) (lf 1008900880974118956)) (node (lf 163852) (lf 8120901717) (lf 3162407) (lf 1144052852273938516)) (node (lf 130304812884109) (lf 1925351) (lf 1117002671837872200) (lf 15973220462)) (node (lf 16711606441) (lf 68726792233005) (lf 6641602572536254922782) (lf 16711606441)))) (node (node (node (lf 2483134469) (lf 139650796011678) (lf 7449927759) (lf 1080950779504394270)) (node (lf 927820697673220230) (lf 62127843434513) (lf 16712016089) (lf 9298086853637220974644)) (node (lf 417827) (lf 2056415) (lf 3187075) (lf 12751798280)) (node (lf 3288702993) (lf 7047274567) (lf 131948912214083) (lf 12617924658))) (node (node (lf 13356032135) (lf 13893181639) (lf 508967238012370992) (lf 7379517379178834346028)) (node (lf 7674638256168252833928) (lf 132505178579089) (lf 1139548161054703836) (lf 1144014369366638646)) (node (lf 88859811120682653817520134) (lf 15101305037) (lf 86867056287774) (lf 6494019603950962294798)) (node (lf 7717969971) (lf 136904835915945) (lf 1117024662070427760) (lf 7717969971))) (node (node (lf 9597722763) (lf 13758980235) (lf 68727597867061) (lf 9371846803936382615596)) (node (lf 450583) (lf 4353854988144442130454) (lf 3162371) (lf 1117005965339295822)) (node (lf 8560081976655523119240) (lf 123709890961569) (lf 100061195714595) (lf 11409817642)) (node (lf 64874877435942) (lf 16040960235) (lf 9297969740255699828752) (lf 64874877435942))) (node (node (lf 774698310208405636) (lf 4058707078566841499662) (lf 8523800691) (lf 1144008871808499756)) (node (lf 6308487182) (lf 794713) (lf 3350935) (lf 1310803)) (node (lf 3288686631) (lf 8929278100447367282850) (lf 112161125466188) (lf 8781442903887011250214)) (node (lf 16644489396) (lf 139104396091597) (lf 7600833264370896437278) (lf 16644489396))))) (node (node (node (node (lf 1204357) (lf 999466) (lf 139104127393965) (lf 9297933719155262193694)) (node (lf 43431850270727) (lf 8781650092566125297862) (lf 16712130791) (lf 9372026947921477763116)) (node (lf 8191075032088930599054) (lf 16711950553) (lf 3195235) (lf 116011228856368)) (node (lf 7449436175) (lf 7852564517) (lf 1135019269370642508) (lf 12617859114))) (node (node (lf 11074084997) (lf 1614019) (lf 140203773485263) (lf 918826688598081576)) (node (lf 44531361898509) (lf 62128917192721) (lf 1024123) (lf 1144013269855010868)) (node (lf 88255274378863047984037892) (lf 2056347) (lf 89619862028304) (lf 90169349013516)) (node (lf 7583703057) (lf 16577781927) (lf 136352529055828) (lf 15839232108))) (node (node (lf 4899086345) (lf 128106595147973) (lf 132507192074417) (lf 8855256905078282829868)) (node (lf 434197) (lf 696403) (lf 2089087) (lf 1117002666804412488)) (node (lf 1384489) (lf 778319) (lf 1144021518340046878) (lf 10738630676)) (node (lf 64324987412501) (lf 128108474212521) (lf 6641602564839673528336) (lf 64324987412501))) (node (node (lf 3020005387) (lf 59928820162573) (lf 136905641320629) (lf 9298077842039919706156)) (node (lf 1476558856) (lf 1777815) (lf 3211529) (lf 1135030259721961556)) (node (lf 94569476931722) (lf 1013431976714764448) (lf 1135014320695902262) (lf 1540256)) (node (lf 12819292327) (lf 9224444023324234301610) (lf 1008885487811330064) (lf 12819292327)))) (node (node (node (lf 1335431) (lf 16912982188) (lf 9298240007367613317292) (lf 9150395795362336374814)) (node (lf 5301723143) (lf 1712209) (lf 17114783975) (lf 819754093865517108)) (node (lf 8191210140077751713934) (lf 1007691) (lf 3244397) (lf 6493884492663606050824)) (node (lf 1450033) (lf 15638241477) (lf 113262784577614) (lf 12617908272))) (node (node (lf 13221798021) (lf 46734412161093) (lf 1144046262788341966) (lf 1144006672785244200)) (node (lf 360314359609655304) (lf 123709085573321) (lf 16980599027) (lf 900819986669961270)) (node (lf 6641602578041397330052) (lf 8389402717) (lf 1116999919636250640) (lf 107761535320076)) (node (lf 97318323159184) (lf 66527500754985) (lf 138551552344148) (lf 114362363281476))) (node (node (lf 110512261111943) (lf 7969930299079227113608) (lf 1085497268139327664) (lf 7527172396562072010796)) (node (lf 10000416900) (lf 3394597273064513765396) (lf 572024230805094494) (lf 1008918473160163404)) (node (lf 468400752277372964) (lf 1827023) (lf 900827139401121836) (lf 936852086518841364)) (node (lf 12148170901) (lf 9150666052579048063176) (lf 7600833256674315042832) (lf 12148170901))) (node (node (lf 5167521805) (lf 8707854109071898132676) (lf 136905641205941) (lf 8855364991469339918380)) (node (lf 10671579283) (lf 9076798002143725928598) (lf 3227941) (lf 1144046255204073556)) (node (lf 486415151055323148) (lf 1892581) (lf 109956800512067) (lf 13959954512)) (node (lf 9076653868811560468630) (lf 68727060930661) (lf 1143993478645710864) (lf 9076653868811560468630)))) (node (node (node (lf 7158066364012550996100) (lf 17047216310) (lf 8523751535) (lf 918821191039942686)) (node (lf 113810124972175) (lf 62127843434569) (lf 66528373178456) (lf 9298059832039456702516)) (node (lf 15033704592) (lf 1810635) (lf 3277173) (lf 10738532360)) (node (lf 401425) (lf 16443547845) (lf 123158389325908) (lf 130853695766576))) (node (node (lf 11208351879) (lf 1026932878448541828) (lf 508967238281003056) (lf 8264952087519248678956)) (node (lf 97317584773257) (lf 123709085556937) (lf 68727664967772) (lf 1080963973643927606)) (node (lf 56628540153895) (lf 8389369933) (lf 900827138461597726) (lf 103364831592462)) (node (lf 1466419) (lf 66528037642281) (lf 1117015865977405536) (lf 1466419))) (node (node (lf 900812294115631238) (lf 7181262859) (lf 68727597867123) (lf 8855337969871575646252)) (node (lf 188435) (lf 974919) (lf 1148555359906676926) (lf 1144026463994544204)) (node (lf 11879653513) (lf 436900847076180048) (lf 107214463991860) (lf 103365234393126)) (node (lf 16443154597) (lf 7315742763) (lf 9297933711458680799248) (lf 16443154597))) (node (node (lf 112709673787525) (lf 8707854109071898083468) (lf 8523817079) (lf 1080958476085788716)) (node (lf 753684) (lf 729173) (lf 3162419) (lf 950340894765252622)) (node (lf 6936768500368374268044) (lf 1892547) (lf 1135017070347386952) (lf 96768029491236)) (node (lf 16711590057) (lf 110016382146554406048989228) (lf 6715389548831227346974) (lf 16711590057)))) (node (node (node (lf 2483200005) (lf 1597507) (lf 8523735119) (lf 1116979577060229150)) (node (lf 927828394254614662) (lf 62127843418185) (lf 1121531563521933528) (lf 1008905279020630068)) (node (lf 1351843) (lf 1728715) (lf 3219847) (lf 127552476479496)) (node (lf 7583703085) (lf 7047274535) (lf 131954482479188) (lf 114361961513040))) (node (node (lf 1122313) (lf 8486430125394151096454) (lf 132507192107241) (lf 7527091331768779194412)) (node (lf 3422724115) (lf 132506252353737) (lf 1139548161054703804) (lf 9298167919530025418806)) (node (lf 819747502366670982) (lf 16980386013) (lf 107212987596830) (lf 96766553096206)) (node (lf 92487031301390908245950482) (lf 128108608430249) (lf 1144046259834699888) (lf 92487031301390908245950482))) (node (node (lf 11476787339) (lf 8634004080183119200394) (lf 66528305913909) (lf 7600977387255553949740)) (node (lf 3691241495) (lf 1777875) (lf 3293443) (lf 1135020364117213262)) (node (lf 1400875) (lf 123709890896033) (lf 100061195821110) (lf 103365905481776)) (node (lf 64874877435926) (lf 16846282987) (lf 819734302656217104) (lf 64874877435926))) (node (node (lf 918813498284261508) (lf 4058707078566841466894) (lf 8523800679) (lf 8855446056262632734764)) (node (lf 51679127060494) (lf 8120901705) (lf 3178821) (lf 1310815)) (node (lf 7449485355) (lf 7852597349) (lf 112155823800387) (lf 12617826342)) (node (lf 16644489384) (lf 139104396091565) (lf 774706002963824670) (lf 16644489384))))))
set_option maxRecDepth 524288 in
private def p13207 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3c1e4849f08aa11b40fc808303ca0d6419882fd0fce154c2a88826801f037c06684ad090a0d44269800f05ea020c41180fd0c01003e1aa80cd01be12b4242835109a6109421183a705ea020c0f9811504161be40f481e505de08a411f800f104d0bd606f80cd090a0bd424f846d03f10bd606f80cd0c4a12b4242835109a60f0421f81f908da12fc25e81cd062a114c0d187df035f1544338854c8347154c338854e819b037c31280cd07920d2c0d18685104a191424481f3093e18dc17a867505ee20ca0d1c3c906621fcc17e81af034619320d7c48903e60bec24f41a3879203743ed849f08ea2082066c6250baa189432a8823067e189406f835306c61c3c14782b900ae068c0f9820b0326033402281af0e31068e41881a3008a02bc03780ed0c9e037418080ea9063172c025844b0ba1195632a804b089619d22eac7f3107d0bee418863a81bf189406f82fb095a213c18285d4909f189406f82fb095a0b9417084d3084a1c4407f804b109d03fe32880ff0bf1213e22585ff0cd603fe04880fe85f70bc44278305109a0bea427c83f102a210632c86710cf120fe32e867d0ce3012c225c0c901cd037e31280df0696112c25685d58ce21a041ac80830ba919c622584ad068a1ffc17e883f108219c241fc4ad0106192406e8837900e19e2225c34b106e0bee34288150d01037e312844b05f6037c41186550c020366180804b01b203aa06fc4ad0ffe037c32c42fb906e0bec411c33f0b8d112e2258711895a210a387c33f10011756322847b1045112e312883706a60bec19f836310020ae402b80810896175433281a3008a01bc0d7870e8897020440a865d0bb220ac02583b903461c44225870e85f70bec32a48378ffe1fcc345466d906e03aa1acc34b0c0212b41a880fd107d0d2e19f880e81fb0d2c21280fd0cd90bfe23484710fbd0bee340868507720bfc42242a3869a0ea206fc34505f6213c24883450c920a8c06f860485470cc41a282a306b220ec2ea484f86a2134c21283588ce3181407e867086b30be4198834505f60d6414a8670909b0cc41adc34506b5212e254884886af0d141ab484986921f3a423c4a90f99211623b84969087020c0ff4801869a044440040fd812203f2420c351084a20fe26984d70922085241ec47b092d020e1a98213010520ee1a98425012e134c175828c907312a426442cf858e0b3a2e6c0c701d1171e1a6836706c60b1408940cd8b8e1734066833901ed033606685d0906f0b6c24b4835900e19d2419c4550cea0cd43ec483188aa19f406687d8905f033407b44df8002140c26f482d808a03aa415c5d900de19a2076c5c900de18fa073c0ed05aa039a414c4170879209e24284650fdb127c3f683ba904b1204411c0dd104304d40f1477d861603da17ac0cd0ce90b4616382f5019a117c19a82d0852701bc14980aa80930ee417f804904760a64122477986820ff425e473b8ef21cec0c3877c903f0d0425e47db88aa11b431d867d018e1f6a40ec2f7100d02261a5808901f920561a484a9102913261a484c890370cd406487da9033129c22e84b690170d4440548178676204a40ac477099118963f586248fbb032407b431386360c4c3ee481388b61f92408c48b091e0df2407c34d057e0c141b1480d80de03e2405c4ad09a9202602380ea900f032407448058102200e037872490030b141b447ff868a0bee17d833106b51ff617f83b5092d0a3615a828c8ff70cf415c83628ff3031c07b42a385f20a8c1ac40fb8692105c07d82db09991fde25487d28feb065c3b047f386921f4619887d08fe30d141ac47ef896612c41be47ed859612c422947eb81920cd407b405981b21f2202bc057000601623f4c33f09810eee1e083ba8a270e841c585128fc306643c7446f88aa1f92233c46708de0df2232c48506a2119423584ad0fc11f9e06487d88fcb129c25b47e383721e623f0c4d30fbf1084211837c8fbb039408447db85ee1f6616382d08faf0f2422747d586820ff426147d38692120426447d185fa0d6a3e7c41709951f360dc82048a2f0d3428b47cb847a09423e4c34b01f5146e107846d0415145e18383a88a230e8426943bb890a0d441dd837d09661084269448788ca11ac1be43a9867e0d9a1d3c351090a1352093c021024d07ee18180ea83db0ea41d382ee8107124426a403d8242020c0f682ef075200f2041c121028207ec243851081030204002808282870b8c17287c8807b00f40a144f589ea13b2289c43f07a514461d482ee89bb137400044f78a3a13da25fc4bf0632131211bc227046d143e01e82ee8a1b144c28b44e389c6144227ac51d09e9142e28683f6850b0db4271850a807308a401c8285074608fa13bc227005e0e6411a427384ee0c5c13944eb8a0613aa277c50f0a3613ba207c385003e04aa206c40d06e2103a3e4c34d06c2134c19182868f8f0d3418282c106c91f160088003072e08d2124c34d060e0d9a123c249048e0bba3e1c0f1002d0f7e1f083df065109ae12a826a8f830c141a682af0f7a0c5c1b147bf869e08f412c82a905111ef611e834d055e0a223ddc33f0c4110be1a682b7067a0d8a216c3e302d50dd62178375085903fe1a580d901fd086e248821a871b0e341e747b98696037a0e5c1b903951ede181849481bf037c07d435785fa0d5a3dac119024d) (ReplayFast.packedGroup 6 0x13a2071c41501c60d220e2c48f09161fbc3ef81c485fb11b425f42f785fa0bdc2cb4051844e08a41bb8373060a0b04126824f00a20f421d2c2bd01a10ab615680d1844e08ac068439987fe082425f43918efa12ea1c7c3bd073106c60fb81b083af075c260432d874a0502179c037027d04f6018813c83bb0bcc19641db83ba0b6c0ed401d870a0074125c4ef07ed007600e87b4846b107c1a440b18b0215f400b405d804602c402e40cf84960e3c0148234801b0e2c1c8849e8007000c00680ce87c71e243c081830e890dc603780ae83c30aac1b1416987c605a208ec3a50a3d00ae015805d80ba01fa08dc3710855043608d811d03c1042e18180e881c70c3c13c40e1883e1262049c0e101260384086810b01c61f0a1adc05d0139048e17e835a8213017c09140ef8312078a070c0ef01c204223ecc341080e130a3e8c3ff09851f3e20a842c8f930ce4406449d853e095411d849c8e230cf438847bb88321b823a8c0c70e8d19a619e86688e9f0c14160836a8e930ed43b8471987d212e2388c2bb06d11be61f884a709710f1e18183c687eb0fd425c4685876a20a2340c2f706060bf4372421d86a60d4410e445f81ba03a2199c45f06661f6233fc47708f61af2338c303092e0b6c074466d85620da2334c2b906d1138e182836686af0cec07c42a7854e0d5a246c4fb09c60fda069c34b067e0ae41fe848d0fa903461a083fd04dd001e069800701a1195602280e68c8b0af405d404f8cc20d643294041809e005a000c2850082000231bc1f50c49180618b836289e708ac194432d865a1fc21e3c04709f90efe1df83c706f911d623a84f28bab10a4213837c8aa708f414342f587f60bd2267c23b099d154611a839304e9147e01b81208a170db4285451d895a146e24283c8878b120426e4399878a0df211bc399046d14461ee840a8a130c1415f836a8a0f084c08440eb85b203aa282c03500a90b3e18082ce891b0c8c13a826f005608d20e0c33f06c5051624681c10289140e19e880e804b009402a450187d210ea27ec0dd01d508ce014823289d30c1c1b144e188ee137625184c889b70c1c1b542cf8672032416744d989be10e226bc30506c5135621284d3895a0f22267c25504f1133620b842c859f08bc16744cb81ba2072262c33d06c5127620a8278881f031c3a7434f86761fe2146c34f0519049e1c481268463046420741bf823a06fa110c221046104ae08c812a84f70d1c13d43498692132a24cc349099d0a061a3828084ff0d1c13f4279868e09e213ec34704f904a608c8128885f147c217447589fa1402229c50309d10db628e836c887f147426e436d8a0a0db221cc50906d910be283836c80031384000413d823604f2216c34909990ea623d87b6862b0d4418a413186a20ea2091c1230859047e08f8130846b089c11a41458596114a097c11f025d0486090814482cf048c0b34369869a0da21b3c34d06cd0d961a6836486c70d341b141418242050209fc121027d097e115825e8467089c1194289869e0a221b5c34d06d505ae091816a82d3048c0b4428b869e0a2a143c34f050d0fe61a884da87930d4426941c586a2135a092c1250389070e09281c2821b0d4c086410786a6041a084c3530211042e1a9810a87730d4426a43a786a213620f4c30503d10e6e25683a686b30c14217410f86a6043a1aac25904e90d161e4849e8627084c1894315891e144217dc4ad01050bd61fc8810852b0fec23884c4847f0d3c11e82ee845b094c031827483d30d3419e82b706c9069619d87e481ff0cec1ad40fd867603da04ac34d0ff5024e0498095002d0366181804b077219b2066c303009603aa007c62501be0364007830706121952007c00f019a12b406c848506a2134c20880df0c4a03f40d280ff067e0a8c1b1828f035e146c236846b098607e41ee80830816073e15d8112835f127c25e83ab07d210e207fc0df0fd619d207ec0ff0cfd036606f80cd001e189406c80fd035e1fac0e741af8d020c1442040fd8cfe0c1407e40d9819a037c06c80590fd6073c0d78604839f18940d284ad06a212d41db8303092e126423a82db08aa134c3e48411086e0fa40ff84bd01061eec30041af8e22033206cc625001e033406f84ad06a219fc19f83a906c60364421811282970d4424b843d08ea104426940fd8cee19c432b40cd801e189406680fd060e0c242ea865481fb189400780cd01be03f4342833f069a0d8c151814b0c7607cc32687b90c1204442ec80450347112c33e414b818e1fe40738339008a19a415d85d881fb0d2425480fd0f9e03fe19f834d06c60a8c06c85d3008a112c33b40d982220b0430180d90cad03f626482db05a620d206fc3450fa10336066868b0d0e0edc181849705b6201c33e40cd8952205426482db05a620da007c625001e0bc406f8309060e19542ea84ad05ca0b8426984250662033404180ff0096112c33582950fe1033606f800f060e189418486550baa07e40d7862505e20c2425682e505c2134c2128331029608b421084230346033416f80fd093a07340e884530fbe0fec1cd414b86621f74329866b009608ec14a824281fb068c21284ad097e0fec21f844108861f7c22981cf0296194c07e866a82970324225875102961d2207ec193052a1e32066c455090e1f9c2a8400f81be03342568485074e)) (q (ReplayFast.packedGroup 6 0x172c1b288050c9d0e2e08884f286f7084c3e1436f86b21962197c3dd06de1442196c4ad062a0cfc15184e305ca134c222838c864708ec04581eb0db2037431f426b81ba1b6201cc039021d08be117826a827f0d44196813f0642146a164c3a3090d05060a0832d091e134a079c013002a03cc164430d8986075425e412d897a0fec09642fd8d1a084c303400d890a14742568307067e0f2c25e849f07ba00341d0840b03c210aa136c33f069a08540888101041606cc26183dd081609b4382832885eb0f74221840a858f011c15283b5048b091436c429581ba1f42039c4eb00e50a163f586d682330c1415786010aa5010e23a81188003010c000427f84760a6413f4283890a1fb20a2c4af028901fe06380f50152039a012c065087e13fc110402380460154005807e8007000c012425f8fd61ada11cc4a7058e0c42102c3e104bd07ae12a827a83970e2c20441c98f521e1c0c2877e832b06543f441bf85de0f7c1bd4137888e04da09ec335105d006600c813d09ea1ed201ec03d027d053e256833f0a02130c14a8469025b0bd43f3412386760f32066c0070ea501d6253878080d3129c102401d87fe0bf200dc01d0036048c2f3401d80360cc42f3401b803601642e1401b829e177c00e85ed003617a406e833f025a17ac03485ef00ea1f442e885db04121102034c12d102a17aa00ec33b025a17ac0a785df08f61494294830301ba00742f183a90666117c245845908ae031406184a706ae078c25c806900620e7c1f6401d803617a40a785df025a17ac1e285ef01ba0c0c23d833d0572050c40785e50bc20d1c11d80cd05ba129c130833b06ae081c25c806302ca0fa400e827304ee1c0200dc12d0bd6053c2ef847b0ffa17840df81c9003617b20e4c3590bc60c0c1d4833909fa11542ed850101f2082403885d0837f04b43fd85ea835f0664342414f81ca076409685eb0a4a14a440a85ef0922084c40585ed094e0cec40c85db040e081407e81a5097205840b281b708a202fc22c81ef037e04cc0f884fb09ee171414284ed03260ebc0e4814e825b06bc2f78307025a17b41de828f0fee177c0f985db0ff20ce42f182b906b207842f485e110661792096c12d069e07cc2ed41af860e0d3424281af0426020c07281eb06320c84193810f05de10441b18085050608e4147827f0bc906be2ef830d090a0c1c2958527095a134c1de833f08220a3c19185e9033206bc22a846d0bb6031c0e54323895a1214092846509790c3609685ec826f0eec258851a8037177c09685eb08f6129c2928529026e0ec41d6833b034a03f41ab80dd0916081c25c84570036030c02d81e300620f5c26c41378bbe04b424c85ea825b177c19d8493094e149429487cd034a081c10284b90bb60f5c0de838308c207dc28a85c506da037409b848303c5034e197812280f70ae41fe833f098612fc0698323072d01d61a585e106020cfc40a85ef05f6050c2ef85e502c2037423d834704760b741868206802f04b4202817900ea01ec00b41eb890a0e9a01ec1eb007913be200827283930724118412b89de04aa052c7610e720294392405d88a206fa015c02b00ba093a1fcc0e507f20c9c08744d782221d3a160c2c109ad1b66180880880af0284023805685130acc144417b86720cec36c412f82221f1a08fc11f02f604ba41fc15700a50b5602f816a800b00d402a80050139091616a82d904891fa609a818c8a0312b43f442fd84120bf212cc7bf010a069c12c43f989220fe2144c09702da044418b831b05120bb6176810689e70b1426d447388ca20a20b6c11102d90e4619d8390885b1204070426b852209aa1f3c25b07cd0966055806304b10b5e25184b881c710b416b80e28797121424f83cb03f10e5e1cb826e85930b24279437b874610aa1b9c37306f611ca1f9c4a7079b0fcc25c419d834e067432342a9879a093212cc259055220dc13a84110a0120de12c82a90aa520d6105882c906708ec0714831876e20f2416c4ad0fa90bfe256882905fe0f220e2c1c507710f3e18a838d879e0e3425e4829895a1de2413c25304e915462a882708be3065c0cc85f0904b0ce403880f890471e0433a4365867a0ae41b2442580da03e2143c143084a0ac418b8319050e0bac1e4480d86762032267c291099d20861068766900f0b141b547fb899a17ba048c09104f51fc6256866d842a0ee2214c429084e0df6238846906f9117618282af06c50f961f2825e86df0dbc215423788ba08da1c9c393071609321f6c3ed09b1050e21282b10cda050c1b147e78fbe0f223edc49107910fd623d8494879f0e2c1e74337866e0fd23e8c47b0606077c1d481c701d10a7e1da829f0879110625687d087a30dcc1bb83d0872b0dcc1bb83ce846f116c353402f805e08da092c4410791015e02b871681830304092413f827e050401d81ec823f0e5408f47cb881a1dca3e1c491074d0b8617083288f130fa40bd43f5894e0fd23c0c161040d1be60cc851f883210f2266c47709990efe18282af0f9501061df8305055e08f4126825100520102199c303092d0b8e11482c905dd032e18180cb066505b6159836505c60b9c1448325020d00760b6801c8a0f0cdc37c44fd81ba1732274c303105912ee24084cc89330c0c41e448b860613f20f0c33d03c1049e07285068233046409343bd867e) (q (ReplayFast.packedGroup 6 0x2c619c87dd0b4d00560a281af01c20054058833904aa0d1c3e4801b047214c2058c145069a02c200ac145069a00542c380b1867e12b407982fb02a90056004801500260044253833b096e116c05840e1828a06bc0e987c90a6612a407041d3902a1622077c0ef0b0906be2c287c90a5d03be40a82848123012404085750122148c0a287c90ad102462b8881700b215dc38785368093020402485730ffe15d2024c04905f22132024c0810b6e02442c18049074a16e40d2845b0b2d027615e807909dd012604085b7019608ec2968299011609ec13f881500920c3c2dd854b082214b41bc801306ee00440b5809d032e02243c085410aaa06bc0d481210e7a061439d40918102032c1488255047603bc048854081df16dc40a85bb0522095411d84cf04f6104404280ef035e158a077c47b01ba03ba0ddc2fb0b71014e029824e81c311dc07041af84260fe20cec22704520c1415f82a8828b089c004822b00260cf41ac82b90aa209bc200807c81db12140a280ec82b315c4265855882ab056406e815482b31584167855a82ab002400a80130022207400d87c90161023e19f83070b8d02060478080829f0c1c04a4143895210541a4408180b2050c3f585b5095202043f9859681030c1c04085b50fa61582047c08f00b2050e3f5853e811f032c3f584850926087c2908143060e03b40278561028a16bc253833b00d203f41ab834f034a081c25c81bb037a031402d855707ae0e0c230851503ee10fc1b68549011e04e40c9841d031905161cd81030a2d050e2cb82f7109904b6181845e81a30ae406840ff867e12b407940ed869a0c1c17140cb8fd6163a040c489009f0d4c07282e280330c8418e82ee801f0c1c24f400d81fe0b4c26e4003809604b4001800d02220a2419f870f05460b9400784ad07921c4419784c3061a082a007c70f0512044400782a305e2053c00c86870cde12a42164019876a20f2007c517029e19e416787110cc90036001812d0196012c006800f0f92006433280dd0db20dba00cc7eb078e013a007c7eb0ba100361de8019055e145c1a58359001e02042e785d30366066420c87930f2e07dc1ba800d095a11ac1364081810203b40a181a7028a20ac037839b020a06cc39f808b0cbd050e343866f0cc60e6c0378105070103b606e881d0cd6038c33b401981ba132c2e886d90ca5000e09680cb009606bc08880190c920ef418381430c7a05542e4863d008e190c06483350006067415c82b10c7e03b4117864080071d2c001871a82ab055404a81b282ab18fc1678642828706bc08885c906960d640ce80ed043100660d7800f028e04442e481430c7a0d2c0ce835901da0204395815502a6055c0ac87270e521c4c00c8732828706bc08885c903a6050c40a864c828706bc08885c9008e0cfc25681430c820a6419187790faa0d940ea863283a70b1c32341af8a2e19240a7824105a2172438782890c8e19041da829703a606bc32642d1829e090402380570e2e055c3fa412d80b204b210cc081028b06cc395412d828a044c096414580960cfc0a282c10bf10516065804b0432051430283bd057617ec16785fe828b180c0a285f68433012c06585f704321824092c33f024a171a10cc33f0432180c2e38307102a181210cc1450c0a0ef415d82b30bf612742fe41d38a2e0cfc1968770828b11ec3fe412d8096032c09682190ed504b6098812585ca1fc2065c04b05fa032c25687db024a0b442118421067e020c1a680f300b214d40e9814506fa04b2168c4ad01061f6c02c82d0865b12b41e742d1867e0d3425680f30c060664168832d0bf20e361608112865b14d420884ad076a10dc21e83e9052e130c25e85fd0852082a168c493067e053c1b483b5065a1dc20e9c04b05fa032c2568083024a17fc16885f483470ed437c40cb83a61764065834b0cba011c0d14365818e039a065c125001e1a1c1b2865d03e20d6431d80cb05090d9618187fd05b607c42e6863a83a7049419f82c10cba0e3434381d3050a1c440888364871b20041b241d383a619cc144836580b21822092c397071a0d9425687db09220cfc28b83bd03e6082c28084c308d604940e78510872f0bec1c6c68b03ea003a065c0cb0cf9051623481448703022c39042fd85fa012a1b2c0590c090bf640a800f0fd607d433c420f89520d22025c0df0d06012c344820f102a1a32107c3650c96131c02c82fd041e1e821b2c0dd103a19ea0e9c19908320a7a025c04b00b2181a025c04b0222175c0e980e7008a18940fb81f50c72192c108c1b901ba13f416981de8097074c073814f0602117c325804b0c6d074e064867a81c7105414e80e2829f08440a783650cb1053e10883810cae0e3432986690c9e15342a788170192032c32d87470c6a074c0a7438d842219741088365102a19621b2c2110702195c18384f306c90e0610883810b96069c21881b30ec10e0610883810e22193a1c0c2110702196c1f8843104c21f2a1c0c2110a2e196419f826108620e0402c85f90512194420c84cd0cba12b4041877503fa0cbc186438184c210c42e58081071900661cf83810031084610884e2871b01bc0d381b30e4508461c6833f042207a4333874f0102200c2eb4211886207a419f840d0ee61d9c1f882110cc203240e98746871b14240f486630e9e020440185d286cb) (ReplayFast.packedGroup 6 0x1b4407dc70f0696006c360804504d61ac2079c015099a1b5a00ac4ad067e016430b808301e61ac4368821101ba022434c801b034e1b64360830508ba0704366828f0832022c21d801507d2198410484c281e712b404186b101ba1c3c1a5801b0db21b02044c0890dae03cc07d86d481e7120402c861705121b3438787cf0da1022602c86170222022436a813101720bc418286d301e61b02044c08900b2185c26b83010d81003602c86170222003436b80ff84261daa07dc05901de185a044c0590c2e04443a780590c2e044404486d706760a2436686c101e61b4c27984db0da20a3c3f286f908aa0eac00740f380b2185c14486cd04760d1c08886fd00250116022801b01e61b4c05c80f081e7011400d80f30da20cfc18180fb0c2e04bc36083b5108903ce38780f180b2185a022c8150da607cc34c836503ea011431340978dae0036006801b0113025c075400d8112185c00680ef0d9d025e2088417083e1b4404b86cc81df03bc00d80eb0512107c36640ef89460d24208841f0d9a046426e86c105b61b62075c4a30691010e02382448043010c0104097812e0ad4145828d064a0bb205dc0bb02121132069c631102e18aa024c0490545007e1c3801f09b10336242802d077103061c1850a817b0e7c26c40b98222145a05ac0590c3502ce18484850689027e18080eb0485017e0ea849e80ab191405e8105013d012e1a082748077031c32a4037826a076a016c4ad005a00dc01d80df0d5100ee0168037095a00ec2ee831900960444097805504921a5c34e8801095a1ab4355803d852e068a01dc4ad0142083401d803d022e1d8a01ec4ad005a00dc01e80890c2100f626884ad041a12cc109812b0076028408b403b807600b401b84ad0142083418c8287101e1a7434b808b053208ec0f5869b0cd20ae43cf805f022500ee0168037095a1aac01d86a9007a0224308805f84261a4c06e87c90db21a6c1ac869680770cc41534037805a00dc01d80d301ba207434f403b805a017c01b80df0d2100de02f81fd00be00b4256820d06320c1c01b80b5016500de18c8249060e121419083510f4200dc0818105007502d618c830706c60924256820d0966044c15d80b90f1e02d401b87a8816b10c421984350f4e072c3d240b38b8e18343dc825e80bf03c402f802d0166016430740b3805a0cec40980590c15017e256820d0f4203fc01684ad041a0c641098113022a0c1c1b185c701721f8402c860c807700ec3d4874303121dfa01dc1ed007500b6256820d005a017c250879d067612dc0e380cc80bf12b410684b1038607943d0402d805a012e01e8215095a017a01ec4ad01dd00de26887a0805b03cc10984ad041a12c401680c1018e1d32016c4ad041a03fc07984b304260c9c072810f05aa1244190835103de00dc0168111007a054c0a8878b0be20644143804b06b605da01ec03d060e0802016c20d0f0a045c0638161016602d43a6804b02ee0544016811e81e712b407f814309a204f425881c3041a06e4079879a827b12b409e86ba828712c40e184ad041a12cc3f185650ace07f40fc838f0286037c35f4143895a003c22a881b0d7504ae3b2812b0e6e06040c481f90ebe054c3ab412b85aa1d6c0c2817f0eae1d7c0a982f281ff12b441040f383721e640828741030e080a078c4ad042603be10687a080bf083425987a103ce13443bf87a9039206240b5805f0e8503861c2812b07ed03561c2824b0461032606486a081a30b7c17040cb81961cbc3d782670f61032e06587b304ca1cd2065c26304d21cc205bc21b042902c60b981b2802b068400a409180120bfa040c00908e501f605b883e80430e24010400f890a003a030c33102f5015604b816c80a701841f24009855a0022010c021044100ee10e81210076143a028c0f102cd013e19f811306d1012617284d2802b01b4055401388f6037416e4011867a044412440098092005400987ff0022013c2cb85610012135c3dc853e809f207440b80dd0ace0d2c2b140118ffe01441a8849100220c14171804f01aa20740e9401180a2165c02c881703761502004c227001208a40088305033a0afc0294051844e0024114801100aa0c140ce82bf00a60b0c1138229060a093c01f8815089616d2009c0490ffe020400a801300a21fac2cb4055902a16ea009c7eb00aa005404080cb0036167c2cb81a7053a004c3e4858080270c141138009045608a4009833d056e09c4126824f04de01f41e8815b02ea1e3202ac7ff0093020404840158092005402a87eb0ffe165a02ac081019616dc2de85a705360772024c081002a032c02480b100aa024406883b50aee205c2b840d181a21fac2d740d1902e15c414b86f881630154048834d072a0cfc25680f301060c0c25684b5016214040ac8297076a0344001820903f903460cf814a81630dcc0ac83b503aa1e92048c7eb0b4d01563f5859e8093020400a80490b7e20542de40498102032c02481430b810126024881500b2151a024c015102a02041ca8009002215e41da8771022214cc02a80470e3d005604080cb0092024400a80ff028a034407780b1102a03842da40ff869a051438780fe828b0b140a281af0b020cf440081d380b214fa0d7c059035e205c2c281550a8506be2c3854502ab044438841458522038402c876f022214fa070c3390fb9)))) (q (q (ReplayFast.packedGroup 6 0x205435e402781420c0c01380dd08f601dc0888497092a0eb41d883b7076a115c08681e3025a122c09c80c5009a139c03e81e90a0e001203ec56f094e081c0b2842e80ef1ee423d80dd06760c0c29c853d0216129c0ef8495018a030c25c8497037a11641f583ad03c6081c21c813902c6137a013c33b094e0fcc40c80f90fca01a410380f70a0e009a01cc33b00ee006c153803880ef005c05080df06061ad42c8859501ba11ec24a849708b2115c1d683b7076a078c0ef812d091604e405f80c5009a13941b6843f07d612940b2841304ae0f6a02ec0df0dd1010e06f86b4802f037c00b80430de2128c42486ea8087005c02184cd0dd9010e2708017802e010c37885070dd5010e00b804300af1f2400d4043802e015c02e80770dda1b9c0888313008501de02e82130672129c28386e302220a2436d834704aa1bec188405d8032141c020c0590c41006602c861c802f001400b86ed0dea1b9c378805909220cf431080e504260064021801b0082017403981f10c5901ce1db84e905b60cca02ec007041a103c35240418dda006c0d385ab0b5e0a9414e86c90dbe0c1441b87bf047e109c04c82cd059601040da870680870a2409786df007a1b2200bc005094e0cec02c80430dd61b94379861f067a124407282130032017400d81a7024619e400b80f90f3e1c2c386807c802f006c2d385a30dd60a9414e807f0d8e1b743518305106e1efc11f84270132026c16682cb008206d400b405d82220a2409786dd0d8e0a5c3b4404380b2001402186e90dde188c2d885b30002055400d404380b2001402e801b00e6187437182130032010c03b81970f2207c40da4077800e083420786a08087084c072801b09220cec253807f0d42010c0db819703de01d407c81f10266029c05480d3029a063407e84b907aa0352039c01b0676129c0d38039067a01dc109801900e601e41a3829d01f21e7c385807d8f22018c18880b1104d01ce19d84a701f2018c03940798b16163400040778a7214f400040398b221654000401981fe084c0728491056e0d84041837b064e00e400c405d8676129c002805d0b36167c30e86e30222084c093833d0576024c19280770e3209d202ec1d900b901ce38c835480bb0cec1f980a1094e206407c87e500d2081c07e8027817e01740b180c5004d01b6036841f082e1b6a036c7bb0ddd0196196874880af1bd428386ee80ab04d43144051908e1a7a025c0070ea21a7a022c6f30d9619fc3fe40338336147a00bc7bf106e17540848016805712441a884ad10521354019802b0771010e03486ec806b19e403a86f0806720a441681d5106900ae20082bd035601e404e804b0056113c18f825d00aa091c3e2402b857a100404e80cf089d00a630f88150c45009e03984f8804b12a425386f480430e0c253807500d2081c02e8165091900264168209105211a423884ad06a200241fe8341012207143ef82e9102202dc12d83e700a20ca200fc2bd0802027403c81ab0fae113c13b80cf017605e200ac0f90972018c3c440138c2613f43054005800a037c36740018676129c25b845701ee0d5c25c80c5018601941f5801308b20ccc16d8479000207ea009c3b1075a136400080db03f5001602c8617002a1b54010809700421dac00a86d500421d9c00286d30dfa1bfc19d830300b2185c2bd857f04261ac40fe80dd011204b423d801303a2129c18881fb0036030c24b87b700660e743aa80f9040e0f6422b8065003d001601080150daa001436880590c2e0c1c1b380ef0dae1d9c189820d0d6202240cc8761004707dc0da402180b2185c010835f000a1b44088801b051e15ec2bf80230d82117436686f9002a1b5400286d100b2185c19d8111003600841af84a709720fbc2bf857b051e008c360845d0d9a0eac01286d3075a0cec0d384a701ee0d5c3f284b9018a030c032845707d6000426c80870159009600a86d500b2185c07786d7067600841b0848508de127a011c1a7008e010c36c80e7015e027c1d980d701b603140124021800a1b4402c86170042044400d802306c60c1c18286d3058e1b02011c0050da2016430b80210222006c0d380230f461e540d981b50f5605c40a9810507c5008e02c8617002a1b5407786d70632020c35880210222006c06e80050da21b64360835d062e069c14e86cd02321ef411e8411010a041401581950e5a1e4c313815701521c72010c0150daa016430b80ef0dae0014368836b06d21dbc18283130d821ac41528089003500360f980cc800b005436a80050036022400686b0800b016430b8021002a1b5407786d7050e1b3401386c10532011c002819701161cfc3a2871508920d841bd8022804f001402c8617002a1b5407786d7050e1b3418282bf101e0c64041808b00461d1438a80a906ad008e01f85810afa065c04583650e7e1d0c34c8157039a075414181fe800b016430b8021002a1b5407786d70b0215f408280050d820c1415f880f06320ee40e282eb07860e4c128824d089e00d4014807c800b008402c8617020a005436a80ef0dae0a1c0508241008e001438e40218a121b040508057008e051c38b802304661c943b6806d004219843aa81a9004e1414052401581e2005436b833f01e61b4c05c801b008a1ac407d86d101c61b34135845d0d8103ee00a80fb0dad03ce00a86d701e6) (ReplayFast.packedGroup 6 0xa200ac59303ee18a409f8135032600dc3bd81b703aa0a0a005c01106a61fac00f800d002a00b410680cd1042146c41d81050202108c3a1820d0e120d0c194820500a6002c3c3812103061dfa00ac061000a037c37384a7066e19d410380f9002a12e200fc0110fd6001406f87eb0dc6141c373401180221fac015801f00ba020406f8592803f00e400f8075006900ae3f5803f01be1b8c02e839b0a3a12b40cc82130086084434f802b006a05a40b081b10f0500fe3f580df0dc616542c88039067600f407b8043018e07cc34f403d8fd601a201ac0df0ce900c603880f4805f105c07540198682006410584c0805708243ec402982821dfa013c33f0a3a12b42368009098212f41ac87c104120cba007c00f03ee07540da878e801b084c00640218a36003c0fb831502360f4a00cc407103d005e15d84c480130cfc28e84ad08da003c25e81f70a250006004800100b2187a000c00900020c0c03c4001801200040148287002e12b419f834b024a1f6c2e3841105ce006400280590c32133c30a4019857200ac027401780820cec00b843100b20d3c07b80f90186018c03a8049094e06942ff801b0972081c0d582c507d200840af80cb04c200bc0bc401783b21ee401e40098002002404380170de60a1c36e80190036065c045802705260012013c2870dba022c281804d0d8d006614386dd0222201c40084d70cd20b9c18d86c7000a041c11d82550522021413d40178952005c387834b00361b1c0cb804700620d2c363804700f61e040738679018e0824351401789521bc419d8035002e006c1a480f9083e018c03786dd000a0ac419e840106a9005e2548289046a1b72004c0010032009c00b82fb008600043ff859306060a5434f83f5001211540028399104a19d200bc0010862015c00d87ff0dce005c07e81a50676129c40c87c9007d015e181884d0dce0cec2538075103203e410384b90cea1a7c00ac0630029009e00c80270e1e006c1a5833f095a0bec14387c9000a19a404a82e51016134c080841101a2094c02b856d0d5e0024108869480af0f1c36c86b305b2022c14040278032009c00d8049832e0a1c21887c9000a0cf415c850300921b7c364808b009b011c14c80ac80930cec253807510320d5c25c820700c601ac1f4816504ea09cc070825304ee1c0c3808310804f0444400880706320c6c18982e505ce0f240838421023a0b543ac875d03fe05f40d6876080330c0c00c884d00f9006600c870f0696006c0cb8027008e00c41a58027008e01ec07380c7102a1a9c104867d0f020c2c2124027902a1b2a00cc431004e006419d882509c219f401281a506ae1f2410384b9046e018c00d801582be0fa40d5801503a205e200cc027067600640ec8025034a206407b803f8972030c010403d8a7214f4310805b0c2500c600282a106e1009e40a86f4803301dc40a85b10b66016c37a40178b22165402d86e6800707840024001804e1bac00088150ddd000600c80270dd6000400b84ad0106097c23d80dd095a16742cc833f096a04b406380c50192030c0f181df075212640fd8133006206f422a83ab06fe052401f8501097a118c315820907d2145401e8003087e063c0b1806702dd00660138018808b0e34271403d82ba07440eb4027804e005c0008045009a066406e84bb0de600f410886a30092006c36c87c900ad0126256833f02221d9c02487610e220c3410482f4807b084401e86a2809b011401387b90c3d0116013847b060603740ec8001002e13340268217092e01140fd83ab007e0efc1ba806d0f590136256847b060603740ec833f096a04b414a80c50332125c24a81e303be20c43fe81fb0762115409c81bd0a0212f423185190a1a114c278804d02520284058877703a207f2013c001004e1ae402c861f05f6212c3794057800a0d64363403d895a0cfc25a84710a0212f41048403000620940024027802e000402b803d0036009c3e4800506b20b1c3574027834e0cfc17d84cd0f92001416386cb00e60adc31780270dc2096403f81f10d4d00f619f812f022200f403b80650d5d00f6144833f025e0bec26686cb007a1b8202bc01700020224046800500ae0664014833f095a0b043ed841100b20a7c30a408d802e0d6402c8615076a036433885f3018e07c4305408980b2184a014c0590051005e3408017109a1b8a043c0df0dc901f640a86e880f3213405a401781be1b942ca8591000212d400b86b501ba11ec0968295018a030c0ef81e30752126424581bd075a0ec401884630a2a10fc1b681630956081a00bc0df0dca205437480590c360bec000c01700021bc437585a50b421ae4034c0dd0676129c3e68069040e069425c81bd07ae0fbc230851506da120c09d81e28003005c00085990b3a1bb412f805b88f6037419d84a7025a077c06280c3037a078c1038357034a12e424c848b0062016c22c83d70179000600b80010d7600e423d80dd0b5a16a4181812d052a031406181e303be0fd43fe8499091600c40de86c907560eb41d8803f08c60efc28a86df06da10fc0b28413011a06640c5403981be1b9a000c017000200e2013c419053a022c21d827d01560fa41164001804e006c03e847b01ba078c245803f09320eac08683c7094e00041038357044a088c2b7818501520efc13c807880fb157c2ae800080ef)) (q (ReplayFast.packedGroup 5 0x53c002839101ea0fa4037801b058a06ac24d844e8017121424f828307820794005400d8c260f143104009800e000c3f58009060e07cc00780590ff2182a004c7eb0006001c0068059060e145c0898017000a0ef4159833f008a187430a86190012127431140098c2a0c040048012801b1fac001800d00b2188407e80c703e6182a006c0590019003e195833906ce0d8c0e78004801b000c3f586130c3a188429c853d0079002e3f7866c800f1fac00180df0169000e3f5800b0022000c00d800705f607cc007800d003e07d400a400d8d42212c3534007803a006c1de851706a6003424280ed07361474256810302020414013800700420cfc1de8307018e03d4073806f0146011c00286f7056e006417783df0ada0b22010c01b0d1e03743e486d9000a0adc34a401d801e006a00ac6a7007618ba006c01b077a003400d83bd0fee097c10784150d661f241558004801b1af406e87c90db2001415b86ca80071fac00580110036000c006800f829e1f24002400d8dda003c35d800d0dea0094424400f81ba1f2436c800506b21b22001c7eb0016006c0088003029e203400240038fd6002c00d8003003a00340078014803b1fac005801100360c1c4068005003a0784010401d80360f1400e402180221fac005801b000608344068005067a0c1c1a980150e122084242802d019a0f240818101037d00561a786a6800707cc001400f894621242ce85990029000e3f5800b00360044183800f101a000a00ec55d0abe0052007c7eb00421fac005801b00220c1c406800506b2131400e828f04be1acc35e81a7001e0eac019401d8fd6037400e86d90ade15ac01e401d81ba1b64362401180161fac008802301be00a400d801d0d3e010c06381f50caa18a2014c051003b12a442486e3003a208a011c7eb0016004406f801b0b2a1644373801586761094254883910921f9410780f908fe11f420d806f01820b5a008c00b0fd6004402e839b0426010c06f81170036065c025826b0ec211b436180b3004500463f5805d01be1fac008800d008500463f5800b0036045c06e801106121b6436140118fd61b9c0ec84a70fd616442ca85930b2e121401e87cd0dc61a7c00a8767026e017a005c7eb0016004405c838b0512008442586ec8043128c01782350db500463f580110015007e063877d003d00463f984a900221a7c063801f89920b6c16980e880231fdc0f980428017002c1c587eb0022007c37780050172141c37a401f82220a2405c838b09ae092418c88210ece0754010400b8fd6017400887eb00160e6c10980050672007c06f87f90d3d007e06f8043104a19d410481f700aa) (q (ReplayFast.packedGroup 1 0x7cc00f860a8017001404780590019001602c83070b8e0c640a78005011e14fc29d86210c46121428d83b90842108c00584670c16031c01885ff08aa) (ReplayFast.packedGroup 0 0x7eb0002124c3f58003000e0024002800b00b2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13207 : (runProg 6 (evenMask 217) (s13207,get4 s13207 0) p13207).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1910 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6345 := (m.poolC false [17, 63] [40] 0 0 (by decide))
  have Z6347 := (m.poolC false [17, 63] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6607 := (m.poolC false [30, 39] [46] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h29 h30 h32 h64 h76 h78 h87 h92 h93 h96 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u31 := (R u32 (R u29 (R u23 Z1574 23) 29) 32)
  have u160 := (R (R u32 (R (R (R (R Z1648 u16 16) u28 28) u30 30) u31 31) 32) u64 64)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u206 := (R u160 Z3614 160)
  have u208 := (R u160 Z3615 160)
  have u210 := (R u160 Z3616 160)
  have u212 := (R u160 Z3617 160)
  have u215 := (R u160 Z3619 160)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u166 := (R Z3679 u216 216)
  have u167 := (R Z3688 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u181 := (R Z3809 u216 216)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3832 u216 216)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3864 u216 216)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3879 u216 216)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3886 u216 216)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u136 := (R Z3395 u211 211)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3510 u209 209)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s13207 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R u92 (R Z1465 u76 76) 92) u96 96),Z2776,Z5217⟩,⟨(R Z297 u78 78),(R Z2022 u167 167),(R u43 Z3018 43),Z5500⟩,⟨Z753,(R u43 (R u12 Z2251 12) 43),Z3641,(R (R Z6345 u64 64) u128 128)⟩,⟨(R u23 Z1158 23),(R u49 Z2526 49),(R Z4628 u106 106),(R (R Z7556 u64 64) u128 128)⟩⟩,⟨⟨(R u1 Z45 1),(R u49 (R u1 Z1688 1) 49),Z2815,(R Z5301 u106 106)⟩,⟨Z353,Z2062,Z3105,(R Z5639 u106 106)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u109 Z2323 109),(R Z3950 u106 106),(R (R Z6900 u64 64) u128 128)⟩,⟨Z1217,(R u113 Z2602 113),(R Z4681 u106 106),(R (R (R (R Z7775 u30 30) u31 31) u64 64) u128 128)⟩⟩,⟨⟨(R u12 Z146 12),Z1837,Z2869,Z5447⟩,⟨(R u65 Z440 65),Z2093,(R Z3207 u128 128),(R Z5790 u106 106)⟩,⟨(R Z984 u87 87),(R u109 Z2363 109),Z4236,(R Z7119 u30 30)⟩,⟨Z1284,Z2665,Z4728,Z1284⟩⟩,⟨⟨(R u65 Z239 65),Z1943,Z2970,(R Z5482 u106 106)⟩,⟨(R u107 Z551 107),(R u107 Z2227 107),Z3327,(R Z5842 u106 106)⟩,⟨(R u29 (R u23 Z1044 23) 29),Z2479,(R Z4492 u106 106),(R (R (R Z7342 u16 16) u64 64) u128 128)⟩,⟨(R (R Z1384 u28 28) u155 155),(R u113 Z2719 113),(R Z4870 u106 106),(R (R Z1384 u28 28) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1563,Z2781,Z5221⟩,⟨(R u23 Z308 23),Z2044,(R u107 Z3035 107),Z5506⟩,⟨Z773,(R u107 Z2276 107),Z3773,(R (R (R Z6598 u30 30) u64 64) u128 128)⟩,⟨(R u23 Z1167 23),(R u49 Z2532 49),Z4648,(R (R Z7622 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z65 65),(R u113 (R u65 Z1720 65) 113),Z2830,(R Z5403 u106 106)⟩,⟨Z366,Z2076,(R u45 (R u29 Z3121 29) 45),Z5645⟩,⟨Z907,(R u109 Z2328 109),(R Z4027 u106 106),(R (R Z6958 u64 64) u128 128)⟩,⟨Z1240,(R u113 Z2617 113),(R Z4685 u106 106),(R (R (R Z7795 u30 30) u64 64) u128 128)⟩⟩,⟨⟨Z160,Z1877,Z2876,Z5451⟩,⟨(R u14 (R u12 Z472 12) 14),(R u109 (R u107 Z2139 107) 109),(R (R (R Z3234 u31 31) u64 64) u191 191),(R Z5805 u106 106)⟩,⟨Z999,(R u45 (R u43 Z2394 43) 45),(R Z4292 u106 106),(R Z7229 u30 30)⟩,⟨Z1327,Z2671,Z4801,Z1327⟩⟩,⟨⟨(R u14 Z256 14),Z1962,Z2979,Z5487⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u140 140),(R u107 Z2233 107),Z3357,(R Z5856 u106 106)⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z2485 u128 128),Z4592,(R (R Z7371 u16 16) u31 31)⟩,⟨(R u92 Z1392 92),Z2734,(R Z4890 u106 106),(R u92 Z1392 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1571 u78 78) u96 96),Z2787,Z5245⟩,⟨(R u23 Z320 23),Z2050,(R u107 Z3044 107),Z5593⟩,⟨Z812,(R (R u45 (R Z2312 u13 13) 45) u173 173),Z3817,Z6726⟩,⟨(R u32 (R u23 Z1203 23) 32),(R u113 Z2553 113),(R Z4673 u106 106),(R Z7661 u31 31)⟩⟩,⟨⟨(R u1 Z91 1),Z1756,Z2840,Z5413⟩,⟨Z380,Z2083,(R u109 Z3143 109),(R Z5681 u106 106)⟩,⟨Z933,(R u45 (R u14 Z2333 14) 45),Z4044,(R (R Z7026 u64 64) u128 128)⟩,⟨(R (R Z1249 u87 87) u96 96),Z2639,(R Z4689 u106 106),(R (R Z7829 u64 64) u128 128)⟩⟩,⟨⟨Z186,Z1888,(R u49 Z2902 49),Z5474⟩,⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R Z2178 u170 170),Z3252,(R Z5824 u106 106)⟩,⟨(R u92 Z1017 92),(R u109 (R u107 Z2420 107) 109),(R Z4346 u106 106),(R Z7260 u30 30)⟩,⟨(R u92 Z1344 92),Z2676,(R Z4807 u106 106),(R u92 Z1344 92)⟩⟩,⟨⟨(R u14 Z267 14),Z1991,Z2990,Z5491⟩,⟨(R u109 Z659 109),Z2242,Z3493,(R Z5860 u106 106)⟩,⟨Z1123,(R u113 Z2507 113),(R Z4600 u106 106),(R (R (R Z7391 u16 16) u64 64) u128 128)⟩,⟨(R u92 Z1441 92),Z2748,Z4899,(R u92 Z1441 92)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1621 u93 93) u96 96),(R u23 Z2797 23),(R Z5292 u106 106)⟩,⟨Z341,Z2056,(R (R (R Z3078 u28 28) u64 64) u188 188),(R Z5626 u106 106)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u109 Z2316 109),Z3848,(R Z6820 u30 30)⟩,⟨(R u32 (R u23 Z1210 23) 32),(R u113 Z2558 113),(R Z4677 u106 106),(R (R Z7697 u30 30) u31 31)⟩⟩,⟨⟨(R u65 Z127 65),Z1784,(R Z2863 u184 184),Z5441⟩,⟨Z399,Z2089,(R (R (R Z3182 u30 30) u64 64) u190 190),(R Z5695 u106 106)⟩,⟨(R u23 Z953 23),(R u45 (R u14 Z2338 14) 45),(R Z4229 u106 106),(R (R (R Z7067 u16 16) u64 64) u128 128)⟩,⟨(R u29 Z1255 29),Z2648,Z4704,(R u29 Z1255 29)⟩⟩,⟨⟨(R Z193 u76 76),(R u109 Z1918 109),Z2957,Z5478⟩,⟨(R u43 (R u12 Z519 12) 43),(R u43 Z2223 43),(R Z3262 u128 128),Z5830⟩,⟨(R u92 Z1033 92),(R (R Z2457 u16 16) u176 176),Z4480,(R (R (R Z7319 u16 16) u64 64) u128 128)⟩,⟨Z1360,(R u49 Z2700 49),Z4812,Z1360⟩⟩,⟨⟨Z289,(R Z2017 u167 167),(R u43 Z3007 43),(R Z5496 u106 106)⟩,⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u142 142),(R u43 Z2247 43),Z3560,(R (R Z6258 u16 16) u30 30)⟩,⟨Z1144,(R u113 Z2516 113),Z4620,Z7489⟩,⟨(R (R u92 (R Z1460 u76 76) 92) u96 96),Z2762,Z5213,(R (R u92 (R Z1460 u76 76) 92) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R u29 (R Z1487 u13 13) 29) u30 30) u31 31) u157 157),Z2777,Z5218⟩,⟨(R Z299 u78 78),Z2032,(R u43 Z3019 43),Z5501⟩,⟨Z756,(R u43 (R u12 Z2252 12) 43),Z3756,(R (R Z6347 u64 64) u128 128)⟩,⟨(R u23 Z1160 23),(R u49 Z2527 49),Z4632,(R (R Z7577 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z62 65),(R u49 (R u1 Z1694 1) 49),Z2818,(R Z5302 u106 106)⟩,⟨Z354,Z2067,(R u45 Z3108 45),(R Z5640 u106 106)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u109 Z2325 109),Z4016,(R Z6920 u16 16)⟩,⟨(R u32 Z1218 32),(R u113 Z2613 113),(R Z4682 u106 106),(R (R (R Z7786 u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R u12 Z152 12),(R Z1859 u164 164),Z2870,(R Z5448 u106 106)⟩,⟨(R u14 (R u12 Z460 12) 14),Z2094,(R Z3208 u128 128),(R Z5802 u106 106)⟩,⟨(R Z985 u87 87),(R (R Z2381 u78 78) u106 106),Z4244,(R (R (R Z7144 u30 30) u64 64) u128 128)⟩,⟨(R Z1302 u93 93),Z2666,(R Z4778 u106 106),(R Z1302 u93 93)⟩⟩,⟨⟨Z247,Z1955,Z2971,Z5484⟩,⟨(R u107 Z556 107),(R u107 Z2228 107),Z3328,(R Z5853 u106 106)⟩,⟨(R u29 (R u23 Z1056 23) 29),(R Z2482 u128 128),Z4496,(R (R (R Z7362 u16 16) u30 30) u31 31)⟩,⟨(R (R (R Z1385 u28 28) u31 31) u155 155),(R u113 Z2720 113),(R Z4877 u106 106),(R (R (R Z1385 u28 28) u31 31) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z1566 u78 78) u93 93) u96 96),Z2783,(R Z5241 u106 106)⟩,⟨(R u23 Z310 23),Z2046,(R u107 Z3037 107),Z5507⟩,⟨Z774,(R u45 Z2300 45),Z3774,(R Z6605 u31 31)⟩,⟨(R (R (R u23 Z1172 23) u31 31) u151 151),(R u113 Z2549 113),(R Z4649 u106 106),(R (R Z7652 u30 30) u31 31)⟩⟩,⟨⟨(R u65 Z68 65),(R u113 (R u65 Z1723 65) 113),(R Z2836 u87 87),(R Z5404 u106 106)⟩,⟨(R (R Z377 u16 16) u136 136),Z2077,(R u45 (R u29 Z3125 29) 45),Z5648⟩,⟨Z908,Z2329,(R Z4028 u106 106),(R (R Z6981 u64 64) u128 128)⟩,⟨Z1243,Z2628,(R Z4686 u106 106),(R (R (R Z7807 u31 31) u64 64) u128 128)⟩⟩,⟨⟨(R u12 Z161 12),Z1879,Z2885,Z5452⟩,⟨(R u12 Z475 12),(R u109 (R u107 Z2140 107) 109),(R (R (R Z3235 u31 31) u64 64) u191 191),(R Z5806 u106 106)⟩,⟨Z1008,(R u45 (R u43 Z2395 43) 45),Z4296,(R (R Z7237 u64 64) u128 128)⟩,⟨(R (R (R Z1330 u28 28) u30 30) u154 154),Z2672,Z4804,(R (R (R Z1330 u28 28) u30 30) u154 154)⟩⟩,⟨⟨(R u14 Z258 14),(R Z1965 u166 166),Z2983,(R Z5488 u106 106)⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u140 140),(R u107 Z2238 107),Z3378,(R Z5857 u106 106)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z2486 u128 128),(R Z4597 u106 106),(R (R (R (R Z7376 u16 16) u31 31) u64 64) u128 128)⟩,⟨(R u92 Z1394 92),Z2736,(R Z4891 u106 106),(R u92 Z1394 92)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1617,(R u23 Z2791 23),(R Z5252 u106 106)⟩,⟨Z328,Z2053,Z3052,Z5596⟩,⟨(R (R (R Z824 u76 76) u78 78) u96 96),(R u109 Z2313 109),Z3823,(R (R Z6730 u64 64) u128 128)⟩,⟨(R u32 (R u23 Z1206 23) 32),(R u113 Z2554 113),(R Z4674 u106 106),(R (R (R Z7666 u31 31) u64 64) u128 128)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1779 u106 106),Z2844,Z5431⟩,⟨Z381,Z2084,(R u109 Z3145 109),(R Z5687 u106 106)⟩,⟨Z936,(R u45 Z2334 45),Z4048,(R (R Z7030 u64 64) u128 128)⟩,⟨(R (R Z1251 u87 87) u96 96),Z2640,(R Z4691 u106 106),(R (R Z7839 u64 64) u128 128)⟩⟩,⟨⟨(R Z188 u76 76),Z1890,Z2942,(R Z5475 u106 106)⟩,⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R u43 Z2213 43),(R Z3258 u128 128),(R Z5825 u106 106)⟩,⟨(R u92 Z1020 92),(R u109 (R u107 Z2421 107) 109),(R Z4348 u106 106),(R (R (R Z7264 u30 30) u64 64) u128 128)⟩,⟨(R u92 Z1345 92),Z2677,Z4809,(R u92 Z1345 92)⟩⟩,⟨⟨Z270,Z1992,(R Z2996 u106 106),Z5493⟩,⟨(R (R Z665 u78 78) u93 93),(R u43 Z2243 43),Z3496,(R Z5861 u106 106)⟩,⟨Z1136,(R u113 Z2509 113),Z4604,(R (R (R Z7394 u16 16) u64 64) u128 128)⟩,⟨(R u92 Z1443 92),Z2749,(R Z5202 u106 106),(R u92 Z1443 92)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z1622 u87 87) u93 93) u96 96),(R u23 Z2802 23),(R Z5298 u106 106)⟩,⟨Z344,Z2057,(R u92 Z3093 92),Z5630⟩,⟨(R u49 (R u1 Z846 1) 49),(R u109 Z2317 109),Z3854,(R (R Z6828 u64 64) u128 128)⟩,⟨(R u23 Z1211 23),Z2574,(R Z4678 u106 106),(R Z7702 u30 30)⟩⟩,⟨⟨(R u65 Z128 65),(R u43 Z1789 43),(R (R Z2864 u64 64) u184 184),Z5442⟩,⟨Z402,Z2090,(R (R Z3183 u30 30) u190 190),(R Z5696 u106 106)⟩,⟨(R u23 Z954 23),(R u45 (R u14 Z2339 14) 45),(R Z4230 u106 106),Z7083⟩,⟨(R u29 Z1266 29),Z2659,Z4708,(R u29 Z1266 29)⟩⟩,⟨⟨(R u1 Z200 1),(R u109 Z1924 109),Z2958,Z5479⟩,⟨(R u43 (R u12 Z521 12) 43),(R u43 Z2224 43),Z3263,(R Z5839 u106 106)⟩,⟨Z1034,(R (R (R Z2458 u16 16) u64 64) u176 176),Z4484,(R (R Z7323 u16 16) u30 30)⟩,⟨(R (R (R Z1381 u28 28) u31 31) u155 155),(R Z2705 u181 181),(R Z4832 u106 106),(R (R (R Z1381 u28 28) u31 31) u155 155)⟩⟩,⟨⟨Z292,(R Z2018 u167 167),(R u43 Z3009 43),(R Z5497 u106 106)⟩,⟨(R (R (R (R Z747 u13 13) u16 16) u31 31) u143 143),(R u43 Z2248 43),Z3561,(R (R Z6261 u16 16) u31 31)⟩,⟨Z1145,(R u113 Z2518 113),(R Z4625 u106 106),(R Z7503 u30 30)⟩,⟨(R (R u92 Z1461 92) u96 96),Z2771,Z5214,(R (R u92 Z1461 92) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R u29 (R Z1489 u13 13) 29) u30 30) u31 31) u157 157),Z2779,Z5219⟩,⟨Z300,Z2041,(R u107 Z3031 107),Z5502⟩,⟨Z758,(R u107 Z2273 107),Z3765,(R Z6458 u30 30)⟩,⟨(R u23 Z1161 23),(R u49 Z2529 49),Z4640,(R (R Z7597 u30 30) u31 31)⟩⟩,⟨⟨(R u65 Z63 65),(R u49 (R u1 Z1697 1) 49),Z2821,(R Z5321 u106 106)⟩,⟨Z356,Z2068,(R u45 Z3113 45),(R Z5641 u106 106)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u109 Z2326 109),(R Z4025 u106 106),(R (R (R Z6931 u16 16) u64 64) u128 128)⟩,⟨(R u32 Z1219 32),(R u113 Z2614 113),(R Z4683 u106 106),(R (R (R Z7790 u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R u12 Z158 12),(R Z1862 u164 164),Z2872,Z5449⟩,⟨(R u14 (R u12 Z470 12) 14),Z2095,(R Z3210 u128 128),(R Z5803 u106 106)⟩,⟨(R Z988 u87 87),(R u45 (R u43 Z2383 43) 45),Z4248,(R (R Z7162 u64 64) u128 128)⟩,⟨(R Z1305 u93 93),Z2669,(R Z4793 u106 106),(R Z1305 u93 93)⟩⟩,⟨⟨(R u14 Z249 14),Z1956,Z2973,Z5485⟩,⟨(R u107 Z557 107),(R u107 Z2229 107),Z3351,(R Z5854 u106 106)⟩,⟨(R u29 (R u23 Z1057 23) 29),Z2483,Z4506,(R (R Z7367 u16 16) u30 30)⟩,⟨(R u92 Z1387 92),(R u113 Z2726 113),(R Z4883 u106 106),(R u92 Z1387 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1568 u78 78) u93 93) u96 96),Z2784,Z5243⟩,⟨(R u23 Z316 23),Z2047,(R u107 Z3041 107),Z5508⟩,⟨Z775,(R u45 Z2307 45),Z3810,(R Z6607 u31 31)⟩,⟨(R (R (R u23 Z1173 23) u31 31) u151 151),(R u113 Z2550 113),(R Z4651 u106 106),(R Z7654 u30 30)⟩⟩,⟨⟨(R u65 Z69 65),Z1731,(R Z2837 u87 87),(R Z5406 u106 106)⟩,⟨(R (R Z378 u16 16) u136 136),Z2078,(R u109 Z3134 109),Z5650⟩,⟨Z927,(R u45 Z2330 45),Z4032,(R (R (R Z7015 u31 31) u64 64) u128 128)⟩,⟨Z1246,Z2633,(R Z4687 u106 106),(R (R (R Z7816 u31 31) u64 64) u128 128)⟩⟩,⟨⟨Z164,Z1884,(R Z2890 u128 128),Z5453⟩,⟨(R u14 Z478 14),(R u109 (R u107 Z2141 107) 109),(R (R (R Z3236 u31 31) u64 64) u191 191),(R Z5817 u106 106)⟩,⟨(R (R Z1010 u28 28) u148 148),(R u109 (R u107 Z2409 107) 109),Z4334,(R (R Z7257 u30 30) u31 31)⟩,⟨(R u92 Z1334 92),Z2673,Z4805,(R u92 Z1334 92)⟩⟩,⟨⟨(R u14 Z261 14),Z1972,Z2985,Z5489⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u140 140),(R u107 Z2239 107),Z3488,(R Z5858 u106 106)⟩,⟨Z1114,(R u49 Z2505 49),(R Z4598 u106 106),(R (R (R Z7382 u16 16) u64 64) u128 128)⟩,⟨(R u92 Z1395 92),Z2742,(R Z4892 u106 106),(R u92 Z1395 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1619 u87 87) u93 93) u96 96),Z2795,(R Z5279 u106 106)⟩,⟨Z331,Z2054,(R (R (R Z3075 u28 28) u64 64) u188 188),(R Z5619 u106 106)⟩,⟨(R (R (R Z826 u76 76) u78 78) u96 96),(R u109 Z2314 109),Z3842,(R (R Z6747 u64 64) u128 128)⟩,⟨(R u23 Z1207 23),(R u113 Z2555 113),(R Z4675 u106 106),(R (R Z7677 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1781 u106 106),Z2847,Z5434⟩,⟨Z387,Z2085,Z3158,(R Z5693 u106 106)⟩,⟨(R u23 Z941 23),(R u45 (R u14 Z2336 14) 45),Z4194,(R (R Z7033 u64 64) u128 128)⟩,⟨(R (R Z1252 u87 87) u96 96),Z2645,(R Z4692 u106 106),(R (R Z1252 u87 87) u96 96)⟩⟩,⟨⟨(R Z189 u76 76),(R u45 Z1892 45),Z2946,Z5476⟩,⟨Z512,(R u43 Z2214 43),(R Z3260 u128 128),(R Z5826 u106 106)⟩,⟨(R u92 Z1026 92),Z2435,Z4352,(R (R (R Z7306 u16 16) u64 64) u128 128)⟩,⟨(R u92 Z1346 92),(R u49 Z2682 49),Z4810,(R u92 Z1346 92)⟩⟩,⟨⟨Z283,Z1993,Z2999,(R Z5494 u106 106)⟩,⟨(R (R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30) u142 142),(R u43 Z2245 43),Z3498,(R Z5862 u106 106)⟩,⟨Z1141,(R u113 Z2511 113),Z4612,(R (R (R Z7396 u16 16) u64 64) u128 128)⟩,⟨(R u92 Z1448 92),Z2754,Z5209,(R u92 Z1448 92)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z1624 u87 87) u93 93),(R u23 Z2806 23),(R Z5299 u106 106)⟩,⟨(R Z349 u87 87),Z2059,(R u92 Z3098 92),Z5636⟩,⟨(R u49 (R u1 Z850 1) 49),(R u109 Z2320 109),Z3866,(R (R (R Z6862 u31 31) u64 64) u128 128)⟩,⟨(R u32 Z1215 32),(R u49 Z2578 49),(R Z4679 u106 106),(R (R (R Z7704 u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z130 65),(R u107 Z1815 107),(R (R Z2865 u64 64) u184 184),Z5445⟩,⟨Z405,Z2091,(R Z3205 u128 128),(R Z5697 u106 106)⟩,⟨Z960,(R u109 Z2357 109),(R Z4231 u106 106),Z7095⟩,⟨(R u29 Z1267 29),Z2663,Z4712,(R u29 Z1267 29)⟩⟩,⟨⟨(R u65 Z221 65),(R u109 Z1925 109),Z2959,Z5480⟩,⟨(R u43 (R u12 Z522 12) 43),(R (R u43 Z2225 43) u171 171),Z3317,(R Z5840 u106 106)⟩,⟨Z1038,Z2474,(R Z4489 u106 106),(R (R (R Z7331 u16 16) u64 64) u128 128)⟩,⟨(R (R (R Z1382 u28 28) u31 31) u155 155),(R u113 Z2708 113),Z4836,(R (R (R Z1382 u28 28) u31 31) u155 155)⟩⟩,⟨⟨(R Z294 u78 78),(R Z2020 u167 167),(R u43 Z3011 43),(R Z5498 u106 106)⟩,⟨(R (R (R (R Z748 u13 13) u16 16) u31 31) u143 143),(R u43 (R u12 Z2249 12) 43),Z3613,(R (R (R Z6289 u16 16) u64 64) u128 128)⟩,⟨(R u23 Z1149 23),(R u113 Z2521 113),(R Z4626 u106 106),Z7509⟩,⟨(R (R u92 (R Z1462 u76 76) 92) u96 96),Z2774,Z5215,(R (R u92 (R Z1462 u76 76) 92) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R u29 (R Z1490 u13 13) 29) u30 30) u31 31) u157 157),Z2780,Z5220⟩,⟨Z307,Z2043,(R u107 Z3033 107),Z5505⟩,⟨Z772,(R u107 Z2274 107),Z3767,(R Z6462 u31 31)⟩,⟨(R u23 Z1164 23),(R u49 Z2531 49),Z4644,(R (R (R Z7604 u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z64 65),(R u113 (R u65 Z1714 65) 113),Z2827,(R Z5391 u106 106)⟩,⟨Z357,Z2069,(R u45 (R u29 Z3115 29) 45),(R Z5642 u106 106)⟩,⟨Z906,(R u109 Z2327 109),(R Z4026 u106 106),(R (R Z6945 u64 64) u128 128)⟩,⟨(R u32 Z1221 32),(R u113 Z2616 113),(R Z4684 u106 106),(R (R (R Z7793 u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R u12 Z159 12),Z1866,Z2873,Z5450⟩,⟨(R u14 (R u12 Z471 12) 14),(R u45 (R u43 Z2103 43) 45),Z3211,(R Z5804 u106 106)⟩,⟨Z989,(R u45 (R u43 Z2393 43) 45),Z4252,(R (R (R Z7187 u16 16) u64 64) u128 128)⟩,⟨Z1317,Z2670,Z4800,Z1317⟩⟩,⟨⟨(R u14 Z255 14),Z1959,Z2976,Z5486⟩,⟨(R (R (R (R u12 Z586 12) u16 16) u28 28) u140 140),(R u107 Z2230 107),Z3352,(R Z5855 u106 106)⟩,⟨(R (R Z1089 u87 87) u93 93),(R Z2484 u128 128),Z4508,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128)⟩,⟨(R u92 Z1391 92),Z2731,(R Z4889 u106 106),(R u92 Z1391 92)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z1569 u78 78) u93 93) u96 96),Z2786,Z5244⟩,⟨(R u23 Z319 23),Z2049,(R u107 Z3042 107),(R Z5592 u106 106)⟩,⟨Z776,(R u45 Z2309 45),Z3813,Z6719⟩,⟨Z1201,(R u113 Z2551 113),(R Z4652 u106 106),(R (R (R Z7659 u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z71 65),Z1742,(R Z2838 u87 87),(R Z5407 u106 106)⟩,⟨(R (R Z379 u16 16) u136 136),Z2080,(R u109 Z3137 109),(R Z5674 u106 106)⟩,⟨Z930,(R u45 Z2332 45),Z4040,(R (R Z7021 u64 64) u128 128)⟩,⟨(R (R Z1248 u87 87) u96 96),Z2637,(R Z4688 u106 106),(R (R Z7822 u64 64) u128 128)⟩⟩,⟨⟨Z177,Z1885,(R Z2892 u128 128),Z5473⟩,⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z2177 u170 170),(R (R Z3237 u31 31) u191 191),(R Z5823 u106 106)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u109 (R u107 Z2419 107) 109),Z4336,(R Z7259 u30 30)⟩,⟨(R u92 Z1336 92),Z2675,Z4806,(R u92 Z1336 92)⟩⟩,⟨⟨(R u14 Z262 14),Z1990,Z2987,Z5490⟩,⟨(R u109 Z657 109),(R u107 Z2241 107),Z3491,(R Z5859 u106 106)⟩,⟨(R (R Z1119 u30 30) u150 150),(R u113 Z2506 113),(R Z4599 u106 106),(R (R (R Z7387 u16 16) u64 64) u128 128)⟩,⟨Z1412,Z2745,(R Z4893 u106 106),Z1412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z1620 u87 87) u93 93) u96 96),(R u23 Z2796 23),(R Z5286 u106 106)⟩,⟨Z335,Z2055,(R (R (R Z3077 u28 28) u64 64) u188 188),Z5623⟩,⟨(R (R (R Z829 u76 76) u78 78) u96 96),(R u109 Z2315 109),Z3847,(R (R (R Z6778 u16 16) u64 64) u128 128)⟩,⟨(R u32 (R u23 Z1209 23) 32),(R u113 Z2556 113),(R Z4676 u106 106),(R (R Z7686 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1782 u106 106),(R (R Z2862 u64 64) u184 184),Z5438⟩,⟨Z396,Z2086,(R (R (R Z3181 u30 30) u64 64) u190 190),(R Z5694 u106 106)⟩,⟨Z945,(R u45 Z2337 45),Z4220,(R (R Z7059 u16 16) u30 30)⟩,⟨Z1254,Z2646,Z4700,Z1254⟩⟩,⟨⟨(R Z192 u76 76),(R u45 Z1910 45),Z2947,Z5477⟩,⟨(R u43 (R u12 Z516 12) 43),(R u43 Z2222 43),(R Z3261 u128 128),(R Z5827 u106 106)⟩,⟨(R u92 Z1032 92),(R (R Z2456 u64 64) u176 176),(R Z4448 u106 106),(R (R Z7311 u16 16) u30 30)⟩,⟨(R u92 Z1348 92),(R u49 Z2688 49),Z4811,(R u92 Z1348 92)⟩⟩,⟨⟨Z286,Z1995,(R u43 Z3005 43),(R Z5495 u106 106)⟩,⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u142 142),(R u43 (R u12 Z2246 12) 43),Z3553,Z6102⟩,⟨Z1142,(R u113 Z2513 113),Z4616,(R (R Z7433 u64 64) u128 128)⟩,⟨(R u92 Z1454 92),Z2757,Z5210,(R u92 Z1454 92)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1678,(R u23 Z2807 23),(R Z5300 u106 106)⟩,⟨(R Z352 u87 87),Z2061,(R Z3099 u128 128),(R Z5638 u106 106)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u109 Z2322 109),Z3868,(R (R Z6877 u64 64) u128 128)⟩,⟨(R u32 Z1216 32),(R u49 Z2579 49),(R Z4680 u106 106),(R (R Z7770 u30 30) u31 31)⟩⟩,⟨⟨Z141,Z1833,Z2867,Z5446⟩,⟨(R u1 Z414 1),Z2092,(R Z3206 u128 128),Z5700⟩,⟨(R Z983 u87 87),(R u109 Z2358 109),(R Z4232 u106 106),(R (R Z7117 u64 64) u128 128)⟩,⟨Z1278,Z2664,Z4720,Z1278⟩⟩,⟨⟨(R u65 Z232 65),Z1939,Z2962,Z5481⟩,⟨(R u43 Z531 43),(R u107 Z2226 107),Z3325,(R Z5841 u106 106)⟩,⟨Z1042,Z2476,(R Z4491 u106 106),(R (R Z7334 u16 16) u30 30)⟩,⟨(R (R (R Z1383 u28 28) u31 31) u155 155),(R u113 Z2718 113),(R Z4843 u106 106),(R (R (R Z1383 u28 28) u31 31) u155 155)⟩⟩,⟨⟨(R Z295 u78 78),(R Z2021 u167 167),(R u43 Z3016 43),Z5499⟩,⟨(R (R (R Z749 u16 16) u31 31) u143 143),(R u43 Z2250 43),Z3632,(R (R (R Z6291 u16 16) u64 64) u128 128)⟩,⟨(R u23 Z1152 23),(R u49 Z2524 49),(R Z4627 u106 106),(R (R (R Z7538 u30 30) u64 64) u128 128)⟩,⟨(R (R u92 (R Z1464 u76 76) 92) u96 96),Z2775,(R Z5216 u106 106),(R (R u92 (R Z1464 u76 76) 92) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13207 ok13207)
