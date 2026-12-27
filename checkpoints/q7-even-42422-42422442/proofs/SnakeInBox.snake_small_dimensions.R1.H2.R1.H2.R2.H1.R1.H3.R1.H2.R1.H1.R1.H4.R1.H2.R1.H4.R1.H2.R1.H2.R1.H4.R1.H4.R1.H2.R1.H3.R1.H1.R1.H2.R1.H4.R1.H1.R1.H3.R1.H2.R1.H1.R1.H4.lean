import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s17281 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135043458022473848) (lf 57349) (lf 57349)) (lf 16443138213) (lf 1990851) (lf 3211577)) (node (node (lf 2885804043) (lf 140751650029648) (lf 2885804043) (lf 2885804043)) (lf 1630279) (lf 16040960235) (lf 3187075)) (node (node (lf 1253401) (lf 140748226920460) (lf 1253401) (lf 1253401)) (lf 8781650092566125265038) (lf 141303419117745) (lf 116558433779736)) (node (node (lf 31339370061863) (lf 1098975076840013872) (lf 31339370061863) (lf 31339370061863)) (lf 5973286937) (lf 14020088513050675216444) (lf 109963377999944))) (node (node (node (lf 872488965) (lf 950352989259120652) (lf 872488965) (lf 872488965)) (lf 1107986675685179542) (lf 15638241445) (lf 3375433)) (node (node (lf 1417357) (lf 6789041405042750504968) (lf 1417357) (lf 1417357)) (lf 99135754527527676485877768) (lf 16175177957) (lf 1135014318682636312)) (node (node (lf 7969822190145161560200) (lf 7674584203072756809742) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16175079633) (lf 13724936101522781798484) (lf 7822347312344609701912)) (node (node (lf 1400875) (lf 1098992669026058320) (lf 1400875) (lf 1400875)) (lf 614427) (lf 1157563659344281824) (lf 1008922876307046484))) (node (node (node (lf 11074183301) (lf 122609506451536) (lf 11074183301) (lf 11074183301)) (lf 102816283967642) (lf 15638257831) (lf 3473761)) (node (node (lf 5436219407) (lf 6789140484234552836104) (lf 5436219407) (lf 5436219407)) (lf 8560226109437932765320) (lf 131957436268750) (lf 16644595832)) (node (node (lf 123708011454617) (lf 1153055654555844622) (lf 123708011454617) (lf 123708011454617)) (lf 1098997070630109332) (lf 16577880247) (lf 13825065000)) (node (node (lf 130303739125925) (lf 7674674293757002055728) (lf 130303739125925) (lf 130303739125925)) (lf 1843423) (lf 3244301) (lf 13825949774))) (node (node (node (lf 2751668233) (lf 1062965521945559082) (lf 2751668233) (lf 2751668233)) (lf 140750441873568) (lf 136905372803303) (lf 3309933)) (node (node (lf 10268876947) (lf 8707800026287440527368) (lf 10268876947) (lf 10268876947)) (lf 129756332376260) (lf 141303419363565) (lf 100065759002648)) (node (node (lf 15369347237) (lf 936839992696242214) (lf 15369347237) (lf 15369347237)) (lf 2023635) (lf 136904835801273) (lf 954873077803057192)) (node (node (lf 16107577516) (lf 140750642249788) (lf 16107577516) (lf 16107577516)) (lf 876645) (lf 3195173) (lf 136354475212896)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008919579114340430) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 101167016476820) (lf 7315726437) (lf 3244349)) (node (node (lf 13624254603) (lf 140753462091886) (lf 13624254603) (lf 13624254603)) (lf 13893181639) (lf 16040943787) (lf 3416479)) (node (node (lf 10330573028832560988168) (lf 7674638245168773726220) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 6510223439) (lf 9445818463007429755056) (lf 102266796441624)) (node (node (lf 57728185999399) (lf 1044936279357980728) (lf 57728185999399) (lf 57728185999399)) (lf 16711885013) (lf 139105000128748) (lf 131953610555504))) (node (node (node (lf 2483134469) (lf 950352989393338382) (lf 2483134469) (lf 2483134469)) (lf 171531867463720) (lf 16443547845) (lf 3440975)) (node (node (lf 647183) (lf 738678308946083848) (lf 647183) (lf 647183)) (lf 128106595147913) (lf 15906676909) (lf 113262785298510)) (node (node (lf 1532059) (lf 6789149494732342476814) (lf 1532059) (lf 1532059)) (lf 1745107) (lf 139104933028053) (lf 9150666008041444212760)) (node (node (lf 1342130965958639626) (lf 140753327358060) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 2056415) (lf 1157561459784024256) (lf 1117015864433901664))) (node (node (node (lf 1006706695) (lf 17181597856) (lf 1006706695) (lf 1006706695)) (lf 1126002723126591642) (lf 15503777959) (lf 3162467)) (node (node (lf 5436219401) (lf 7674593206973476683784) (lf 5436219401) (lf 5436219401)) (lf 1695947) (lf 62129856946281) (lf 131954483085424)) (node (node (lf 352291) (lf 747687708834709540) (lf 352291) (lf 352291)) (lf 974937) (lf 66528440295481) (lf 12483739688)) (node (node (lf 130304007577741) (lf 8560226095687728234544) (lf 130304007577741) (lf 130304007577741)) (lf 1585320401323098192) (lf 3178773) (lf 16644522104))) (node (node (node (lf 79791760605869319544422404) (lf 950360688256548912) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 1614019) (lf 9150666052579048063176) (lf 3457393)) (node (node (lf 1253525) (lf 720654015100207116) (lf 1253525) (lf 1253525)) (lf 129756332327052) (lf 132507192074417) (lf 102266125352984)) (node (node (lf 1324114368224616482) (lf 140748629737510) (lf 1324114368224616482) (lf 1324114368224616482)) (lf 1826967) (lf 9445854497302006923448) (lf 1135043453861691432)) (node (node (lf 1378164161560985618) (lf 140753461166140) (lf 1378164161560985618) (lf 1378164161560985618)) (lf 942183) (lf 3326245) (lf 116560716283988)))) (node (node (node (node (lf 1138823) (lf 9150539933640156676168) (lf 1138823) (lf 1138823)) (lf 101717107957927) (lf 7852630117) (lf 3547567)) (node (node (lf 7453250302387237781643) (lf 6051162634893771505672) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8486430125394151096454) (lf 1941613) (lf 3408255)) (node (node (lf 88520954912905) (lf 1153035863212032012) (lf 88520954912905) (lf 88520954912905)) (lf 7583965257) (lf 16443662515) (lf 1135007171857055768)) (node (node (lf 57727649128485) (lf 129753110380604) (lf 57727649128485) (lf 57727649128485)) (lf 15101272217) (lf 141304224751809) (lf 116560716202068))) (node (node (node (lf 4630814725) (lf 116009618112550) (lf 4630814725) (lf 4630814725)) (lf 106115288719513) (lf 7449944167) (lf 3490133)) (node (node (lf 13825597578) (lf 828750301493657608) (lf 13825597578) (lf 13825597578)) (lf 119310502109321) (lf 7584211051) (lf 138550009159804)) (node (node (lf 10738679956) (lf 140747018305550) (lf 10738679956) (lf 10738679956)) (lf 1744981) (lf 16980549861) (lf 116559775957032)) (node (node (lf 1053944578930204834) (lf 7674638258362913259556) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1728667) (lf 3195139) (lf 13423263816))) (node (node (node (lf 10134560903) (lf 950360687585460262) (lf 10134560903) (lf 10134560903)) (lf 21207416893) (lf 62129454227497) (lf 3228009)) (node (node (lf 1812111379) (lf 7674638242969750470664) (lf 1812111379) (lf 1812111379)) (lf 13893197963) (lf 62129856913457) (lf 123158390112352)) (node (node (lf 1400995) (lf 936838893184614436) (lf 1400995) (lf 1400995)) (lf 974871) (lf 13872496543863466033208) (lf 116560715481128)) (node (node (lf 8707655931444491223180) (lf 1153035865627951152) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 141302345441489) (lf 3424537) (lf 15033958496))) (node (node (node (lf 900803497552822404) (lf 140751649767472) (lf 900803497552822404) (lf 900803497552822404)) (lf 11953940559313576148996) (lf 1117024664621465800) (lf 3277173)) (node (node (lf 1237015) (lf 738678309214519308) (lf 1237015) (lf 1237015)) (lf 12322920481182758551566) (lf 132507057856721) (lf 1080958478770372632)) (node (node (lf 100066766635142) (lf 801737501433020464) (lf 100066766635142) (lf 100066766635142)) (lf 9076798002143725928598) (lf 16980599027) (lf 13423181896)) (node (node (lf 16308953267) (lf 8781713142954398154832) (lf 16308953267) (lf 16308953267)) (lf 1925349) (lf 3326247) (lf 136352328237176)))) (node (node (node (node (lf 1597579) (lf 9298276037806919712880) (lf 1597579) (lf 1597579)) (lf 828762948696850582) (lf 6778560549) (lf 3260741)) (node (node (lf 1155211) (lf 1152998479547695112) (lf 1155211) (lf 1155211)) (lf 44535120437257) (lf 1639378441399517284) (lf 13087473688)) (node (node (lf 119309428007049) (lf 1071944681774759950) (lf 119309428007049) (lf 119309428007049)) (lf 16174948559) (lf 68727597867093) (lf 1080966175351767064)) (node (node (lf 31339370061833) (lf 140750643003460) (lf 31339370061833) (lf 31339370061833)) (lf 9150593986187708924056) (lf 141303956250849) (lf 138550948757628))) (node (node (node (lf 13221568645) (lf 122607358967856) (lf 13221568645) (lf 13221568645)) (lf 16711688377) (lf 7449927719) (lf 3318163)) (node (node (lf 3288457229) (lf 1062937482117349384) (lf 3288457229) (lf 3288457229)) (lf 128107132035209) (lf 132507192058063) (lf 13423370312)) (node (node (lf 157231907782670) (lf 9002947934765865107470) (lf 157231907782670) (lf 157231907782670)) (lf 102762974726248130400632852) (lf 991351) (lf 1490984)) (node (node (lf 97318390292645) (lf 7674638259462424887334) (lf 97318390292645) (lf 97318390292645)) (lf 1126021966727823514) (lf 3350935) (lf 16644489336))) (node (node (node (lf 13355835527) (lf 116009885728810) (lf 13355835527) (lf 13355835527)) (lf 141300197695649) (lf 66527500509225) (lf 3178861)) (node (node (lf 46730922074131) (lf 936823494652952584) (lf 46730922074131) (lf 46730922074131)) (lf 15906513093) (lf 62129722499121) (lf 1135017070347386952)) (node (node (lf 1315106069458231330) (lf 140748495519780) (lf 1315106069458231330) (lf 1315106069458231330)) (lf 1777863) (lf 136905775456441) (lf 123158187999272)) (node (node (lf 1450033) (lf 1153055656837546032) (lf 1450033) (lf 1450033)) (lf 1013431976446263456) (lf 3440927) (lf 136353267253326))) (node (node (node (lf 109961364447364) (lf 140751649833016) (lf 109961364447364) (lf 109961364447364)) (lf 15369576645) (lf 8255283307) (lf 3424633)) (node (node (lf 12282175639) (lf 87970325954572) (lf 12282175639) (lf 12282175639)) (lf 131405532684431) (lf 132507057660081) (lf 12483493912)) (node (node (lf 26940786663461) (lf 936845490254381104) (lf 26940786663461) (lf 26940786663461)) (lf 6510288969) (lf 16846250171) (lf 16107536496)) (node (lf 8929061901273685835922) (lf 1892547) (lf 3326251) (lf 954873084648259656))))) (node (node (node (node (node (lf 90117) (lf 1008916280579457096) (lf 90117) (lf 90117)) (lf 12416491669) (lf 1990819) (lf 3227961)) (node (node (lf 9597722763) (lf 1062977069569114216) (lf 9597722763) (lf 9597722763)) (lf 5302198343) (lf 15906726059) (lf 3219847)) (node (node (lf 31337759285257) (lf 6789140486433576091660) (lf 31337759285257) (lf 31337759285257)) (lf 8781650092016033906830) (lf 9445818464107210014928) (lf 131951596797976)) (node (node (lf 26940786663433) (lf 140749300826160) (lf 26940786663433) (lf 26940786663433)) (lf 8120901657) (lf 141304224719085) (lf 113261912883278))) (node (node (node (lf 2483101701) (lf 950373879980359692) (lf 2483101701) (lf 2483101701)) (lf 1515577) (lf 16443613413) (lf 3424585)) (node (node (lf 1171471) (lf 7674485120582419595272) (lf 1171471) (lf 1171471)) (lf 99135754527527676485861384) (lf 16980517101) (lf 1409187)) (node (node (lf 1269787) (lf 8560027918612425900046) (lf 1269787) (lf 1269787)) (lf 132506252353737) (lf 13724936103172250566740) (lf 9150512885654113337368)) (node (node (lf 163830118498314) (lf 140751448309840) (lf 163830118498314) (lf 163830118498314)) (lf 1007643) (lf 1157563659344281792) (lf 1117009267364134996))) (node (node (node (lf 13221666949) (lf 127557510103144) (lf 13221666949) (lf 13221666949)) (lf 137451504287914) (lf 16577847527) (lf 3490145)) (node (node (lf 3288440841) (lf 7674584199774221926408) (lf 3288440841) (lf 3288440841)) (lf 8560262138234951729288) (lf 131957436235982) (lf 138550680248444)) (node (node (lf 123158188531864) (lf 747685509006147604) (lf 123158188531864) (lf 123158188531864)) (lf 9002984002601856041108) (lf 16577781943) (lf 14227767336)) (node (node (lf 130303739125901) (lf 936845484885508144) (lf 130303739125901) (lf 130303739125901)) (lf 1827023) (lf 3293453) (lf 14228602964))) (node (node (node (lf 4899151881) (lf 1071972721200316458) (lf 4899151881) (lf 4899151881)) (lf 1153027619828400288) (lf 132506789404873) (lf 3342701)) (node (node (lf 10268876947) (lf 8781587002582412951560) (lf 10268876947) (lf 10268876947)) (lf 114362766885004) (lf 132507192107185) (lf 954846689523728408)) (node (node (lf 1026915284114751620) (lf 1044926383753330726) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1728663) (lf 9445854497302812360888) (lf 1117002666804314152)) (node (node (lf 16107700401) (lf 140751447654460) (lf 16107700401) (lf 16107700401)) (lf 942181) (lf 3227941) (lf 138554572243056)))) (node (node (node (node (lf 1106053) (lf 1080977173152399438) (lf 1106053) (lf 1106053)) (lf 134152768077988) (lf 7852597349) (lf 3277117)) (node (node (lf 11476787339) (lf 140753864646772) (lf 11476787339) (lf 11476787339)) (lf 15503794375) (lf 16846250155) (lf 3506557)) (node (node (lf 84122774184073) (lf 1153018271025725452) (lf 84122774184073) (lf 84122774184073)) (lf 7583965263) (lf 1990771) (lf 105565331324952)) (node (node (lf 57727112241161) (lf 1062950677867495480) (lf 57727112241161) (lf 57727112241161)) (lf 14564368537) (lf 140754468897004) (lf 136351657066616))) (node (node (node (lf 4630618117) (lf 950373880114577422) (lf 4630618117) (lf 4630618117)) (lf 12953526455) (lf 16443547813) (lf 3457359)) (node (node (lf 9597698182) (lf 747685508200841224) (lf 9597698182) (lf 9597698182)) (lf 128107132035269) (lf 16980484269) (lf 116559776604244)) (node (node (lf 12550627467) (lf 7674638246268285353998) (lf 12550627467) (lf 12550627467)) (lf 1728707) (lf 16980582645) (lf 9298275989428408090648)) (node (node (lf 102815948431499) (lf 140753461575790) (lf 102815948431499) (lf 102815948431499)) (lf 1826971) (lf 9482761497348356702400) (lf 1135030262943416416))) (node (node (node (lf 2617319431) (lf 17181696160) (lf 2617319431) (lf 2617319431)) (lf 2588733) (lf 1908841) (lf 3260771)) (node (node (lf 1225023080049508360) (lf 7674611221371986198536) (lf 1225023080049508360) (lf 1225023080049508360)) (lf 1925323) (lf 62129856946257) (lf 138551552852092)) (node (node (lf 417827) (lf 792723705108496420) (lf 417827) (lf 417827)) (lf 729111) (lf 66528306077753) (lf 12886392872)) (node (node (lf 130303739076749) (lf 8707800048277673082928) (lf 130303739076749) (lf 130303739076749)) (lf 193520556802136) (lf 3277077) (lf 16912957564))) (node (node (node (lf 110511187370119) (lf 950373882396278832) (lf 110511187370119) (lf 110511187370119)) (lf 1630403) (lf 1117024664621465828) (lf 3482023)) (node (node (lf 14295441557) (lf 6493893502061884063756) (lf 14295441557) (lf 14295441557)) (lf 1695823) (lf 141303419363505) (lf 900814493675225112)) (node (node (lf 10847144904496058220550) (lf 792727003643379754) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 2023623) (lf 9445854496202495295672) (lf 1491116)) (node (node (lf 1378164161560985618) (lf 140753863868476) (lf 1378164161560985618) (lf 1378164161560985618)) (lf 942187) (lf 3162407) (lf 123157786050656)))) (node (node (node (node (lf 1597575) (lf 9298276015816687157320) (lf 1597575) (lf 1597575)) (lf 101717107859607) (lf 7315693637) (lf 3178821)) (node (node (lf 1155085) (lf 6493884492663606050824) (lf 1155085) (lf 1155085)) (lf 1646665) (lf 68727060930661) (lf 3441023)) (node (node (lf 101715631349909) (lf 738678309348737038) (lf 101715631349909) (lf 101715631349909)) (lf 7584096337) (lf 9224480056519836713138) (lf 900822190256619544)) (node (node (lf 31338833158153) (lf 130852622024764) (lf 31338833158153) (lf 31338833158153)) (lf 16711885001) (lf 141304224686305) (lf 123157785968736))) (node (node (node (lf 9463472261) (lf 122606687879206) (lf 9463472261) (lf 9463472261)) (lf 136902151184567) (lf 7047274567) (lf 3359063)) (node (node (lf 13825597574) (lf 87970057519112) (lf 13825597574) (lf 13825597574)) (lf 128106595131529) (lf 7584211023) (lf 1597622)) (node (node (lf 10738679948) (lf 8560226076996030562318) (lf 10738679948) (lf 10738679948)) (lf 64327135043605) (lf 16980549845) (lf 131952938975272)) (node (node (lf 1053936882281627786) (lf 7674674287159932289060) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 2056395) (lf 3252619) (lf 14228570196))) (node (node (node (lf 11208302727) (lf 950356289807319082) (lf 11208302727) (lf 11208302727)) (lf 21207416893) (lf 66528037642313) (lf 3260777)) (node (node (lf 3422724115) (lf 1153018270757289992) (lf 3422724115) (lf 3422724115)) (lf 14027415749) (lf 62129856716849) (lf 131954483134576)) (node (node (lf 1466531) (lf 1044925284241702948) (lf 1466531) (lf 1466531)) (lf 12618104419557378146326) (lf 13872496543862660726840) (lf 136351925076008)) (node (node (lf 1062946280693907596) (lf 8707908134668730171440) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 141302345441441) (lf 3490073) (lf 16107700336))) (node (node (node (lf 109960357789828) (lf 1044951124375568440) (lf 109960357789828) (lf 109960357789828)) (lf 97926681115941660810297348) (lf 1117024664621449416) (lf 3309941)) (node (node (lf 204823) (lf 747685508469276684) (lf 204823) (lf 204823)) (lf 12322920481182758518798) (lf 132507057856689) (lf 1116987275789402136)) (node (node (lf 126456052375714) (lf 828759099197292592) (lf 126456052375714) (lf 126456052375714)) (lf 6510288981) (lf 16980599019) (lf 13825835086)) (node (node (lf 16308986035) (lf 1153051260938453072) (lf 16308986035) (lf 16308986035)) (lf 1876163) (lf 3162411) (lf 1135020368009855054)))) (node (node (node (node (lf 1597587) (lf 950352988990685192) (lf 1597587) (lf 1597587)) (lf 1107986675685277862) (lf 15906709733) (lf 3293509)) (node (node (lf 11610988683) (lf 720654014831771656) (lf 11610988683) (lf 11610988683)) (lf 57729259970569) (lf 1639378441600868452) (lf 107215269855256)) (node (node (lf 6789122479188201341064) (lf 140748226936846) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 132505178595529) (lf 68727329300565) (lf 1080969473886650392)) (node (node (lf 57728186064937) (lf 1044949473497514064) (lf 57728186064937) (lf 57728186064937)) (lf 761931) (lf 141303956250817) (lf 954873083708735560))) (node (node (node (lf 10000375941) (lf 116010826072120) (lf 10000375941) (lf 10000375941)) (lf 16711622809) (lf 16040927463) (lf 3375457)) (node (node (lf 5435940877) (lf 1071944681372106760) (lf 5435940877) (lf 5435940877)) (lf 128107668906121) (lf 1080995317913796814) (lf 13826023502)) (node (node (lf 12953329817) (lf 1153035863346249742) (lf 12953329817) (lf 12953329817)) (lf 134704470204565) (lf 16712130803) (lf 1523752)) (node (node (lf 97318390292621) (lf 7674674288259443916838) (lf 97318390292621) (lf 97318390292621)) (lf 6510321749) (lf 3547567) (lf 16912924796))) (node (node (node (lf 11208417415) (lf 950367284923760682) (lf 11208417415) (lf 11208417415)) (lf 141300197630113) (lf 108807751488355205487820840) (lf 3195245)) (node (node (lf 46730922074117) (lf 140746615652360) (lf 46730922074117) (lf 46730922074117)) (lf 14027366541) (lf 62129454063665) (lf 1117009266760155220)) (node (node (lf 10773348921001831055364) (lf 792724804620124198) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 2023641) (lf 141303956283625) (lf 131954281152552)) (node (node (lf 7583703081) (lf 140749434224690) (lf 7583703081) (lf 7583703081)) (lf 1153045214564909216) (lf 3473695) (lf 131955623329876))) (node (node (node (lf 1138699) (lf 17180549180) (lf 1138699) (lf 1138699)) (lf 13490495621) (lf 7315742795) (lf 3449251)) (node (node (lf 12282159251) (lf 936836692819181580) (lf 12282159251) (lf 12282159251)) (lf 8781650092566125297862) (lf 141303419314385) (lf 12886147096)) (node (node (lf 31338833174565) (lf 1044931881311469616) (lf 31338833174565) (lf 31338833174565)) (lf 8120967257) (lf 2072701) (lf 16644407416)) (node (lf 12416606373) (lf 1990891) (lf 3162419) (lf 1080973874214862920))))) (node (node (node (node (node (lf 90119) (lf 1080973874617516104) (lf 90119) (lf 90119)) (lf 16443187365) (lf 8929278100447367282850) (lf 3277113)) (node (node (lf 10403029131) (lf 1099008065611399276) (lf 10403029131) (lf 10403029131)) (lf 6912811079) (lf 16846282987) (lf 3375485)) (node (node (lf 10330573011789929414664) (lf 7674584201973245181964) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1712209) (lf 8892402629997261095088) (lf 136349643374616)) (node (node (lf 57727649128487) (lf 101165807665208) (lf 57727649128487) (lf 57727649128487)) (lf 15101272277) (lf 140754468946164) (lf 116560447766612))) (node (node (node (lf 4630585349) (lf 140751649472524) (lf 4630585349) (lf 4630585349)) (lf 66524279021593) (lf 15906676933) (lf 3457353)) (node (node (lf 122891) (lf 1152999579059339272) (lf 122891) (lf 122891)) (lf 128106595147973) (lf 139104396091565) (lf 12215222307)) (node (node (lf 1269907) (lf 8707601871202370748430) (lf 1269907) (lf 1269907)) (lf 1080987069898670280) (lf 136905641320661) (lf 8855392002071987912728)) (node (node (lf 163834346430498) (lf 140753058922600) (lf 163834346430498) (lf 163834346430498)) (lf 12765696388744587329562) (lf 1157563659344150720) (lf 1135023665873649748))) (node (node (node (lf 13221798021) (lf 127558315409512) (lf 13221798021) (lf 13221798021)) (lf 137451504287898) (lf 16040911015) (lf 3514795)) (node (node (lf 5435924489) (lf 8560027915313891016712) (lf 5435924489) (lf 5435924489)) (lf 8560262142083443769480) (lf 131407344877774) (lf 138551552819324)) (node (node (lf 303139) (lf 792721505279934484) (lf 303139) (lf 303139)) (lf 1098995421161226388) (lf 1117028513516142774) (lf 16107044904)) (node (node (lf 97318390243469) (lf 140749300006960) (lf 97318390243469) (lf 97318390243469)) (lf 1843297) (lf 3326221) (lf 15033909344))) (node (node (node (lf 4899282953) (lf 1098994318964588586) (lf 4899282953) (lf 4899282953)) (lf 565315) (lf 136904835915977) (lf 3162479)) (node (node (lf 1220755) (lf 9002947931467330224136) (lf 1220755) (lf 1220755)) (lf 129756332376204) (lf 141303419363561) (lf 11543969816)) (node (node (lf 1368103) (lf 1062940782262845478) (lf 1368103) (lf 1368103)) (lf 1827015) (lf 9445854497302812229816) (lf 1080977167783411752)) (node (node (lf 168228701880338) (lf 140753058463804) (lf 168228701880338) (lf 168228701880338)) (lf 827427) (lf 3260709) (lf 12886425782)))) (node (node (node (node (lf 1138821) (lf 1080980471687282772) (lf 1138821) (lf 1138821)) (lf 134152768077972) (lf 7047258181) (lf 3309885)) (node (node (lf 11476885643) (lf 5239505895649074839560) (lf 11476885643) (lf 11476885643)) (lf 13490512007) (lf 15772246187) (lf 3359103)) (node (node (lf 88520954929289) (lf 8560117989505461846028) (lf 88520954929289) (lf 88520954929289)) (lf 62128917192777) (lf 7852679219) (lf 954863186761908248)) (node (node (lf 31339370061861) (lf 140749837697080) (lf 31339370061861) (lf 31339370061861)) (lf 15101272265) (lf 210014909153390) (lf 138550680322172))) (node (node (node (lf 2483200005) (lf 1071979316391034894) (lf 2483200005) (lf 2483200005)) (lf 12416639129) (lf 15369543845) (lf 3539279)) (node (node (lf 113259295359110) (lf 765699906710355976) (lf 113259295359110) (lf 113259295359110)) (lf 114912455598217) (lf 9298240007368016167084) (lf 123156846370912)) (node (node (lf 10805797005) (lf 1153018271159943182) (lf 10805797005) (lf 10805797005)) (lf 1990867) (lf 16712114405) (lf 1409064)) (node (node (lf 129205167038635) (lf 140753864228980) (lf 129205167038635) (lf 129205167038635)) (lf 1728715) (lf 3162371) (lf 1523894))) (node (node (node (lf 2617368583) (lf 950352990869733412) (lf 2617368583) (lf 2617368583)) (lf 21207416893) (lf 66528037642343) (lf 3178857)) (node (node (lf 1225023082331226120) (lf 6789194527430081380360) (lf 1225023082331226120) (lf 1225023082331226120)) (lf 1663115) (lf 62129856946225) (lf 109964250579016)) (node (node (lf 1351843) (lf 828752502127525924) (lf 1351843) (lf 1351843)) (lf 974919) (lf 13872496543863466164312) (lf 138550679928872)) (node (node (lf 792728653582860428) (lf 8781587024572645507120) (lf 792728653582860428) (lf 792728653582860428)) (lf 193520556802128) (lf 3293461) (lf 13423345736))) (node (node (node (lf 110511187370117) (lf 1004417077924724784) (lf 110511187370117) (lf 110511187370117)) (lf 1663171) (lf 1080992019110461640) (lf 3178869)) (node (node (lf 1220741) (lf 7674485122781442850828) (lf 1220741) (lf 1220741)) (lf 12322920481182758551622) (lf 132507191877809) (lf 954857689203769368)) (node (node (lf 10847144904496058220550) (lf 936842191719497770) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 1630359) (lf 2056315) (lf 1523884)) (node (node (lf 12550856883) (lf 8707908152260916215888) (lf 12550856883) (lf 12550856883)) (lf 106994141370981130044981282) (lf 3211559) (lf 136351925583992)))) (node (node (node (node (lf 1204363) (lf 9298276019115222040654) (lf 1204363) (lf 1204363)) (lf 135802102669479) (lf 7315693605) (lf 3195205)) (node (node (lf 147335430619140) (lf 6789032397843495747592) (lf 147335430619140) (lf 147335430619140)) (lf 57729259987013) (lf 13429788193594314408036) (lf 3473791)) (node (node (lf 101715094446217) (lf 792721504877281294) (lf 101715094446217) (lf 101715094446217)) (lf 14027448521) (lf 2007157) (lf 927843788020891672)) (node (node (lf 57728185999397) (lf 17181179964) (lf 57728185999397) (lf 57728185999397)) (lf 14564270233) (lf 141304224686273) (lf 131953878990960))) (node (node (node (lf 10000343173) (lf 116009886548010) (lf 10000343173) (lf 10000343173)) (lf 136901614297241) (lf 7047274535) (lf 3424599)) (node (node (lf 113259295359110) (lf 936836692550746120) (lf 113259295359110) (lf 113259295359110)) (lf 128107668971721) (lf 13503521126143666995278) (lf 1523747)) (node (node (lf 10335977612) (lf 8707800029585975410702) (lf 10335977612) (lf 10335977612)) (lf 102762974726248130400632900) (lf 9298276040563618513108) (lf 136350985551912)) (node (node (lf 8633913990596238000266) (lf 140748494700580) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 1663131) (lf 3285391) (lf 15033876576))) (node (node (node (lf 13355786375) (lf 950357389318963242) (lf 13355786375) (lf 13355786375)) (lf 106115288670369) (lf 66528037642281) (lf 3309929)) (node (node (lf 7748434236364146507923) (lf 7674647250169005228040) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15906463941) (lf 62129722695761) (lf 138551552901244)) (node (node (lf 1351717) (lf 1062939682751217700) (lf 1351717) (lf 1351717)) (lf 1777875) (lf 13872496542763149099064) (lf 138550948364328)) (node (node (lf 1062944631225090188) (lf 8781695110963702595632) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 141302345375905) (lf 3522841) (lf 16644571256))) (node (node (node (lf 900803497552822404) (lf 1062965522885083192) (lf 900803497552822404) (lf 900803497552822404)) (lf 11953940565910645915652) (lf 1925227) (lf 3252619)) (node (node (lf 10268893331) (lf 792721504743063564) (lf 10268893331) (lf 10268893331)) (lf 131405666967695) (lf 141303419347153) (lf 1135001674298916888)) (node (node (lf 126455045701766) (lf 96767761154096) (lf 126455045701766) (lf 126455045701766)) (lf 8120901717) (lf 16980598971) (lf 14228488276)) (node (node (lf 102816619585683) (lf 8781713156148537688168) (lf 102816619585683) (lf 102816619585683)) (lf 1876131) (lf 3244331) (lf 138551351525500)))) (node (node (node (node (lf 7158066364012550996100) (lf 950373879711924232) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1107986675685277846) (lf 16443580645) (lf 3342661)) (node (node (lf 11610988677) (lf 6051171642093026263048) (lf 11610988677) (lf 11610988677)) (lf 57729796874249) (lf 15906726061) (lf 954870333587488792)) (node (node (lf 7969822190145161576596) (lf 6125057700878335901710) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 15101206729) (lf 13724936103172250681444) (lf 1116998270905679896)) (node (node (lf 57727649128457) (lf 1062963872007028816) (lf 57727649128457) (lf 57727649128457)) (lf 761883) (lf 141303956119745) (lf 1008916279237279816))) (node (node (node (lf 11074117765) (lf 122607895838776) (lf 11074117765) (lf 11074117765)) (lf 1116998273120780440) (lf 16577798375) (lf 3408225)) (node (node (lf 3288457225) (lf 1098966279136378888) (lf 3288457225) (lf 3288457225)) (lf 8560262142083443769540) (lf 131957436268774) (lf 15033983072)) (node (node (lf 15100813465) (lf 8781695092272004923406) (lf 15100813465) (lf 15100813465)) (lf 1098997070630109380) (lf 16712130791) (lf 1572904)) (node (node (lf 130304007577771) (lf 140748628918310) (lf 130304007577771) (lf 130304007577771)) (lf 8389402717) (lf 3293449) (lf 1573050))) (node (node (node (lf 13356032135) (lf 950373881993625642) (lf 13356032135) (lf 13356032135)) (lf 106115221553312) (lf 108807456308923179341512744) (lf 3244397)) (node (node (lf 1243006692703223812) (lf 7674728314962298044424) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 15906513037) (lf 13577312604388730732592) (lf 1080987068958376032)) (node (node (lf 1315106069256880132) (lf 828753601639153702) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 1777815) (lf 141303956185305) (lf 136352327729192)) (node (node (lf 132504104607917) (lf 140749836877880) (lf 132504104607917) (lf 132504104607917)) (lf 1153045214564843680) (lf 3522847) (lf 136353669906516))) (node (node (node (lf 1006739467) (lf 17181597756) (lf 1006739467) (lf 1006739467)) (lf 15369674949) (lf 7315742763) (lf 3473785)) (node (node (lf 12282159239) (lf 1062937482385784844) (lf 12282159239) (lf 12282159239)) (lf 8191291231262545068174) (lf 141303419314353) (lf 109961363914776)) (node (node (lf 22542605918217) (lf 1062946279820984368) (lf 22542605918217) (lf 22542605918217)) (lf 6510288921) (lf 68727329366077) (lf 16912842876)) (node (lf 12416606357) (lf 1925315) (lf 3227955) (lf 1135017069743407176))))) (node (node (node (node (node (lf 155655) (lf 954876383585796174) (lf 155655) (lf 155655)) (lf 16443023509) (lf 1876069) (lf 3178813)) (node (node (lf 11476770955) (lf 140753327775852) (lf 11476770955) (lf 11476770955)) (lf 98531217785703672605851654) (lf 16040943819) (lf 3391869)) (node (node (lf 10330573028832560988180) (lf 6789149493632830849036) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 5436465225) (lf 9445818464107209818288) (lf 138548666662936)) (node (node (lf 31338833174537) (lf 936849888300892216) (lf 31338833174537) (lf 31338833174537)) (lf 14564368585) (lf 140754468946156) (lf 123157517533280))) (node (node (node (lf 1409392645) (lf 122606285078542) (lf 1409392645) (lf 1409392645)) (lf 171527639466008) (lf 15906676901) (lf 3359055)) (node (node (lf 122887) (lf 7674512142180183867400) (lf 122887) (lf 122887)) (lf 114912455614601) (lf 16175177901) (lf 13087752364)) (node (node (lf 1269899) (lf 8781388847497343172622) (lf 1269899) (lf 1269899)) (lf 696403) (lf 16712114419) (lf 9298113859841822457880)) (node (node (lf 1342130965958639626) (lf 1071986464424575084) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 1827019) (lf 1157563658807279808) (lf 1080987067414872160))) (node (node (node (lf 1105927) (lf 130856850292846) (lf 1105927) (lf 1105927)) (lf 137451504222362) (lf 16577781927) (lf 3539297)) (node (node (lf 5436219405) (lf 6789149491433807593480) (lf 5436219405) (lf 5436219405)) (lf 8560262142083443753096) (lf 1974385) (lf 116561320296532)) (node (node (lf 319523) (lf 140747420958740) (lf 319523) (lf 319523)) (lf 729159) (lf 2039929) (lf 16912449576)) (node (node (lf 130304007577765) (lf 7674728336952530599984) (lf 130304007577765) (lf 130304007577765)) (lf 1585320401323098192) (lf 3522833) (lf 16107651184))) (node (node (node (lf 40134926082057) (lf 140751649718314) (lf 40134926082057) (lf 40134926082057)) (lf 581699) (lf 136905372803273) (lf 3285391)) (node (node (lf 10268876933) (lf 1153035862943596552) (lf 10268876933) (lf 10268876933)) (lf 129755929673868) (lf 132507192074449) (lf 100067102097432)) (node (node (lf 1324080283297005574) (lf 1071947981517602854) (lf 1324080283297005574) (lf 1324080283297005574)) (lf 2023647) (lf 9187586568371679461560) (lf 1117009263874179112)) (node (node (lf 168232929878050) (lf 140753326932028) (lf 168232929878050) (lf 168232929878050)) (lf 876647) (lf 3309861) (lf 109963646517320)))) (node (node (node (node (lf 1597573) (lf 1080987068757049440) (lf 1597573) (lf 1597573)) (lf 134152767963284) (lf 7047258149) (lf 3350935)) (node (node (lf 13624500363) (lf 720652915320127496) (lf 13624500363) (lf 13624500363)) (lf 15503843527) (lf 9224444023324234301610) (lf 3383707)) (node (node (lf 101715094462601) (lf 140746884087820) (lf 101715094462601) (lf 101715094462601)) (lf 6510223433) (lf 16577896691) (lf 1008906382290452504)) (node (node (lf 26940786647049) (lf 114359947362364) (lf 26940786647049) (lf 26940786647049)) (lf 16711950553) (lf 141304224751857) (lf 109963646435400))) (node (node (node (lf 4630683653) (lf 950352989795991572) (lf 4630683653) (lf 4630683653)) (lf 16711622839) (lf 1892455) (lf 3391829)) (node (node (lf 113259295359110) (lf 792721504474628104) (lf 113259295359110) (lf 113259295359110)) (lf 128107668906181) (lf 1957999) (lf 131954482970736)) (node (node (lf 10805747853) (lf 8560117990604973473806) (lf 10805747853) (lf 10805747853)) (lf 1728659) (lf 16712114389) (lf 12886310952)) (node (node (lf 837764100167843978) (lf 7674593222366639472676) (lf 837764100167843978) (lf 837764100167843978)) (lf 2056403) (lf 3187075) (lf 1573046))) (node (node (node (lf 9597689991) (lf 950352991003951142) (lf 9597689991) (lf 9597689991)) (lf 21207416893) (lf 66528037642341) (lf 3211625)) (node (node (lf 1225023082331209736) (lf 792708305234821128) (lf 1225023082331209736) (lf 1225023082331209736)) (lf 15772278987) (lf 62129856913489) (lf 116561320345684)) (node (node (lf 1368227) (lf 90170691387428) (lf 1368227) (lf 1368227)) (lf 581655) (lf 13872496543863466164280) (lf 109963645616168)) (node (node (lf 1062946280693907620) (lf 9002947953457562779696) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 193520556769360) (lf 3408153) (lf 13825998926))) (node (node (node (lf 83572078723204) (lf 1062965522348212272) (lf 83572078723204) (lf 83572078723204)) (lf 1613893) (lf 1117020816129425608) (lf 3228021)) (node (node (lf 1745045) (lf 1152999579327774732) (lf 1745045) (lf 1745045)) (lf 12322785372643846045710) (lf 141303419347177) (lf 1008900884732313624)) (node (node (lf 127005875298439) (lf 140748898172970) (lf 127005875298439) (lf 127005875298439)) (lf 2023575) (lf 1024123) (lf 1573036)) (node (node (lf 12282388627) (lf 8781695128555888640080) (lf 12282388627) (lf 12282388627)) (lf 1892581) (lf 3227943) (lf 138550948839548)))) (node (node (node (node (lf 1335435) (lf 9298239993616737894484) (lf 1335435) (lf 1335435)) (lf 135801968418983) (lf 7852564549) (lf 3227973)) (node (node (lf 11610988683) (lf 7674476113383164837896) (lf 11610988683) (lf 11610988683)) (lf 57729796874309) (lf 1639371844329750628) (lf 94568939978776)) (node (node (lf 101715631349897) (lf 936836692953399310) (lf 101715631349897) (lf 101715631349897)) (lf 15101206735) (lf 68727329415253) (lf 954865385785163800)) (node (node (lf 57727112224777) (lf 936856485370658884) (lf 57727112224777) (lf 57727112224777)) (lf 16711884953) (lf 141304224555201) (lf 136351925502072))) (node (node (node (lf 11074084997) (lf 116010289201200) (lf 11074084997) (lf 11074084997)) (lf 12953526425) (lf 7449927751) (lf 3359067)) (node (node (lf 1006739465) (lf 1044923083607834632) (lf 1006739465) (lf 1006739465)) (lf 119311039013001) (lf 132507192090831) (lf 1597626)) (node (node (lf 10738630796) (lf 8781587005880947834894) (lf 10738630796) (lf 10738630796)) (lf 102762089264516544363790356) (lf 2023543) (lf 138550008840232)) (node (node (lf 1053944578863022218) (lf 8560226089090658467876) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 2056347) (lf 3318163) (lf 16107618416))) (node (node (node (lf 11208351879) (lf 950360687853895722) (lf 11208351879) (lf 11208351879)) (lf 141300197695665) (lf 62129453998121) (lf 3342697)) (node (node (lf 1220629) (lf 7674674271766769500168) (lf 1220629) (lf 1220629)) (lf 13624713357) (lf 62129722695729) (lf 1117002669690388552)) (node (node (lf 1315073083908046852) (lf 1071946882005975076) (lf 1315073083908046852) (lf 1315073083908046852)) (lf 1827033) (lf 141303956300009) (lf 116561118134312)) (node (node (lf 1062946280693858444) (lf 8781713125362212110384) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1153045214564909264) (lf 3359007) (lf 16913006716))) (node (node (node (lf 109961364447366) (lf 1098994319904112696) (lf 109961364447366) (lf 109961364447366)) (lf 14295834821) (lf 7449976939) (lf 3408249)) (node (node (lf 10268893319) (lf 828750301762093068) (lf 10268893319) (lf 10268893319)) (lf 113813078204559) (lf 141303419347121) (lf 12215058456)) (node (node (lf 1035927981061849222) (lf 882802294725836848) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 5973385241) (lf 16846315707) (lf 15033794656)) (node (lf 133603213631667) (lf 1925351) (lf 3309867) (lf 927851486883987528)))) (node (node (node (node (lf 1089541) (lf 140751649439752) (lf 1089541) (lf 1089541)) (lf 9076626847213796245654) (lf 15638241477) (lf 3211591)) (node (node (lf 1155205) (lf 6493893499862860808200) (lf 1155205) (lf 1155205)) (lf 99135164195684672269221896) (lf 139104396091621) (lf 1080971123154092056)) (node (node (lf 7969822190145161576584) (lf 6789140487533087719438) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16174948553) (lf 13724918087124272316500) (lf 7822320290746845429784)) (node (node (lf 57728185999369) (lf 1071971071261786192) (lf 57728185999369) (lf 57728185999369)) (lf 680011) (lf 141303419248833) (lf 1117005968829251662))) (node (node (node (lf 13221601413) (lf 116012436684880) (lf 13221601413) (lf 13221601413)) (lf 102816351084699) (lf 15638257863) (lf 3440993)) (node (node (lf 5435940873) (lf 140748226887688) (lf 5435940873) (lf 5435940873)) (lf 7969930299079227113608) (lf 1080995317913796814) (lf 16107724912)) (node (node (lf 15101075617) (lf 1153052356020912142) (lf 15101075617) (lf 15101075617)) (lf 972894631594852500) (lf 16712130743) (lf 13422362664)) (node (node (lf 95119232770189) (lf 140748897353770) (lf 95119232770189) (lf 95119232770189)) (lf 8389369941) (lf 3178765) (lf 13423296584))) (node (node (node (lf 1122313) (lf 1044951123436044330) (lf 1122313) (lf 1122313)) (lf 140750441873584) (lf 108807751456828358694338600) (lf 3260781)) (node (node (lf 1243039678052057092) (lf 8560226073697495678984) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 15906414733) (lf 132507192107241) (lf 10200875032)) (node (node (lf 11611185285) (lf 882796797167697958) (lf 11611185285) (lf 11611185285)) (lf 1728711) (lf 141303956185273) (lf 138551351017512)) (node (node (lf 12886352044) (lf 8560226100085774745656) (lf 12886352044) (lf 12886352044)) (lf 843877) (lf 3178789) (lf 138552693194836))) (node (node (node (lf 2885787659) (lf 17181696060) (lf 2885787659) (lf 2885787659)) (lf 8412670170696942895236) (lf 7449960491) (lf 3506553)) (node (node (lf 819738705199775878) (lf 1098966279404814348) (lf 819738705199775878) (lf 819738705199775878)) (lf 8781650092566125297806) (lf 132506789224625) (lf 113259898847256)) (node (node (lf 57727112241189) (lf 1071953479075741744) (lf 57727112241189) (lf 57727112241189)) (lf 8120901705) (lf 14020088513050675347548) (lf 12483739820)) (node (lf 12013838485) (lf 1925283) (lf 3309875) (lf 954876383183142990))))))
set_option maxRecDepth 524288 in
private def p17281 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x106c23545e3888a138c25e43eb87d6178a339c39306e1198e24181b08cbf12040ea465188fe069a30dc4410c0d182e333860a834f02040d3408d811a0ee22fec08b036509d613282748bf708fc2ef45f38c72186a2f7c5c90bbd05760a2815c85af0b5c1dc45d5851a0072139c265066609ca2ddc65f0bc516de263846a8b67137c23645b1805215ae0a2840f02b9158e2b1835b0ad516be33a86508b5b10ec24084df097914862fa840702d500262d680088a13051c0f344758b6200221f5c6750c110f9621884d108b506d633a865c8347099420b833304e9057e16a83b8803f17bc472815f11ae06d40d18041114e17bc472804511ba0ccc00f815f11ae07ec46a814b01a628721f1c6810bf50f8608485bb0ba9068e2f788e502be235c0d181b58a1a06d20d1c15f11ae068c0dac1fb11a9068e0da88a70296034c50c81a286870ecc17240df8a42037c2db86728347068c32c8474834706d4453815f11ae17bc472814d084e058c0e081fb119623540a4850d01a607ac0d185fd0cea17d20dac15f0406235a0afc5ef11ca198c44b83eb02be0f841f183e5082e237450b81c1119601fc0d385f30bea16bc2d985bf0bfa06d445381ff03ce23520dac89700fe009c04a415f87d617bc47281b511a220744738509008a010446e88a706660d0c46f84ef103a06d446885ef11ca142402088a7008a2374199834311be2364132801f07d6109c0af818111921104236829304e6185c32fc5b30c12092a0afc041008a057c1a2873086870104022819b0a96057c1a145098cc6225c1f585090382232c0a48a2f11b116d602e837087d706d446888d90bde2394470857d0e5e058420882530c12182c2d985b50cde197c24c849b07d61cca39ac65f0b6a182c12944758bde239446c88e10afa10440da88d10932126c23a84c709ae238c46f843b09791cce28e84c709ae238c2a388df0ce310ec23546198c32199c338472f8cc6285c174466391b200f428481cb0bde2394470857d082206fc465847d0292126432c85af0be6068a284c1b511a223642f788e5029a058c210842711be238426b819b0afa1ccc39787370b2a14221a1c73106861cd22f7c5ef11b1181e02b81748bdf081c10088a711aa17ae0a586068b7316e433145c98d0217aa203c5b30bdd07a626384bc834b120425e416f880a00740b78405003a150c07e82208347068c0d2889708fa072c47041a380fe068a0dac1e9080e06d2127c14d049e058c1f783f11455101e512814d0292052c46588d5049e058c1f783f102e607b40d8424f801600340ba83f7036506d651281e9029a06d4006801102c60fbc0ba41b5945a289450b88dd1472239420388d7029a06d401e81630842109c46f88e10a9623644538333082e15f4291866f0b66182412741b5945a289450b88dd147223942e481b505d1172645388e5066600bc46a80d3146617ec2d785c901bd28e651688a70402235446c860781a607942fd85af0c0e092a51bc483036507a60f488d89467034c0f241e9944a28cc46581e911ca28dc51281e911ca10ac0a6800d02c528de0a681af090e080451ac129048928ce51288c903d223942158147029a28bc44b8a31807a058a517c07f0496068c11f8606944705340b1466d847e16fa329c269008a10b413f41e983d223221a1c389068507a6512840711ae285c46e841703d2237c2a588d7031210d40f084c708b6194c2e6c5b50c0a08a22dbc5b70b9906d6516889711ba105c512814d036907a65128a17029a10840b1803d05d2289450b88dd145a10840f488d5029a058c01e8897001a105c0dac1b5119601fc511423f8d0217ca0dac483036a08fc09a41e9828e28b44538a25080e235c069850d03d217ec2d786130cda285c46e8265082e00bc199851f04e6151c2a5829311be239c27e8470945b28940a68041145a23842138162945b28b444b812f116928b65128a17012612441744a2b82ea00440d94a27940604d2512c1c711c223640e288970372232c03f847d144e28944534a29812a19842e1c6390b852896013807f02922892513c47d0292081c472857d035217cc2d78607049928960d48a0d941a17ca511c02b04ca07fc10088a711ca0ccc04a82751443170450fc6750c2d28362d78a0c880f285c46e8407003e010445381fb040a2354472814b01a614341998a1d81be28642e44a1b80fe0252203ca1711ba05340b1820303f608142038427114e235447288d911c2034c199814b0a1a15f4290866d143316bc2fd81ea942f0534022842d02c5285632e8a138cea178a508c0570155283e20a802d02b928362df8094941712240d94a098be61a0432c45d7870a0f620b5c149009a05aa059c68f0bad02c6058801101651c2e112870a940f012c21a816a940b022c24181b68c4b19ac312447389f611c623983ef08e10abe1e0831705920bf2152c2af054a0dc2245c489097d121e24581b2890b121425d42c78af215dc20242c1858e0d641604485890e12141dc4a03824a049c00e4a018c7a27fe344862e85a30b4418149fd87860a24164831505f9130e2ba858889830b24170424389860fdc2604121835e06cc094848b091a0ee208dc12106ba046a120c243076e09024fdc37307760f2a471c8e311c2133446849f986260df41e7408986fa0f1a042c08501120ee24fbc14502b5) (q (ReplayFast.packedGroup 6 0xddc376837d0f410dde1bb83730ddd01de11180770dda1e844fc863f0cde03cc53340778f5208ac532867f00ee27ec3c34a65844608ac39684550aaa14643c647a9844608e43d486f30f4603cc53283e08aa705741a9c61d0bd10a46148837081e318dc31183530aa60a840788223152d2a6613782e6952f017c08f4a9585120bea549c3b505c92a46214827e9197232c19c4a8f84fe10941724a8d94c604c2177c28305dd130618c84c09517266c4b0817f12a12a265018130950f12cc17982f1069e0e861d08138950b112c26e81db0e5929de0318a76945b0ecc2c44695895e1632322c6450afd0bb617686950b19176607980a9020a19bc2ec45cf8b9e0ce2151c2a305420ccc5164a79870214541a2826f054629e414f4a83878a050a540c3b305cd29fe191814294fb00e403844b78ade14e425b4a7b81e60bbe05482ee94b3145452c4541870e03bc335435186a2154225bc4b30b19127e25188dd093e0ecc17282e1007e09fa0f8c54103e2144a167c2cf096e0bea31cc4770812117424b86390c9d03ee01a807081ab03ec06a46298116282a2ecc5d90c520bba53cc34f0a96042253bc37d08a60a8c150834f069a0414199854c9473114c51c4a7585960ee232dc0fd0cb529ce1dd8519140327ec5008334919727fc4654a0f866e27fc31e83c8940f03bc29a41ef8896159a06ac1ef01a9225e16482fa8d1f0e3c1ec4683881e27da340c3bb0a3219ee1e48a010671173e2e781048cf315d4122467583da0862333c49105c9199614482bc8cc701541b8465b81f60072090c1510241195e1dd889682b710640ad464b82a2198a0d3c147034d19260c58a0683cf05145074167828e059a0a5c14b03cd07ae0a581ea83cb052c0f24169828e05a20d4c149035109c6132827082b305140ac4339864e0ce219ac3270669055e0a281568c0719d430144758d0611d230ac6830c29178634185e08c731a0c32d43538cf60d4a31bc67b0cf10e9634783a48c1f183c32b461d8c1e18722dec6390b79181633386048b97199c2e5461f8d02187a004c681001118d6340866487db192c1f6461f8c920fb21d2c63707490d4e31a8352850f187c1434a71886a05b60a3816c867b0e1c19e4a4d827a29321edc3c107b5068e01781a28ca3052432845fd82a217f2303c14f0c0d11260a88448940b0544502448782a2121a168c3c305a109fe134827e8a270cb428940d5865e03520bbc14f02ed06be0a881ae87bb0f041ee43d987820f621ebc3c107ad05d60a7817482e7053c0b94171829e05c21a2c32906890cfe194833e85fb0f0c17e429184d60a420dbc151036d06c60a881b0836705440d942ff87860bfa17dc3c305f50c061e1830086070f0c18141f982a607e230bc38d0c2d186e0a7861a849f06e41274a6f8b32190a461c01f118529b604980ce87970ef41e545d1879618fc33d85d101e60422535c12906df07b41b7434187120ca4077834094d30a2c1b84a6782122996030872c85df04e41d082ee868314bc1a04a6186fa0424512808887c30df41f089fa949f0b2417243e187c2191a517c03300dd14c619480ef149d127e24f85310b151cc615483708c2f0f0418e83d8836b06d430b46458c621a2a321c3c1145d1166210846c80cf2354321863f0c8a19ec33f85d107060894033845914c115ce08487310aa515c62b985710809298e1db85888c4719ec3114a6194c2042219bc327066d29861a8855294bf0a0c150473387121cca505c1511415041e079810694bb05e44b94a5b80c2042252cc32701ae0ce2318c6450c61184623889a48b8f18442e346278d1e189a52bc5750b0b14ac2c24a3782a228da522c59314891cce1948a56867b0ca419e466b86521cca334c66b0cd1295e29483408b1f163c46e4a5581ae0412529c36d06d60872470c2c9077118be2ba88e486df2384106842b0411086e1df862e843308641b7821a8c5f15bc29c832706ea14643174a3994721532528c3270a320ce2527c533068129361c88a329497035c5214a3381f208b4519469185ea02c2344c5390aa119de0f6822d041918be19c862f0c621a2432286770d221a2c524c54d0b1a13242bf46338d1e18cc1a94a47865203ac1c58340948b0f04191838d07ad290e0948130948304a446c46958d2a18ae335862a947f018c084411b846e046a1edc59707b50f1e1bf84530aa5058e0f6820d041603b40b1430d86f20c341e34a3d865a0ee251dc44108d90216042801c94730d341504a3381d20472518c53f0ac928be19083d6945b0d3c0824a2b86f20c3c1e445dd8c221772512c63f0cdf19ec2e8453b8a7a14ec202451d8a3a182433a866e943b0ca41a0433d84ee0cf203cc329067901de3228642801701dc00580788b6710ec20d85b28a4f149c2968404943307b412048e583da0912471c3970239238609a8a310411237e1c984670ad1229e1e0838f114d1a36347868c91bb128c2c3422f83da08bc10e48d981d204c2453c13f114d23561be83ca919718f41e540e181ce038400e48c987820f6a343c6890d0d229e2ce83da912f0c9c1b98339140227ea2e7c62f0d12173a40ec1ed04391cde2b7858082c710840b145d78782175a0adc03102b51cce13b833e8893021c50544478892111c1b843ff891212f21fbc3ff07ee014c0ba47318cfe174e32285d28e5f) (ReplayFast.packedGroup 6 0x1cba3c9c13b00cd1e46088806e8f13109c511467b86e619ea1edc14107b50f26178839b07911e1e05e891a8cd704a40994387870e19aa01dc03b007e0cfa3c2c083015d1e064e880c312211dfe22e87378c1e17a237ac59511b91bbe1dd88ca8ddb0d4c13846b18956161a2ecc2830bb11ab650985c0894b12940e745d980c6176221fc43f087a0dc2355c3bb06710fae0a4815a84a70fac1294487848a121c12046a5801a06ca0e1c1c3146d1a8e19083dc8c3f0e34464460d91d2226c06189148c130a2418d82c48c0716e424b45cf846614fc1b745cd8726119c15e4585846628c22bfc08b003914de17a832486ef187c309435d8a7e08cc55281ed0ace083410580410842288a033c76f027e019a125c4f907ad019e033876f04962a141bb87870dce1e141ae89fb01e618fc337878b0e5a146e1128a5a8a2f021c0d944b186320bfa1aec35d0f110e660298a2e86bb164429584a30b150a1613683b884970ddc033876f050a0e6412586ed0dde1bd437983bb0a3227ec374863d025227fc19c80d70961092e3bb87750efa0eec19380f313f618ec31e863f0d0e18dc3bd851914e614e439b86330aa215341258225081a10cc1ae44b1845607b4122820d086f08242bb842b0a690e8e0308a5487331b9c3c3828506ee019c3c2878d01e60eec19389fb0c7618f431f868d0f161a1c31b851914e614e42b7858d0e6e18cc2a8854d086e092c112840d06bb0a5422e85af0c110a163728377050a1dac3b783990f4a1e841de835d0f210e66079876f00ce0ddc142876b07321e9c35687ab0f3a166c1df806307461e4a1f6c26f05c50e8e29f823305462a9406b85650a2a173a1ccc3bb0eda0d76079872d00c21dc4515863f0cde041406b86a305450a163b7806706ba0a121b7c59b11bd0d7629f823306ba237c0f0825e86bb166c3bc42858f0a0ddc3c3839300ce1dbc1dd87890b36119c14283050472237c2b1836b0a2a0af41378a00850b119c3b7859b07760e4c1ae807711be158c31e836b0a2a27fc19a826f063e0af203bc3bb0791019e3b7813f00ce2a8403380770ede0dbc54f876f00ce01dc1b783a3153a27e431f866f0c4618dc1cc828514c90e8e033876f00ee0dbc1bb859104660fb43cd831301e6018c1e7863f0c8e19bc2e381050f22035c1d143ed8ede01dc033836f06ee27ec31f8647062619bc2e3839900c608cc2c880f3020a035c12f81d9019e024c09a83b70b090e8e094813504be024c0ec80ce873318bc3c7436f8dce0dbc3c289fb0c7e1e2c31b86230cde0a143c0436f8efe07be2c88a5680cf1ddc3b7807700ce0e643b58233154a1db2033c37703de019c37686f5077627ec28c863b0c7a18fc34686870c6e1e7a033c07706de1e943cd83bd00ce1cb21b7c07713f618fc31b86230cde1dc4142c31314ed07be03b83770dca1dbc14281ef0d561e8c3cd89f901e6018c31f866f020a1e4406b82a3846629aa0f7c77b13f618f431f866f01e60c4c32385c70c461a1c1dd876f046614fc0f7878f0c061e620f7c76f025214fc11980f3062627ec32385c70c7e19bc311863d0d0e0eec3b8806307c204140f780d701b60e8c12587370d620dba142c78501e627e431d878b06260eec1ae83270c8e171c31f866f0c4618f434389ff0d1a189c059860d0a6e18cc133878d0d4a1e042b7806305de0a142c683e10f0612c415183350afe09bc24884cd059229b417342a38a2e146c15183ed08ae1732306c0f3077627e432385c70c7e19bc311863d0d0e0c4c3c687810c0715bc03183e1020a07bc06d858104960e8e304860d0c06170c1d141ef8a2a07bc15143a3938608a21aec223153501de54b8076819b123404781b280ef1ddc1bb80cd07260a4c03b86ed0dea1bcc4fd85190ade1ea203bc377019a1dbc03b839306ba0d6c5338aa307462a943c843a3954a1e6428c83a2954b0d741ad881c954720743cb47a98f5218f2533c7850f1603cc4fd863d0c7602cc149878d0a32299a550c7870c5e1e4a066ca9701992a7e31786e8953b18bc3c84a978ed62a16317876c94cb1e5c317c1290c5d292621188cf89021012066c0cd0ee9058e030822514c103363b7837700ee03343d589fb0c7a27fc1dd86b102c60ce406b878d14d61e620b1c5150f1a058c3cc81ed04be1a5e10c820b0927093c12041638a2a1ac426385a10a7e159c0b18798819b1dbc1bb8077019a1bbc14986e713f618f453286970a2a1464379853f0ace058c37440cd8eee1dbc1bb8493019a0e8a3cfc56f0a7229221d1c9fb0c7a18ec059829301e60e8a066c9fb0c8219a432385c706260ddc03b8a9d0a321cb40ed80610f3e0332249ca970ede0ddc03b84c70b421dbc12d89fb0c8219a432385c70c7a1a1c4ff8313077e0a4c4678335067215bc017857f092609c430e85c50e5a270e0ed8061019a033c03e809487470e8c09c80a3015227f43b943a181520e8417848cf8a7e14542b3872d150a076c030857d119e0ae44e14a6794ce04e41d1c3a30f512a6e54d872c953b14542b18a850e5a15f403089e30572236a54bca970f0d032e06581390126048c09a4a9b80c203cc5304a9793f6191c2e38313152d1e7e05180a913fa1e7a54bc72d03b601840668a67814602a44fe878294cb15bc3d4c68713fe0efc19a83390b0215fc017824b0926182450f827086ef))) (q (q (ReplayFast.packedGroup 6 0x24c1e5863f0c6e18f4343863b0d1a0ef4189879f06f60f2c079863f0cde146c31185190f8603bc1c38a790e9d024e049813b0df1024e3d6837b066e27e431f8623062618dc51c86410cd2191c2e3866f0c7a27fc31d822b0f96083c29987c3064e0eec33d833501b6035c13783db03b2040c13780b301e6024c09a8123025a04e424880a9014e02dc26e8109089a113c2a482710c66099e30a82668207040c06743db84be035c09d8583025a2c82107c313041e1f0c33d80d70f2612ac531879c867b14cc107412d876a04b417343378a2a0f6c18989f90c7e188c337833701de0cf453c87e687db145409d83ec87b7145419b80ef067a083c18989f90c7e188c3378a790ff9083e07783450456083c1ed83b70f3a285a1edc5890956285a19bc433066e1f0c1db83b3062604ec03384ab0f3a035c0978a9907b510ce28a813b066e0fb62c484ab00cd0cde4fc863f0cde03cc558429581ae04bc1f68336850f0ef41bd832714a20a1c319802f081a10cc14a845d04e218543274b2981ae2c863ce80668f1b1e743c642d782520ca459280ef05ae0d1206ac0e501a928e60318a389617273c0824a3d814212a40eb842d05cd0c5616483151529128616484ab0142161c2c582e5062a1282260c3b305ca0c7c250c3b707662c8409a427d84fa2c2a167c319059212e41e18289059e0e84250827909810e8620282c71479022609c83a1073a189c31d80888793176c059862b0c760f22593c319112d2c960778b0c960f2c1c171408586c603dc042495992b205e44b44b23882a0562590c2e70677010c19d4b1f89f6260a533c18314cd18b60a981510481177631685dd02711a0607487a28ccf0ed409943398d020ce41828666820f0ef40834a8f951e0b8a58ec72f0bde29c2569c03d010e06fc56981b29637028409b4b1986420f6258bc0a90162246a58ac41902b90dd61df837496270e441ec4379861e0de2588c0a10265290625380a105c90d461a58350925b260c45f818f12b1242e09e8a4091a7242c46980b7125919de074867694d3150c534488b8b56222a587c449048d2c360948134869311541a44b0b858e0ee22eac26b0ba92c2649b83d51231144610784230a21160628c8580960f0ed409a4177888e05da234c3f307f211a2571c3f904d60ff41368ae2823f2abc08f4b05838a2b42581c08315fd2c0609d8a4095ff013c05546e380ca1b8a1c1c06107052bf615c847095f705c40b9805b088d023e04781b695f305340a881cc83eb054c0fa816e86eb0dd45284787917e1e1c4c1476180c601843b04af78b3e2bd60ee82628d2f09740f6869695e7013c03743fb87e20fec29a4acf885607145674af1839e1cb2577c5150cf52bb6337851a9563146c3aa40d5824a0352344c12903da2ac4120410382061a22575c3951465046e09d80e902352ba61ca803304422b9e029807294f3018c53c4493845607b412f8219092608224ecc14d0411273e07980d70206032a083c107144a23522b9c9d913020f544e74383870615ca572c09d01da04da093c127012e04ca2aac26b06560dc22a7c04f006601ca1a4c54f0692155219cc37506712a960948aa381de04c2539c0ef1439283e0a78aa28eff06443bf451b8706146a3c8c0350f2119ee1dd867a8e5f103c397428786e629ca133c267050d0cee214833a89bf10ec26f415b84562a920a2c14502b50f6e1b983bb141d08c61c883da828308c407c81408a23083c10485110a690cfe13480ef067d27be2c8852b0b151abe2cd82628d531aa425986ae8673146419c49ed93da272426689ee95c712f4181493d896602a449e46bf89661afa530c06114c12b86136832b025215d41dc479987161e622e6c26904d61732332c389067d19161cb832b04d614fc07c837086730efc322833886370c6c332433b867609fa56fc0a90ee51a061bd8680905b12cc054882c95bb07fc1224adb836609220e1c0870385123e24784048c93051c32440df8a1a037a56cc3c10abe16a256bc3ab0752091256ac42b14451e2601e878895a70fc45114ad188422b3e01e8a22959b11040b941eb8a1a07aa565c1910e592b262108ac7806e288a562c2b900e52ae655c8838958702a441345fb8bf60572560c44100a605da55fc47d03512af6029806e8ae703cc2b94abb888a05ca55cc833030220f255bc7bd11ca1eba55ac0a90f9d23961d583a911c92ace01a8072956308240df8134954711045514aaf80a605d2556c05302e12aae0298aa9888205d23a0c4b30e8116ee2dd89c2954f03a40a14aa382ea004c2024a678096299a550c053153f11140ba4a9d853a117205ac08b01692a6e23b8496952f11fc0d4477f881e1344218877f02b12a16218845c94ef01345334a6d83da1ce2535c1dd0b41299e21c816c94cb1274202476586120c4c3b24a5b840e04d203bc37300ed295e18483ce94ab02a43a04a318c1e17c2515c4c7048528062228606938700a40ab491184160cec10448df804627da2fec483037a17f2465c4150f521eae50a84968f5300a44fb47a787be0f9c24b47a580fe06a23d1c13b026d05061c88141023903ee028810b01f501e61c4852900f112e625c828f05f509f61648319094209f417047a18566107c01c827e86f30de41e7479d814204d2284c50d0a111e66075833e8e5f05fc0ac44df89be) (ReplayFast.packedGroup 6 0xa560f786f903de0f140a1822d052a0c642cd87bf061e018c00588e6852b1be41788339052a1f021cdc34104590e1e1c4831f08ce09dc1c382c1057a01543c843578b36128c294858a86730de41e7837d0e250bc6184830f0fed0a56079862701660bbc14a874e845b07bc06587c8841f02a43ec41ef85e208b42ba820f03dd0bc6116857503de04ec09480cb0faa0bc4113835f0672225a1a2c08b14210ce62ba80e9161a14ac16e858885e30d5c2ba858f089a18ec4fd8345101a201c19c839d073612cc1e7834b05e111363e7862701660c2408187d286af03ac39942f181521774178420f841e0cd60748b0c846b129c173422d83de0d5c07c822d0a7e08d440e422d866a08b2219c4a7063e0b92211c1290f390d5e0f7813b0f5d0d164fd8339079907de512810483eb07dc0fa42d191da030c49542cf8aea1bd2137c5150cad083614782fc824709bc09141ef841a032c1e281430c5e07bc3dc426787122872106c26706ae0f140a1812903da09141d7822b14a623940ad80cb059e18ec059862705a21c1429f837101fa04a40f682450766294c12082190c5a035438186990626040c10681750dfe03b4222857f06050b4631f866f0c7a27fc1e28143019603cc1be812903da09141d7822b14a6090410c88e50c5a056c1a2853f06820dc407e820d02ea035c07683f908821114082865b0ace018404582d10a2a1d0c3b2867a868b07b4120822b04320f142d0849304be035c077824f0fba0d1410543578dee0df40658267059e1ee41a0843300c21ce2167c9fb06ae108c1a082cf06261c92211c42306261ca21abc37d13f20f2c1ab8341103110ce079863f0cde04a45948104885303cc32385c70c7e19bc31d80b31616042214ac0a9061218ec05980f3050e0e7409c426784ce10ca143c37d01e6191c2e3863f0cde18ec059806116162982133c3c50286056c11581ed043204a412285790aee0a54065828704cd0a56115859b0a7e16142b4852d141d0a1e0f6822b025209141d980cb050e083438280d70c7e19bc31e89ff019603cc1be810500c601843b487670ec60ef418f8294859f27ec1e783cd06fa0ef4393426793f604a4211830506120c3c21482c9086e099c36d85410dad099e1678267102110ce06587b9068210ca21bc013003209ac05582fc88670f140a183fb03ba019a214c8150e460df41e54423879e0f341be83bd0e550fee2cd823904bd0246166809087db12ac0ea428586560a121edc4a705c90d5e4fd83cf0626205a116c22d01d20d5c33b81ed086d0d5e09480e90cee2c340f683fb0132028456d4335845a1e6459281ed01420cd21a2c5150d550cf6187831310090ce61848806841f04a40508b0e8197083c074809301962c343de40cb8126032a19bc15313b10cd650b891085ff0b2417f43278956162216bc313079d083e0498a8282470eec19a40cb81421dba049c093041e048a049c1230126165446e8575019604ec3844123819604ec37c813b0196048c37b427d863e1412091c129027608ac0f68287048a15b41d9820d01ae04bc38083390e0d032e049813b0196165425188dd0b16130405080670a66162a065c53901260dec0658129024609f416b83cb0ade18ec346862d0b1a12bc19b812901de1e7419343378632099c1358896864f0e1c3d8837b079618ec31380b301e60c3c177878285af03cc1bd86c30d8a099c3f98309079e18fc337851b0e9909f60798539098e1eec13e87b28247024c06582870a72048c1bd83cb01e618fc337851b0126131c13e87428247024c065828701e61f7c4fd81230e8d0a1e11580ef0419032e0798539098e1f2c13e87c30a7215bc1bd83cb0c761a342c684af01e6191c2e38627016603bc1c387bf061e018c17780cb0f82028c16484b084fb0dec1e5863f0c6e18f44ff863b0a3215342a88225050d099e19483c305920c6425c827c844f0f0c470420d83da2c343448209041a027c56a420f81261654251858b11ba1304050813b067a019a091caed0c7d024e04987b7078a024c1bd8547024615ec1de83cb0b4218f44ff87c70926035c52880ef0fb5048e04987e30c5e1f1a081c0a9150d024e09d837b0a8e0f140498103024615ec1de83cb0b4218ec31e863f0d1a27fc3438637041e0c4c3cf85190e1a2c9407782d6841f124c06b80ef14a21c02091c103012604ec2a381230e22083c049813b0206151c091837b06260f3c31f86370c7a27fc29c82670aa215342298455089e0c4c1bd870d044e0eec33d83350c0200bc30a827084cf151c049813b0206048c3888515098612ac3734123878a18bc0f6822b0b42090410c849304be0c4c12780d701de082c57787268207040c049837b0a8e0f14091857b077a0f2c2d0863b0c7a18fc34686870c6e099c59280ef06261e7c16bc515068a0b7c16d89e30afa27ca133c37b079618fc31b863d0d0e18ec34683bd0f3e14643d941238206024c091820f01de04a43c6420f8aea14cc298835705ad048e189810306f60f3c31d863d0c7e191c4ff86370c46171c0918a390a7215442a6844d089e1ecc05980f3064e0eec33d83350c66036c4e782710152029c13341238206024c3dd857507d9040e04981290a8e0f1431781ed0456168412282410432124c12f83b30aee093c09780ef041614d4211842905cd024e09d86f906f6)) (q (ReplayFast.packedGroup 6 0x1adc03c86ba81130ff41fc86b70976003c35d80190026165c57080930dba02b44164079896601da007c00f0d821aec1fe801907f2004c03c80890b321b4c25d84b3015a02a41858b08811301e435d80a900260064056800f0d820e3c35d83fd07f21b4c25d84b3127d01e636088a7001f003c35e407791122b82007c6c100f2003c0f78013003202b435d80a9104e1914359400f8d82003c35d830900f2022434e80770c76189c0598019002607bc05680a90206246c34f854107f61a6a044c26901de1992007c6c10026006405686bb001e022403880a70152226c03186b8814f07bc03c408980f207bc03c85490d761234354808880f31aec1cd86c9061201e431d86270166040a03cc26900ee1b1c03c80a70d950e6e11a86a6819f18f446a408981e602a418480cf01110c8e09f83e080eb0cfc09f8269001e004c4cc861f08d2269403a88bf07360a6c28c86d8857f09a4007826b00260e3419182be8a83140427b8540857f01bc15f433f870a0cfa11ac26904da028411a4551895627ba2a4c31f0b990e3e1c78a6e8a8702dc46d454184d209b41704285878204a4142453387822b82297c37b08190ea61d783a906e114b60dc8ac68a5311f43d24523817224c224fc0b9111d019603286df00c61cfa032c06100ca1bf21e3c237097109ee2c98a450c860c841c2849e843b0b14160827b0ba903c6031845306220f1c33e867f0c4a174c078411f83da19d410e8543023d14862f788de8a3f08ac34b41418b6a0502261c4c3138226ec0bc89b28987130c4d88181135d130e0bd818d1371130646688c702f2230209cc0250271006e009801b01fe155225cc0e9066d12de4a4819112c512c60c7894882ef0dc410a817682d710d422e8a3102d509ce017827283d70144087806e81a7034c0f544a3878216a2177c29300e1037e199802f01a6037a078c0f105dd128609e8b1286a70d4c0a2449392b6252c0be88ae881b146437742678a5e099a1f4c43f08d90f9e17a82428797054c0a782188273103409c436587d205b219cc43908fe0ce21acc5c9047e05ac1f381a681eb0d941ac836d06be10fc154846c81c703d407183ca891f093c12e411b8276046a0d4c66d035112360948b1087bb23d405b88ae8707288404a428381ee198a084c455044a0e0a06dc77700cf019c09f876e80cf019c37286170ee20e04246877901b623241ee838f060a0c5c031877b0ee6114c1418a5f0c4202cc3138a7a81b7036c3bd859d0edd036e24687790212036c3be448d87c21dba084c5970edd019e033839102122322033c77900ce1dba152c43d087e0a9413f838908e10d6e236846b0a7e19ca08dc0f9046e28cc08d868106b62ba21b4c9dd136a05ec4de408586d20212243c4f303c111d62a98270889f045401a8af2889b10543d44429835600721f0c59f0d4508be29f822e879f01740ba43cd81d20f2e11d88e2879314840d3439f80a60ae4238800b1566238c07c8ac0873b0cac19683ad075e123a1bfc41706fd0e6e3b086e30e3d0e1e20f827e86ff0ccc13986190a450de619982730c32147a0b9c21102e50dbe50a815c85e70acc179436b817623d21abc983123602e4480400d80220034037434f899a2a6a1a6c4cb15350d2e08c82bb00150ad62b082b508e10d1e0bd89f6867b17c42fc833982da00140d442f3883e11ba178c38d07ad0bbe1c08a3e85db013c3c242a181da027409a429f91b60a6c4f0423183b61f4a116c22d04610a56164831914810a462048435053a135422e4287881a192413886150bd9049608b806e81e30d2c1a782a081b703c42eb8317098e090c05880da81e303c43b64085876e0494042428183221ea2119c04d02d908c64a5894d0336254a116c22d032206344c4422d92f606544b94141888e0a4209cc29b04e1048e19e88030622203a084c59f0edd0416065837b0eda2a943ba876b0c5e1df428c86ef14961db2033c067114e1dea033c2310efa15bc1c88539020a1dd42eb83050c2e0c5c3b8877308a612cc25b82830d260bb41cf8066820b08c43be821b01ae05043b540f18eea292c10d40db95be1dcc259891881b304a404c80a1090d00260f7800902761ef2067c5db079218ac1a382f2814f0ef41e640a582020022047c48d011d019e1bf80f08013042400481ef0df207bc03383130f8d019e1be81ef079e019c31d80b301e627f40518139073a0a1c39d406783de0df41e7863b0166189c3e381030f8100260f786f903de042411983390c760e6c11683c5028603cc09187c1001216442508066801307bc084823306720e6c31d80f302461f043df87cb06fa07bc11980630852028c065863b059218fc311868d0ade029414f82650f8e1f0c35a8008814b0a041a68695060500261be80f30c8e171c31f866f07c2041421480d901b602940538475001218042df822903b60254067423386260c3c3fd41238c4e02cc08182ef0ff50426084863b13f608b41e2814303de048c1c385cf0fd1048e1bc82f10e260d5c1be83cb0ff904261cd822d03de0a542338393021227f418d860904f62bca084c10913f61c5c3ff837d14ad042618f83c50286166c084871501520c24058893a821303cc1be863f0cde18f44ff8123044608cc08480610e91048e1c984670b360dbc2b1836b0a7e145415e81230fd10bc64fd83790ff1) (ReplayFast.packedGroup 6 0x4bc427817f086a055c2f4860f06f21172097c0490002215c08b800b04aa04c41af8355157a00e415e8a7f03c5003600088570092045c0068829005a04c442f812f02aa214c0e681910066055c2ef85c9015e2af442740af886a08ca006c049025e000442b8155009e052c41a8117001a28bc0e6400d8002215c0248117009e04c41aa8255001a002c057831b03c5052e024803902950746207817f086a1172098c1d1026220ba0e8c04906521e8442d84190062000442b811500160a4c23a41318092000442b813110ba0ae412d800a826304bc0aa813110a607340e880c11051074602480330297000442b825b15e504c6097804906521e8406b800110ae0ec40a58135009e0ec401981250261052e18283ad105202ec41081c905c101a6149800a8093206c034885d009202fc4144049903601240a588530c36213c0be81d10046055c2f485b900d221740f184f309d221844318415069907460a5833f10a501a60a588530002215c19580490296214c27f81e28093206c097815510be012414e834710ba0e040ea404990be206c011819702ae17a4307840f0296214c0ef800110ae01a442e804910c610c422e845f098e151c43382570b5101a640d8023032e055c2f4860f081e052c429812f018a02fc41088290392218426a829108ba213c21786068093217c40d8023032e055c2f385bd0296214c0ef800110ae0744414804900d220d40808255028507460a5885309da217c40d819703be04bc0aa835f06aa0bd4192839b05860b640ea414b9036052c40d81d1017a20a20e8c81b03b20dfc0e8885f0496139c14981df0a6d092e40d81d906fe074405e824b10510dfe40d837f018620821bfc81b031e0e6a125c85f1036008c0c781570bbe17244318a6706fd07460978155068e0e040e841df8496077c40d439b85b6029c42d41df90a6077c0a5437f8c36213a125c81b0002215c125837f03c5077e0ef886687030a6c16c885a86ff0d5412a82571191092e01184c70496218420a837f10be065c0ab85e90c1e219c275850110c621742188a9c86ff0d5427e84ff07ad0c1e21d830683bf0f5441a412f86fe077c0974025853600921bfc12f067f0004195885684970d5427b824a8657095441a4303876204d212dc117106904be429812f1596217a097c12f109e05e4396412f8002215c396818f10362b04115876e80030004427825b060604ba183c32d0656106c467430390a60c0c30d8828860702e405e80c11042206c42e82738066014c562412f84b6214c0c6815515e220d4181881b04b6214c0c6885f081e05642f4860f0b7204bc18382ad05be21740638820825f096c429885f02aa216c09781cd159504be097882f04e60a5c16e885c84e7096c429818d081e05642f385f30002213c0a7832d06561dfc139886310ca1114524430390be096c429818d02aa1cb419f81cd05360b7c42d425b84b60c0c431886709d6078a1bcc4c703c50c0e257825b10ce0c0c1bc885f032a1cf2181c001109e0eb41af830305f6186c280885f081e06540ac85e50c0a08a42a3883507aa16a21bcc001109e110427e8aaf1036064c3a0874484b7096c41a43658c3602dc414434785360a7442d82db10b90cfe000884f0efe02f44318a0110510c1e01c8329152209fc43284250a96218426b87a708b507e642988210186206a0f2c29b0ec5052e064885c800305ec00085ed0bc2052c20c841510b6218416f89c31041052e00085ed0bc20d1c0168029105e2084003c12f106900060bd8329000e0f8c2ef800114e205b442f83df068e00c4011885b0f42206a000c17b0652000402583470d06206c20c885f0f42216a003c36104460d8c0b2822102f60ec41d7832d065e091c0fc885503ca052c003836484b7096c43342f787de0fc425e42cf87860d7c17b83b8857f12f41ff865e83970a5c0534103801e004c18c81028033114c45b40138396006400980aa84a7094c0ae4287805e0dfa012c025050d041608280da814f00c4053428581162bfa13ac13f15ed037e20b80de80eb0e0403a40b3883202ca139c41704e5040e136810283972b8c007416f83961e22083c3cb02dd040e21b800e816700c413a40a9930626340c08968814f10643768144812710544fb408181022afa044c493012602244a44093830606042604089831a257203cc41706f101de20a88de803726ac4d184cb1351003e03c80770d6e003c35d80190026006c04480ad0d7a0dec0498a4301ae029c20680a9154a1a72054c0931486035c1bd8547020e088c12e82610a821682053c37b0a8e1a84054830900ea245c48d86d9063e1682044cb010d6d006e35b890b001e1adc03b801a80eb0c1c2ec401b8a8e10041fc83f3067e14d409f851f0a8a0f0400d826904da0ff41f0848d095a0b841e88075135901e603b800f0a8e1aec200801907e6004c03c86d50da20cfc29a86cf0a3202b405489410b460c842508939057e0c1c3664079801e151c03b83c50d76006400980cb015a02a42d2891a80ef1adc00786bb0032004c03b8079059e1b4457080cb015a2b0a03bc3fd07f212ec03b86b70d762b8435f884680f314cc35b407781121adc2ba8077050a1b7203bc3fd07f212ec03c86b7001e1aec25980770a8e128c57040898196003a03cc00f012602241fe83f9097601e409f86dc80f3)))) (q (q (q (ReplayFast.packedGroup 6 0x236c4e28067089d02064fe84be80cf0b7422f400791b6271422f88db138a113c4f3806711b6271416d89e1082602044f284d7033a0a7c0038138810327144f3808113d2139c21d82db10fa21fc05e899512620bd4096848481030b6c4f08413069e196432e85c9047e287c5338139137a27942208ad1037e26fc04084ba80cf236c4e2806708be27144da818f05ba0b7c4f189e10532029a033c8db138a117c4e289e7136a105446d8023031e024c2f485b9069e27a403389e309b2125c23e89bf01421122033c9c513ce26d420a88db0046063c04985e90b720d3c4f485e70be6177c11f82db13c209c409c829313ca127c05080671262020422489be80cf0bd40338324893f131c273849708ee27a21cfc00b00e6014c4de8189073d0fae273849e873f0e7c4ee42a787d6177c11f86510a9e24c210ac21506e100be138802f128d05de0f58073054e0adc0bb453d80662b1229bcb030a670304498451f89922a12289c0b71261140603f847d128e125c0138a28897b070451143078526104c18385f3018e0e0c05c866113c601fc49884bd137d13fe21381c7158d130649885fb0ca10e0e0158382897b0ae419589e5063627a225dc607126112ce4de80b70c3624c2251c0b9094624c2257c0b91262025403f8285137d05764da841900560572251c04f00e5127e21d845887070e0c1384117822e045409b444b80fe01f422589be89270ab44f0448b91b626d4135817d083628ec4de447393d20cac4984469818a278a22fc0c3121d114e063890e889f03244f1444b8bfa24c221bc2f5091510be49880bb121d023e55089bc811b120c047808d036d105e4ee89b506d2064c55088da881b19b454b426194d60982200c25704aa26521fec1dd0b36097a1fdc1dd0d5d09f6253827c87f310e425a4079805e01e218dc40906350a460c5829083f3008c0fc41f38aee07ca140c40f05010a961f782a4860710c418143dd8c1a0f7405e849e87431754162412b82560b341d043f3817222921f8c06111610f8627689e287bf14f429d82c714e908261058a5904110f3e22383ce87b7107c23643d18062052a1e2c4a914c90f0e18b8a4e873f045c4ca439b86420f6a1c0c3b3076a091208fc237023d0dfe1d982e286a7030c4b942fb85b6075a136c9c504b225d2059c353016509ae46d89b5032e2792007c26b04da0bec007436589121312199c6a514450afe4ac8982849b1e04473422983b2032405e82d08237097400cc33304c200641b2873a8033093439c81bb11f206e44a789c30bd216e42f28605037a264420a8333130a046c0ee8229003215ec1bf8993057e19d439d437f88ee1262126c1bb03720ccc126894d0b7623da126c1bb037206f408d81dd06fe23f4478841502b209342f2437f8e760ccc1bf86750e710dfe0d581bb037206f408d833303ba0afc3a28a11049a17944e189551226255c05d80b709922544454839f12a50936302860b045209342bd80198202151c00c85a0823f056c08f411b8e72046c36f411f81f2047a1bcc31309b90dbe2238aae86cb29b412040198e8a185c00584710e7e019400c434796220edc358433f8376091a15fc445057d0cce115873883e707cc28941b388260c1c0da84988363132c269897c819b06cc06681b102560ee2195c04f05ea02d218dc4c915350c1e209802b04e10c0e264863884b7096c06080c91135096e45780bf1229092e4bc88b5018623ea119c1c7142d07e6207819713ed07962e08a130ad5077e18382fa82d30e2413f4157886a0f220aac14d085a194c5348404829710541b78496826310543d581e6825f220c442854b10e9037e15c8472815f0eb4194865305560b92024c185015d003621c8168800f17cc33086550f4e1172000c001000e0122000c001109a01240b7882f0002213406f820110ca04bc006885b06660ebc19485890fbd0036000884d040221940248859001a214c16f82db10c2217420884d90e6a126a097c8650092000442688590afa05bc43040df90b220bc2f58854809300044268049006e20840068853060620d40888af3017220a2024c1f9001b0034000884d02620122006c001109a01240e3886110b20ec41d780df10ca16242be800d025e07fc1248754825f0004426812f00910036000884d0092215c006881b038a20840c3819f109e0d9442f40df8002213402481c50762296a024c001109a0ec40248207159e04d2024c00d10ca0124000884d0082219440d835f06c20d5450b82031446216c42b842110be159c161854b033e0792024c001109a0ec4024885f15a204d2024c82f0002213450b885b0666003440d832906be0d54225829b05861e6a006c0df10ae000442683af06c20d54024820710ca00345638ac907de109c42f856710b21624430854b0afa052c3b4400d800221341d68329038a071c00683ad05cd0126000884d0762012441780df10ae0004426832906c20d545638ac9142e0fbc215885f10b621942b383330a961d9c0a5c189155e213a06fc001109a08144328203105e052c5638a17084e07ec42d886110b221542be80de829700044268131840604be1d88049838a04d2006c653055a0b92000c00110ae0124098885f001a20bc08a8035089e2af4414884f02fe013458e400d906a00b4098885f081e01240008857022e003412a800b0526) (ReplayFast.packedGroup 6 0x10ec27489e7160a26d402489bf08fa01ec0be88db160624c40d385f5010600c405640678696019a03dcb05136a01244df8415087613a403d893106b2177c03b814511b6020e4f082b307b501ee58289b500f62c0c46d407b91be177c025c5c90096059a024c4890091003e006843b000e13a443e887f157605d402e805b05ee0d6a006c007001a003c017c4ff11b6071c0b7890f018a278c27c81e0801f26d400680b513ca103c03d89bf001e26f40bf802f121e011e04986ad0f5100be16e82df008e278a007c00d01a2236c4f4847f0106001c396819513ba003c487844b005d003e029814f05ba00cc1cc800f024a045454440d183f2179c2e185f3012604e4068407b936a02d4041807b001903464f082df121d01ee4da89e5038628dc487807b0052079404a40b5936a020c0068487000d02b65098b14810700344f48007039206f448789bf089611fc017c1a9012500b60c489dd040607ec0178946801b27a44f38477000e00344f2843109920c6c32c865d047e18d450f802d0106236c05689bd016a26fc3288a97096a24c403f82eb009e1e1448740b58a5a06e4215842d0e5a27ac4f08189034627741018946815b00dc43e887f049e014c4df86511262181c5798073155a03e41ca8446810700b44f4831b0cc2170c32e8a1f0cb2172409c89e1010619244de4083800e093c50b89bf038a243c03f8021012900b64f4831b0cc2170c32e8a130cb208fc4da81f911b600b44df86511262024c041890e812700a450d4083809e1e1418a854e805b0c6c32e8a13136a07e446d85af0cb217242648151010626f40bf81d1089a024c53b81450526243c016893113c2021c4a3804f04d2038453e4083936a07e446d800707ee01242d8890e809306ec28b400d93ce27a4003800d160a1084487804911b614b44df807f152e17dc2e18095004e00ac4a389e1040e1e841598a47001501260038b05121e27a40108083084211dc12781b9137a288c3968a17028e10e4020818713c2251c4ee8265082608140fd89eb005f276c0d1850d06ed00364f389e9000e26d400688db005e243c0148049010726fc03f804d812a16fc11f8abe809326d400389e913ce003446d802f121e00a45558285126201f405d809513c6170415c8a13001611341b4811503ce251a017c9b5082a11dc43e887f005e26fc02489bd087201344988651079217e41b485b906960d3424b89e3098e019e15c853d15fa002c2ac8282809b1054027854f0a7a0a4c15989e313c20d3401881b504e1012630d82731262278c3288a09069900be43e887f0376021c090400d936a10544f4800d121e0124259400d882a27a400689bf005e26f4024c04b02fa10e4290816c805f008c20a861b0981003600381bb001a26f40be872c801b021c00381bb0e5a06bc566819313ba084406c4007938a00bc4f18007009a0032003c9b5138a001c4f28191005e278c024800c800f00342d6802f13c627140068007009b05bc2294007805e278c00689c5136a001c4f281910093031c48782df008f072c4f04007936a00bc4f189c50a6600bc4f189c513d20034003861b137a05e4063890f05be070c4f089bf014e0a4c153402f801a00bc00382dd121e0b644f0802b138a01344f480b313ca011c4df807f012a17042038aa1137a01243488930808f001c02689e9001a0b74487804713890136006802f084e001c01b82dd121e0b644f0802b009a12f44df404d80fe103404a402f801a0b7448782d913c200ac00389c502ba179c2e184ae801b271400689e308a600344f189e701ba279420489c509ae0134003802f154226f40c284350182034449889bf037e18a2017c00d138a001c02680670106013c01b8073062a02b2006c9e701ba279420489c509ae0134003800d121e00bc4f48aa1137a061421a80d1137e011e1958522805f279c003804d01ba0034487802f138a279426b847708620c6c32c85c9047e18d407d89bd030a012419c83f902da24c44df82eb008e02d207dc03715cd00be00389c5060e124a006c9e713ca0b6c0068409138a135c55089bd030a10d406889bf037e1122006c9e113ce27944e289e9005e26f40c2831b0cb21724006402f806e279c4e2805300e601bc149840906060c6c0cd865d13ba287c08a802e81bb01340a6800708422b2406e81d301f610ec059848905d209a43d082f3080a149413383890a76080c2b240fb81ba01340038421006e21f443f812d0a0e0ba43d082b308da11c415280fb04cd04b64e280dd121e001c02680370572128a06ec007009a028456440b385720faa026c9c5009a278c059845281a311f4301833c8167271402689e30a6e001a038cb031261019e29989e2809b279c4e289b5009a243c0eb802900ce26f403889e509ae064414088cb0bce11dc23e85c313d226fc04a807b1415019e01489c5082a001c0bc80930bbe17a411f85b90a52019a038caab000d019e05c834f08e626fa026c9e7138a26d420a800710f600cc16d89e1006201344f284d70322024c05380b30bbe17942f482930b92172c2dc860f06361e9c24d849713d2116c1df847d08f211ec4df858106561a143458931074a18c40248375137a034406e8053020201c2026c9b50062279c4e2841504e626f40bc80930bbe17a42e485b9069e27a4578832b126201340b34007800e)) (q (ReplayFast.packedGroup 6 0x6404e88a701e2293457280a10c2e2c4458d800b076a03bc5478317016201841f8889b044a083a06ac013013a2934078813f04ea229c04b801915ca028430b848d16222c6c23883b501ae03bc547831701621c14121871908aa086c49e8720812f004c09f80f104b9004e06a8013012e1f1206ac09701ee1f8204bc0f7012e035400987ca81ab05dc400409781aa059c00980970df1004e04e80f10796004a06ac3bd11aa18fc33781628027027406a80f102520ff41178a19002603f4150842882cf03dc0bb87c882c70df407980a1014a04dc1d1811a820f08941a8851a81ef041c0508b2501ee1f12083c0f70a8e1f1404e80d501e204a450c81ed054206b40d58245070215dc0b181dd046a28f40834163813a04a40f682450aee28640d581ad0542035405080f10b42004c0b38107037a06e4540820b04f22a4207bc0cb0a8e058a071c4550c21027604e813f091a1eb204ec7b502ee1eb204bc0f10276027434083cd078e038c1fd809701ee004c00e411b81e2046a0c8c0f10032098a06ec8d301ba02f406188ee831302840c4879c82c703c40b14189894e2a4a0b3c0f104bd042608487e2828f051c1f4416384c20972095c18912b503c607880a1095604ac12c8255035104ae07884ab01420d1c588813704ae298c10381d6813b027407387a281e303c40d1822b0e9103c6078822b03461fba078c0f1045608dc0d1822302560c8c3f5412b877a059c38440f1847208ac0c8823703461edc095813f0e12088c29c861701e21f9a095c1a30fde068c11b87b7025603cc3f58749077a0c4c0b1412b84461c44387837b05ae18fc32086e10c6e19a422a81db06920de42be812a8323068c3f641098a720422066c0cd032222a40ce89528353162c10281d68347068c09f848c834f0b6417d41a3845605dc3da4191819a06440c788b682cf01840b3417783de12320b6c8b3117a15f445c416786fa17420aec37d01e607dc46a415983da08ac33a8a19091e08220aac1db0e79054e329833b04150526184880a828f155c39841458b2a2bd209cc4c9139904b60a983f5029a100c29a820a8257100413641258812147a090c36107bd0406134815481f7005c09540f583b611542a684dd0a2a124453140e1833606044b140dd87e6226202ac055055d036638d85990e390346080870b0fe10336457897b032e252a05ac8b106a623da04dc2cd01360e6a059c0c1018e2232056c0c511d50266385874a81270db41e7408f816e2412041c29308dd02060e08a1680f7084c10a407781320384544407188420126566844115520174024405f89ce10ec21b405b80a2198a025c1eb087d012602d835a805f08c43ad402d884219c2012c4430989008e01b8abc8043196c10f400f847e0ce2006c053006605da003c4150f5601da002c007000a00bc0068007000a138c43e887f136a003c20b802111b62a844de817f13ca106c07a85b309be0a4c15d82b9056615644f189e106e2008c018841904e226fc30e85c5004a024c4874025806607aa010c9b50902138c02f817d04d6122c4de843b0c360202007c9b5000a0034003800f11b600844f18023137e009448780290126170450989f7028a103c4f089e5056616ca012c1c909c60782011c005000e17f40e1842e80430014006800710fa21fc16c82dd13c2243c01089bf01261ab40a240218902138c0de864b019a15d417b84ac801f26d40028021137a003c4f18023018a243a011c02305be278420c829904e2012c309400f80be26d400282d905ba27844878419001e26fc04986ad11bd003e00282dd121e001c2fe800e8043003400284810bc6001a007c54312610016006800713ce003c4f284090042243c0028049004a236c55089bd0312277401689e305d21354216852d040614044df402d801a001c01288db000a00dc02489e7001e2794010890f09da01ec0168931137e01f455f85f70b86286c0158493073d01260028007001a279c00789e50042102401288db154200dc4de84350092278c17484d5085a14b44df847d0792125c498865d009e16bc039804d85261172024caa1137a13b403d8931005a26fc23e83c8805b06e40f04025800e00344f3800f13ca00844878469001e2794003800d13ce00844878513000e01ec0064005801e279400689b5000a09ac0bf808e800b001c00689e7001e2794010890f005211342ef85e70b92170c04a800500fa24c403d89e3018a236c5508a71137900862048049137e052423e8021136a07140128acf142e27ac4f08265009a236c55089bd086a00b2026ca1713c2067c09c89dd0c26080c0fd83e3128e034c4ed4025804226d40e28049137e102401288db154226f450b89e103c2131c27689e3052e05ac0384025804226d40e2804d137a00944f182910c9e185409c8a1713c1009616d802513c101ee27683e6809b280449880bf07c20782010c049137e11f401088db154226f40bf8aa1137a10d402489bf08fa10241e48931009e1e1417a89e309aa125c32e8a1302b1008620481f90bce17a42f985b90272125c4f084d505b6278a007c9e7001a001c274843b001e26f403d890f016611640568007001a108404189bf00fe008402640b3800e003400789bd00f613a405981d503c102ce003800d087613a41ff40ad91b602cc15982e8810706e4244833280f7) (ReplayFast.packedGroup 6 0x40c43781ad01b1040e1d7815d07620d841aa8233036a06ac05782490ace04bc40040e5801212441d680e5036a040601d81e281cb00241d7858900460eb41b0835510e2028405782e50076159c18e85aa81b309243fa40d181d2018a05fc36106aa159c1d783b103420924194886910ee21cc42881850ea21d5428c8752816f00241d783b1034209243f240a583b61d7a011c0a5063a0c7c0a683b1075a0cb41af836106c60d5400480a105ce056c09d81bd01d2080c10381ff017e0b0c2b38023016d02fe1b083630882119405bc21f0b56018c43c40a5875a0b840b782e2813703a4288404180b601ba01ec041007a04da04cc077020e04ca049c3cb0205023e0a8812280cb0d9c090404d809a059a031c0990e96034438e404d89ee018a012c321094200941c68385064201341e980a501420704065818905960ba4021838704fe140c1f784c4809b028433381c0804b0c8c19083c10c86028405281c10196026c0c483ad07660ed416582e9009a05340ff820301de03940e48653011e0594032821d00b600940e281ab049208643f2408f81420c8406582e9009a06240778653029a026c0e480e50406081c0e082cb076a0ecc1d680a50c860c8c1c784c7078202c4032821d00a6014406c80b703e20402032c4fd010a2b740db404d8642062405080cb05d2010c0e082cb013602943218323071e131c0c8806309fa13ac0a880b1036e072c049815900c6054404780bf01b205040e7843502fe103c0fc85e900ca183c02641419142225405d88d6817f010c05b80ef01ca07b41d0815281270eb41e08afb0126047c1c082170281023e0e6808f113a249c490829d0315023e04788910176230a047c0bf011d07364628923017e26da0acc1590701062e48e8925113a062c18141cb81420704165809b0196018c0c881b7014a0c8458c80b10c8613f40c482e900860eb4191838f04f6131c1e0800b0f22014c02d829304f207340e581fd0701072e0e5820a839b143c50341cb80c606dc09380b7039607340e7c90d13be02ec49741cd81b2074439b872e8397240c4d980bb123d03664838929017626ea05bc74b013202da064c8ff1342031c4c040b781a20362059c0b7016623a40638914816703041b540ad84b625e448b80bd1169007e04b801f0166032444f4097812e02b20e4c0ed01ca00720acc1ed0479035607280ed01a9052645588af02f222a209fc15b05d102ce0598229003d02ce11480b2824710ec09f4055809e0152064c0c10176224a04bc0bf012d02b616880c9015902de4bc88fb0172245a04ec123016e0c5404e8148816f056418a809d86260c2c404409784520b4405b890880c3027403084d7012d071e50c8163023d00ee219803a8313062401d41a7834e00ea04dc09b0075071613e803a827704ec01d41c1873600ea0dfcb1b007506f63ce803a8377127401d41b9838e00ea0dac1c5007506be0e4803a835b070401d41ab837200ea0d4c1bd0075068e0dd803a833b06b401d419183ae00ea0bbc4a9007505860b0803a82cf073401d4163835600ea0aec3270075056e255803a82b30024407414581d2027e211803a80f701ec01d4077813e01da007c5c9001d04fe24480fc820714fc08f822080ef040c03b40218206008209dc1030789048608181208273040c29d4127820607d208fc1030cb5047608185708237040c29341098206289a083c1031405041608182c681fb040c202401d8206007207dc10301f503de149846c81eb071450b409381260b12079c4a5007503c657c803a81c7073c01d40db824e00ea06ac10302a215fa050c0a10075033e00485a48197129c01d40a5852a00ea042c1d300750026004803a80c7075401dc76f00c61dd407780db0076032c078403b80c61dd401d83410f16056c3cb403b81b6018c3ba803b0682021406580a50de5021606d80630eea14c43be83bd14e6145401d80ef0682290c374879711aa18fc31b866f020e1cb201dc0ef07161e6411b868102760f1c01d8269023a021455140638ede0cc43c980db06e60eec031876b01aa1e3c0ac811f13fe033c37540d58ed62bac06a876b01b60dcc1dd80e311aa18f44ff81590ed9038e07180d70ed608ac19b82a30dd1038e06d826f0ed60d743b640638ed61db406d83730776018c18680e30c79018e03180d501b60c3c2cd89a301e60c643b940f385d62c5a031c0db01e6035c1dd80e90de2018c0ae40f394861e52078ca430ed9038e4ff815880c30764030809681ab04143bd407b81420fb202ec05d00f5027604e89c913a6132c4ea409d813a135426789d6813b04e44e5409793da134c26c89f480c3134426d89f080330b2c172401392e606744584009801215440094009803204fc03080090fc10186009809d00c218bc3e2406181960062004c0090033004c00c8591068d006600980970f92004c04b80f1028a1f1c0098019012e01843e240198026025c078814501aa1f1c1bd82d70c7e19bc00c86f881ab025c07881450f8e14e41bd809706260b5c31f86410c6e19a439d80f511b1025e078866b025209742ba833e80c303c40a285970c3e038c0c8401981e6146c08d401381e2004c09f88a704ea027403080a10c2e2c4409b83b501ae2934572809701de0064547831701aa1cac409807510290356084870680c30354009813f012e))) (q (q (ReplayFast.packedGroup 6 0x15740544011834a157c0088152803b00dc00e810f00a20bba00ec1cf006e108421f80830ab208ec02d82ee80270034555800d0882181c00680ad0026015c27d87868027003400e8013012a02b441b8839163e01c200ec00d088200744a5805d12e6064c55788ae812700cc07c806e80bb007441b8839001a110430d8acd155e05d4056805d01260ad204ac61b0019015e0ed8152804f0734425401d803a003430d8441155e015c0c7818d11610076006844102e6004c006861b0882053c0b28129146a19e4082841d0836015c0b4818f02d9004e555800d8026009c04a80cd025612dc07680a501a2014c0a780e30322021c00e832f03fa2a7c00640ed81da0254013812b096e0294103412b830a05e44a94095812a0004569820681a711f40eb409583f6004a013c01312f604ac4ad817f129608144c080e112d6066c0b788f5040607ec03f894512e2009c06985ff0b8602520cdc17f129603844b582051302102c4ba897d08fa15f40fd89710a1a075c12884550a3904ae41b88390026029410380e1019a014c54f800d01db070c000400d8322003403040e195a60002052c013042207ec55680cc80270384009897b12e6067c05288ae8027004c11640e181da03844c4818512b903b64bd812b12e5029611680a50027004c0b78000814b08b401b805300de01cc0208837155a03e40524013845a03b40cd8013006e06144ae8053107620f4037807300820824076819b030a2574557801281db08b44c48199030222dc4b1805302ea00dc222806100a6210c422806f00e603b4104c44701f22ab2030c0610a0a054a103c24102c907f656b8164839305740e441f981960d0a0eec09103b907be16481ee83ef00940a940af89fa0262017c0af005d03ae075813483eb032c0a941c9817607220f9c1e3060107c60f180e683df078c17e40f58c5a03d206cc0d9019d01ce149807283cb0a4c13f41cb852611c2073c2c501cd072615e80e683830aac07341bd855a039a0dbc27701cd069623380e6833b118c073416184f2039a0aec46501cd04de15480e682230aec07341098566039a083c2b901cd03b615b80e681ab0ac4073406b80d6039a036c06d01cd02f614680e681770a2c07340b58726039a057c1110211024e49684fb0199024618e80e6801707fc005408d915e092c06288f481130b040f24081914a0f544514057929622a405e891280830e54073403d823604e4046400392f2267c4cd896d0006254201ac99d133e13344bc4011934602444d4400b82520922000c13700ae00d40748af3010200f41ab80b3011204dc01e8081002203a402b800b06ae02cc15b803500de014c0788191010a07fc00081610082024c09c80ce812706740f74011826e080c0b3809300220644241866b036d024e02b8137006a045c037404180820eac091405780ae02d41ee8137040606440b3866b1409022627a818a80af088c078813700ae059c0ff80af01b6072202bc13701da03bc1ee8081007a035c04580d500ae02bc0ff8089034a072c0e0852f037a024c05d40af87ba015c33581ee810304dc0408133076e081c0ae408182660edc1d583b10cd6020201ec133076204a41e083b7010204cc094813703fe080c01e80af07ba0d140f7403d826603c401e810700a604dc101812903fe07be10c87ac815f04dc01e813301e2041c1ee8057015d07b6272802c815f07fc1018219015d07ae0e783b883cf131c04c41e58536039a0f1c28901cd07861c680e683bb0bc40734127833a058c09341d7882215f439a849483ab0f0c05841d38196056c0d040a5839e0dba004c009014902be00480ae82ab00240aa40638012018a0e8c0091569073e0048ab6839b002456c41cb80121d620e3c0090f9d071600485aa838300243ab41bd80121d720d2c0090ebd068600485a2831700242d34189801216a20b4c0090fad059600487bc82b300243e8415380121f4a0a1c0090df505060658025031202841728667027b0024553413b872605a2097c3290002194a091c009028604ca090c2c101cd04761d985868207185c07340d980120362080c2c9152a039a07ac1c7045d039e00487cc81cb00240a140d9804a168a068c033006e064205fc0090479000e20783e50c9a193c11f85e1152e000c34140bb80121d2a05bc0b7034a0bfa05bc2c9041902be12087e4814b04742d2409d8142021204cc00903c5024626c8982811b07cc07e408182ce02340c84077827a03a40df403b829a0544071402f80ee026407381368047246c05d8900800b03bc0de400181b200bc2bd8023008a0534196836106c60d5400480f5000a0b7c16c8081019604ec000803b0566029410381ff0ace024405f821f01a102461d8832f00a6111400e809115e6044458985ab013a220201dc023000a0204000814d065a04ec16c83b106be0d541628441037a0d841b181ff043e02da002c0a100460024017857b085a0eb41b08355015e0b9401d831d014a081c2b385ab0206039400240f5804600241d680f50201040e19683290a6a222a072c57d110d00be0178207014900be01780d98762080c0de402f805e07fc052c3b1037900be07280cb075e057400480d9014a00ba072c023075e057400480d9075a0d841aa80a1015e0b9401d8567055a0c742d5881f0186209206cc02301ca0ec41d7800902ba) (ReplayFast.packedGroup 6 0x5940a28004801f0c4422b89c8800b00a40078005039e04bc0508129044e0ee416980b1003d00a600281ab0017002c04f400f800a01a40de800f036a06e40d58a93049207fc04f400f80d206f4022806f009e07bc09781cf01aa0424015800f000a073c097812902be090c030400f8196141422183650139002609c81a0800b00b400280a103f10016016842d029a041400280bb0aea0edc0e78045025e00a408181e103ba0684032815d00560dc4007800880530284014402d800a0b6c04880298cd60cd4072402781320372002c3b7008a10b400281e48047058c0b2401d81de0792009c1e1070a0792008c9371266132449a400f86da0434073400d834606d403d400980de039a003c30502a60c4418581f3038d000e00080a11202008c06d80c515fe22fa000c9a30002001c34780030315001e00081a1000700744a88007132e1064018898f0af6094a000c01d001a003c00480e301e600044d184e10006151c06c4001803a0034007800101c5003e01389a3000e004400e84c7107e210427b801309d600cc4cf800f00a60e640b8817500e601040498446801f266c00e8951000e265c018800d12da2584545800f0bbe1a0a003c01d001a001c01480e305be059a014c0af134500062798000800f00044cd800702a600a4006801d134601ec081818a805702f402d80e6805300744a8840f08ae0284006801d12a225b402388fa800f003400e8007009a268a003c00d003a131c4cd896d007e06bc4ce847d000e00a4039804f00a6245c4b08a8b02ad00a6263801d035e2674003899b12a220fc42080d5005200ac545819502e20dbc1098986805700744a889a309d6267c092864f0bc22c8a014c01d12a2266c207800d12da013c029891712c22a2c0b54007801a25b423e801d12a2266c45a8197000d009e27e89a2803b00040da801b8cd60592008c99b116a02244cb400d801a06a4000400d8022006c00681e70321006e0d580008023003400880b30356003400880b30352268c009c99d02a623ec4a8802909d6267c23b814a8023054c00688fb002225e42fe899d03562544009899f08ee268c27e88cb01162844545401389d6268a008c1d9000100360d1800181420002004c009012a003410181be801b0024009800d030606644ae400d8012004c4ad818712e5002602f800d0012054c02b80270056038c04284210022006c57e853d00ba076c0288837028e260a00dc0350022003402f802b01c6108400481530026006c338801d005a156c4c14035802200ac009896512fa06044c5402d801a015c004805f0056038c2108153003610ec07b81090ce2151c0088013003a25d44ad896b130225dc23e84110afa0a1c24c89450cb207fc1f1850912e1007626c89610302261a008c05f0056038c02b800902a60034008855f03da2bf400dc035036225fc26c89a68023017c01580e300ae00240a9800d002200b457e801a802300ac02b800d0ac200740838010803b003402f802b01c6015c424801c805700240a981db0055009e009800d004e2ae2015c02b02de020c02b8033001a106c0048839106e25cc0338979006e04444c1855f009611aa01bc0090622054a015c00d0836015c004805f02ce00dc0e7803b106e00ac0e5806901ee01cc1cb8051087d00ae02f896b11ea01fc41b800d02ce073c01b80f10836044409b8109020e25dc059804f00de00ac54b897f09be10ec2408547023603f409c80c90a160dc403c810b128900ae015805f12d601fc5064057915e00ee02b800980be004c2638087001222b405288b3115e22ac054818102de22c445c820501a622f2004c08700be003403884ef0076038c0688421039e023405f80c100d2067400480cf015a1622060c4e509de06942ae855708c20bbc1ce805a817f003402f84ef039e038c21080d10076139405f81a50aba155c230839d00b601ca05fc08d00be003427780e3019e03a454680ad8402081a046c00d07b204441c8806880e3004c15f80cb098e017c4ca896f135201c410280d31359021e02f800d09e213ec071807103f6081a02fc013001a021c0528ad307ba023445781ad117202a402f88bb099a054c27d88be8153223c45780c7116902360438013014a2b4c046895b018623ca046c187030625cc043800d0026029456983dd011a017c4bf830511ea25d40d6897d08ee260c2af84fb039607044bb81b30af615f40e282050ae502960a48095812a05f40c1894a812b004c258895a810f004c00680e10106021c08880a5012a2572052c00d010e044407080a5012b0464034408781c200340438095014a157c054894b015a072c08489770062106423a40ad801a252c26384ef09ca25f44bf8477001a052c0988031128a25dc08a8069021102a6006809501c2021c052855f01be05e44a880a902a613bc272819101a20304489804f00e604dc59382ec8153134c26c895709be2552052c08314ba253204ac0e100260afa043c0e100260afc070808300262574006855f010e037c4b04087801a0384041801312ba157c4ad808709de137c0a984d312cd021e00680e10106004c4ae855f129220cc418895b02a206440688965010e13640a984e512ce11dc04a80bf023e10fc17983d112bd025608a81311285020e009808312b606344a44083830205ec4a54071802602a202ec013001a)) (q (ReplayFast.packedGroup 5 0x5544e840038622004c00480a10036000a009c05300360014009812100860024515801b000a04840b0800d03c6039c02080e5003d004e18880a10036004c0f3824c80270064004ca2b0036028416482e3078605dc00e803900260f5c02a81bb001a008417c8077005202ac00a80170046002402d802d0752018407f40218036017a00ec0210036028416482e3078605dc00e80528043001400d81e103e10016005800500360284013400583ea001400d804d0042013c03381dc8043001402681e70142001401280210212045c03440218036008412640258142006c00282e3160e00cc333402186260562001c02f01ca000a00cc00d00690016002800b80360192002c0050876006c00c81e8800b0014188801b000f04040588006800b02840f3802b000a008402280290836006c078816700160dfc02b80590086023c0ae801100620792005c02b000a0084014801b008a03c40058037044e035c0dd841b00920b5401e805d004a00fa024c02903d5002e00d80b10592089c16781de800b006c0d6800506fe002a010c1e70036008417183a700a200ac20d815500ce0124261801b1362029c4e34021808a00ac20d800d003a06dc09681e702ce008c02181bb0836003400d81550b6e019c02589c1088206dc010809b00c500ae00d802783ce00ea006c15b003601ac0068a93004e07dc0154027803601ac006815b149e04fc0138a2b0021009e00d815b00d600341728a2d0a56009c08e406b8036056c050803a8037028400d40218042059200fc4c7003d012e263804a8023131c0084009898e0022005c00b02c9001e263800680cf131c0e5403d807a0592032c14102a5018607a816480bf131c05b4049898e012202ec33502c9016e123816480b304140b240578aee0592016c4c70341009e2638188803700b4048807700d2006a012c1c700ea050a00dc02d062e02c4016801b004a009a00dc02d07aa006a017c11700d601b425c802e80a7027c0b24021824e0082028c3ad05c5013e2b0855f07ad01362af81d2807700ec174401f8276007a025c139087a11aa01fc0b5039100ee0028190803f0714001401d80860072008c01f0022028c17f81d08023054c01d83110142007c01f8425083e0754008404785fe225c02c828f015603ec0b24019814206ec00c403f814200ec01f8043008b2c340b2403f83ca2c940b2403b8142054c00f8103020202c40038099012e07444958937010213440848932806f21ac41580b9104500c60508030806b131c0c5403382260392018c0eb0245007e00f80a1005b00a4015c133027a04d2014c12902c9007e00f8005034d007e0128098800b) (ReplayFast.packedGroup 2 0x5801b0006000418880068003006c0aa80a103ce2424004892b000201f404b88d100060bfc00289c914aa003c228802f0706039400889c68013079c00d8155000621b4050803b037605dc02380b08007003400480350005003e002801b001d000e00d800303ce)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17281 : (runProg 6 (evenMask 217) (s17281,get4 s17281 0) p17281).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h15 h16 h22 h31 h63 h64 h78 h79 h84 h87 h90 h94 h102 h110 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u95 := (R u31 Z1572 31)
  have u32 := (R u63 (R u31 (R u15 Z1582 15) 31) 63)
  have u29 := (R u63 (R u31 (R u15 Z1588 15) 31) 63)
  have u27 := (R u63 (R u31 (R u15 Z1591 15) 31) 63)
  have u23 := (R u63 (R u31 (R u15 Z1592 15) 31) 63)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s17281 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5750 u29 29),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u90 Z1342 90),(R u113 Z2518 113),Z3582⟩,⟨⟨(R u1 Z206 1),(R Z6670 u64 64),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1784,(R u113 Z2708 113),Z3866⟩,⟨⟨Z565,(R (R Z6931 u16 16) u64 64),Z565,Z565⟩,Z2047,Z2886,(R (R Z4973 u23 23) u87 87)⟩,⟨⟨Z994,(R Z7341 u16 16),Z994,Z994⟩,(R u43 Z2251 43),(R Z3181 u64 64),(R (R Z5445 u22 22) u27 27)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6050,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1411 u95 95),(R u113 Z2552 113),Z3652⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z6738,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,Z1862,(R u102 Z2772 102),Z4116⟩,⟨⟨Z617,Z7076,Z617,Z617⟩,(R u102 Z2089 102),(R Z2971 u26 26),Z5036⟩,⟨⟨Z1042,(R Z7386 u16 16),Z1042,Z1042⟩,(R u45 Z2310 45),(R Z3311 u127 127),(R Z5494 u22 22)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6272 u16 16),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1513 u94 94) u95 95),(R u113 Z2605 113),Z3761⟩,⟨⟨(R u8 Z363 8),Z6783,(R u8 Z363 8),(R u8 Z363 8)⟩,Z1886,(R (R Z2837 u87 87) u127 127),(R (R Z4412 u23 23) u87 87)⟩,⟨⟨Z822,(R Z7172 u64 64),Z822,Z822⟩,(R Z2204 u110 110),(R u107 Z3041 107),(R (R (R Z5333 u23 23) u84 84) u87 87)⟩,⟨⟨Z1128,Z7646,Z1128,Z1128⟩,(R u109 (R u107 Z2409 107) 109),Z3375,(R (R (R Z5535 u23 23) u29 29) u87 87)⟩⟩,⟨⟨⟨(R u8 Z158 8),Z6434,(R u8 Z158 8),(R u8 Z158 8)⟩,(R (R Z1674 u94 94) u95 95),Z2659,Z3816⟩,⟨⟨(R u78 Z486 78),Z6870,(R u78 Z486 78),(R u78 Z486 78)⟩,(R (R u102 Z1990 102) u110 110),Z2868,(R (R Z4940 u27 27) u84 84)⟩,⟨⟨(R u90 Z927 90),(R Z7314 u16 16),(R u90 Z927 90),(R u90 Z927 90)⟩,(R u107 Z2233 107),Z3098,(R Z5384 u84 84)⟩,⟨⟨(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R Z7781 u64 64) u94 94),(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87)⟩,(R u49 Z2491 49),Z3489,(R (R Z5578 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5769 u32 32),(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R u90 Z1354 90) u94 94),(R u49 Z2523 49),Z3601⟩,⟨⟨(R u65 Z227 65),(R Z6708 u64 64),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u107 Z1815 107),(R u113 Z2720 113),Z3875⟩,⟨⟨(R Z590 u16 16),Z6976,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u8 Z2058 8),Z2892,(R (R Z4991 u27 27) u29 29)⟩,⟨⟨Z998,(R Z7357 u16 16),Z998,Z998⟩,(R u107 Z2271 107),(R (R Z3209 u94 94) u110 110),(R (R Z5450 u22 22) u27 27)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6118,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R (R Z1435 u26 26) u27 27) u32 32),(R u113 Z2556 113),Z3683⟩,⟨⟨(R u15 (R u8 Z309 8) 15),(R Z6764 u16 16),(R u15 (R u8 Z309 8) 15),(R u15 (R u8 Z309 8) 15)⟩,Z1873,(R u102 Z2779 102),(R Z4344 u22 22)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z7085,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,(R u109 (R u107 Z2129 107) 109),Z2984,Z5051⟩,⟨⟨(R (R Z1067 u22 22) u29 29),(R (R Z7394 u16 16) u64 64),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,(R u109 Z2320 109),(R Z3315 u127 127),(R Z5500 u22 22)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z6290 u16 16) u64 64),(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1517 u94 94),(R u113 Z2617 113),Z3765⟩,⟨⟨(R u8 Z372 8),Z6800,(R u8 Z372 8),(R u8 Z372 8)⟩,(R u109 (R u102 Z1918 102) 109),Z2841,(R Z4540 u29 29)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z7293 u16 16),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u43 Z2213 43),Z3061,(R (R (R Z5352 u27 27) u29 29) u84 84)⟩,⟨⟨Z1137,Z7673,Z1137,Z1137⟩,(R (R Z2457 u16 16) u47 47),Z3412,(R (R (R Z5539 u23 23) u29 29) u87 87)⟩⟩,⟨⟨⟨Z165,Z6454,Z165,Z165⟩,(R u113 (R u65 Z1714 65) 113),Z2675,Z3829⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z6885 u16 16),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,(R (R u102 Z1995 102) u110 110),Z2873,(R (R Z4955 u22 22) u29 29)⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R (R Z7319 u16 16) u64 64),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,(R u107 Z2237 107),Z3103,(R Z5415 u84 84)⟩,⟨⟨(R (R Z1278 u26 26) u27 27),(R (R Z7795 u64 64) u94 94),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,(R u49 Z2496 49),Z3496,(R (R Z5657 u27 27) u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5804,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1388,(R u49 Z2527 49),Z3620⟩,⟨⟨Z244,Z6716,Z244,Z244⟩,Z1833,Z2734,Z3882⟩,⟨⟨Z602,(R Z7026 u64 64),Z602,Z602⟩,(R u8 Z2068 8),(R u113 Z2928 113),(R Z5000 u27 27)⟩,⟨⟨Z1002,(R (R Z7366 u16 16) u94 94),Z1002,Z1002⟩,(R u107 Z2275 107),Z3303,(R (R Z5458 u22 22) u29 29)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6238 u16 16),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1445,(R u49 Z2576 49),Z3713⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R Z6769 u16 16),(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,Z1878,(R u63 Z2789 63),(R Z4362 u22 22)⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),(R (R Z7144 u64 64) u94 94),(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,Z2155,(R u90 Z2990 90),(R (R Z5321 u22 22) u84 84)⟩,⟨⟨(R Z1090 u87 87),Z7428,(R Z1090 u87 87),(R Z1090 u87 87)⟩,(R u109 Z2324 109),Z3319,(R (R (R Z5523 u23 23) u27 27) u87 87)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6362,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),Z2641,Z3795⟩,⟨⟨(R u1 Z411 1),Z6823,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u109 Z1931 109),Z2847,(R Z4572 u32 32)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z7301 u16 16),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u43 Z2224 43),(R Z3075 u64 64),(R (R Z5367 u29 29) u84 84)⟩,⟨⟨Z1144,(R Z7677 u64 64),Z1144,Z1144⟩,Z2478,Z3434,(R (R (R Z5546 u23 23) u32 32) u87 87)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z6490 u64 64),(R Z189 u72 72),(R Z189 u72 72)⟩,(R Z1754 u38 38),(R Z2679 u84 84),Z3847⟩,⟨⟨Z512,(R Z6917 u16 16),Z512,Z512⟩,(R Z2020 u47 47),Z2878,(R Z4962 u22 22)⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R Z7332 u16 16),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,(R u107 Z2241 107),(R u109 Z3137 109),(R (R (R Z5422 u22 22) u23 23) u87 87)⟩,⟨⟨(R u90 Z1284 90),Z7837,(R u90 Z1284 90),(R u90 Z1284 90)⟩,(R u113 Z2507 113),Z3506,(R (R Z5669 u27 27) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5869,(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1407 u95 95),(R u49 Z2532 49),Z3637⟩,⟨⟨(R u102 (R u78 Z282 78) 102),(R Z6730 u64 64),(R u102 (R u78 Z282 78) 102),(R u102 (R u78 Z282 78) 102)⟩,Z1850,(R (R Z2759 u22 22) u38 38),(R (R Z4068 u23 23) u87 87)⟩,⟨⟨Z611,(R Z7065 u16 16),Z611,Z611⟩,(R u102 Z2078 102),Z2958,(R Z5008 u29 29)⟩,⟨⟨Z1006,(R (R Z7382 u16 16) u64 64),Z1006,Z1006⟩,Z2294,Z3307,(R (R Z5462 u22 22) u29 29)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6248 u16 16),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u90 Z1452 90),(R u49 Z2588 49),Z3756⟩,⟨⟨(R u8 Z356 8),(R Z6775 u16 16),(R u8 Z356 8),(R u8 Z356 8)⟩,Z1882,Z2819,(R (R Z4388 u23 23) u87 87)⟩,⟨⟨(R (R (R u15 Z746 15) u16 16) u47 47),Z7161,(R (R (R u15 Z746 15) u16 16) u47 47),(R (R (R u15 Z746 15) u16 16) u47 47)⟩,Z2178,(R u63 (R u43 Z3005 43) 63),(R (R (R (R Z5328 u23 23) u27 27) u84 84) u87 87)⟩,⟨⟨Z1122,Z7506,Z1122,Z1122⟩,(R (R u109 Z2328 109) u110 110),Z3328,(R (R (R Z5529 u23 23) u27 27) u87 87)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6414 u94 94),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1670,Z2648,Z3810⟩,⟨⟨Z463,(R Z6850 u94 94),Z463,Z463⟩,(R u102 Z1981 102),Z2856,Z4616⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R (R Z7306 u16 16) u64 64),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,(R u107 Z2228 107),Z3087,(R (R Z5377 u32 32) u84 84)⟩,⟨⟨Z1201,(R Z7687 u64 64),Z1201,Z1201⟩,(R Z2483 u110 110),Z3463,(R (R Z5569 u23 23) u87 87)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),(R Z6566 u64 64),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,(R u102 Z1769 102),(R u49 Z2686 49),Z3860⟩,⟨⟨(R u107 Z548 107),(R (R Z6923 u16 16) u94 94),(R u107 Z548 107),(R u107 Z548 107)⟩,Z2041,Z2882,(R (R (R Z4968 u23 23) u29 29) u87 87)⟩,⟨⟨Z990,(R Z7337 u16 16),Z990,Z990⟩,(R u43 Z2247 43),(R u109 Z3151 109),(R (R (R Z5427 u22 22) u23 23) u87 87)⟩,⟨Z1306,(R u113 Z2513 113),Z3525,(R Z5719 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5756 u32 32),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u90 Z1347 90),(R u113 Z2519 113),Z3583⟩,⟨⟨(R u65 Z221 65),Z6674,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u43 Z1789 43),(R u113 Z2714 113),Z3868⟩,⟨⟨Z579,Z6936,Z579,Z579⟩,Z2048,Z2887,(R (R Z4975 u23 23) u87 87)⟩,⟨⟨Z995,(R (R Z7342 u16 16) u64 64),Z995,Z995⟩,(R u43 Z2252 43),Z3195,(R (R Z5447 u22 22) u27 27)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6078,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1413,(R u113 Z2553 113),Z3654⟩,⟨⟨Z300,Z6742,Z300,Z300⟩,Z1863,(R u102 Z2774 102),(R (R (R Z4314 u22 22) u23 23) u87 87)⟩,⟨⟨Z618,Z7077,Z618,Z618⟩,Z2092,(R Z2972 u26 26),Z5039⟩,⟨⟨(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R Z7387 u16 16) u64 64),(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,(R u45 Z2311 45),(R Z3312 u127 127),(R Z5496 u22 22)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6274 u16 16),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1514 u94 94) u95 95),(R u113 Z2612 113),Z3762⟩,⟨⟨(R u8 Z365 8),Z6787,(R u8 Z365 8),(R u8 Z365 8)⟩,Z1887,(R (R Z2838 u87 87) u127 127),(R Z4506 u27 27)⟩,⟨⟨(R (R Z828 u72 72) u79 79),(R Z7174 u16 16),(R (R Z828 u72 72) u79 79),(R (R Z828 u72 72) u79 79)⟩,Z2205,(R u107 Z3045 107),(R (R (R Z5334 u23 23) u84 84) u87 87)⟩,⟨⟨Z1131,(R Z7654 u94 94),Z1131,Z1131⟩,(R u109 (R u107 Z2419 107) 109),Z3378,(R (R (R Z5536 u23 23) u29 29) u87 87)⟩⟩,⟨⟨⟨(R u8 Z159 8),Z6438,(R u8 Z159 8),(R u8 Z159 8)⟩,(R Z1677 u94 94),Z2660,Z3817⟩,⟨⟨(R u90 Z488 90),Z6871,(R u90 Z488 90),(R u90 Z488 90)⟩,(R (R u102 Z1991 102) u110 110),Z2870,(R Z4946 u84 84)⟩,⟨⟨(R Z932 u84 84),(R Z7315 u16 16),(R Z932 u84 84),(R Z932 u84 84)⟩,(R u107 Z2234 107),Z3100,(R Z5387 u84 84)⟩,⟨⟨(R (R (R Z1252 u72 72) u84 84) u87 87),(R (R Z7786 u64 64) u94 94),(R (R (R Z1252 u72 72) u84 84) u87 87),(R (R (R Z1252 u72 72) u84 84) u87 87)⟩,(R u49 Z2492 49),Z3491,(R (R Z5582 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5770 u32 32),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R u90 Z1355 90) u94 94),(R u49 Z2524 49),Z3602⟩,⟨⟨(R u65 Z232 65),(R Z6710 u64 64),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u107 Z1818 107),(R u113 Z2725 113),Z3878⟩,⟨⟨Z593,(R Z6981 u64 64),Z593,Z593⟩,(R u8 Z2059 8),Z2893,(R (R Z4992 u27 27) u32 32)⟩,⟨⟨Z999,(R Z7358 u16 16),Z999,Z999⟩,(R u107 Z2272 107),(R (R Z3210 u94 94) u110 110),(R (R Z5451 u22 22) u27 27)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6146,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u90 Z1440 90),(R u113 Z2557 113),Z3684⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R Z6765 u16 16),(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,Z1875,(R u102 Z2780 102),(R Z4346 u22 22)⟩,⟨⟨(R u109 Z664 109),Z7112,(R u109 Z664 109),(R u109 Z664 109)⟩,(R u109 (R u107 Z2139 107) 109),(R u90 Z2985 90),Z5054⟩,⟨⟨Z1076,(R (R Z7396 u16 16) u64 64),Z1076,Z1076⟩,(R u109 Z2321 109),Z3316,(R Z5501 u22 22)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6292 u16 16) u64 64),(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29) u32 32),Z2628,Z3771⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z6812,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,(R u109 (R u102 Z1924 102) 109),Z2843,(R Z4548 u29 29)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z7295 u16 16),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u43 Z2214 43),Z3067,(R (R (R Z5353 u27 27) u32 32) u84 84)⟩,⟨⟨Z1140,Z7674,Z1140,Z1140⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3417,(R (R (R Z5540 u23 23) u29 29) u87 87)⟩⟩,⟨⟨⟨Z176,Z6470,Z176,Z176⟩,(R u113 (R u65 Z1720 65) 113),(R Z2676 u84 84),Z3830⟩,⟨⟨(R u78 Z498 78),Z6889,(R u78 Z498 78),(R u78 Z498 78)⟩,Z1996,Z2875,(R Z4957 u22 22)⟩,⟨⟨(R Z959 u23 23),(R Z7320 u16 16),(R Z959 u23 23),(R Z959 u23 23)⟩,(R u107 Z2238 107),Z3104,(R (R (R (R Z5419 u22 22) u23 23) u27 27) u87 87)⟩,⟨⟨(R (R Z1279 u26 26) u29 29),(R (R Z7796 u64 64) u94 94),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,(R u49 Z2499 49),Z3498,(R (R Z5658 u27 27) u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5814,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1394,(R u49 Z2528 49),Z3632⟩,⟨⟨Z247,Z6719,Z247,Z247⟩,Z1837,Z2745,Z3883⟩,⟨⟨Z603,(R Z7053 u16 16),Z603,Z603⟩,(R u8 Z2069 8),Z2942,(R Z5003 u29 29)⟩,⟨⟨Z1003,(R (R Z7367 u16 16) u94 94),Z1003,Z1003⟩,(R u107 Z2276 107),Z3304,(R (R Z5459 u22 22) u29 29)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6240 u16 16),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1446,(R u49 Z2578 49),Z3716⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R (R Z6770 u16 16) u94 94),(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,Z1879,(R u63 Z2795 63),(R (R (R Z4376 u23 23) u27 27) u87 87)⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),Z7158,(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,Z2175,(R u90 Z2991 90),(R (R Z5323 u22 22) u84 84)⟩,⟨⟨(R Z1091 u87 87),Z7447,(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R u109 Z2325 109),Z3322,(R (R (R Z5526 u23 23) u27 27) u87 87)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6402,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R (R Z1545 u14 14) u22 22) u26 26) u32 32),Z2645,Z3797⟩,⟨⟨(R u1 Z414 1),(R Z6828 u64 64),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u102 Z1970 102),Z2850,(R Z4576 u32 32)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z7302 u16 16),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R (R u43 Z2225 43) u47 47),(R Z3077 u64 64),(R (R Z5370 u29 29) u84 84)⟩,⟨⟨(R Z1145 u94 94),Z7678,(R Z1145 u94 94),(R Z1145 u94 94)⟩,Z2480,Z3437,(R (R (R Z5547 u23 23) u32 32) u87 87)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z6550,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,Z1755,(R Z2680 u84 84),Z3848⟩,⟨⟨(R u43 (R u15 Z519 15) 43),(R Z6918 u16 16),(R u43 (R u15 Z519 15) 43),(R u43 (R u15 Z519 15) 43)⟩,(R Z2021 u47 47),Z2879,(R Z4963 u22 22)⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R Z7333 u16 16),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,(R u43 Z2243 43),(R u109 Z3139 109),(R (R (R Z5424 u22 22) u23 23) u87 87)⟩,⟨⟨(R u90 Z1287 90),(R Z7839 u64 64),(R u90 Z1287 90),(R u90 Z1287 90)⟩,(R u113 Z2509 113),Z3517,(R Z5691 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5978,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1408 u95 95),(R u113 Z2549 113),Z3639⟩,⟨⟨(R u102 Z283 102),(R Z6732 u16 16),(R u102 Z283 102),(R u102 Z283 102)⟩,Z1853,(R (R Z2760 u22 22) u38 38),(R Z4084 u32 32)⟩,⟨⟨Z612,(R (R Z7067 u16 16) u64 64),Z612,Z612⟩,Z2081,Z2963,(R Z5017 u32 32)⟩,⟨⟨Z1007,(R Z7383 u16 16),Z1007,Z1007⟩,(R u45 Z2299 45),Z3308,(R Z5475 u22 22)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6254 u16 16),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u90 Z1455 90),(R u113 Z2602 113),Z3758⟩,⟨⟨(R u8 Z357 8),(R Z6776 u16 16),(R u8 Z357 8),(R u8 Z357 8)⟩,Z1883,(R Z2834 u127 127),(R (R Z4396 u23 23) u87 87)⟩,⟨⟨(R u78 Z815 78),(R Z7162 u64 64),(R u78 Z815 78),(R u78 Z815 78)⟩,Z2201,(R u107 Z3028 107),(R (R (R (R Z5329 u23 23) u29 29) u84 84) u87 87)⟩,⟨⟨Z1124,Z7525,Z1124,Z1124⟩,(R u45 Z2330 45),Z3339,(R (R (R Z5530 u23 23) u27 27) u87 87)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6422,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1671,Z2650,Z3811⟩,⟨⟨Z474,(R (R Z6855 u64 64) u94 94),Z474,Z474⟩,(R u102 Z1982 102),Z2859,Z4682⟩,⟨⟨(R Z906 u22 22),(R Z7308 u16 16),(R Z906 u22 22),(R Z906 u22 22)⟩,(R u107 Z2229 107),Z3089,(R (R Z5378 u32 32) u84 84)⟩,⟨⟨(R u8 Z1220 8),(R (R Z7704 u64 64) u94 94),(R u8 Z1220 8),(R u8 Z1220 8)⟩,(R Z2484 u110 110),Z3464,(R (R Z5573 u23 23) u87 87)⟩⟩,⟨⟨⟨Z194,(R (R Z6597 u64 64) u94 94),Z194,Z194⟩,(R u102 Z1770 102),(R u49 Z2687 49),Z3861⟩,⟨⟨(R u107 Z554 107),(R Z6926 u16 16),(R u107 Z554 107),(R u107 Z554 107)⟩,Z2043,Z2883,(R (R (R Z4969 u23 23) u32 32) u87 87)⟩,⟨⟨Z991,(R Z7338 u16 16),Z991,Z991⟩,(R u43 Z2248 43),Z3158,(R (R (R Z5428 u22 22) u23 23) u87 87)⟩,⟨(R u90 Z1335 90),(R u113 Z2515 113),Z3553,(R Z5721 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5757 u32 32),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u90 Z1348 90),(R u113 Z2521 113),Z3585⟩,⟨⟨(R u65 Z225 65),Z6694,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u43 Z1792 43),(R u113 Z2718 113),Z3873⟩,⟨⟨(R Z587 u16 16),Z6940,(R Z587 u16 16),(R Z587 u16 16)⟩,Z2049,Z2889,(R (R Z4976 u23 23) u87 87)⟩,⟨⟨Z996,(R (R Z7353 u16 16) u94 94),Z996,Z996⟩,(R u107 Z2269 107),(R (R Z3207 u94 94) u110 110),(R (R Z5448 u22 22) u27 27)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6098 u64 64),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1433,(R u113 Z2554 113),Z3656⟩,⟨⟨(R u15 (R u8 Z302 8) 15),(R Z6747 u64 64),(R u15 (R u8 Z302 8) 15),(R u15 (R u8 Z302 8) 15)⟩,Z1866,Z2775,(R (R Z4321 u22 22) u27 27)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z7078,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,(R Z2100 u72 72),Z2975,Z5043⟩,⟨⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R Z7391 u16 16) u64 64),(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,(R (R u45 Z2312 45) u47 47),(R Z3313 u127 127),(R Z5497 u22 22)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6276 u16 16),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1515 u94 94) u95 95),(R u113 Z2614 113),Z3763⟩,⟨⟨(R u8 Z366 8),Z6788,(R u8 Z366 8),(R u8 Z366 8)⟩,Z1888,(R (R Z2839 u87 87) u127 127),(R Z4508 u27 27)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z7176 u16 16),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z2206 u110 110),(R Z3047 u127 127),(R (R (R Z5336 u23 23) u84 84) u87 87)⟩,⟨⟨Z1133,(R (R Z7659 u64 64) u94 94),Z1133,Z1133⟩,Z2435,Z3380,(R (R (R Z5537 u23 23) u29 29) u87 87)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z6442,(R u8 Z160 8),(R u8 Z160 8)⟩,(R u49 (R u1 Z1688 1) 49),Z2662,Z3818⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z6872,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,(R (R u102 Z1993 102) u110 110),Z2871,(R (R (R Z4952 u22 22) u23 23) u87 87)⟩,⟨⟨Z936,(R Z7316 u16 16),Z936,Z936⟩,(R u107 Z2235 107),Z3101,(R Z5399 u84 84)⟩,⟨⟨(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R Z7790 u64 64) u94 94),(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,(R u49 Z2494 49),Z3493,(R (R (R Z5653 u27 27) u29 29) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5775 u32 32),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R u90 Z1356 90) u94 94),(R u49 Z2525 49),Z3603⟩,⟨⟨(R u65 Z237 65),Z6713,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u107 Z1819 107),(R u113 Z2726 113),Z3880⟩,⟨⟨Z596,Z6996,Z596,Z596⟩,Z2066,(R u49 Z2902 49),(R Z4996 u27 27)⟩,⟨⟨Z1000,(R (R Z7361 u16 16) u64 64),Z1000,Z1000⟩,(R u107 Z2273 107),(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R Z5452 u22 22) u27 27)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6160,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u90 Z1442 90),(R u113 Z2558 113),Z3688⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R Z6766 u16 16),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,Z1876,Z2782,(R Z4350 u22 22)⟩,⟨⟨(R u78 Z699 78),(R Z7117 u64 64),(R u78 Z699 78),(R u78 Z699 78)⟩,(R u109 (R u107 Z2140 107) 109),(R u90 Z2987 90),(R (R (R (R Z5313 u22 22) u23 23) u84 84) u87 87)⟩,⟨⟨Z1077,(R (R Z7397 u16 16) u64 64),Z1077,Z1077⟩,(R u109 Z2322 109),Z3317,(R (R (R (R Z5521 u23 23) u27 27) u29 29) u87 87)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6298,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R (R (R Z1541 u22 22) u26 26) u29 29) u32 32),Z2633,Z3793⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z6819,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,(R u109 (R u102 Z1925 102) 109),Z2844,(R Z4556 u32 32)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7297 u16 16),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u43 Z2222 43),(R Z3073 u64 64),(R (R Z5361 u27 27) u84 84)⟩,⟨⟨(R Z1142 u94 94),Z7675,(R Z1142 u94 94),(R Z1142 u94 94)⟩,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3418,(R (R (R Z5542 u23 23) u32 32) u87 87)⟩⟩,⟨⟨⟨Z182,Z6472,Z182,Z182⟩,(R u113 (R u65 Z1723 65) 113),(R Z2677 u84 84),Z3842⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z6895,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,(R Z2017 u47 47),Z2876,(R Z4960 u22 22)⟩,⟨⟨(R Z960 u27 27),(R Z7326 u16 16),(R Z960 u27 27),(R Z960 u27 27)⟩,(R u107 Z2239 107),Z3105,(R (R (R (R Z5420 u22 22) u23 23) u29 29) u87 87)⟩,⟨⟨(R u90 Z1281 90),Z7833,(R u90 Z1281 90),(R u90 Z1281 90)⟩,(R u49 Z2505 49),Z3500,(R (R Z5660 u27 27) u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5850,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1395,(R u49 Z2529 49),Z3633⟩,⟨⟨(R (R (R Z272 u14 14) u22 22) u38 38),Z6721,(R (R (R Z272 u14 14) u22 22) u38 38),(R (R (R Z272 u14 14) u22 22) u38 38)⟩,Z1840,(R Z2756 u22 22),Z3884⟩,⟨⟨Z605,(R Z7056 u16 16),Z605,Z605⟩,(R u102 Z2076 102),Z2946,(R Z5005 u29 29)⟩,⟨⟨Z1004,(R (R (R Z7369 u16 16) u64 64) u94 94),Z1004,Z1004⟩,(R u107 Z2277 107),Z3305,(R (R Z5460 u22 22) u29 29)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6242 u16 16),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1449,(R u49 Z2579 49),Z3719⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R Z6773 u16 16),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,Z1880,(R Z2810 u23 23),(R (R (R Z4377 u23 23) u29 29) u87 87)⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),Z7159,(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,Z2176,Z2993,(R (R Z5324 u22 22) u84 84)⟩,⟨⟨Z1093,(R (R Z7460 u64 64) u94 94),Z1093,Z1093⟩,(R u109 Z2326 109),Z3324,(R (R (R Z5527 u23 23) u27 27) u87 87)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6406,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1668,Z2646,Z3799⟩,⟨⟨Z455,Z6833,Z455,Z455⟩,(R u102 Z1975 102),Z2852,(R Z4584 u32 32)⟩,⟨⟨Z883,(R Z7303 u16 16),Z883,Z883⟩,(R u107 Z2226 107),(R Z3078 u64 64),(R (R Z5371 u29 29) u84 84)⟩,⟨⟨(R Z1146 u94 94),Z7679,(R Z1146 u94 94),(R Z1146 u94 94)⟩,Z2481,Z3439,(R (R (R Z5548 u23 23) u32 32) u87 87)⟩⟩,⟨⟨⟨(R Z191 u84 84),Z6554,(R Z191 u84 84),(R Z191 u84 84)⟩,(R Z1756 u38 38),Z2681,Z3854⟩,⟨⟨(R u107 Z542 107),(R Z6920 u16 16),(R u107 Z542 107),(R u107 Z542 107)⟩,Z2032,Z2880,(R Z4964 u22 22)⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R Z7334 u16 16) u94 94),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,(R u43 Z2245 43),(R u109 Z3141 109),(R (R (R Z5425 u22 22) u23 23) u87 87)⟩,⟨⟨Z1292,Z7843,Z1292,Z1292⟩,(R u113 Z2510 113),Z3521,(R (R Z5715 u29 29) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z6006,(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1409 u95 95),(R u113 Z2550 113),Z3641⟩,⟨⟨(R u78 Z290 78),Z6733,(R u78 Z290 78),(R u78 Z290 78)⟩,Z1856,(R u102 Z2770 102),Z4100⟩,⟨⟨Z614,Z7068,Z614,Z614⟩,(R u102 Z2086 102),(R Z2968 u26 26),(R Z5018 u32 32)⟩,⟨⟨Z1008,(R Z7384 u16 16),Z1008,Z1008⟩,(R u45 Z2301 45),Z3309,(R Z5476 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6256 u16 16),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1464 u84 84),(R u113 Z2603 113),Z3759⟩,⟨⟨(R u8 Z359 8),(R Z6777 u16 16),(R u8 Z359 8),(R u8 Z359 8)⟩,Z1884,(R (R Z2835 u87 87) u127 127),(R (R Z4404 u23 23) u87 87)⟩,⟨⟨(R u78 Z816 78),Z7164,(R u78 Z816 78),(R u78 Z816 78)⟩,(R Z2202 u110 110),(R u107 Z3033 107),(R (R (R (R Z5330 u23 23) u32 32) u84 84) u87 87)⟩,⟨⟨Z1125,(R (R Z7538 u64 64) u94 94),Z1125,Z1125⟩,(R u45 Z2332 45),Z3357,(R (R (R (R Z5532 u23 23) u29 29) u32 32) u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6426,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1672 u94 94) u95 95),Z2651,Z3813⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z6863,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,(R u102 Z1985 102),(R Z2866 u64 64),Z4696⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z7310 u16 16),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,(R u107 Z2230 107),Z3095,(R (R Z5379 u32 32) u84 84)⟩,⟨⟨Z1242,(R (R Z7740 u64 64) u94 94),Z1242,Z1242⟩,(R Z2485 u110 110),Z3467,(R (R Z5574 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z6598 u64 64) u94 94),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u102 Z1774 102),(R u49 Z2688 49),Z3862⟩,⟨⟨(R u107 Z558 107),(R Z6928 u16 16),(R u107 Z558 107),(R u107 Z558 107)⟩,Z2044,Z2884,(R (R Z4970 u23 23) u87 87)⟩,⟨⟨Z992,(R Z7339 u16 16),Z992,Z992⟩,(R u43 Z2249 43),Z3176,(R (R (R Z5429 u22 22) u23 23) u87 87)⟩,⟨(R u90 Z1336 90),(R u113 Z2516 113),Z3557,(R Z5723 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5768 u32 32),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u90 Z1353 90),Z2522,Z3598⟩,⟨⟨(R u65 Z226 65),(R Z6698 u64 64),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1807,(R u113 Z2719 113),Z3874⟩,⟨⟨(R Z588 u16 16),Z6949,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u8 Z2056 8),Z2890,(R (R Z4977 u23 23) u87 87)⟩,⟨⟨Z997,(R Z7356 u16 16),Z997,Z997⟩,(R u107 Z2270 107),(R (R Z3208 u94 94) u110 110),(R (R Z5449 u22 22) u27 27)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6108 u16 16),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R (R Z1434 u26 26) u27 27) u32 32),(R u113 Z2555 113),Z3680⟩,⟨⟨(R u15 (R u8 Z305 8) 15),Z6758,(R u15 (R u8 Z305 8) 15),(R u15 (R u8 Z305 8) 15)⟩,Z1870,(R u102 Z2776 102),(R (R Z4328 u22 22) u29 29)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z7079,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,(R u45 (R u43 Z2103 43) 45),(R u90 Z2976 90),Z5045⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R Z7392 u16 16),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,(R u109 Z2319 109),(R Z3314 u127 127),(R Z5499 u22 22)⟩⟩,⟨⟨⟨Z88,(R Z6284 u16 16),Z88,Z88⟩,(R (R Z1516 u94 94) u95 95),(R u113 Z2616 113),Z3764⟩,⟨⟨(R u8 Z369 8),Z6796,(R u8 Z369 8),(R u8 Z369 8)⟩,Z1889,Z2840,(R Z4532 u29 29)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7264 u64 64) u94 94),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u43 Z2212 43),Z3052,(R (R (R Z5338 u23 23) u84 84) u87 87)⟩,⟨⟨Z1134,Z7667,Z1134,Z1134⟩,(R (R Z2456 u47 47) u64 64),Z3399,(R (R (R Z5538 u23 23) u29 29) u87 87)⟩⟩,⟨⟨⟨Z161,(R Z6446 u64 64),Z161,Z161⟩,(R u49 (R u1 Z1694 1) 49),Z2671,Z3823⟩,⟨⟨(R u78 Z496 78),(R Z6873 u64 64),(R u78 Z496 78),(R u78 Z496 78)⟩,(R (R u102 Z1994 102) u110 110),Z2872,(R (R Z4954 u22 22) u27 27)⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R Z7317 u16 16),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,(R u107 Z2236 107),Z3102,(R Z5405 u84 84)⟩,⟨⟨(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R Z7793 u64 64) u94 94),(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R (R Z1276 u26 26) u27 27) u29 29)⟩,(R u49 Z2495 49),Z3495,(R (R Z5654 u27 27) u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5779 u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R u90 Z1359 90) u94 94),(R u49 Z2526 49),Z3613⟩,⟨⟨(R u65 Z239 65),(R Z6715 u16 16),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u107 Z1827 107),Z2731,Z3881⟩,⟨⟨Z599,(R (R Z7008 u64 64) u94 94),Z599,Z599⟩,(R u8 Z2067 8),(R u113 Z2921 113),(R Z4997 u27 27)⟩,⟨⟨Z1001,(R (R Z7364 u16 16) u94 94),Z1001,Z1001⟩,(R u107 Z2274 107),Z3301,(R (R Z5455 u22 22) u29 29)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6182,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u90 Z1443 90),Z2575,Z3708⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z6767 u16 16),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,Z1877,Z2787,(R Z4356 u22 22)⟩,⟨⟨(R u78 Z708 78),Z7132,(R u78 Z708 78),(R u78 Z708 78)⟩,(R u109 (R u107 Z2141 107) 109),(R u90 Z2988 90),(R (R (R Z5317 u22 22) u32 32) u84 84)⟩,⟨⟨(R Z1089 u87 87),Z7405,(R Z1089 u87 87),(R Z1089 u87 87)⟩,(R u109 Z2323 109),Z3318,(R (R (R (R Z5522 u23 23) u27 27) u32 32) u87 87)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6350,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R (R (R Z1542 u14 14) u26 26) u29 29) u32 32),Z2639,Z3794⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z6820 u94 94),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,(R u109 Z1930 109),Z2846,(R Z4568 u32 32)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7298 u16 16) u94 94),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u43 Z2223 43),(R Z3074 u64 64),(R (R Z5364 u29 29) u84 84)⟩,⟨⟨(R Z1143 u94 94),Z7676,(R Z1143 u94 94),(R Z1143 u94 94)⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3433,(R (R (R Z5544 u23 23) u32 32) u87 87)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z6478,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,Z1731,(R Z2678 u84 84),Z3845⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z6900 u64 64),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,(R Z2018 u47 47),Z2877,(R Z4961 u22 22)⟩,⟨⟨Z982,(R (R Z7331 u16 16) u64 64),Z982,Z982⟩,(R u107 Z2240 107),(R u63 (R u45 Z3108 45) 63),(R (R (R (R Z5421 u22 22) u23 23) u32 32) u87 87)⟩,⟨⟨(R u90 Z1283 90),Z7834,(R u90 Z1283 90),(R u90 Z1283 90)⟩,(R u113 Z2506 113),Z3501,(R (R Z5661 u27 27) u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5858,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1401,(R u49 Z2530 49),Z3635⟩,⟨⟨(R u78 Z281 78),Z6725,(R u78 Z281 78),(R u78 Z281 78)⟩,Z1849,(R (R Z2757 u22 22) u38 38),(R Z4062 u22 22)⟩,⟨⟨Z608,(R Z7062 u16 16),Z608,Z608⟩,(R u102 Z2077 102),Z2952,(R Z5006 u29 29)⟩,⟨⟨Z1005,(R Z7377 u16 16),Z1005,Z1005⟩,(R u107 Z2278 107),Z3306,(R (R Z5461 u22 22) u29 29)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6246 u16 16),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u90 Z1451 90),(R u49 Z2587 49),Z3733⟩,⟨⟨(R u8 Z354 8),(R Z6774 u16 16),(R u8 Z354 8),(R u8 Z354 8)⟩,Z1881,Z2816,(R (R (R Z4380 u23 23) u29 29) u87 87)⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),Z7160,(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,Z2177,Z2999,(R (R Z5325 u22 22) u84 84)⟩,⟨⟨(R Z1094 u87 87),Z7474,(R Z1094 u87 87),(R Z1094 u87 87)⟩,(R u109 Z2327 109),Z3326,(R (R (R Z5528 u23 23) u27 27) u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6410,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1669,Z2647,Z3800⟩,⟨⟨Z459,Z6842,Z459,Z459⟩,(R u102 Z1976 102),Z2853,Z4610⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R Z7304 u16 16),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,(R u107 Z2227 107),Z3083,(R (R Z5376 u32 32) u84 84)⟩,⟨⟨(R Z1147 u94 94),Z7682,(R Z1147 u94 94),(R Z1147 u94 94)⟩,(R Z2482 u110 110),Z3460,(R (R (R Z5549 u23 23) u32 32) u87 87)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z6562,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,(R u102 Z1768 102),(R u49 Z2682 49),Z3859⟩,⟨⟨(R u107 Z547 107),(R Z6922 u16 16),(R u107 Z547 107),(R u107 Z547 107)⟩,Z2035,Z2881,(R (R (R Z4967 u23 23) u27 27) u87 87)⟩,⟨⟨(R Z988 u87 87),(R Z7336 u16 16),(R Z988 u87 87),(R Z988 u87 87)⟩,(R u43 Z2246 43),(R u109 Z3150 109),(R (R (R Z5426 u22 22) u23 23) u87 87)⟩,⟨Z1293,(R u113 Z2511 113),Z3524,(R Z5718 u29 29)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6026 u64 64),Z35,Z35⟩,Z1410,(R u113 Z2551 113),Z3644⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z6736,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,Z1859,Z2771,Z4108⟩,⟨⟨Z616,Z7072,Z616,Z616⟩,(R u102 Z2087 102),(R Z2970 u26 26),Z5023⟩,⟨⟨Z1009,(R Z7385 u16 16),Z1009,Z1009⟩,(R u45 Z2306 45),Z3310,(R Z5491 u22 22)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6270 u16 16),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1509,(R u113 Z2604 113),Z3760⟩,⟨⟨(R u8 Z360 8),(R (R Z6778 u16 16) u64 64),(R u8 Z360 8),(R u8 Z360 8)⟩,Z1885,(R Z2836 u87 87),(R (R Z4408 u23 23) u87 87)⟩,⟨⟨(R u78 Z819 78),(R Z7171 u64 64),(R u78 Z819 78),(R u78 Z819 78)⟩,(R Z2203 u110 110),(R u107 Z3035 107),(R (R (R Z5331 u23 23) u84 84) u87 87)⟩,⟨⟨Z1127,(R (R Z7604 u64 64) u94 94),Z1127,Z1127⟩,(R u45 Z2335 45),Z3372,(R (R (R Z5533 u23 23) u29 29) u87 87)⟩⟩,⟨⟨⟨Z141,Z6430,Z141,Z141⟩,(R (R Z1673 u94 94) u95 95),Z2652,Z3814⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z6869,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,(R u102 Z1988 102),Z2867,(R (R (R Z4938 u23 23) u84 84) u87 87)⟩,⟨⟨(R u90 Z926 90),(R Z7313 u16 16),(R u90 Z926 90),(R u90 Z926 90)⟩,(R u107 Z2232 107),Z3096,(R (R Z5380 u32 32) u84 84)⟩,⟨⟨(R (R (R Z1248 u72 72) u84 84) u87 87),Z7754,(R (R (R Z1248 u72 72) u84 84) u87 87),(R (R (R Z1248 u72 72) u84 84) u87 87)⟩,(R u49 Z2490 49),Z3488,(R (R Z5575 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z6600 u64 64) u94 94),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1781,(R u49 Z2694 49),Z3863⟩,⟨⟨(R Z559 u79 79),(R Z6930 u16 16),(R Z559 u79 79),(R Z559 u79 79)⟩,Z2046,Z2885,(R (R Z4972 u23 23) u87 87)⟩,⟨⟨Z993,(R Z7340 u16 16),Z993,Z993⟩,(R u43 Z2250 43),(R Z3179 u64 64),(R (R (R Z5443 u22 22) u27 27) u29 29)⟩,⟨(R u90 Z1341 90),(R u113 Z2517 113),Z3560,(R Z5732 u29 29)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17281 ok17281)
