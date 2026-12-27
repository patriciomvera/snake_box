import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s33226 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342703) (lf 57349) (lf 57349)) (node (lf 92919941079177) (lf 900812289551695912) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455614661) (lf 738665109706276872) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080992019110461608) (lf 140749837828144) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 110512261243017) (lf 954870335600754742) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040468647) (lf 113262180548666) (lf 16040468647) (lf 16040468647)) (node (lf 62128917192783) (lf 1153011674090078222) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312604388730732592) (lf 1062953972912341052) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1187977) (lf 8264898028930557345808) (lf 1187977) (lf 1187977)) (node (lf 7852154901) (lf 131956428636256) (lf 7852154901) (lf 7852154901)) (node (lf 2023647) (lf 1153012775078117412) (lf 2023647) (lf 2023647)) (lf 140754267570412)) (node (node (lf 86441664369572064459407374) (lf 864774699392434200) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575607) (lf 1004417077522071594) (lf 12953575607) (lf 12953575607)) (node (lf 1990891) (lf 8560081975002093977638) (lf 1990891) (lf 1990891)) (lf 3178801))) (node (node (node (lf 1597579) (lf 3277179) (lf 1597579) (lf 1597579)) (node (lf 128105521160329) (lf 116559507521576) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262142083443769540) (lf 765686707470549000) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15772246187) (lf 8781587024572645507120) (lf 15772246187) (lf 15772246187))) (node (node (lf 11611021451) (lf 927848738507571264) (lf 11611021451) (lf 11611021451)) (node (lf 1071953479747289230) (lf 1080969471202000960) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 123709085573321) (lf 801730896981164052) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507057660081) (lf 1099008059235991612) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5704425491) (lf 7379562399781945344016) (lf 5704425491) (lf 5704425491)) (node (lf 135802505339063) (lf 140752454746120) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101272277) (lf 8560081973902582349860) (lf 15101272277) (lf 15101272277)) (lf 3293443)) (node (node (lf 319523) (lf 7379454321087469649950) (lf 319523) (lf 319523)) (node (lf 12953575601) (lf 1062972119417978928) (lf 12953575601) (lf 12953575601)) (node (lf 16443580645) (lf 8781695105466144456742) (lf 16443580645) (lf 16443580645)) (lf 3227973))) (node (node (node (lf 1105927) (lf 10939924496) (lf 1105927) (lf 1105927)) (node (lf 12550758539) (lf 1008900880974053420) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114947140) (lf 101164197052424) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057823917) (lf 936846584397135922) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9961593097067773902854) (lf 1597516) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11216124835161333661736) (lf 1008916274136842312) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1745107) (lf 936845484885409812) (lf 1745107) (lf 1745107)) (node (lf 9224480056519836713138) (lf 8781713142954398154832) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671546515) (lf 1080943082922934288) (lf 10671546515) (lf 10671546515)) (node (lf 864792845495894168) (lf 1004396186398179364) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 137453853360330) (lf 140749837729828) (lf 137453853360330) (lf 137453853360330)) (lf 3522833)) (node (node (lf 1026915284114751620) (lf 7379562407478526738462) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681079912863791333380) (lf 116011630624828) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 1062950678538584106) (lf 16040927463) (lf 16040927463)) (lf 3293521))) (node (node (node (lf 13745036271621) (lf 1080971123556745246) (lf 13745036271621) (lf 13745036271621)) (node (lf 11879686315) (lf 12214435894) (lf 11879686315) (lf 11879686315)) (node (lf 131405666967695) (lf 7674701293364533772296) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943823) (lf 1044939579503476798) (lf 16040943823) (lf 16040943823))) (node (node (lf 44531361898505) (lf 684626316250775568) (lf 44531361898505) (lf 44531361898505)) (node (lf 8855301943827363070096) (lf 14227767372) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 729111) (lf 129749620326420) (lf 729111) (lf 729111)) (lf 1693419988264583272)) (node (node (lf 12416393353) (lf 8264852997332330070040) (lf 12416393353) (lf 12416393353)) (node (lf 138001260109995) (lf 950352991003951142) (lf 138001260109995) (lf 138001260109995)) (node (lf 17248821465) (lf 8707800041680603316260) (lf 17248821465) (lf 17248821465)) (lf 3309861)) (node (node (lf 8486322021408760414342) (lf 1008893186003435550) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503794375) (lf 1062965524495695952) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642281) (lf 8781587021274110623786) (lf 66528037642281) (lf 66528037642281)) (lf 3195235)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506545) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101716168335497) (lf 900812292504485928) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912455614601) (lf 8707601867903835865096) (lf 114912455614601) (lf 114912455614601)) (node (lf 1080992018976014504) (lf 1044931877553012784) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 7379454317793297612932) (lf 13087719478) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12819194023) (lf 123157785346106) (lf 12819194023) (lf 12819194023)) (node (lf 62127843418185) (lf 828759097989267470) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192107185) (lf 1062957271447273532) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1712273) (lf 7379472327789397770256) (lf 1712273) (lf 1712273)) (node (lf 7852040213) (lf 950349690455752712) (lf 7852040213) (lf 7852040213)) (node (lf 2023575) (lf 765702100633337892) (lf 2023575) (lf 2023575)) (lf 17181868268)) (node (node (lf 1302681) (lf 109961363914776) (lf 1302681) (lf 1302681)) (node (lf 12819292319) (lf 1098994318964588586) (lf 12819292319) (lf 12819292319)) (node (lf 8929278100447367282850) (lf 1044936279760633894) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506487))) (node (node (node (lf 1409359877) (lf 878285499884830736) (lf 1409359877) (lf 1409359877)) (node (lf 8560118005452542083208) (lf 1080956277599633448) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560262142083443769480) (lf 8707628889501600137224) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129722662989) (lf 8781695110963702595632) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1417349) (lf 109964249628744) (lf 1417349) (lf 1417349)) (node (lf 1450033) (lf 927847084408291392) (lf 1450033) (lf 1450033)) (node (lf 132505178595473) (lf 936838887815544852) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419117745) (lf 8560226103384309628990) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 5704425477) (lf 8855301925681393827856) (lf 5704425477) (lf 5704425477)) (node (lf 105015642841239) (lf 122605076447246) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564270233) (lf 828760198977306660) (lf 14564270233) (lf 14564270233)) (lf 3178761)) (node (node (lf 1368227) (lf 756691606870229022) (lf 1368227) (lf 1368227)) (node (lf 141300197695665) (lf 116010422599730) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906676933) (lf 828759099868315690) (lf 15906676933) (lf 15906676933)) (lf 3424585))) (node (node (node (lf 9597689991) (lf 107212584878104) (lf 9597689991) (lf 9597689991)) (node (lf 26941055131685) (lf 8855364991469339918380) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124504285802504260) (lf 1044936277747367944) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 1957999) (lf 8707718984583891894322) (lf 1957999) (lf 1957999))) (node (node (lf 113809185431687) (lf 14228676692) (lf 113809185431687) (lf 113809185431687)) (node (lf 11879686289) (lf 8265069196502723313736) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 97860561813524) (lf 1744981) (lf 1744981)) (node (lf 8121131093) (lf 8781713156148537688168) (lf 8121131093) (lf 8121131093))) (node (node (lf 12282159239) (lf 113259361976336) (lf 12282159239) (lf 12282159239)) (node (lf 864792845495894168) (lf 122607895871524) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 794719) (lf 1044925280483246116) (lf 794719) (lf 794719)) (lf 3424537)) (node (node (lf 10847144904496058220550) (lf 105563719991326) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 117111478853765) (lf 129756532932668) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577847527) (lf 936842186350624810) (lf 16577847527) (lf 16577847527)) (lf 3424599))) (node (node (node (lf 40134926082057) (lf 878301994170105896) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906218155) (lf 116560447045686) (lf 15906218155) (lf 15906218155)) (node (lf 8191291231262545068174) (lf 8707800026287440527368) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856946281) (lf 1044949475108126800) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1225023080250851336) (lf 7379409277394614468624) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 133603213631667) (lf 16107044940) (lf 133603213631667) (lf 133603213631667)) (node (lf 581655) (lf 936856480001851412) (lf 581655) (lf 581655)) (lf 1693419988130267224)) (node (node (lf 972878684850667656) (lf 7822176175558769311768) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 137451504287914) (lf 950373881725190182) (lf 137451504287914) (lf 137451504287914)) (node (lf 876645) (lf 8707908128071660404772) (lf 876645) (lf 876645)) (lf 3227943)) (node (node (lf 57727112241189) (lf 94569274638376) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486430125394151096454) (lf 1099008065611399276) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807456308923179341512744) (lf 8781713122063677227050) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3228009)))) (node (node (node (node (lf 1335429) (lf 3408249) (lf 1335429) (lf 1335429)) (node (lf 97318121808009) (lf 1080956277062467624) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455598217) (lf 828753600028393480) (lf 114912455598217) (lf 114912455598217)) (node (lf 7181262891) (lf 140749300006960) (lf 7181262891) (lf 7181262891))) (node (node (lf 2885804043) (lf 1080966176089964602) (lf 2885804043) (lf 2885804043)) (node (lf 16040583339) (lf 900825483691229248) (lf 16040583339) (lf 16040583339)) (node (lf 62127843418129) (lf 101164599705614) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419363537) (lf 1062963868517138492) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 114910844559497) (lf 8855211853688846254096) (lf 114910844559497) (lf 114910844559497)) (node (lf 11437512780695877238806) (lf 950356287525617672) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8120901717) (lf 8707628904894762926116) (lf 8120901717) (lf 8120901717)) (lf 141303352131776)) (node (node (lf 1253521) (lf 113259898847256) (lf 1253521) (lf 1253521)) (node (lf 1441187619047702576) (lf 116010288382000) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7047258181) (lf 1044926379994873894) (lf 7047258181) (lf 7047258181)) (lf 3408193))) (node (node (node (lf 4630683653) (lf 837759150552727568) (lf 4630683653) (lf 4630683653)) (node (lf 10994520700901422022666) (lf 102266124582956) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 7181279307) (lf 7231916385199915925512) (lf 7181279307) (lf 7181279307)) (node (lf 110016382146554406048989228) (lf 1153051258790969392) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 17043571204103) (lf 13423370312) (lf 17043571204103) (lf 17043571204103)) (node (lf 35737416605713) (lf 116561118134336) (lf 35737416605713) (lf 35737416605713)) (node (lf 1080987069898670280) (lf 792726996127137812) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 9445818464107209818288) (lf 1153051259730493502) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1677910023) (lf 7600959357463881646096) (lf 1677910023) (lf 1677910023)) (node (lf 9076653869361651925158) (lf 116009885581332) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 680011) (lf 9002812838871671652388) (lf 680011) (lf 680011)) (lf 3326217)) (node (node (lf 3020234789) (lf 7822239229252087496734) (lf 3020234789) (lf 3020234789)) (node (lf 1597507) (lf 116011228921918) (lf 1597507) (lf 1597507)) (node (lf 15369543845) (lf 8707655929791062081578) (lf 15369543845) (lf 15369543845)) (lf 3457357))) (node (node (node (lf 10134610055) (lf 13087473688) (lf 10134610055) (lf 10134610055)) (node (lf 59926403964965) (lf 131952938975276) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644900102929465414) (lf 140749837500424) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1648379043718709326) (lf 107764488110140) (lf 1648379043718709326) (lf 1648379043718709326))) (node (node (lf 13892706443) (lf 15033983072) (lf 13892706443) (lf 13892706443)) (node (lf 12953460881) (lf 8855446071655795523656) (lf 12953460881) (lf 12953460881)) (node (lf 102762974726248130400632852) (lf 140749434142740) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2023543)) (node (node (lf 10330573011789929414664) (lf 123154966773776) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638710399019) (lf 950373881590972452) (lf 34638710399019) (lf 34638710399019)) (node (lf 1827023) (lf 140748494700580) (lf 1827023) (lf 1827023)) (lf 3359007)) (node (node (lf 11342766215) (lf 1080950779504328734) (lf 11342766215) (lf 11342766215)) (node (lf 1026930679425286276) (lf 17181696060) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15503777959) (lf 1098971775351881770) (lf 15503777959) (lf 15503777959)) (lf 3375457))) (node (node (node (lf 79791760605869320014209030) (lf 1008913530189774888) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 15906218149) (lf 12214796342) (lf 15906218149) (lf 15906218149)) (node (lf 1712209) (lf 8781695088973470040072) (lf 1712209) (lf 1712209)) (node (lf 62129856913457) (lf 140751448506448) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9731956873) (lf 711647914015047696) (lf 9731956873) (lf 9731956873)) (node (lf 1089971177395601554) (lf 1008919574282502222) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1827033) (lf 6272640672762163413028) (lf 1827033) (lf 1827033)) (lf 2056427)) (node (node (lf 3959644179) (lf 94568200896536) (lf 3959644179) (lf 3959644179)) (node (lf 4362575917) (lf 1004399485335765034) (lf 4362575917) (lf 4362575917)) (node (lf 1925349) (lf 9003074047650059616292) (lf 1925349) (lf 1925349)) (lf 3522857)) (node (node (lf 26940786647049) (lf 7379562412976084877352) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120437257) (lf 101164196724744) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789404873) (lf 801737494722134064) (lf 132506789404873) (lf 132506789404873)) (lf 3195245)))) (node (node (node (node (lf 1335431) (lf 3506553) (lf 1335431) (lf 1335431)) (node (lf 128104447385737) (lf 8855364989270316662824) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668971721) (lf 8707610875103090622472) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906726059) (lf 8707746005082144538672) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476787339) (lf 12482797626) (lf 11476787339) (lf 11476787339)) (node (lf 16040386703) (lf 900825486644019264) (lf 16040386703) (lf 16040386703)) (node (lf 62128917192721) (lf 140747018305550) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057856721) (lf 1062977062656868412) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013723795) (lf 8264961079325340647440) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 122604673794056) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288921) (lf 792723698397610020) (lf 6510288921) (lf 6510288921)) (lf 3219847)) (node (node (lf 1843345) (lf 123155503644696) (lf 1843345) (lf 1843345)) (node (lf 175926223011888) (lf 1004417077924724784) (lf 175926223011888) (lf 175926223011888)) (node (lf 7852564549) (lf 1153025969352065062) (lf 7852564549) (lf 7852564549)) (lf 3522881))) (node (node (node (lf 13221568645) (lf 1080953530431176720) (lf 13221568645) (lf 13221568645)) (node (lf 12550774955) (lf 8265042159511796252716) (lf 12550774955) (lf 12550774955)) (node (lf 13893197963) (lf 1153018270757289992) (lf 13893197963) (lf 13893197963)) (node (lf 16175177963) (lf 1062950679075455026) (lf 16175177963) (lf 16175177963))) (node (node (lf 9961376916589078724614) (lf 123158389325900) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 62126769446953) (lf 1080969471739166784) (lf 62126769446953) (lf 62126769446953)) (node (lf 8855446076609906933904) (lf 1062942977795899412) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16846332147) (lf 1153051260133146692) (lf 16846332147) (lf 16846332147))) (node (node (lf 10268893331) (lf 900799098364952592) (lf 10268893331) (lf 10268893331)) (node (lf 106115288719529) (lf 127557509644308) (lf 106115288719529) (lf 106115288719529)) (node (lf 2056415) (lf 936849888569327652) (lf 2056415) (lf 2056415)) (lf 3375377)) (node (node (lf 774711505958748292) (lf 837756397210255390) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1663171) (lf 127558315606120) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 8707664936990316838954) (lf 7986815079) (lf 7986815079)) (lf 3440975))) (node (node (node (lf 13356032135) (lf 878304192522305566) (lf 13356032135) (lf 13356032135)) (node (lf 59927477755949) (lf 102266795671606) (lf 59927477755949) (lf 59927477755949)) (node (lf 100949364644899552838074382) (lf 1062924286098374664) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194347) (lf 130854232637500) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892837519) (lf 16107724912) (lf 13892837519) (lf 13892837519)) (node (lf 132503030833321) (lf 1008919572671742028) (lf 132503030833321) (lf 132503030833321)) (node (lf 134154915848402) (lf 134152767569940) (lf 134154915848402) (lf 134154915848402)) (lf 16577880247)) (node (node (lf 1261056275853246472) (lf 7084261376612771282968) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 34638576115755) (lf 1062965521542905892) (lf 34638576115755) (lf 34638576115755)) (node (lf 12986944728738600517712) (lf 8560172045895129923620) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178789)) (node (node (lf 12282290311) (lf 8855364983772758523934) (lf 12282290311) (lf 12282290311)) (node (lf 5302198343) (lf 1099000917376532542) (lf 5302198343) (lf 5302198343)) (node (lf 66527500755017) (lf 7674728333653995716650) (lf 66527500755017) (lf 66527500755017)) (lf 3490145))) (node (node (node (lf 110512261111941) (lf 11543085091) (lf 110512261111941) (lf 110512261111941)) (node (lf 11879669903) (lf 927843783054819386) (lf 11879669903) (lf 11879669903)) (node (lf 44535523155985) (lf 6272631653468280750094) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129722499121) (lf 1099008063799459948) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9731956873) (lf 7379454313390888255504) (lf 9731956873) (lf 9731956873)) (node (lf 4094058517) (lf 1008922872817385556) (lf 4094058517) (lf 4094058517)) (node (lf 1728711) (lf 7674593222366639472676) (lf 1728711) (lf 1728711)) (lf 17249034485)) (node (node (lf 10551960965571011592206) (lf 837753101628162072) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356211743) (lf 122606955495466) (lf 35738356211743) (lf 35738356211743)) (node (lf 1925351) (lf 765703200144965670) (lf 1925351) (lf 1925351)) (lf 3309867)) (node (node (lf 10920688686960707141640) (lf 8265006128515753967656) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 99135164195684672269221896) (lf 6125057697579801018376) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789388457) (lf 936849889374634032) (lf 132506789388457) (lf 132506789388457)) (lf 3162479))))) (node (node (node (node (node (lf 90117) (lf 3408241) (lf 90117) (lf 90117)) (node (lf 128104447402149) (lf 7822320299542938452008) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147973) (lf 7231862342004387381256) (lf 128106595147973) (lf 128106595147973)) (node (lf 8855486620552901755048) (lf 855780690384879664) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 6198790635083801870468) (lf 1008913531129298998) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12819243151) (lf 8265096210403906191418) (lf 12819243151) (lf 12819243151)) (node (lf 53331750412305) (lf 765690006005432334) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192107241) (lf 140750239547452) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11879456905) (lf 8855193839290336739344) (lf 11879456905) (lf 11879456905)) (node (lf 4093943829) (lf 15033368672) (lf 4093943829) (lf 4093943829)) (node (lf 1826967) (lf 6494019616045590200356) (lf 1826967) (lf 1826967)) (lf 17181917428)) (node (node (lf 12819095703) (lf 105563317338136) (lf 12819095703) (lf 12819095703)) (node (lf 12819325111) (lf 1044951123436044330) (lf 12819325111) (lf 12819325111)) (node (lf 1925283) (lf 1153018272770555942) (lf 1925283) (lf 1925283)) (lf 3211569))) (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 6789194545579406164104) (lf 8855446054063609479208) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7969930299079227113608) (lf 7231889363602151653384) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9224444023324234301610) (lf 9002947953457562779696) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1417355) (lf 954870336271843392) (lf 1417355) (lf 1417355)) (node (lf 1071961176731369614) (lf 105561169952832) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 132505178595529) (lf 101166075904020) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419314385) (lf 140753326932028) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1677893637) (lf 864770298393133072) (lf 1677893637) (lf 1677893637)) (node (lf 101717107859607) (lf 116008006352910) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564368585) (lf 8707655926492527198244) (lf 14564368585) (lf 14564368585)) (lf 3326211)) (node (node (lf 352291) (lf 756691603917439006) (lf 352291) (lf 352291)) (node (lf 141300197744817) (lf 1098994319367241776) (lf 141300197744817) (lf 141300197744817)) (node (lf 15638241477) (lf 1153049059096592422) (lf 15638241477) (lf 15638241477)) (lf 3293509))) (node (node (node (lf 1006706695) (lf 13087408144) (lf 1006706695) (lf 1006706695)) (node (lf 15772115115) (lf 1080958476085723180) (lf 15772115115) (lf 15772115115)) (node (lf 12249052440094493458500) (lf 855785093397463048) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16175177901) (lf 1062947375842558002) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731956875) (lf 1008919579315667022) (lf 9731956875) (lf 9731956875)) (node (lf 11216124826914660876304) (lf 1080973869248512072) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1728707) (lf 1062946276330831892) (lf 1728707) (lf 1728707)) (node (lf 2007157) (lf 1153051260938453072) (lf 2007157) (lf 2007157))) (node (node (lf 12282159251) (lf 9664299024) (lf 12282159251) (lf 12282159251)) (node (lf 105565532897448) (lf 950356289404665892) (lf 105565532897448) (lf 105565532897448)) (node (lf 6510321749) (lf 855774093315112996) (lf 6510321749) (lf 6510321749)) (lf 3277077)) (node (node (lf 1368103) (lf 864777994974527518) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 116012436029500) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 140749837778986) (lf 16577798375) (lf 16577798375)) (lf 3391829))) (node (node (node (lf 22541666230281) (lf 107212987891742) (lf 22541666230281) (lf 22541666230281)) (node (lf 130304007577771) (lf 8265069186607118663734) (lf 130304007577771) (lf 130304007577771)) (node (lf 113813078204559) (lf 1153025967338799112) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911055) (lf 1062953978012991550) (lf 16040911055) (lf 16040911055))) (node (node (lf 44533509398543) (lf 83572547584016) (lf 44533509398543) (lf 44533509398543)) (node (lf 1466419) (lf 1080987063388209228) (lf 1466419) (lf 1466419)) (node (lf 680007) (lf 134148203708436) (lf 680007) (lf 680007)) (lf 1693419988264583256)) (node (node (lf 14563877001) (lf 86871619387416) (lf 14563877001) (lf 14563877001)) (node (lf 104466155454634) (lf 1004399485067329574) (lf 104466155454634) (lf 104466155454634)) (node (lf 17248821457) (lf 8781587017975575740452) (lf 17248821457) (lf 17248821457)) (lf 3326245)) (node (node (lf 1384489) (lf 123155906297886) (lf 1384489) (lf 1384489)) (node (lf 13490512007) (lf 140751650029648) (lf 13490512007) (lf 13490512007)) (node (lf 62129453998121) (lf 1153035865225297962) (lf 62129453998121) (lf 62129453998121)) (lf 3309923)))) (node (node (node (node (lf 1106053) (lf 3539313) (lf 1106053) (lf 1106053)) (node (lf 128105521160359) (lf 109962437656616) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595147913) (lf 8781388844198808289288) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 1062946276330930224) (lf 7449976939) (lf 7449976939))) (node (node (lf 7379454317793767399558) (lf 107214866579514) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11476983951) (lf 1080966173204283450) (lf 11476983951) (lf 11476983951)) (node (lf 44535388905489) (lf 792711603769704462) (lf 44535388905489) (lf 44535388905489)) (node (lf 141303419363561) (lf 1071964470836232252) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14027202705) (lf 774698305845559312) (lf 14027202705) (lf 14027202705)) (node (lf 1499191) (lf 1004392885984198664) (lf 1499191) (lf 1499191)) (node (lf 9076798002143725928598) (lf 7010528450110397169700) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 17248952545)) (node (node (lf 1302673) (lf 927825091357147160) (lf 1302673) (lf 1302673)) (node (lf 864796144299327646) (lf 140751649718314) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1876069) (lf 1062950678270148646) (lf 1876069) (lf 1876069)) (lf 3359035))) (node (node (node (lf 2483101701) (lf 878288798419763216) (lf 2483101701) (lf 2483101701)) (node (lf 8560118009301034123400) (lf 131952670539816) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443753096) (lf 1153014972222357512) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129722466349) (lf 1153049059767681072) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 94567664795780) (lf 927851487487967304) (lf 94567664795780) (lf 94567664795780)) (node (lf 35737416605737) (lf 113262583201856) (lf 35737416605737) (lf 35737416605737)) (node (lf 132506252353737) (lf 1098968476816801812) (lf 132506252353737) (lf 132506252353737)) (node (lf 9445818464107210014928) (lf 8707800055974254477374) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10182981044251920580612) (lf 864770301345923088) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 135802505322675) (lf 1098994317085540366) (lf 135802505322675) (lf 135802505322675)) (node (lf 761931) (lf 801730897652367396) (lf 761931) (lf 761931)) (lf 3211529)) (node (node (lf 1400995) (lf 92369580261406) (lf 1400995) (lf 1400995)) (node (lf 17248559289) (lf 1098994319501459506) (lf 17248559289) (lf 17248559289)) (node (lf 15906676901) (lf 792726996932493354) (lf 15906676901) (lf 15906676901)) (lf 3457353))) (node (node (node (lf 10134560903) (lf 10200834072) (lf 10134560903) (lf 10134560903)) (node (lf 33538393350187) (lf 113261241024556) (lf 33538393350187) (lf 33538393350187)) (node (lf 1695823) (lf 1062950676256882696) (lf 1695823) (lf 1695823)) (node (lf 13503521126143666995278) (lf 1153025970157371442) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10671497359) (lf 1080987068958376032) (lf 10671497359) (lf 10671497359)) (node (lf 16174686381) (lf 8855365006862502707272) (lf 16174686381) (lf 16174686381)) (node (lf 64327135043605) (lf 855781789896425492) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662549) (lf 1153051262549065832) (lf 16443662549) (lf 16443662549))) (node (node (lf 6715326495144419672198) (lf 116557896908816) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105565532782744) (lf 116009483075620) (lf 105565532782744) (lf 105565532782744)) (node (lf 778319) (lf 1062939679261163556) (lf 778319) (lf 778319)) (lf 3473689)) (node (node (lf 88859811120682653817520134) (lf 900806791993557022) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377182341) (lf 129757338239036) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911047) (lf 1044928579018129450) (lf 16040911047) (lf 16040911047)) (lf 3359067))) (node (node (node (lf 79790579942186610048679940) (lf 837761900606865448) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11879686309) (lf 1008906380142968886) (lf 11879686309) (lf 11879686309)) (node (lf 8781650092566125297806) (lf 9002947931467330224136) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856946257) (lf 1062963873617641552) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1225023082331250702) (lf 711647911062257680) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 133602945163411) (lf 983116) (lf 133602945163411) (lf 133602945163411)) (node (lf 974871) (lf 1062963868517138452) (lf 974871) (lf 974871)) (lf 2056315)) (node (node (lf 2080595987) (lf 756688308335345688) (lf 2080595987) (lf 2080595987)) (node (lf 4362575931) (lf 1044957720237375526) (lf 4362575931) (lf 4362575931)) (node (lf 876647) (lf 8781695104366632828964) (lf 876647) (lf 876647)) (lf 3309863)) (node (node (lf 26940786663433) (lf 8264961092519480180776) (lf 26940786663433) (lf 26940786663433)) (node (lf 1646665) (lf 140753462091886) (lf 1646665) (lf 1646665)) (node (lf 108807751456828358694338600) (lf 9003074050948594499626) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3309929)))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 1597573) (lf 1597573)) (node (lf 128104984289445) (lf 92367030419496) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107668906181) (lf 747672308961034248) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040960235) (lf 1153025970023153712) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171595) (lf 102265521111098) (lf 1171595) (lf 1171595)) (node (lf 16040419471) (lf 7600959383852160712768) (lf 16040419471) (lf 16040419471)) (node (lf 62128917192777) (lf 936849887092932622) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363505) (lf 1071971067906097212) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14027202705) (lf 94567664025616) (lf 14027202705) (lf 14027202705)) (node (lf 11437512784544503480342) (lf 1004399483054063624) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 5973385241) (lf 9002776810074652622884) (lf 5973385241) (lf 5973385241)) (lf 3162371)) (node (node (lf 1581209) (lf 8265096191712208519192) (lf 1581209) (lf 1581209)) (node (lf 175926223028284) (lf 122607358148656) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047258149) (lf 1062940778772791334) (lf 7047258149) (lf 7047258149)) (lf 3440961))) (node (node (node (lf 4630814725) (lf 89619861962768) (lf 4630814725) (lf 4630814725)) (node (lf 10994736881380184383522) (lf 105564659515436) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 5167996939) (lf 7674638242969750470664) (lf 5167996939) (lf 5167996939)) (node (lf 13429734148749316948012) (lf 1153052358302613552) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 43432789811215) (lf 113262784528460) (lf 43432789811215) (lf 43432789811215)) (node (lf 62126769446957) (lf 8855446067257749012544) (lf 62126769446957) (lf 62126769446957)) (node (lf 1008921229322158224) (lf 101166478606356) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 9445818464106941382832) (lf 8707800059272789360708) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 3691192343) (lf 7822320286348798918672) (lf 3691192343) (lf 3691192343)) (node (lf 9076626847213796245654) (lf 116010288283668) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 614427) (lf 1153019372147982372) (lf 614427) (lf 614427)) (lf 3211535)) (node (node (lf 88255274378863047984037892) (lf 8264961087021922041886) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 565315) (lf 122608298688574) (lf 565315) (lf 565315)) (node (lf 9003074085041038983332) (lf 9002803834970951778346) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3490125))) (node (node (node (lf 11208351879) (lf 756694358199435294) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723179) (lf 11543707692) (lf 59927477723179) (lf 59927477723179)) (node (lf 100948774286038799349235726) (lf 882780298319200264) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1648379043718676558) (lf 114361557975100) (lf 1648379043718676558) (lf 1648379043718676558))) (node (node (lf 10671480967) (lf 131954482544752) (lf 10671480967) (lf 10671480967)) (node (lf 16174817457) (lf 123158724870216) (lf 16174817457) (lf 16174817457)) (node (lf 134704738771141) (lf 12348522516) (lf 134704738771141) (lf 134704738771141)) (lf 8121147507)) (node (node (lf 1261056275853262868) (lf 131951059927056) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 33539064487979) (lf 1004417077119418404) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826975) (lf 8707718976887310499876) (lf 1826975) (lf 1826975)) (lf 3440927)) (node (node (lf 15503532199) (lf 86869472280606) (lf 15503532199) (lf 15503532199)) (node (lf 8412670170696942895236) (lf 1044951124778221630) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266164902) (lf 140748897353770) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408225))) (node (node (node (lf 79791760605869320014209028) (lf 107213658980392) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1062946280693907620) (lf 864793391090106426) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 44535523156041) (lf 1153049057083326472) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856716849) (lf 1062977067757174888) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187983) (lf 86871082516496) (lf 1187983) (lf 1187983)) (node (lf 1089973376418857106) (lf 123159127523406) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1777863) (lf 6494001601647080685604) (lf 1777863) (lf 1777863)) (lf 2056379)) (node (node (lf 3959644171) (lf 8264961083723387158552) (lf 3959644171) (lf 3959644171)) (node (lf 1564735) (lf 950357389318963242) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 1153051257985663012) (lf 1990885) (lf 1990885)) (lf 3162411)) (node (node (lf 57727649128485) (lf 864783492532666408) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259970569) (lf 74770817384456) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404841) (lf 1153019372953288752) (lf 132506789404841) (lf 132506789404841)) (lf 3244397)))) (node (node (node (node (lf 1597575) (lf 3539321) (lf 1597575) (lf 1597575)) (node (lf 101716705222793) (lf 113260972589096) (lf 101716705222793) (lf 101716705222793)) (node (lf 119311039013001) (lf 8781397851398063046664) (lf 119311039013001) (lf 119311039013001)) (node (lf 16846282987) (lf 1153029268558086192) (lf 16846282987) (lf 16846282987))) (node (node (lf 13624270987) (lf 13087752250) (lf 13624270987) (lf 13624270987)) (node (lf 16040583311) (lf 109964048269376) (lf 16040583311) (lf 16040583311)) (node (lf 101553901283135817486237712) (lf 1153025967741452302) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507057856689) (lf 1071984262045827132) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 115460667523219) (lf 100065222246416) (lf 115460667523219) (lf 115460667523219)) (node (lf 135802102669491) (lf 1044951121154342920) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120901705) (lf 7010555471708161441828) (lf 8120901705) (lf 8120901705)) (lf 3227907)) (node (node (lf 1843393) (lf 131951596797976) (lf 1843393) (lf 1843393)) (node (lf 106115691389105) (lf 1044951123838697520) (lf 106115691389105) (lf 106115691389105)) (node (lf 7852564517) (lf 8560226090190170095654) (lf 7852564517) (lf 7852564517)) (lf 3547567))) (node (node (node (lf 1351813) (lf 1080971122617221136) (lf 1351813) (lf 1351813)) (node (lf 11611234443) (lf 8855337969871575646252) (lf 11611234443) (lf 11611234443)) (node (lf 15772246155) (lf 828760197098258440) (lf 15772246155) (lf 15772246155)) (node (lf 132507057873069) (lf 1098979476094484530) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9961593089371192508422) (lf 131954482479180) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 62125695639569) (lf 131954281152576) (lf 62125695639569) (lf 62125695639569)) (node (lf 1080987069898621072) (lf 140748897206292) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16443662515) (lf 8707908152260916215888) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671562903) (lf 109960827043856) (lf 10671562903) (lf 10671562903)) (node (lf 106115288719513) (lf 129756532932628) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728715) (lf 1044936279626416164) (lf 1728715) (lf 1728715)) (lf 3408145)) (node (node (lf 1026915284316102818) (lf 8264979101420431556638) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1613893) (lf 134154580066420) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 1153019372550635562) (lf 7047274567) (lf 7047274567)) (lf 3457359))) (node (node (node (lf 7305658333200028598407) (lf 878307491057238046) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59927477723173) (lf 105565330604086) (lf 59927477723173) (lf 59927477723173)) (node (lf 131405666967755) (lf 1071931485487333384) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192058063) (lf 134152767569980) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7600770206283894702214) (lf 1335416) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 132504104607917) (lf 1080977167783411788) (lf 132504104607917) (lf 132504104607917)) (node (lf 134154714497220) (lf 17181376532) (lf 134154714497220) (lf 134154714497220)) (lf 16577781943)) (node (node (lf 10268893321) (lf 7379409281792660979736) (lf 10268893321) (lf 10268893321)) (node (lf 94905178124558541550665754) (lf 1062972118612672548) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1585320401457348696) (lf 8707745998485074772004) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3195173)) (node (node (lf 15503646887) (lf 113260301500446) (lf 15503646887) (lf 15503646887)) (node (lf 6912860231) (lf 140752455188542) (lf 6912860231) (lf 6912860231)) (node (lf 66528037642341) (lf 8560172049193664806954) (lf 66528037642341) (lf 66528037642341)) (lf 3514795))) (node (node (node (lf 92919001391241) (lf 11543273516) (lf 92919001391241) (lf 92919001391241)) (node (lf 16040468651) (lf 1008908577555447866) (lf 16040468651) (lf 16040468651)) (node (lf 53331750412361) (lf 738668408241160206) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129454063665) (lf 140753327554668) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 114908697059465) (lf 756683907336044560) (lf 114908697059465) (lf 114908697059465)) (node (lf 7852236851) (lf 123159530176596) (lf 7852236851) (lf 7852236851)) (node (lf 2023635) (lf 8560036937906308562980) (lf 2023635) (lf 2023635)) (lf 17249034477)) (node (node (lf 10551960982613777399830) (lf 102264782405656) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 34638576148511) (lf 950363986388828202) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990887) (lf 1153014974235623462) (lf 1990887) (lf 1990887)) (lf 3326251)) (node (node (lf 10920940892388331913224) (lf 8855301938875533361192) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 99135754527523827993837576) (lf 6272631650169745866760) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 128108474212521) (lf 1044936280431722544) (lf 128108474212521) (lf 128108474212521)) (lf 3211631))))) (node (node (node (node (node (lf 90119) (lf 3457393) (lf 90119) (lf 90119)) (node (lf 101716705222823) (lf 8265042157312772997160) (lf 101716705222823) (lf 101716705222823)) (node (lf 110514274869385) (lf 7674584199774221926408) (lf 110514274869385) (lf 110514274869385)) (node (lf 1049465172316979368) (lf 882802288551755824) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7379382255801213173892) (lf 12214255651) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040583345) (lf 116560715481146) (lf 16040583345) (lf 16040583345)) (node (lf 62127843434513) (lf 8707628892800135020558) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419363565) (lf 936856480001851452) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14026940553) (lf 756683910288834576) (lf 14026940553) (lf 14026940553)) (node (lf 7852236837) (lf 16107110512) (lf 7852236837) (lf 7852236837)) (node (lf 2023623) (lf 6567806592340562624548) (lf 2023623) (lf 2023623)) (lf 17181917420)) (node (node (lf 12819095695) (lf 7822320290746845429784) (lf 12819095695) (lf 12819095695)) (node (lf 105015911309471) (lf 1062965521945559082) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990851) (lf 101166210318374) (lf 1990851) (lf 1990851)) (lf 3244337))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8560118009301034123428) (lf 1008898683561574440) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560226109437932765320) (lf 7674611221371986198536) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941613) (lf 1153035865627951152) (lf 1941613) (lf 1941613))) (node (node (lf 1187973) (lf 12886237248) (lf 1187973) (lf 1187973)) (node (lf 1071961176731336846) (lf 12885524544) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 114912858284177) (lf 90163980304404) (lf 114912858284177) (lf 114912858284177)) (node (lf 141303419314353) (lf 140753461166140) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 46730922074117) (lf 7600923328666862616592) (lf 46730922074117) (lf 46730922074117)) (node (lf 135802102669479) (lf 950352989393338382) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368537) (lf 9002803831672416895012) (lf 14564368537) (lf 14564368537)) (lf 3350935)) (node (node (lf 417827) (lf 8264898036627138740254) (lf 417827) (lf 417827)) (node (lf 17248559295) (lf 140751649767472) (lf 17248559295) (lf 17248559295)) (node (lf 15638241445) (lf 1153051258119880742) (lf 15638241445) (lf 15638241445)) (lf 3342661))) (node (node (node (lf 2617319431) (lf 878294296514854936) (lf 2617319431) (lf 2617319431)) (node (lf 8633913990596238000266) (lf 11543347244) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12249124497688531386436) (lf 882806691161735176) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906676909) (lf 1098976173398392882) (lf 15906676909) (lf 15906676909))) (node (node (lf 113809185431691) (lf 113257751363619) (lf 113809185431691) (lf 113809185431691)) (node (lf 11879686313) (lf 109959216463944) (lf 11879686313) (lf 11879686313)) (node (lf 1990867) (lf 140749299908628) (lf 1990867) (lf 1990867)) (node (lf 8121131123) (lf 1153052360450097232) (lf 8121131123) (lf 8121131123))) (node (node (lf 10671546503) (lf 8265069165716397735952) (lf 10671546503) (lf 10671546503)) (node (lf 105565532897432) (lf 1004399484933111844) (lf 105565532897432) (lf 105565532897432)) (node (lf 6510321741) (lf 882795691481989156) (lf 6510321741) (lf 6510321741)) (lf 3375385)) (node (node (lf 10846928731713944436742) (lf 7600923336363444011038) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 97926681115943859833552900) (lf 122609505796156) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257863) (lf 855777391849996330) (lf 15638257863) (lf 15638257863)) (lf 3539285))) (node (node (node (lf 40133852274697) (lf 10940039198) (lf 40133852274697) (lf 40133852274697)) (node (lf 11611234469) (lf 113261912113206) (lf 11611234469) (lf 11611234469)) (node (lf 131405532717199) (lf 8707745983091911983112) (lf 131405532717199) (lf 131405532717199)) (node (lf 1080995317913796814) (lf 1071961177267748926) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 44533509398537) (lf 6198817656675055681552) (lf 44533509398537) (lf 44533509398537)) (node (lf 3959873587) (lf 123153356161100) (lf 3959873587) (lf 3959873587)) (node (lf 974931) (lf 17180360724) (lf 974931) (lf 974931)) (lf 13872496543863466164312)) (node (node (lf 14564139161) (lf 7379454317788934766616) (lf 14564139161) (lf 14564139161)) (node (lf 137451705688242) (lf 122607895887910) (lf 137451705688242) (lf 137451705688242)) (node (lf 1153045214564909264) (lf 9002947946860493013028) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3162407)) (node (node (lf 26940786663461) (lf 131951999451166) (lf 26940786663461) (lf 26940786663461)) (node (lf 15503843527) (lf 140752455336016) (lf 15503843527) (lf 15503843527)) (node (lf 66527500509225) (lf 8707908131370195288106) (lf 66527500509225) (lf 66527500509225)) (lf 3178857)))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 128104447402121) (lf 927833887450169384) (lf 128104447402121) (lf 128104447402121)) (node (lf 119311039013061) (lf 1153011673687425032) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315742763) (lf 1071953475719888944) (lf 7315742763) (lf 7315742763))) (node (node (lf 7379454317793767399556) (lf 1008908582051905594) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16040419495) (lf 131953878499386) (lf 16040419495) (lf 16040419495)) (node (lf 62128917192781) (lf 7674638246268285353998) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192074449) (lf 140750642249788) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11879456905) (lf 7600833256674315042832) (lf 11879456905) (lf 11879456905)) (node (lf 34638307680295) (lf 1004393985495842824) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510288981) (lf 7674611236765148987428) (lf 6510288981) (lf 6510288981)) (lf 17248952513)) (node (node (lf 1581215) (lf 10201169944) (lf 1581215) (lf 1581215)) (node (lf 1581121) (lf 140752455024682) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 882796790993616934) (lf 7315726437) (lf 7315726437)) (lf 3350935))) (node (node (node (lf 4630585349) (lf 878294295977984016) (lf 4630585349) (lf 4630585349)) (node (lf 8560118009301034107016) (lf 11275272232) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1663051) (lf 828759097586614280) (lf 1663051) (lf 1663051)) (node (lf 13429734148749317144652) (lf 8781713125362212110384) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1171471) (lf 1008916280780783688) (lf 1171471) (lf 1171471)) (node (lf 26941055115281) (lf 8265096213702441074752) (lf 26941055115281) (lf 26941055115281)) (node (lf 123709085524113) (lf 140748494503956) (lf 123709085524113) (lf 123709085524113)) (node (lf 9445818464107210014896) (lf 8781587032269226901566) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1237015) (lf 105562780467216) (lf 1237015) (lf 1237015)) (node (lf 135801968418983) (lf 140752454795278) (lf 135801968418983) (lf 135801968418983)) (node (lf 1007709) (lf 7010564478907416199204) (lf 1007709) (lf 1007709)) (lf 3227913)) (node (node (lf 1466531) (lf 94568603549726) (lf 1466531) (lf 1466531)) (node (lf 17248559281) (lf 14161477692) (lf 17248559281) (lf 17248559281)) (node (lf 16443547845) (lf 7010555475006696325162) (lf 16443547845) (lf 16443547845)) (lf 3539273))) (node (node (node (lf 11208302727) (lf 10939990040) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416811) (lf 116559775957036) (lf 59926672416811) (lf 59926672416811)) (node (lf 61028331806735) (lf 1071957875511640072) (lf 61028331806735) (lf 61028331806735)) (node (lf 1648379043718709350) (lf 1153055656971763762) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 13892722831) (lf 123158389522528) (lf 13892722831) (lf 13892722831)) (node (lf 12953460905) (lf 113263120072776) (lf 12953460905) (lf 12953460905)) (node (lf 102762974726248130400632900) (lf 936846584397053972) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443547861) (lf 1153052362060709992) (lf 16443547861) (lf 16443547861))) (node (node (lf 1253401) (lf 8855446040869469945872) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 122606552842276) (lf 1531963) (lf 1531963)) (node (lf 778271) (lf 1071946878650122276) (lf 778271) (lf 778271)) (lf 3490073)) (node (node (lf 10847144912192639614982) (lf 109961766567966) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1026937276696404162) (lf 134154579509308) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040911015) (lf 1062942977796046890) (lf 16040911015) (lf 16040911015)) (lf 3391835))) (node (node (node (lf 79791760605864921497911300) (lf 900827139132686376) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130304007577765) (lf 123157516910646) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092566125265038) (lf 1153035862943596552) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856946225) (lf 1071971072872398928) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10035389090457605750792) (lf 7600770206279531741200) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 133603213598867) (lf 116562057658446) (lf 133603213598867) (lf 133603213598867)) (node (lf 103367511432038938879508502) (lf 1098992666072973332) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1702428286762434618)) (node (node (lf 2080595979) (lf 92369177608216) (lf 2080595979) (lf 2080595979)) (node (lf 35738222026797) (lf 140752454991910) (lf 35738222026797) (lf 35738222026797)) (node (lf 106994141370981130044981282) (lf 1153049058962374692) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326247)) (node (node (lf 57727649128487) (lf 100066832859176) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259986953) (lf 828740405888663560) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751488355205487591464) (lf 1153051258388316202) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3342697)))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (node (lf 101716168319113) (lf 11274911784) (lf 101716168319113) (lf 101716168319113)) (node (lf 119310502109321) (lf 7674593206973476683784) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846266603) (lf 7674728336952530599984) (lf 16846266603) (lf 16846266603))) (node (node (lf 1400971) (lf 12482723875) (lf 1400971) (lf 1400971)) (node (lf 12819161231) (lf 8265042170506912530496) (lf 12819161231) (lf 12819161231)) (node (lf 53331750363153) (lf 936826793187835918) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507191877809) (lf 1098992666072973372) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1204243) (lf 6863008529720864587792) (lf 1204243) (lf 1204243)) (node (lf 105015777091763) (lf 122607895642120) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510288969) (lf 1153014974101405732) (lf 6510288969) (lf 6510288969)) (lf 3187075)) (node (node (lf 1843353) (lf 116558433779736) (lf 1843353) (lf 1843353)) (node (lf 1441187619047702576) (lf 950367285326413872) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315693637) (lf 1071947978161750054) (lf 7315693637) (lf 7315693637)) (lf 3473729))) (node (node (node (lf 1122437) (lf 107212048007184) (lf 1122437) (lf 1122437)) (node (lf 10994736873683535806474) (lf 900814488574951468) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 5302214667) (lf 8560081958509419560968) (lf 5302214667) (lf 5302214667)) (node (lf 13429720636300764741676) (lf 101167015624754) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 43432789794827) (lf 116559171977292) (lf 43432789794827) (lf 43432789794827)) (node (lf 62125695672337) (lf 1008911877701107776) (lf 62125695672337) (lf 62125695672337)) (node (lf 1080978823360086160) (lf 93462515236884) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 9445818463007429755056) (lf 1153035866970128452) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 2080563219) (lf 8265042144118633463824) (lf 2080563219) (lf 2080563219)) (node (lf 9076653869361651826838) (lf 116010422517780) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608356753915930) (lf 101166076100644) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3244303)) (node (node (lf 125905692598437) (lf 819742001653530654) (lf 125905692598437) (lf 125905692598437)) (node (lf 1614019) (lf 116011631575108) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 1153018273038991402) (lf 1892455) (lf 1892455)) (lf 3539277))) (node (node (node (lf 13355835527) (lf 819744752982736926) (lf 13355835527) (lf 13355835527)) (node (lf 33538393350181) (lf 7379535399074901999670) (lf 33538393350181) (lf 33538393350181)) (node (lf 100949364644900102929465358) (lf 936823494652952584) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1648378493627318350) (lf 127555697705020) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 113810124955783) (lf 16107044899) (lf 113810124955783) (lf 113810124955783)) (node (lf 16174686353) (lf 131954818023496) (lf 16174686353) (lf 16174686353)) (node (lf 1098997070630109380) (lf 114361557975060) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 8121147495)) (node (node (lf 10330573011789929414664) (lf 9664659472) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 33539064487963) (lf 1044951123033391140) (lf 33539064487963) (lf 33539064487963)) (node (lf 1843297) (lf 1153025969217847332) (lf 1843297) (lf 1843297)) (lf 3473695)) (node (node (lf 100616656707719) (lf 10603823134) (lf 100616656707719) (lf 100616656707719)) (node (lf 1026937276495052932) (lf 1062965523287736382) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1908841) (lf 8707718980185845383210) (lf 1908841) (lf 1908841)) (lf 3440993))) (node (node (node (lf 110511187370119) (lf 11275624488) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879669927) (lf 105565599039546) (lf 11879669927) (lf 11879669927)) (node (lf 53331750412365) (lf 1153051256106614792) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722695761) (lf 140753059119208) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11879456911) (lf 6715371526736136437776) (lf 11879456911) (lf 11879456911)) (node (lf 8929061901273685835922) (lf 131955220676686) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2023641) (lf 828753601907441700) (lf 2023641) (lf 2023641)) (lf 16846315707)) (node (node (lf 1302559) (lf 100065759117336) (lf 1302559) (lf 1302559)) (node (lf 35738356244535) (lf 116010826154026) (lf 35738356244535) (lf 35738356244535)) (node (lf 1876163) (lf 1153052357497307172) (lf 1876163) (lf 1876163)) (lf 3195179)) (node (node (lf 57727112224777) (lf 7600923341861002149928) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874249) (lf 936823494652624904) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608430249) (lf 101166881407024) (lf 128108608430249) (lf 128108608430249)) (lf 3309933)))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 128105521225897) (lf 8265096200508301541416) (lf 128105521225897) (lf 128105521225897)) (node (lf 128107132035209) (lf 1153012773199069192) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943819) (lf 8560226095687728234544) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624500363) (lf 107215269232704) (lf 13624500363) (lf 13624500363)) (node (lf 855780697633505422) (lf 927847081589702720) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 101553901350691461298454544) (lf 1153035863346249742) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 141303419347153) (lf 140753058463804) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1677893651) (lf 837748703581650960) (lf 1677893651) (lf 1677893651)) (node (lf 105015777091751) (lf 1044957718224109576) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973286937) (lf 7231916400593078714404) (lf 5973286937) (lf 5973286937)) (lf 3252619)) (node (node (lf 1008911880251703440) (lf 10201530392) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 12953575609) (lf 1044957720908464176) (lf 12953575609) (lf 12953575609)) (node (lf 6778560549) (lf 1153035864956862502) (lf 6778560549) (lf 6778560549)) (lf 3178821))) (node (node (node (lf 1613957) (lf 107212048367632) (lf 1613957) (lf 1613957)) (node (lf 15772000427) (lf 109962706092076) (lf 15772000427) (lf 15772000427)) (node (lf 1053955576127045770) (lf 801715504489578504) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15906726061) (lf 140749837844530) (lf 15906726061) (lf 15906726061))) (node (node (lf 9961593097067841052682) (lf 13087211596) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 62126769446929) (lf 12885884992) (lf 62126769446929) (lf 62126769446929)) (node (lf 1728595) (lf 101166881308692) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 8781695128555888640080) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268893319) (lf 927820693310636048) (lf 10268893319) (lf 10268893319)) (node (lf 101717107875993) (lf 1004393987374891044) (lf 101717107875993) (lf 101717107875993)) (node (lf 2056403) (lf 1062950678135930916) (lf 2056403) (lf 2056403)) (lf 3457297)) (node (node (lf 8412490009117514285188) (lf 837756400163045406) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 46734412161093) (lf 17181597880) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274535) (lf 101166478753834) (lf 7047274535) (lf 7047274535)) (lf 3539279))) (node (node (node (lf 1122313) (lf 107212987531294) (lf 1122313) (lf 1122313)) (node (lf 11068532865974057410602) (lf 109963377180726) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 114912858300559) (lf 1098953083654209544) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194343) (lf 17181376572) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187857) (lf 1597560) (lf 1187857) (lf 1187857)) (node (lf 132504104607913) (lf 113257751363660) (lf 132504104607913) (lf 132504104607913)) (node (lf 729159) (lf 104457765879828) (lf 729159) (lf 729159)) (lf 135805928259766)) (node (node (lf 12416393367) (lf 7600770210677578252312) (lf 12416393367) (lf 12416393367)) (node (lf 105015911276715) (lf 140751649669156) (lf 105015911276715) (lf 105015911276715)) (node (lf 1585320401457348688) (lf 1153029267752779812) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3227941)) (node (node (lf 15503515783) (lf 8265096195010743402526) (lf 15503515783) (lf 15503515783)) (node (lf 5302181895) (lf 1062965523690389572) (lf 5302181895) (lf 5302181895)) (node (lf 66527500738633) (lf 8560226092389193351210) (lf 66527500738633) (lf 66527500738633)) (lf 3539297))) (node (node (node (lf 110511187435657) (lf 13087637548) (lf 110511187435657) (lf 110511187435657)) (node (lf 12819243175) (lf 1080966172667117626) (lf 12819243175) (lf 12819243175)) (node (lf 62127843434569) (lf 7674584203072756809742) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488510795824) (lf 140753461772398) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14026940559) (lf 7600815242275805528080) (lf 14026940559) (lf 14026940559)) (node (lf 3422855189) (lf 131955623329876) (lf 3422855189) (lf 3422855189)) (node (lf 1728663) (lf 8707610890496253411364) (lf 1728663) (lf 1728663)) (lf 16846332141)) (node (node (lf 10551960982613777399822) (lf 864774696439644184) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115691405495) (lf 950367284923760682) (lf 106115691405495) (lf 106115691405495)) (node (lf 1892547) (lf 828759099599880230) (lf 1892547) (lf 1892547)) (lf 3391789)) (node (node (lf 97318121824421) (lf 864783495485456424) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485877768) (lf 6493992579054663139336) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789159081) (lf 1062950678941237296) (lf 132506789159081) (lf 132506789159081)) (lf 3244399))))) (node (node (node (node (node (lf 155659) (lf 3482023) (lf 155659) (lf 155659)) (node (lf 97318121824393) (lf 8855337967672552390696) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107132035271) (lf 8560027915313891016712) (lf 128107132035271) (lf 128107132035271)) (node (lf 1080992019110232232) (lf 936845484885508144) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 7379454313395251101828) (lf 12214362166) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16040468623) (lf 1008908579166224442) (lf 16040468623) (lf 16040468623)) (node (lf 53331750395977) (lf 1153014972625010702) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192107217) (lf 1044942872669356092) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1450129) (lf 92368640737296) (lf 1450129) (lf 1450129)) (node (lf 7852236821) (lf 116009886015530) (lf 7852236821) (lf 7852236821)) (node (lf 1630359) (lf 828755800930730020) (lf 1630359) (lf 1630359)) (lf 16779215084)) (node (node (lf 999903581552427150) (lf 900803496411463704) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12819325087) (lf 1071972721200316458) (lf 12819325087) (lf 12819325087)) (node (lf 1597603) (lf 936849888703545382) (lf 1597603) (lf 1597603)) (lf 3359031))) (node (node (node (lf 1089541) (lf 1597475) (lf 1089541) (lf 1089541)) (node (lf 8560081976655523119240) (lf 123156577386536) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560262138234951729288) (lf 8560054936911655288840) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129722712141) (lf 8707908134668730171440) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1417361) (lf 13087801408) (lf 1417361) (lf 1417361)) (node (lf 1071961176328683662) (lf 8265069192104676802624) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 132506252353743) (lf 855774093314916372) (lf 132506252353743) (lf 132506252353743)) (node (lf 132506789224625) (lf 140753863868476) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5704458261) (lf 8265006115321614434320) (lf 5704458261) (lf 5704458261)) (node (lf 105015642841255) (lf 116008006680590) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272265) (lf 1153018272636338212) (lf 15101272265) (lf 15101272265)) (lf 3547567)) (node (node (lf 1351843) (lf 8855193846986918133790) (lf 1351843) (lf 1351843)) (node (lf 12953526449) (lf 140752455073840) (lf 12953526449) (lf 12953526449)) (node (lf 16443613413) (lf 6567833617236861780010) (lf 16443613413) (lf 16443613413)) (lf 3408201))) (node (node (node (lf 2617368583) (lf 837759151089598488) (lf 2617368583) (lf 2617368583)) (node (lf 1417261) (lf 8265069181109560524844) (lf 1417261) (lf 1417261)) (node (lf 12249124504285802504266) (lf 936849886690279432) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1080994218402152620) (lf 140749434224690) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9731956871) (lf 13826023502) (lf 9731956871) (lf 9731956871)) (node (lf 12953460909) (lf 13422395464) (lf 12953460909) (lf 12953460909)) (node (lf 1728659) (lf 101167015542804) (lf 1728659) (lf 1728659)) (node (lf 7852679253) (lf 1153055658985029712) (lf 7852679253) (lf 7852679253))) (node (node (lf 12282224791) (lf 8855364976076177129488) (lf 12282224791) (lf 12282224791)) (node (lf 101717040758936) (lf 950357388916310052) (lf 101717040758936) (lf 101717040758936)) (node (lf 6241820749) (lf 936838887815741476) (lf 6241820749) (lf 6241820749)) (lf 3408153)) (node (node (lf 10847144912192706764834) (lf 8855301933377975222302) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 125908377215173) (lf 127558314950716) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257831) (lf 882798990016872490) (lf 15638257831) (lf 15638257831)) (lf 3359063))) (node (node (node (lf 40134926016521) (lf 13087522846) (lf 40134926016521) (lf 40134926016521)) (node (lf 130303739125925) (lf 8265096208204882935862) (lf 130303739125925) (lf 130303739125925)) (node (lf 8781650092566125297862) (lf 8560226073697495678984) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974385) (lf 140750240546878) (lf 1974385) (lf 1974385))) (node (node (lf 1225005488064806920) (lf 6715326490739862650896) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 102816619585683) (lf 15033172044) (lf 102816619585683) (lf 102816619585683)) (node (lf 974919) (lf 140750239547412) (lf 974919) (lf 974919)) (lf 1693419988264484952)) (node (node (lf 119309428007049) (lf 756688305382555672) (lf 119309428007049) (lf 119309428007049)) (node (lf 137451705688234) (lf 122606687060006) (lf 137451705688234) (lf 137451705688234)) (node (lf 843877) (lf 1153035864822644772) (lf 843877) (lf 843877)) (lf 3211559)) (node (node (lf 22542605918217) (lf 10604183582) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893165191) (lf 140753059438696) (lf 13893165191) (lf 13893165191)) (node (lf 108807751488355205487820872) (lf 1153049059365027882) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3211625)))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 1204357) (lf 1204357)) (node (lf 101716705222821) (lf 1008898681950797864) (lf 101716705222821) (lf 101716705222821)) (node (lf 128107132035269) (lf 6494001586253917896712) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449960491) (lf 1098975073886765104) (lf 7449960491) (lf 7449960491))) (node (node (lf 1138699) (lf 1008913531397734458) (lf 1138699) (lf 1138699)) (node (lf 12819193999) (lf 12483231802) (lf 12819193999) (lf 12819193999)) (node (lf 53331750395921) (lf 1153018271159943182) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192074417) (lf 1044949469739221052) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14026940553) (lf 8264916043329066860560) (lf 14026940553) (lf 14026940553)) (node (lf 11437512784544503578646) (lf 950352988990685192) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5973385289) (lf 8560054952304818077732) (lf 5973385289) (lf 5973385289)) (lf 17248821441)) (node (node (lf 1843359) (lf 927825094175735832) (lf 1843359) (lf 1843359)) (node (lf 35738356260913) (lf 122607895969840) (lf 35738356260913) (lf 35738356260913)) (node (lf 7852597349) (lf 936839987327369254) (lf 7852597349) (lf 7852597349)) (lf 3375425))) (node (node (node (lf 2483200005) (lf 878301992559493136) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 100067101294636) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 792708305234821128) (lf 5302231115) (lf 5302231115)) (node (lf 13429734148749317144620) (lf 9003074054247129382960) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 17043571204107) (lf 1080973874818842696) (lf 17043571204107) (lf 17043571204107)) (node (lf 62125695672361) (lf 8855392024062220468288) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178546321) (lf 101166210138132) (lf 132505178546321) (lf 132505178546321)) (node (lf 8892402629997261095088) (lf 1153035866567475262) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2080579607) (lf 900799095412162576) (lf 2080579607) (lf 2080579607)) (node (lf 7010591510958326464662) (lf 116009482878996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761883) (lf 7674647265562168016932) (lf 761883) (lf 761883)) (lf 3293449)) (node (node (lf 1351717) (lf 7600878300367170224158) (lf 1351717) (lf 1351717)) (node (lf 1153027620231119024) (lf 14966784060) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443547813) (lf 7674638261661448142890) (lf 16443547813) (lf 16443547813)) (lf 3391821))) (node (node (node (lf 13355786375) (lf 10201096216) (lf 13355786375) (lf 13355786375)) (node (lf 33538124898341) (lf 123156845821996) (lf 33538124898341) (lf 33538124898341)) (node (lf 61028197556295) (lf 1098979473275912200) (lf 61028197556295) (lf 61028197556295)) (node (lf 13503521126143666995278) (lf 104465953177660) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10671480971) (lf 15033720928) (lf 10671480971) (lf 10671480971)) (node (lf 16174686377) (lf 116561655005256) (lf 16174686377) (lf 16174686377)) (node (lf 102762089264516544363790356) (lf 1098976173398310932) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 134706416615636) (lf 1153052362329145452) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1261021641035644936) (lf 1008885489422041104) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 34638710399027) (lf 1004407181514620964) (lf 34638710399027) (lf 34638710399027)) (node (lf 1843423) (lf 1098968476816998436) (lf 1843423) (lf 1843423)) (lf 3522841)) (node (node (lf 12282306727) (lf 927828389892030494) (lf 12282306727) (lf 12282306727)) (node (lf 954873085387358340) (lf 17181597756) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16577781927) (lf 1071950177185005610) (lf 16577781927) (lf 16577781927)) (lf 3318163))) (node (node (node (lf 79791760605869319544422404) (lf 927833893154439208) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15906250925) (lf 131953610063926) (lf 15906250925) (lf 15906250925)) (node (lf 8781650092016033906830) (lf 8707908112678497615880) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856913489) (lf 1098992670636671056) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1225023082331250696) (lf 8264852992934283558928) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 1089973376620322978) (lf 8855446074954330406990) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1777875) (lf 140751447654420) (lf 1777875) (lf 1777875)) (lf 2056435)) (node (node (lf 3959676955) (lf 7822194189957278826520) (lf 3959676955) (lf 3959676955)) (node (lf 4094124077) (lf 950356289807319082) (lf 4094124077) (lf 4094124077)) (node (lf 1892581) (lf 8781713118765142343716) (lf 1892581) (lf 1892581)) (lf 3457321)) (node (node (lf 57727112241161) (lf 102265856147496) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874309) (lf 639585917903945736) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205353373736) (lf 828760199782613040) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3178861)))) (node (node (node (node (lf 1204359) (lf 3473785) (lf 1204359) (lf 1204359)) (node (lf 128105521160357) (lf 8265069178910537269288) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595131529) (lf 8560036922513145774088) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 8560172052492199690288) (lf 15906726091) (lf 15906726091))) (node (node (lf 1663115) (lf 12483584058) (lf 1663115) (lf 1663115)) (node (lf 16040583335) (lf 8855337980866691924032) (lf 16040583335) (lf 16040583335)) (node (lf 62127843385361) (lf 1062927584633257998) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419347177) (lf 140751447654460) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3422724115) (lf 7379517363785671557136) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957927) (lf 116007604027400) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120967257) (lf 828759099465662500) (lf 8120967257) (lf 8120967257)) (lf 3195139)) (node (node (lf 1581201) (lf 1008889887468552216) (lf 1581201) (lf 1581201)) (node (lf 175926223028272) (lf 950373882396278832) (lf 175926223028272) (lf 175926223028272)) (node (lf 7315693605) (lf 140748628918310) (lf 7315693605) (lf 7315693605)) (lf 3506497))) (node (node (node (lf 11074084997) (lf 1008913528579162128) (lf 11074084997) (lf 11074084997)) (node (lf 10994736881380117200906) (lf 7600959372857044434988) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15772278987) (lf 8707655911099364409352) (lf 15772278987) (lf 15772278987)) (node (lf 13429734148748914294828) (lf 936849889508851762) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 43432789794823) (lf 116561319460940) (lf 43432789794823) (lf 43432789794823)) (node (lf 35737416572945) (lf 123158187999296) (lf 35737416572945) (lf 35737416572945)) (node (lf 1080987069898670224) (lf 936842186350477332) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16577896691) (lf 8707908145663846449220) (lf 16577896691) (lf 16577896691))) (node (node (lf 3691241495) (lf 8855337954478412857360) (lf 3691241495) (lf 3691241495)) (node (lf 9076653868811560468630) (lf 14160461844) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827019) (lf 855785095276511268) (lf 1827019) (lf 1827019)) (lf 3293455)) (node (node (lf 125905692565637) (lf 100066161770526) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630403) (lf 122609506648144) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 801734196187250730) (lf 7449944167) (lf 7449944167)) (lf 3359055))) (node (node (node (lf 11208417415) (lf 878301993499017246) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416805) (lf 7600896327959819272246) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929432590) (lf 1044909887320457224) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192090831) (lf 129754720993340) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 13892706439) (lf 16107044931) (lf 13892706439) (lf 13892706439)) (node (lf 106114751766697) (lf 13422755912) (lf 106114751766697) (lf 106114751766697)) (node (lf 118761551708356) (lf 129754720993300) (lf 118761551708356) (lf 118761551708356)) (lf 8121147447)) (node (node (lf 1261056275853262856) (lf 6198817661073102192664) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 67624059232307) (lf 1044957720103157796) (lf 67624059232307) (lf 67624059232307)) (node (lf 12986944728738600517712) (lf 7674728330355460833316) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490079)) (node (node (lf 127005875314855) (lf 8265069173412979130398) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630279) (lf 1071972722542493758) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 1153025969620500522) (lf 66528037642343) (lf 66528037642343)) (lf 3473761))) (node (node (node (lf 110512261111943) (lf 13087604776) (lf 110512261111943) (lf 110512261111943)) (node (lf 12819243179) (lf 109963645616186) (lf 12819243179) (lf 12819243179)) (node (lf 62127843434573) (lf 936826793187508238) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722695729) (lf 1071986466035187820) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14026940559) (lf 7084306408210998558736) (lf 14026940559) (lf 14026940559)) (node (lf 4094058533) (lf 13825409102) (lf 4094058533) (lf 4094058533)) (node (lf 1777815) (lf 747687702123823140) (lf 1777815) (lf 1777815)) (lf 16846250171)) (node (node (lf 34636696870927) (lf 8264979098121896673304) (lf 34636696870927) (lf 34636696870927)) (node (lf 35738356244511) (lf 116009885728810) (lf 35738356244511) (lf 35738356244511)) (node (lf 1876131) (lf 1153055656032239652) (lf 1876131) (lf 1876131)) (lf 3244331)) (node (node (lf 57727649128457) (lf 7822284270745919422504) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485877828) (lf 140746615324680) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789388489) (lf 855785096081817648) (lf 132506789388489) (lf 132506789388489)) (lf 3342701)))) (node (node (node (node (lf 1335435) (lf 3219847) (lf 1335435) (lf 1335435)) (node (lf 128104984289417) (lf 8855392010868080934952) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107668906121) (lf 828755799051681800) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943787) (lf 8707800048277673082928) (lf 16040943787) (lf 16040943787))) (node (node (lf 1187979) (lf 927847087293972544) (lf 1187979) (lf 1187979)) (node (lf 1071961176731369638) (lf 1008911876090331200) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 101553901350691461164236816) (lf 1153051256509267982) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 141303419347121) (lf 1071986461069115452) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 46730922074131) (lf 102264245534736) (lf 46730922074131) (lf 46730922074131)) (node (lf 105015777091735) (lf 140751649439752) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120901657) (lf 7674638258362913259556) (lf 8120901657) (lf 8120901657)) (lf 3260675)) (node (node (lf 303139) (lf 7084306415907579953182) (lf 303139) (lf 303139)) (node (lf 141300197744825) (lf 1062965522348212272) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906709733) (lf 8707908129171172032550) (lf 15906709733) (lf 15906709733)) (lf 3195205))) (node (node (node (lf 13221798021) (lf 9663963152) (lf 13221798021) (lf 13221798021)) (node (lf 129205167038635) (lf 927836086473424940) (lf 129205167038635) (lf 129205167038635)) (node (lf 59928820162629) (lf 7674647250169005228040) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175177957) (lf 855781789896507442) (lf 16175177957) (lf 16175177957))) (node (node (lf 9961593097067841052678) (lf 1335372) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 11215908654132547092496) (lf 927851479636213832) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 696403) (lf 96761050169364) (lf 696403) (lf 696403)) (node (lf 16846315699) (lf 1153049061915164752) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282175639) (lf 1008885487811264528) (lf 12282175639) (lf 12282175639)) (node (lf 106115288604825) (lf 950352990869733412) (lf 106115288604825) (lf 106115288604825)) (node (lf 2056395) (lf 1098979475154960420) (lf 2056395) (lf 2056395)) (lf 3490065)) (node (node (lf 1026913085091496068) (lf 102265185058846) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 55531042086981) (lf 122608297689148) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927719) (lf 855785095679164458) (lf 7449927719) (lf 7449927719)) (lf 3244369))) (node (node (node (lf 13745036271623) (lf 1008913529518686238) (lf 13745036271623) (lf 13745036271623)) (node (lf 11068532865974057410596) (lf 1008906378532192310) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 114912858267791) (lf 140746615652360) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194319) (lf 936853188446388286) (lf 16175194319) (lf 16175194319))) (node (node (lf 26939175854089) (lf 7822104113566684741648) (lf 26939175854089) (lf 26939175854089)) (node (lf 132503030800529) (lf 13825065036) (lf 132503030800529) (lf 132503030800529)) (node (lf 974937) (lf 114354578489364) (lf 974937) (lf 974937)) (lf 13872496543863466164312)) (node (node (lf 101715094462601) (lf 7822131139562495524888) (lf 101715094462601) (lf 101715094462601)) (node (lf 138001528610987) (lf 140752454975524) (lf 138001528610987) (lf 138001528610987)) (node (lf 1585320401457315920) (lf 8560226089090658467876) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3260709)) (node (node (lf 127005875298439) (lf 116558836432926) (lf 127005875298439) (lf 127005875298439)) (node (lf 13893181639) (lf 140752455237700) (lf 13893181639) (lf 13893181639)) (node (lf 66528037642313) (lf 8707800044979138199594) (lf 66528037642313) (lf 66528037642313)) (lf 3162467))) (node (node (node (lf 110512261177481) (lf 837769597188259894) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879637135) (lf 12482871354) (lf 11879637135) (lf 11879637135)) (node (lf 44535523123217) (lf 8707601871202370748430) (lf 44535523123217) (lf 44535523123217)) (node (lf 13577312605488242360368) (lf 936853181466918972) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 114910844559503) (lf 7822176171160722800656) (lf 114910844559503) (lf 114910844559503)) (node (lf 7852154917) (lf 14228062292) (lf 7852154917) (lf 7852154917)) (node (lf 1827015) (lf 8781397866791225835556) (lf 1827015) (lf 1827015)) (lf 17248985325)) (node (node (lf 10551960982613777367054) (lf 8265006119719660945432) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575611) (lf 950373881993625642) (lf 12953575611) (lf 12953575611)) (node (lf 1892515) (lf 792724797909237798) (lf 1892515) (lf 1892515)) (lf 3506477)) (node (node (lf 101716168335525) (lf 105564391079976) (lf 101716168335525) (lf 101716168335525)) (node (lf 99135754527527676485861384) (lf 828752500516749320) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1080992019110461640) (lf 1071957878195994672) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p33226 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e641cc4805900e2012806c1e71859402e1e384d49f4b15347d2500986ee04bc7d1c3931f463eda198c51f0661401e7fd86e2a00b154c0a38186a0071b0c7e950018e1a0b4c1d74fff85320d2c19a4fdd8d9616227d4c5171dbe1b247d4433182a63e5c371432f865e142419846df9fba1b7a7fec17b1f460e5a7fdc5ef10213fe636486e29e9713047a54ff7806a02aa7facff5061d1e1e41287869feb31ac3c347c7904a1f1c2764ff38fb21f543ed881510321d24771830702a51366260852509b13fc636186e29fdf153c25585270ac91e663cd87988f77201c3dd4fed812602aa7f5c06502ad3ba636b8ee89fd3177c3734fe58de63f927f3c4c50a813f961c1836506ce0ba47de4fe38b8e180a7f0ced500493f7e254846c9fbb139c1fe4fdb8c721bc43804fc58f1e1e5c41287db0ea21f647e2817a9fb30c146994fd78faa3f5640a87489f4b3e940bd4fd38de61c0a7e8c78f0f2e20943ed87510fb205ec297855a8f8704cc1bd85190a9205bc7e4817a8eaf1d5c3e183949f9f130426c4fcd898213527e5c7db0fb13f2677d81529f8f04bc7db408d86063312045c08b001602327e2c4e10ab53ebe28984bf1f5d3f0e76f8fc187263efe3ec87c38fb61e5a3a3c4bf0a2604bc09381530e8a1d1c41288230ea21f0c0bd852f09a13ef612185889f7714642ad4fb987be10a27d8c513097e150c7d84fb78a9a0ddc0b7817a9f63049c7d84fb587fe1e9e3e188230f4d3ece25f850d1f6313447878ede9f5f13440a98fad8f86208c3a34fab8fb61d5a7d4c6e31f4f1f643ed88189f4b0e4c7d1c751104a1e3a0d9c03303653e8629184d69f3f147c0ab4f9d88723c027cdc06d0ecb1d9440e87289f3317442e7850a9ed706a42e88f6a9f2f20647cac7db0e993e4e2d086009f23168c78c86049f1f167c3234f8d8c32025413482449f17183c7c4c09104693e1e196850a9e5b07047964f85835a1aec1784f83835a1afc17847a38f9e1e8a7c0cf690eb13dfe0d6857305e13df61f084289ef7170c2c44f7984c209127b8c6691ee130563348c149eef0f8c0124f758766132c1e14f73835a005c1784ed38c1e3b4a7b8c60b0c5d3dbe291850a9edb167c3004f6b80b207827b1c7850fd320343f44c6b904a203a630c7770e3a3cd2389c71300111c5e38b8008987f20343f9474f82ae1c9e393874e982b182c2db8c14837f069c0df4c158c5e15b43f7881d0fbd06fe2d281be97eb069c0df476980aa142a1eac3b507a9071e2d781bb834e06ea0e0cbf5182a071c1a681a71ec616bc0e0800f1e8e1da25facc15038e069c1328c251ed630fc6238c55069a0d44630831505de1aec5fa8c6a9ed709946128c15038e0d4c62a47f78c6e1c9639287f69ed320743b24c15834230547b481ff188d06e60d382470371071e0e38f699ec23d8e7b18c6a9ecf069c01f85b1037d3d960d381b9807606e27b1cc5517eb0c1c5fa4f61834e16bc01d81be9e7b170430047158eca1c543f7862e838f071c3b4cc3f17ea0be462a471d8e3a1da20e3c1c717e93cee30682329e73185430b85409def0b043bac765103a1e020efc589004a077c2c480250db61c660a48334838f071c61282651e763d5a0e3c1c706161c6479c8773834e16bc35d81c1001e0bc238ccf3d1866091c623821718ce1c64634860d0b1a19dc11987730e2a1fbc77b471998aa0c1c63586ff18d9071e0f18f61048e311c0ff8217182a319c2de81c70ece1c643ba82330c1a09c46344f61988e078c79e8c33034e07fc10b8c1518ce16f40e387670e321dd401d81c10b5631a4306824d04653d7e3b38f5d903e1dd27adc5af1eaf069c7ab4f59834e07027abc03b03813d561da803f0b620f427a9c1a1038d3d460d385a503753d3e40e87729e7b09ac0d38f3c9e9b13dc19a4f4b8a4613627a4c80d0f413d1e35d82f29e8b069c0dc4f43834e00fc2d881bc9e831fcc3aec80d0eb93cfe310809d04893cf65fa8c47041e06ec79dc5af1e7331ac1838c549e6f1dcc40e87ee9e6b068c02381c89e671ce4798c8250ea13cbe35d86ce9e5b301462a830317e93cae7978f2d1e56122423989469e5f3cbc795893708ee24c2797cf2f158611e45654f2f8922121455f4f2d892e122c23f8ada9e5724f44a0847d125d3ca6182830917e53c9e02285bd03913c9604e85409e47162432d86469e430e5c40988150f25182640387aa8c0f18242b786069e3f153c26085210a153c760f681e5180d3c6e2a88f029e33104c201850a9ce73c6433d86791ce53c666fd86751bf93c5e30d866488571bdc37a8588884b10ac27984249e2b069c2d881c08c37187430d85409e2710dc2a0861b08dd3c4629481689e1f1f4c2f7c8230f8517b62f785670bd93c3621784429e1710e42374f098de63c1e11c83669e0b153c2508f0387be11b2780c3df0a9e12842344eff8de61c1a77ec1571df71d4441287449df31b6c2c44ef78c1a18ba77ac5b70c1e193a779c141030d3bc60da85fb04493bbe2d085fe9ddb0dac1c94eeb8c7a19142c44ee985ca0c3a0aac12702a93b9e04084269dcb0ecc249848d07813b8e28f86e29dbb0de476e4ee18cde19ac74c4edf8a9214342a1855a9dbb04dc0bd4edb8a8a123c2214ed98a92126428c855e9daf15142a4848f0aaf14642ab4ed5812e1502769c1a306a208ca768c19f0365) (ReplayFast.packedGroup 6 0xf5286fc0b301d143763dd87d6a1b713a422950d986f605bc82c50d78a6605e286ac3df096d434e1bd8ee8a1a3184c32350cf809a0892866c03d2141432e29f8706a1930eec2214fb5877a151c7da84cea18f401c26850c5807a0f42861c65f08cd42467ea9090a183128c84350bf87b202cc85f909082a3054426850bf8f520ff285ec3bb09ad423628e86c309b60eec1fcd08d07f142ee0eb86db0ba542e601c8084a16f04bc28f842f016605e43a987550fbe1eec22984e71fe23f3a85ac6f3215142ce0248084a16304bc857c0b3104142b63dd8754a15740cc2a050a98e0a1c0c2a085a70c2e191a842c5192109429e0a990a589d61b8a7d6c5330885053e7d6814ea14709041b350a19daa02aa84fc6c9024e0cc284ec5210ac9426e2c48657886e195c23350998c1616342f48631212f1f843f35095a1063e5c814509383ae174a3d3c3ff0f4e1332848c7530f722082847d0831f2e414a0aac51302a942362748156a11700d40558015010942263618fce88cb186c232843ca10f0f7c2345085824e41aa841c13302ad42061ec8452a0ff00e41e7507d8bbe1b7a411c14910453c3e78784cca0f71f447988178a0d7150c83550798282009283bc5190abd41d626b8fcf20e716b41e84ffb9ff61332838c42f08a541be2998452a0db164c768506b8ab21f4c2f78f3aa0d3156478784d08a6b050408d435786ae14d2833c60b20cb1c843e550638b460f42228c42f088219a422841519f5a0542830c1cf05491c660ea8718a0bf177c1ff4f798fbe3de47e883bb0d86136a82ec1cf04553f160ab8fd51f89411e7d3855e9fbf1b9427383f69fa3177c3744fc58faa157a7d9cf311f131f442af4f798f521f7c2ef83f709ce1b9a7b8c42f08a13cee36484d08197032c8284f27839e0cba791c5a307993c76014811f0e2f01b438b872a9e2b0f7c2104f138072135a61fc149104b013c285482382860092410c54b208d207e3098f22903b15247e848158a923f12409c5431f651d1e2a68746901b1544789480780763c52400c307187d056615581588fff15447ef41b38b3a06ca3fcc58d1ee11fc60d58f788fdb06847c447e383d63c723edc1ef1e4d1e6e0d18f3a82fb15340be41c5834207122afc5490abd07260d081c8839b06840e64235834608d2118c1a3046108ce0d18232846f068c11b43c187660f021e1c3b307850f161d983c488a7152c22944d1897e1342266c4bf099915762a4855c830315340c041798a9a05e20bfc54d02fd11662a5845888af152c22b44518a96114222ac54b08a91dc63cd87708e7f1f6c39f471b901a1c6a396c80d0e591f2640f87c88e2f207c38b479f903e1e7a3adc81f0eb51f8640f87f08f63201c3d8473d900e1cf23b7c8070edd13b640a84ec8fbf2054409472390461c8a3d7c8230f5d1df6411877c8a6b209429a478b904a1e2a3c6c78d10011f3e3c687ec8f4b1e343d247c18f9e1f0239bc7cf0e6d1cbe3e7872e8ddb1ffc37647438ffe1d0a2b6c81d0ad91c4e40e87128f9b20743fc46ed90421bb22b6c7df0ad91f2e3f1856c8f931f842b645358f9614d2391c7cd0a6913b63e484ec80131c8c004471f8e3e002238dc71b0011416e2de81cb8342072a82cc13702f715340bd45598a92156282bc01d05e5415635d811906320bc2829c6d71dc53b762a68edc9e07128c7814fa189823e827c5c1a31f153d1e2d78f2e9e1706b47a34c058aa23c2a1e6c3b507990f4e1da83d28d831314360411b898e046a0dec1a7037907860d481e08acb153c2b244db8982136a26bc4c109ad10f61dc843c879f0ed41e743d1876a0f42234c55108d10fa61db83e8848b06ac122446b8aa211aa233c55108cd11b62a8846c88df154423741c183823012179c1ad05e50bd60d682f485e306b417842ef835a0bba828c38520093e360d58f8c9e7f06ac79f4ef38aa63bca827c039010541360a38389030f154c0c3504b825e049c0a9504987c2142a823c1790a66114a822c3df094a10a2821c42f0881410609985578a3215240ab8fd70aad1d3e3a787dca07f076c2e9503d806a020a81dc57b0c01402e26086cd201540de093902687f717941fd5025813e00927ddc55107be142a61fc3091a691f66205850a8f670dcc1b247ab89962e8a3d0c2bb0cfd1d3661f87a08e931f6c3d944d58a923eec3ec87d50fb6205440c874920490fee26080690a3e40dc27584e702ae1d2c3a688070fb61eac40c83fb0dd20eec36184d4a073201c27387ab07f9409628f80690bca40922adc5490ab540de260851f0bca40dc37384e9102e201c3d583fb0776135a81bc51f00d2179481ac1571f2e1b9a811c54d025e05ea635c47b20451d4627087508f6f31ac3db50338de21bbc2c447a9902a1ea2818c3411cb940b631f902ca05f1d2440a8793072540968128156a05b18e42c44f038cbe3c0a520c473148140ae7d386e6a0531b5c3734f038aa6036478144cf897e133a813c6c91f5d3ff62a68ffc8ea315341cb878f0f26209440a8751102605ec812c4eb0dcd408e1ec83fc8e4300243e78720a04304bc0a9501f80c6055a80ec3fd183718243a547418f361d02605cc71181607a460d501b904a1eda0acc2b9056e24420a7c15909c2053a80cc70b1fdd405e3c3878ea02b3f543c950138bca146c03383d908fe0ff2808c7dd201f)) (q (ReplayFast.packedGroup 6 0x1f3c3b652138092036a908c8fd08ea23ea5dccbb9171e07cc5a4520f83e607d4616520d8492482e0158ed0a4131c348f6520788223d52902c60f0586457411a5203808e16f4900c2c30eea0722663d201198e0c0c694520185f20bdc65151ff87b211ec22948b5916e22d401251fd81b24142565cacb158611ec56d51fb82320ca41784abf891a2afa8fcc47708fa2b0255fc48109262afa565c475090e2b2a8fbc65b07ca119a86fc47921bd47d628a847b0ab147ce28a855e982b163460a4fdf8a36177c7ef51f19f82156a8f7c0390b46105c1e84e699cd637e433b8e68a3db18642d582670c8d380e69d8c4903ce36226ebc011003e02aa6d6c247015533ce2d485ad0e11303e1f78ac297f3303c0f981ed03ee2fe2607ccf303ea07a46074cf399e62ff268dc517091a45b2465c6831ed9230e6d68d1b049e380a457c3531bad22b645688c3115e123445448c38926121c45d48ad919622b423e88c2a0d3143483451eb8e821f728f4c33f068d344e6898d71049a34928b5d16b0dcd33ce0f78cf2a3cf08447a251e58b5606ea8f1c5c30db9478621082210845477e22a852b0ab147762fe915aa3b715142ac51d98df215028ebc545091a15628eac28b044d3f5e28c849500ca157c7eb9082a3a71f5476b51d1a39e12ca004c0090785473e35a84610d59470e01f84d6a08f04247124fe98fbe470a188c5170926411c7f441a58342069418851cda2fe1f4a8e5c52322b547262f9865d0d65471e3aa87bb0ea615348e34c1b8a3e177c032815718360ffa8e3c0b307b213b42988452a38b147c0a951c3a112414a8e0ceeb0e0946fe62f80df193146f611c8272a37717cc0e985d2a37310e401251b788da46d62838186a367185c21e51b18a4610a28d7c11b004946b62ea86e68bff15e42ff51ab807a135a8d4c59f044d030e06180c7004945ee01d917aa31f201c1135145888e11242189145078544b628c855a9fe717a43e787629dd344b42f449938bfa1aca3e2c4f70a0e109a3e1c5931da213467c081c8867f3ba43e1833f0336264c7f9918f0d92150c09384d10bde20443e28727214d463e7f9833f1dd21f0c19c91691f51462605681c30541409e2c086cea04b01fc8c74ff386723ba40c6911914d22a1482c89de9f933fcc2ad4ee995fe44647744faf814a4092774c19b067e0ce44ce8a71031a049c8c447c383360cfc19c87c314d6265c57c81270a2606344f091191f922a1a541d1010781299e6db8961849237c23e1c19b067e0ce43e18973031a258482c911912ed1f0e0cd833f0672299c88c87c3031a27723e1c12713262a0c0a987450f0e06344d989bb0f863ba2541c133031a26ca533c33f0336264c19c8175025e446453386c9024e3ebc0a9852f0e8a3cc4813902294cf299c82c8a82a2330e741d586f32231469e2f4806d234b1cbc3f551a388c212da8d0c475085e1152869c6430e094166869905921b1467e11c8362a0f3051483c4ccb85ee332a8cec6ef05dd45463129150a00f401c26650d3826e434a8cdc5810c8d44f621e8540a0b33eac3c44181a27a06027e4c16f06f604dc7e49058a31f17f42578424a04f1f0c8c48a708f871f0c5348975136e29b42a1812f204d1f0e36b918f1f521f0a8c7d18f15114666124825704aa37328cbc24f04a2382a8cac57b0d9d464e2d78f588f8729a454289df0f8626528c8c6c915f5463e1bd89e29327145c4c9518d8c8609ca8c5c0650aad46265818a8f13ce1f0c4ce49938a22147c4c951878a8e13428c2c419080e142a8c1c5c50b86142a7dac4891f6946062d786cea2ff1ebc22351498b4245227ecc1a3049206ca726c24f04aa36d26bbcd771c9a3f647234e4d85f60bfc6a84d779aee3934753517d8c8602aa8bdc5ab04e23d628bcc6d7123545de0998ee8a2eb04cc0a951738de60d928b8c6c90a8e431a267c3bd099d45be36b8a68a2db1b8c8b5cfa70ab145a636b8974a2cf1b5c5365165812208c2726c2f71c99458e1bf8f06a2c308e41b4515f847e16228aecf5d0f05456e1ef84a30851456624c855ca2af0de409b881d0725444e889855aa2ab0f247d0515388da13cc2b25131a26210828a8c6490d59441e19c9106a0bb0b3482e40098f4a00228a7c06301d9453604c8024a29701dc01251498b3e1c228a3c0d908dd45162b6879ca2871a842b25141894e44fe32f86b2a27b42b422b5119a2323f4a89dc381200144e618787870e8944de026903ca26b123c24a8a34a2670bc400e800f015544c601c83d4a25f0ce416e83aea25b1f3c004512b86e60eba894c2d306fe0eba893c5430ab144961bd816f0fa23cc482c5123859a44860e78224a23f08ac03b8079004944762fa85fb0b11446e0e88222a2330d9438286bb0b4e1b3a88bc5a7222b184c2c451139f4e414a888c0630aad3e5603190f310323e540ab50d78166435c22a510f831a26b2886c24306cd442e0598178a213070c1885107859a0eba882c381075d440e0f88e00a083018c82051018f4a1d8a87fc5a907a143f60599080a1b7436c0bc50fb90323f2c2ad50f98a4a41d287bc505085143d61ef8466a1e717843744fdf8fbe1ea47ef50f1807a0f3a877c5ad07a543b61ec8f708193032401250eb830e43a606780d30049439e1ec90ae8dbf019c2f286dea1cb197c3ff50e389e6141c0b450e18b62) (ReplayFast.packedGroup 6 0x26fa97ad17109d640da979c52709423ee23a8c16f06ee1d4497452f182b20ac44f452ef885e02cc0bc90ad08a5405e15c82b313d10b8e784916106e60b8c1cb9017061d40261b59008a5db0dc41588398a5d70de4097908f20a6203c40d8f310f324baa8b0c6f322c14bae0bf80df072d4ba60b783771ff940de2a39036a5cf1b6c1f28f1ea5cb0e0c78452e3a23a452a8bfc42f016605e4075852f22fe1cea8a5c52709420f7c21084290072452a314c6290c4e1f22970ce110ac6381a96fcea30ac63a4296ecdf90ac6380277dc377025e49dc77d8f9ea5b7147c37350358a3e40d296cce530ac63972724c489092224826d8cd23232e36c271cce571b820d4c71c4c858dae296a63fcc9718fe093c6424db99b72375472483531d0136e696c8dcd069e36e296cc35906a2390a96bc2450ae23d6296ac3b70986142a89ec01d098e44f27fdc5111ff53db67b6859f24dd4b4e9698e2b0d3238c2969c6a30d3a389a968c0c703b24b22967c27704ea0cd2689cd13259e095c1248deaa59f38bc1288db29c3304e408d4d1d9c0a347412d8e18a59b04f402d4701a3ca06ec2d78700a597381470784cb197d4b261f1805aa5670ddc95952c78852108c962c5a307a94aee29292baa587012401a80869ff314447fc40738922123423b894480e301c400080728dc31b8426f86e8a583197c87a52bf8a8e14442ef83bd1ff73fec374500795aa29bc57e86d7200d215e0688c0490ab215442b8024a57b090411c80aaa5774aa47e786cd2189401e28d8547077a1b2480350278ae2409a95cc65f1e3545c628f812722e14ade3798f0906ce090405544cf8a8e133a95ac57f035206ac2c18665053d4ace1ba89b6a407146c3ef87a90dce1ba427386c30d920fdc4ca83bb19fd2c2e5858b629ce707b49014e699ce639a280fc51f203d3ed62878fb4a11f147c84750f38a3e43ca84ac51f21293f4628a8fd0a53f186494f4b9d83522e72565cabf159547e624091f89e7b168479e50698a8641a2906c1f12419465e1249196a053147c81450838a3e420a944c2072511232e2e088caa3cf00dc8f341b3833e06ca8ecc52109ad402e291900aa37311b423583e723713dbe2608f6ea0d71304232c5410136119275ec42f23fd39e673c8e57060a34f267fc5211f9931c61da83b70afa15d429384ad0842108c03f8600981731c460581ef03ea33fa6d0c5512555360675d8e1d0cda3af26b5c51720d5346e10881bc98e331c46d081e71ad533ee2a28d1a982f0ed41dc84c323b23f325fcc4af25491f8e5fc8d810fc633ec0f88c16a5630ed41db8529084d44161639104a55f1bcc382496192c234aa956c529076a0edc2fe8ee6a5570ee426188b38de61502455c8b308ea121c45548b3916611ec45452a98a4a135a953c3b9098615028e6c54508ea10bc8e691268f631ec43eb52a5876a0edc03e92a38a52108a6c0cbf9186a34840f38d80a543084c7a8529f84c6191a941c8c111620ef446447f1812a1fc27d9c43908d13c562518f1496e3073c1c18334921f15442a7890f16e2291c23f8a3896e3120c24a8a36921f15442a7890f121a11ec4844b459f6605fa5a0cb4516e22de412a8b4096e3092c9414b4597262d141278b70a53b0dfc7c6529b8aa2153c08284b6a5331684302528180162e8600a80aa96b74a045ad825504b62e825adcb4504b22d6a94bc03d252b16a41ea5293924e2a7c948c48b15294a3e5af8bd104aa2e9a943d28716a5196632e86590b114a365a9928b9702093c5e25201923e0dec48d4b6b8aa2153c25b4b578aa2153c25b8be4967b06b40d58368963b188c2c44b0d812a0da23edc047240106860d087da96172c2c3528b6d16be079c5904b0b961a2cf45ab81ef16152c365b58b0d03d22c725b5c1e703ea2daa944c103226d494e02680829627494c5895287973209545e25285903a0e5a941c24916994a065e58b9304ae2d3293fc54f0d3e1c4293ec20b0d5d49ee8088edea4f33e040e2527782de408a93ac5a5043200dc0de525b841a496a939c64f0f9a1f92938c72f0ec149be2bc8646a4db14e47835249847a08ec5ce924903c1494e9298b1d03e22d5a929c1f324a549ae2e38b48971f17340f04b498d2e3db258acb8f169207c458a5269883a021a933d23505452e762be81dd00492c4e5a28b1303ea2e72932c5c703c1498e026804905414986479925f86ee247a921d243139149763ac8f4f1f152d965c78b6503ca2d2292dc5c724b301340f052578c1a08d292ac101033940d60979034a4a707dc5854f379e6e3e2a5b1d25316c62c4c0f38b44a4a7494c0f281eb1615494e58681f1167949463058630a49f113477a524da49a493c59e81f316d5493e0f681e516ad49365a28b9d03d22d8a1abc53921a50d561aa8356a49714e42a991610715492600d8588a48f27bc4ff855306ee26aa922c0452449490e1bd8a74a4831e0c161523f812208d20e5c045039548f61fa85e8a46b15442a99234a47703dc8d15235812648d291cc60f046948de06e82c2a46b03c490952338ce248c62db85e8a45f0394161522d86ba0e2a915c047244948a602381c8a44f17042a886130d061992912c5bf0391488e0489204a443024c06d521f808e16f40e4521d8aba157c29584dd08a5449e2869126a43701b43968784a433072490bc5e9242b))) (q (q (ReplayFast.packedGroup 6 0x95468a47279faa407a36fcf4b07a2136a304d059151115261f689e307da26641f687cb14da18240cb837d12a2257c38686f30a9244bc3828ad3011645ec0328c5f181a0c0c5fb4609832e2a244a888d1119e257c3868fc9149e0d5c32187090e0a1b0c36690330db6028c05488230c122b4c1f08f6e8c1304bc28f848b00ca055c3a2874b0e4e3cc4304881b24ee1b7c1b9912f144d3f261b78e5d06720e9c51382ad1c212c360ea84f300b52bb624583d925dd26be11c829e92bf4bd457d4549a2aa2c32298c5e50a8e0ef47fd443181ae00921f6c7cb0a8a145c218830b0dae0fb4298854912b6121c473855912be1f543ef86e30d8626ba2a4c5170a8a43ec3718ff90d86444a298c1970a9204cc36b830b0a2e45443ea87df20a61b0c29889af89b63d543868703264246746bb454982661b5c18585170a623d2c3618aec8a63145c2a291e90e1a3f2472e43ed88621f2c1f681970a2e15142ad89af0a621f421f6d3050a2e4c043ea8fd521061f7c82986c320521b5c09b87d10fa61ebc79885450a924c7424383eca63b43649908a76a60b4c043ea87df20a61b0c1858f4b23d2145c98087d51faa40843ef90530e1a0c1c72e5151a3b63b5c24388e8a2571ab432f84b2a2273d2c4af50cf88ea3c32794c5450ab52bb62a291128a633cc429849afa64a1b5c28b8545135e238a4d8c6590d5d14c686c897a886314c44b185310f9610c40cb85170a8a273424385590fa61f543d787df1faa26c437186e70d861c3438486250c86422c8bd93051e5230324d8c517136129561818d66936313ac7f588f28a631f2c218853112ea24540cb89890e1a26c436184db19e643124d8c5450a2e121c2ac87d50f521f7c28b838111c61c3436f912f12d9245e867822c922b26244ca88e78a2e151498e4531832e1f2c47393010faa3f543e88f31025e10c428b854502ae14c448a84d500ca0b4c483891f06721c348959276922b24ec98087d51faa04bc80f8a0b067244ea298d3010faa3f54097851702ae15141be891509aa019448b43ed87da0fcc3e385310885245e9938906922b0df449d93010faa3f54097901f264e282a473c431032e4c043e88f31025e151448b8557122a239c93b920100ca297248ac70d0faa1f7c3e987af26421bcc36187050dc218949828a5c91cf29540328914886310c44738962935f123c8b648e78862239c0cb89af1e961b0c28b854511e6123c76b87d50fbe1b8c37084eb0baa44442ab9323135526be97a89de91cf26bc0cb88e6935f145c2a2848f1dae42143e987d513621ebc3ef8fd50a463d2c7d086c307761b8c37084eb0baa055c02e915b1e1a26ba218c19708622bb42918f4b1f421b0c1da83bb078e4544365870d0a2e1514471884d0ab6123c3e887d51e62406c3ef82d30cb21b8c37084eb09ce175485786b3094626428a8c6c30a2e151409793010fa21f4c3ea8f3120361ebc3ef8fd502ae1b8c370805d09ce17548ad870d2656252421784751ee211041699150a65704bc247901f216244ec19c8a1a961b0df495b4aed88622bb458688e30a8a145c2ad87d50fbe1f44798848f132a25ec0b78ff909d6139c9778179132202b4994c4a325712c361be870d26421bcc38283650c7e0ba43674aeda6021f547ea87d11e6210c4586812f206e2bb2993c70d225d2c3698087d51faa04bc28b8b0ca64b1b0c99050a780ba175482e4b0d86fa40dc0ab894b00c61c348978a2094af0f842e94431a64a25d42918f4b1f420eec09786c322aa151428b855b0faa3f543ef87d30f5e1f447988b0d14ae05bc0bc891b110a221c85381570dc61b8408e81230daa1b4c2184b0d8e1a1b2c37987050c8645f48998b0c94af04bc2a285170ab61f547ea87df0fa2406c7988915091e055c37186e100ba139c2ea915b2162295a992c975025e40dc534463b8c7616227a6c4f51e99433e8678084922f121c247891695db252c4ca8a85025e49dc0b7901f06e605e451080ad01660b4c0e78aed0cbe0a92991c05d20b94c863868fd2a583128c960531f891e254a3e5c7cb031a2aea98ec6c91e1d4c6e28b855b0faa1f7c7ea90a6a1ab109c86a8424a633116c25b47cb8f962aea982c545090e4c1298bd29708494c5606682a4a6271b5c3715311840e4c3e02680869e1f121c1de8f0f0ab14c36235846f07be12ea985c1d71ddd4c261328f56a60f3d5426d47cb83261f2a981c48f23b54bf62438936a4131b0c26c47cb8f96279282ec33920b91f2e4cd87cb025e4c0c3798b0114de4c043ea87df1faa414c81490830d86175402e8fd30e0e065c1d283ab075a254c1b3901f241208b451548d7a57a00ec01a822c8f974bf4983899b0f962c0246ac51f02ae1b9c02e85d504551f2e98087d51faa1f7c3e987af0fa23cc4097851f238a4bd40ab811d02462a3446b88d515fa05bc2918fa102f23f3c1dd86c30dc21b8c36a86d325fe10c60218545091e02bc22484430e42163421887caa60f4bf44cd837d25ea2bf48aa8197256d447e0d582cd039e090c120911d223d4c161f98448a5fb4bf44f2530396024c043e88f31151a436453753018a8a44b297fc19712a54bf60cb8ad5133604bc28f92fd12a601940ab8fd50faa47cc58052fd890e122c4a652fb89ea13dc5b852f9900a1e5295fca8514ee1b2495f52f786f20ddc52c52b3a566) (ReplayFast.packedGroup 6 0x203453a46558ff61952576c3bd183520360b7812f0a3e066449692f5156214845768abb092233fc54d900b22aa42dc55584a1101a0d2c4ff8bf51a723e541848cd4901b04bc97a8ab120b2296c0b7892d0a422bb455d849119fe2a6c80590b71556128484e91550982229c452851f0a9e20342fa90332142452e80585f5206645547a5933d0d96447421b8661047a188a7cec21d069520368aa84c1114e22940b7812f07be4bcc02e81570e8a3cc40bc80ad1e0a3e7440686632296208c2c482eb02352bb680c870b1536159457684a715554d5e0518822a073124431584469e673ccc0755035a06a40e43a54cff98364d5c1dd86c319fd4d5e28f80650bbe3e5e0ab8f970dc14d561248d50a6a71a14150535186f229b29a7c72f00d94d0e04f80a51045031e4cc80c7268229b499bc379025e054c7fa8392a2731b347e74ff58dae04bc7fa830705f644e48e24ff58dae04bc8298ff5266d031e4cc934325ea031c11f871115f623444678fd30d9a4b947f28579269d031e9a186f325ea08fc0ba8afb11a2233c9a383831fca0d941b3865d03b60b9c12080c6a69f1bcc7e987050d9a191a9a6c38305494d268318706818f067416a82a5018e029401253478d9a18fc38341538dae147c3c787930f0e1f7c7ea830f20a60c040a95343a6862a22252c4a51e354d0e9a0900913314d0611f8ab6a67f1c1438186cb1dd534fe72d83031a7d331e6638d351c6a0bf466953198a7611ba985cf9903c14c1e2ba857d0c014b562be85850dba4b5211fc193047d4c162bb857f0c01431e28890c6a40311bc34884689feb0be47fa51fb84d6479a11fc19b047d237e4b4806711bd438601f90e092bf33cc1e6423f933208fc4af4e69883a181a11fc19b047e1b0c73483ad23f61c22734c38d02ea0fb411f86c323f61c2436183ab032e199c26d8f4b097643142d18e68a3f708fc3619062a33735046e1824f1cb941ae36d86d91dd5418e26d8f4b260a4312736c5770b06191a732c6f1048908fe0cd823e9c7b3a8471782551ae137de2908fcf20e647626f7cf8506c9344e3368e6c99cf0f8c7b74bb78ae6466a224c2551ae5111630c824485af0bdc69f423f85ae065c1c6817507da111437987070e0a1b3436583ab074a0eb41b28367122e08fc2248b57a2aa4ada224c6671bed08fe04a81ad0cce11240548265047e25dc7c2801716ae02147d0911d082239a25abc22d223a4cfa4bbc1ad05ce077a48bc3b5255613c426b4449a2663f2401d803522aa4c2a222c1970cce4c143798def0c8e09a41b3839d268d0cc6222852b08910b5e48b82d7071a05d41f6819706620ce44bb83ab16ad2ece82c8a6c96af1c1437782ef073a2edc673497795120dec53642d7871a05d41f6819705ae0cc619889988dbf3a0c67383031aa90cc6097851f1cca254216bc91717660e340ba83ed032e0ce416b916707560e744bb812f0662234431e93051f1a02a436f86670d961bf41778bb7240212445ab8cdb0352074c2c44cdb853e41ac14e4bb79d060be47254bb3a60a0e340ba83ed0cce191c0cb8dee922f0e340ba83ed032e245c5db93410d9a344c5d98cdb1cba02a45fa934297671b343658667074a0eb437c8bb31ece3e846fbc4bb0c0e39a25d9c4c104e606ac5d9823d1c7a37dc4bb92010a3e04bc732cf95144d38f633386010b1239a41da8fa1097537de0ed86db2655344e1c6817507da06ec527862b26992ede7a59306922f065c9a489171a2525de4bb905912e5245e16b838d02ea0fb4260891704ca06d487d86cb176e0ebc73d87050a72199c7008e3d0cf219dc17791fb065639c473a918509752ede1c6817507da0e9436586f9034e199c2608bb31bee480446884911cca16245db82031cd212dc2a884370a812ede14e829f23462edc8354e658cce074c14e829f234617047344df7839e0a7414f932b0a0241aa5d9c6671cc62ecc6fb85410cf219b472f93191cc9245e05482d7268a4d3c26d8f4b20c6245a9a7c6cb0d9a0b5c13983a5035608f4468858903a60894111911d0b82021402482a4a69b335c72b83031a79344e9a48197071a05d41f68667149e18ac73d83ad1a264d2e01d8f590d9a16c426d4d1389822d6c689803d006a455499f84da9a2702ac7e48ed50df2344a9a4c19726834d1c9a04e3d99b6397417c8e3ca68f45ec054933d268b336c72e9343860635029a0d305071a05d41f686670c8e37be30b86f10cce13042a084f10aa23f3c03986ff16ad32f665e8df505f237ba99fc22d0446171c777533d8dfe4c1436f509580c6178484a533b881e418a73bcdfd1cee19cc73553078cce12ec9838e6ea617088c985822ca6730f8c03b8426a66f04bc198533583a2089a999c0b308a54cc6024808295fb4bd457e532f8b5e09ac0dd532d839e4cae197833502860bca993c2611f914c1e2449306a64b16b4991c03d07a90ca619583290a154c762788540a60f124449a53058b4e16a426d519d8a4647728b8c47523b545462d58f58a22719241524fc9812a02aa064c36f055a06c468c40c5818a0322304c65d0ba515262d78bf487db0fb44f1854907da1f2c7e48608a1f73d2c9834fc993321c3436b830b11a2233c8b893210de62bec0cb86c30d9a1b2c3828951211e18e4321917b00ba018c2c49133144e17cc1b282dd073a08b25fbcdd31b6a)) (q (ReplayFast.packedGroup 6 0x137e1c181cf059e0a9211fc0c70a52137c11f4fa58102477211fc23f268233fc544423f818e14a411f84df8d863f3c8c842e38db6412211fc7512682031c11f8fa509c2137426f85111ff64d44901852922620204579855123ba1c4457d8b0114da130415e82e32169480e059842f25d544c629480dd06862bec5368a2722aa3f3c36582b705c615248998cc69ff714447fd4fa5a6821d447d2913122b74d448b38f21057a2c02898c23f1f4a1c447e986f30e0a169c3a891310d9e13247fd4a23856e288a898c5a7167a15ec2c28fe49f4b031c294875126823e948b3935121fa02042fe915b0dc6203c7988a6d15e604dc059817ea1fb4d448b38f21056e289a80ac6d116e13e963a88fa51ff7037457d915507064ada7fcc2651f913e9606385290ea24d047d285470f1e1e443c98f31203617bc3ef84cd1ff21b841dd84eb09ce175478a8af308f242ba7d2d2ed25ca293a60bc247214125be29290f91e26257a1e6c5a90799257e09f833d02d11d463a88950902f0e0c78347b5827e020419e8f108ea3064406346e98a4a3f3c3618cfe818f08fc063935f182e4cfc1fd8fa50dd21d444c49019132a26444bd899b0a8e10bc05982bd0f6a25c4972897522d204dc17147518ea23e949b286e99f4a257c4b7898912f61bcc89885d5132a266c28885470d92124415e86e91ff6205c1dd873d1f2a0174077496fa03226224afcfa5091625ec379875107d61c2c25392bf12be3a5c75a8371077a25ba7d2ccff0d92265267fc16f06ee0dac90184e11f49305e1fd933f21fa305c80a8989203225ec3798cfea02b0ddc0b7836b1dda3e943c7899109d2406c21780b31ed9305e1fd933f21fa40549b185210a9e26242508565182e33fe1fd933f21fa262480591550982153c4cd885112f6124415e854119fe25d48b48345026e0b8c96c837112e1305e805853f0de643d460b884726cf198c819501586ee05bc29084c106d63bb482c8fa50f1e25d44268851131204b4798900b1f7605f436c80ad202a3c0287ed33f07f61d441fd90fd267d480e1bb816f06d63bb47d290070f2543f690190fd26cb26444bd8c8d0de61ef495f879925da25c287ec3771dda1e3c87e8990a4074d8c3a8c99b0bbe0af424592030ea21e4c4bd839725da1bcc1b98f0712e14d8e38584a7213944c61ef84a10a4e44c421085ad216e1c1a9b0c6c30dc14d7e11f80c707f60664471535b814e25c29acc1cf044d4cfe1fd89828f6b12443da9038a66f149c2508564a2ff3d548bf83d0a5d705fc8568f6c8f6f146c64687b70dc54b9e2f086e09e433c84371514ba2961b8296ec62108793c3623c8f0ca2970eec2ea8f14a1fb406c64650078fbe42927fac0b301d53db623c8452991b122c21790fc95fb0c642854aed8a423f3a1fdc3fb191a2bb43798afd0d861c1c7a58f6d266e401a7b6d0190a9e4aac0cc92e507062edc7b64afd87f632345768ff50a9e4aac379819925d62bf480392e507060d941748f6d8de60d9c1218241167a4064293854f256e00d401e8f95087a150427c8427084644742b18f6d0e093e5629383df0942108a57ec51f191a04bc57e8ff51f2a4bac15e849122960d144f692dd25b20b141b88a2ea2970fec379854f09821504576900b22aa4aac67f5015886e4b9c2c44ff587f63234576854f25561bcc0cc8ff5229613048aa900b0a8233fe59e8cfe95fb2bb480c8c8d07f61bcc59e854f25562bf4260915520164cdc2a08a6f19ff0e0c7f2836506ce15e41208cff0879401e97a8a689eef0edc7bb4aed991a0fec803933f025e4cdc406935b15da3e7c972935920294d7615983710731401e646933f07f604bc379880d26b63e7c9ac901525ca4afc803535b80ca4bd456753599faa1e4c976533f901a06647fa533d87060d9a95fc70b21a52bb652e8aed14d145fe2d48272a2974cdc48d5015a5ea29327fad2f512951ed607587410f69392637983671e12090c3234c8d991a336a67fc2e905ce25dc971834a991b0fec6468cff20161bcc3338199125a1244724834514b64b647fa837306ce0d941218f092266191c36587069c9306648aa84c10a9e1bcc97290a099ff323480c8aba8e731ce40754c8d991a336e97a8ab0991b32340cc8e49025e336c67f8a9a99b706644964c8d833224b497a8ab10a3e04bc55d8a9b0e16122c032909d02ae129c3a28aab1e62406c1ec90b098373b5421e480d8a4246ac6fb43fb901a4cf41fd90150332225c44d8c1b266e4bd452c8a852016323466d8ce7a0664cfa66dd15522fd32360cc891f057a4bd4542933714b2306c44d8897257e3d2c97a8a850982226c44b8491033204bc28f854f02ea1b0c7ca89ef058a073c97092dd22962a04059854119b6158c6464cdba2aa026c21e882301b61884673832119b5452e16284a1229633049798303042a347a95fd155201640cc8bfc6db07c24d5c78f501587f60664097891f092229dc67f92be983704bc518891f056a18ac97684910f1e1e4c3ca8f311faa20148bf8f9f0d02306c54043fb87f6406454643fb833240545468897113629dc165870b0c864bd43828709150a1bbc37886cd0a420fec32c858913de17cc3565015825e247c53b8a3100ca4bb480a8f9ea67b4024406513189420f7c293913125e542de2d4859f0841306e2ea805d25e52bb62488aec901b) (q (ReplayFast.packedGroup 6 0x17549b090fa9ef3145c9b584931ef21f520fcc51703f2407476c87d51faa446498d837d0de60d9417382e906ce04bc80f88c91442055c032911f159d40760cb843083f307e40cb8431025e3b643ea8fd5203e1f7c28b931b14421b84853815683f3065c2188ed90faa3f543e88f31263604bc80f8517150a07e40b783ab075a05e40ab902101be0c1c6fa4431a636252a068c0d1086107e60fc8a20a0033cc493b8a589f5729a486c8a849327141402d476f83b60a923a5c79f0fcd0b7605982dc88af019483e42dda1ae13a422b41f98702441a073c6f30e0a190c09781f908e2123c24a8a45158e197c78d80ad05ba2854031901f055a1d2c39e80e685bb0b744c947538aa247dc7f341f9825e1bcc38286250a2e07e42a285590fa21f4c79887af0ea610b422347538aa24aac37987050c7218fc59e85411fce13e4260865b23ee446423786a1075e02b41b9817e83f304bc22586f30e0a190c7e98a450ea60dfc16983650d7644cc89781f9142a479422e82ad0362347a3a9c5510de6150426084c527111c063798537087a44f404e836906ce0df47c243d789061bcc38286390c7e190c59e8fd3118229141bf82d322520d9488c86bb0982162432c91330a82076c36d912f09fe174c8f28699250d032638080c90a7e1dbc05683d71322214442682d30cbe11bc1f290330c7e452435643d782de145c097875321b2408c1b983d70a8a44447d5912f143643048c58a0a9f572994860918b14b90f5e56f8a612182197c8978ac708de285403285e507ae407480f47538a2e1d4c7988fd50fa215642a28adf21823fac563476f819214fc0b785170ede26344c885450ab21f443ea8f310f5243640bc817d12ea13a41b992c1225e26244b680670bca0ff23b7c517025e05e43a98f311faa1f4480f8559224e15145708adf142a3bf402e8065233a2b1a064c0c90e0311c4247849515be26345638701015a4ae2380c12f02de05e43a98fd5203e285416e85fd227d0326382864302de0324056870121b240043b7899105a6197c1c0855105463cfc7d5846e8edf1c14321812f20460dcc89781f90a8a444450d82d30cbe3e3415141f995be291450a82d30cbe018c80f82ad054a1d2c0e1876f036207e2800ca6114ca25d42a28551025e408c169865f22220dcc4f6900105460cfc79f909389821502380c7050c7218fc38185170ea63cc47ea87d10ab2449c2a28ae1131a230445f86cb025e162480f9059142a424c0ab40c98e0a190c0b791df21b205e40be812f06e625d44b8912f05a61c04064896ca3bf1c1431c863f0e0605bc28b87531e623f543e88559224e1514570898d118222fc365812f0b12407c82c8a151dfa424e53082dd067217cc0eb9374a0d3049c83447bb8a2e05bc86d80b30906263446088bf025e05e43a987551e62477c7ea87bb0fa2192480f8559224e28542958ae108a647fc1eb8ac70bfa402c82c9033212629828e3c6d10a2e05bc86d80b30906263446088bf025e05e479891c70fa22b1c8938ae1201640cc82c86db14c14da628b816f21b602cc24187050e06263446088bf0c8618fc31c812f02f21d4c3aa8f311faa1eec3e8901f0ab2449c50a852b15c20b748ff86cb158e16248aa90591dfa298402e833903ae4da286dc4830a8a15643e88f312036436a7f3c58908563f9a86dc42f0166436a8efc7551e621eec3e891de913f15143128639113e10bc23a85590fa61ebc85e8440a7131c14381863f0d9d4e1e1f287fea1cb12bc29185f107c20404214500f87be4392450c5f10849227e44f88a10b113e9e173811a9b371b248938fa7201d319e6338d5f03ce366a9c2c1d925993f8627e813d1fc14e0e0e1864905414e061f2850aa6ff239c55850a3a146009266dccdb15494c6e2a181270d924c6a9bec1cf04454dee249848d15214de60638aa4a6ef1f2c550534d839e4d329bac05d04554dce9ae8a44a6e34c040635157a2ae25ea9b7d00915194db63cb8fcb23e54dae249855ea6d308ac11185f91eb12ece5d98a888c97192c9b2c78d0ed94d7e1bb89eea6a3031c5075341818e263299fd00913dd4bc631787e10ff54bae53b905914b94b461b88a3ca407031c53d51dd86ee29da8c8c5fd0e2146260f59244a2af1f743cc86e88f13145c1bc9157101e0bec3c4516783aa4b228adc14925a144c60d681ab06c543f667983d4a1db029c51850e5819a4392864c5a30c01429621790c89dfb04bc77e8178a0e3012401250498d861754370501786f204dc7fe4f339e6605f20acc15925e2405c4814f9780d217947cb47578eae05ea80ac47321d9403e2f286e09f5713e42a047898dae04dc18787891f963eac807480fa626203c40c8f311f96403e76e852f0ab5401e3c687629ff7145c8b64f6d843a181a790d2e70572403c40d481189c242923dbc65f0d591d4627090068dd30ddc7764655856e0e5a11fc47520e1031e0638195047d18a62178f6c8a63189c3148654862714442a384cc847f08fc5449341018e1ba411f8a8926822bec3648cfe847f08fc3a89341018e2b4c298881114da04dc9a891670a36456c87e87b70dc63c841678af3101e0ac432f8f310f0e293c0bf831304724622298c0c70a62204636184d9232114c611f8ad3018e14c495d8afa8a6304fc28d85470a620ef451384cd067a17bc40890150dc5) (ReplayFast.packedGroup 6 0x123c85786c91556452c18949b18de6064437186c31fa61c1c321869d0de641744d880aa961b32147d48ab093272a9437984d922aa1b0c4c989b125ca02aa4d8c0952679264e28b85450ab61f543ef8c850dc5227e0bc80c925761146552937f153505e606485170aaa05d40ce8179154a15142ad87d10fa61f5480d87af0fbe3f544c1812f19b6227c291815726ee135c7e7805d091a0eec361916d0dc2139c2ea904508a22aaa44fc4af0a2e15142ad88a7114a1f547ea87df025e336c805852302ae3f3c02e86c30d961b842ea904508520f8444f82d51361155e02e855720923d2a2abc4c122aa148c21484ff1e4a3dda0bcc1750aaa03240ce85170aae441c5528a9b0a8a29d42ad816f0fa2260c798901b025e336c26a902302f227fc7bc8373015a4ddc16a81cf054a192432f90151555155e0ba8555019206742ab93770e224dec3798705014e0424083917b1466411c74b88a384aa359a2abc0c91146260c379812f154a2a6c98d85452602121c55887d10fa61f542ab93471e621ebc3ef9023218a14cc26d84430d860fcc37048a382ea1554064819d0a2e0dcc586834b154a15142ad87d50fbe3f544c186f306ca2cf4097902102ae0174053809f014a03cc7a2911905ce25dc4c990371145264e9a18faf03b2264c19a49778de60d941748367268e245c1218976a233321440086e2961b03244c181750aaa03240ce82df0de60dcc1b28517025e446498087d50fbe3f5488f82e9161a4e240ab805d014e0294079912f8de6073c9a686850d161c1c8c98226961b1bcc1b9836505ce04bc59e815700ba245c05280f326863ebc5869074a253141c19a511f825e1bcc1a28c850dc61b9c0ab86c30baa0174383917b045944660648aa4a0034bdc28b878914c215142ad87d1200225d2724c3731c91444e1b98367047228bc15880eb07ae02b49948a64a1e7145c879855aa0fb17dc83e5107954a260c98090f38fa23cc453a90d914b5417e1de905ea1af00ec7fc50a7898214947dd92baa0fb17c42c4506586f20e5a82ec03d006a46b42124fdf825e4ba27e8ca8d0d923f449738fde9feb4b945264ff19f7e4bb27efca770f6a27ba7e2c4990abd3eae3ee8799127633fc9768a7725ca28f279dca8d1ef229da773d31b150937464908483152535ae5e1824f16fd2dc67508dd1049a383a492c49508f624925abc5750b0a1b3a510c33d16e1221e26286ce910b0b9c70c47bb80ea3c42380c5291dcd13362a18f3a899304bc8e244318a8613321f6ccff14b10f5e2418ff486230ac415b89e883bf148c21040e78bfa1082064c55503260e340ba81df0cce0fb44c6855503260e340ba81df0cce0fb40cb83110e1a032407386f326422b7c38283d70c721c02064c70d14fe03249b491c70f750ff698d8a20862315540c9838d02ea077c33383ed032e250a0efc55503260e340ba81df07da2ba20fcc49500ca3f120efc1f90992145c24c855f0faa1f7c0c981df22d23ea418886e3132a26241bec6c31e95077e0fc81930a2e132424c855f0fae20143ea83fd0862077c4c485df0de6064c3ef92e512e20ad434086250e0e1c1436183ab25ce3f7c4b683bb25f6135a0efc37d0de60d9417382e906ce064c426885125ca090412181df12e110c61be86f306ca0b9c17483670326214428b84990abe1f543ef899522321b24973896d223e3f444c443fd8a2e132424c855f0fae20143ea87a90fa23cc40fc819312f605bc1c084311312177c44284eb09ce05e41fe80ad00ce037c4b6867f039e0b34889488586222622218c19303f2132428b84990abe1f447988431098225ec0b7884d10a2406c8aa85232016221436884eb09ce05e485780ad132215441ef8fbb214e208a442c4c90a2e12642af87d50fbe3fc40c981f909923d2c218c3810a2e12642af87d50fbe265436492e712da0cfc0e7832f059a35ac09481210a861f4c2f784cd0fa23cc44bd816f0616213c4258fa90da213ac36a932b02f21bbc35d80ad016202bc383829d0e422edc3b0876b23da091c0d98f5319e9077e8aa900b03be3ddc4118f59074e0eac18d84308993065c0c981f911c510c69478f6e83f3065c28b81f908623eac76c87d51faa408408e8ed90faa3f5428b84990fbe1ea483e84c916ae297482986f30d864d22264ced90faa3f5428b812f02ae018402f84990fbe1ea483e87d30f5e1f4479884c925d6148c7a58fe90d86298452c8885110e1b8c370854502de1b5436985db02f202bc832862722893eae7bc893b0a463eaa5abc37f16ad3eae48d89431fd21f549b8443183f2064c0cb851723d210c476c87d10faa3cc43ef8fd5263640847d5916f0dc61b0c400901d8de645ec38341f9825e065c28b81f9203a417424c8ed90faa1f7c3d48fd5203e41f41be8b5714160ce497d91ab256d41f6032908d08ad41760cb81f920ba40720efd00b22aa077a82ec37d032e3de45ab893aa03b40740978ed90faa3f5480f87df0fa2406c79884990982145c2aa8f7902ae408402e907d0dc61b8436884e70baa42c482e887713de21d45058a1b02de402c8aa85230aa23eec1ef8179104602b4853ced526ce301283ec6c306120c1c7a590fb0976351a80ed01d120e3de449d852312864dc43ea87df211243ca80ec339025e250c2a2848d26e2155c3ea805d0fbe0b340e7905d0446))))) (q (q (q (ReplayFast.packedGroup 6 0xff624a91f287db120c2ae81290fa10f5e331846e877f23fc0328a028627074c115417f920a0194504417b898e1314178417994aa3a5a0bbc7451faa3cc43ea912d0a5e408a094d01b1e6202cc0bf817d09d241ba08ec499016d032628b84cc816b145c0bc8129016a0644064811d0a8a156c3ee879902ee1ba428b85450ab61f543ef87d30bde1f4480d8f310a52247c5428789091e3ea4364843107da13ac27386e107763f4485785d51e2a2a020bbc5170a8a156c3ea87df0fa2406c798852909821364361880f0dc620441f686d109ce3edc09f891f1f76123c8578a80823b29fc67f86c30d92136457040c98a2e03242a2855b0fba1e6408e86e914ee239c542411d8a2e03242a2855b0faa1f7c3e88f3109b21b0c40786e110220fb47db896f1f5617944f740c98a2e29fc5638943092a1ba405bcfbf0abd02d609481790192145c2aa854d02ea0674800817b0a8a156c3e887d30faa1f748ab8f3120361ebc3ef8fd50f3204bc2648f9f1f6e01740148899112a4c6c08e8a85077e0c4c7a585231f421b0c1dd86e30dc2139c27286d30baa41145408475085e3dc441080b5016e11040bb871f0c161bb439143138a2e15142ad87d11e62455c0978fb726362a1480d8a771e761354189933e877f04bc7db839306e243b2189c2df06e6073c18982a50c92197c80a8a80862702b40668ebd150105ee53f9009131904a60bc80c90a2e15543798451032204a43888fd30e0a1b0c31285a7101e26c428b92a9077605ec2a2855b0fa61ebc198848d263d05ee28b8ae91286298424c82bd027e0f5c2af412982f21e2428b817908a206441fe817b09e215142ad87dd0f321f543ef87d30bde1f4480d8f310a521c5c48a8fa90d9213ac27386d50da6461c18986e1024204a41d983bb077e175478a8557107e252423a8f711042473405a80b720cd155e24792ed215e155a38bc5170a8a156c3ea87df0fa617bc3e8901b1e62246c534848f1f521b2427584e706261b8485783bb0baa3c5453244f192862b8476f87890fba29843cc92ed25ca29120bdc6f3167a145c26c92a920161b0c36583bb101e13c42a2855b0fa21f4c3ea87dd1e621ebc3ef87990e821b8c40886d102f604fc8538717219e252238bcf0d25da155e9728a4a82f7246c2478edb222614cc0bd44f18a2e1364361880f25520ed4260852914c2250c09f87b5142a0adc1eb855f08e2120c56f855107be0b8c84d43d789b21b0c28b87d50fba1f7c3a086e307ae1b448538ade88a31bcc064855508a2227c228817902ea1554064819d07fa145c25784f10a8a156c3e987d50bde1f7c2ab89950d9210c437083bb0baa040421245578f12145c2a2855b0faa3f543ee87990de62cf4097931b1f3e29a4464805d014e29341b8839306e6456c1b282e71f5d11460bc81750aaa03240ce878907fa0fac37985172016114438887050e2e15142ad87d10faa1f7479887df1faa1e64724839707260dc42ab897125ca25d238bcae9131a04bc724881d26ba029c522445187fa4554805817902ea1554064819d0f120fac379851712ee15142ad87d10faa1f7479887df1faa1e644c98451072e0e4c1b8935b0aaf0dc406e812f09923e7c811817f023a048c183816d0086029c370887b10f207dc38b4451895e455459e837306ca0d9c17382e90aae21442284557825e155c7cf4993a2aa402c3798b3d068a22240538f4b232628bc87286cb06e216241cc8d350c72090c8cc49778f121bcc28b8a61131a04bc4bb881d0726029c1b88a4492ef230459e837306ca0b9c174845185aa1964061891687fb05e41fe819108a1227e3888fd30e0a169c4d84451a576145c22885450ab61f743cc8789113e245436488e71f5524564a592ed1fe9227e52e88e714d1114695d8ae1158e250c3c48fa9092a29843688d9b027e288450a43fd8de603242aa8175033a11441fe87111fa61c142d386cf014e2eda1fec45109e2245428b845102f205d42aa80c9033a13c42a2855b113e1f547ea812f26363e7c567805d00d2121c05383fd021202940798107149a0dc48978e96922f0e0c3b78fe489e32b8498d898c88a305d42aa80c9033a114438884c10de6029c05290a909e241d2228c51708a215142ad87d50fbe05d42aa80c9033a227c3799347167a029c48b809f014a03cc0838101218a4d0c7ac907509b613cc36186e10baa4d641a58977198e0c9c173805b1f5d227e0bc81750aaa03240ce8789068a297424380a7021228bc1b88e5288a311445638f7915d111460bc81750aaa03240ce878914c2263409788c1158e1bcc9a38b3d0a2e03cc86284db0d861b2c7cb8a150cb2137a0bcc0c90a2e15540bc8191113e11442948b0d154a15142ad90f30fa21f4c3ea8f31203617bc3ef8ab10d920c4c1dd87b513fe1b842f085d50dc620449bb84e71e2a264a586c4510a52145c26084d90d862a942a2855b21e61f443ea813f1e62406c3ef86e310221b442738fbb132724b4555848f215d1146228851709b21b0c55285450ab643cc3ea896f0fbe27fc37085e51535227e0bc80c90aaa1bcc44f93770e223f4c38286250b4e264c4d8c6cf0d7645845db49938a2e4aa41dd8aa50a8a12342ad87b10661227e0bc81910192145c44f8529154a15142ad87d10fa61f54798901b0bde1f7c4c98b0d136213ac273892d1562) (ReplayFast.packedGroup 6 0x28d28b4c0471e6a02e439b876aa2b7184c3448646a2af168c862514b8a160c94985513f8b7a44fa8a2c5b70bd222fc3f2513f8bd2485479a512f8d4e042c170512d834602440218712a1db091c876511f8f9a193a88cc5251f99441e0f79106a22700d40818feca20f16f41f9802d0b2a22640d0862b242d44061238f449eeb00c47ba50f3848e201a876c5a51ead439e12380371e89439612391e6a1a7012c0af8082a19f07a42de8047243142c620890c7010918b63a6862ca157091c7ad50658a9e1c42829c03d07a23d2c1ea4f8f8d363e3a81ac7e70fd61c5c397806e9a3700dc68d5003807243fa530c729117f3da40d047b387d602123a3c6470de23b523a2c6bf05e5177e5758241a00627548328a4520a6250c15884c915d21d1457390ab131a04bc7ef8a7f0bbe2b1c3a387930fbe3f547cf805d0f661b5c1208a61090a0e0c56f92b7007a3e523d9d2db1dc617543618fd31dfe3d2c2b193168e8f1324574906526e5090680189d520a6250c2648ae9215626342ef8ac720ca29141588fdf14fe1bcc3a28ae7071a230445f84e70dae29841c1836506ce0dc497682e705d2090412192d90f1e0d2c798901b25c642c456f45df825e147c2ef849700ca40d46564745a00602d44ea44c9a006275426480b515cd13268298943200627543859019032a2b1c4c68065025e433c7cf8a7f0e8a1bcc7e98f312036132456f936315c24e243a386bb0f65433e80189d50a9a3bec573806520322b1a832d0531286400c4ea80b521562b9c4c69065057a2ba495f90190de62b1c78c8a7ea0cb400c4ea90ab131a3f7c80189d52156263453f86f325ca3c1c530837302a64192855c0b5032a2b9a829d003219e27520a9c13302a5400e0c4898d0316250c28f838d031e2b9c801855f1db20ff42418ae9158e3c0c56f50038faa3f543d487df26362b848018ac700ca1254656908d1021400e06e87d50fbe15540a68f4b1f421b0c2d690531dc6298436884e7033a148c26087d12036230445f8553028e0e241718fbb030e2b7c056848308a610b48554747a0061d1a867c0b503322b9a863d0f9079d42be2ce83c3220206ca856c035010942a638690d2a14f019423f80e8a0df41e428550678a4a05a282ed36d072d415615b80ec8c3b187421e5049835a06a419746e98b221ba2699c5bf0c1e34ca823c26f04d635826eccf691e9e3cd42b587ec98cf376467c81ef18cd37660d781f518cd30966ec83f3184941161f98d56a04702d406350218d92431a3d0c5e10f4104de09b92e893f71314179489d90b6031c44e415982b228cc81089fb056a23da810c2ad055e24a260dcc1b0a814006364894a87d3102402783e89feb06a40d582a09fc304e47f04f1980ca3bea770c5c31e32181a69fcd3f1dc23a3c3348e909a7f3a4c74d86751d3d20064009199232e36aa400cd191a96093468445578aae200469f4d29860a34a27f5c2fb05ad3f4669a82ff1c69114624583bd08a106061ec847f016606027dbc20b24c91d2e014858f07e6132c1e1874b0bd53ebe0b2815d0a15072e01581cb1f023b427d5c48d0ab93e8e4c283689f2f0e1c7844f89841a021a789c36b1f45133e1c484ce98c33a8c6a882511ba502de28c80b707252c767899074930b0dfc122493398c21fb246fc4c3098a14ec29e8b1c877f237c1df806900c624ca46fc8df13093dc62d183d29eb3183491f4f3d887e0fc41e04f3b8c0e168482a86bb0c02460c29186ce9e4b091c323449b8cd6113424d4f0d89ee0c8c6714edb8b464c8a698c5c719c73dac0f080570a15336620b8cd8999f16fc0f287da99934a444934cab802a00340434ca199423914664830505ee333a650cca11956353c1808d2a99570be41838d309943328465282fb195533267228cc905fe338a722c30906060bf47224ecf802a00340414ebd864208841cd83429d5b19ac9284eab864a496a754c167083e022a724c4190c0d26c601689b100d938ee0488f8b0176366e39b87789b071db43bd8d338392001411a4cdb81b246da66cc5a30c0933462938564995b14747f544cf828e03640c342dd81660b7439c414f829e133a651c1e703e2360a586d0d509752a5e54b8b0d195a0be46994b0d86060bdc6684a979aa2339417e8e4694d3317c1f98e8c94cb008400980aa94ab16b48624a2180661d6c3cf81b30c560f02504c43708dd24de33d83f5126d280e33886771d9d26c693881b2932b145c8b549939ece2fd42d2842692ef123c271896fa3d603aa48ac2311ebe3d4a47fc8ff1c5619bc71248ff8ce619c475f48e78d760bba44fc58d0b7a0fd433a85e8913316440d0889587821e7c3b3487b843621e60b080828e2f16743cf8716907f12ec0cd8a9685af38ec16b8e5a9043154c953480f8a2e157a3dac037037d1e9e68b8d3b03da33d2391c2cb0cb21ab238fc2bd01d5138e2a2848f0ab9113e271844f0e451c5e09383c28ddb160417946e987e60f022abccd319b20c14651454d86ee05bc28b8efb20463f7c79880e51f1105f61bb817c85bb406c79882dc82fb04a43e8817c8a5747a41a244f1a5ee4aca267c50f099d139607892c289bb1a2c79e44cd83524922264c47f21cd114628787a682a3144c0a8444187ca11ba1f6cead1d5619a4754417d8166120c1f6855f0a5e14ac26e817d215a4cca218c4830251)) (q (ReplayFast.packedGroup 6 0x1446244851083f314740fc46e180661b82416c545208120ae01990ae904f165479e410d821a21ea410c5451e1d1f1e1268f588b33088475444e18b323dd20a4c14909c11e9e01b91e88eeb09ac950475584e2479204ec09d25b9146e7fa891688af146c22b45118a22417a270c07722cd047615e8757072a138408e471f857a405c1cb852f0f2e3f2c8ac46eb83b60cd2373c2170a911b862ce8a8303651956002800324f23b42316c03d252e46c487f454d8b2e3b422a5c1ef19e914560f5916c89d313a46088d7d03ee3622274c4e903d607b462444e9985a07bc6fd44c989d213243d344e9a2d633d2264c1e503d237ea25fc475128d11562cb920a878b165431683c488a70b043ba8f52886b15cc81d44319d7e3b0c3348ec487631bcc8b143018de64afa073c30101ce47dc468430186020d5605a88dc81cf039c44d430181ce219c8ff889a83bf211441641a58a2a405480d92148303018c82a40ed86e60e4a073c8dd01ce02d407640e791a2066c07341739b9236bc12a8d0c81db219c0c680e782e6039c46e88a701da0604468819511b20af40638fdf109103b60b980e711ba03b40d288d118e2063c41541a5818e22e46388834830305cc433817d831e23420b9c0e711ba03b445388c70a2e05cc0c08453034a14a40ef855f0fa21f743cc830102fa2184415830f857a0e5a180cf3106ee4364218882e834b114c1808888830305cc46e8517114e039c07688c701ba06040d2880f22e2120445d41a587d60ed40d28fa1119106961d888511112150c25f87dd0f321f547ea87df0fa21e1c28b854b0dae0dd48148133210645d43e38fc3072e069418781f707ba0d5421a8f1c8303145c1da92a900fa22ac95885d503021f543ef86e10dce1b2436b88808303476c89388b682fb004c011802100360dd40c4885482e7039c45388c702e606442298843031205f4433417382e6214446e8517114e231c07384530abe1f447988fc70301114e24184811075060607388d911ba145c45388c70902157c3ee8799030220ac227c2bd07b70dac1cc4181828e237428b88a7118e12042af87dd0e820e240c380ad0e3e210a0b9c8dd02e302d43aa40e791ba03b445388c701ce20dc0b88843255a145c241855f0fba21dc3cc865503120ddc433417190a2231c45380ed11ba060407388370a9a051c28b866707d6152c1d888210dd6210c41384c9090610bc2a291710fa21f4c3ea901b0fbe3f541c48187015a115422984e909ce0f6c1ee844f238a3e7c80f86e71dc605c40b980290b1e3ba22a6c8a711ba039c46380ed106e219c2a68842906f2fe428b8851099245c43e88f311f8e1d560c5886681cf1d5407380ec8eab0654468418181da229c0c080e70a5206549568bf9110621c441b82b703be04dc42f41df8aa604ec96a40e791a20664073418191ba03b445388c7030222240ef8301090611d441a430186ea1b5c28b855f0fa21f543c387df1faa4c4c428813322ea0c0418743f78a463f320efc6d70a2e0ed40098023076e008400d84af07ee1e4c3cb87df1f961b9c76f91710baa077c45a43f786ea3bb20c0c8dd01da229c46383b525524ab45fc818107ee1e5c7e58edf101e120c4a543f786ea0e5c42182b710ed06061da92a90026008c010801b110221a44178543090615743ee8799031219541bb885481cf0ed400983b70036149c07384ab182903b646e83f703021d5407688d09053217c06388b88eab23647bc88b0830303b41fb88ad09620ed438892831d6903b60c788dd10ce229c1fb88c70302146c0cc885d01da210a0c0c555105103b67e387550e7a04bc0b7837708fe019405981811df642fc076867111a50fde1fb88b1033220f442ec19510a120f6463818f107a2174239886c90bb20d4656885c90db155443680c7105521b61ec921710cd20f61ec88bd107a218c23992169053031c45443f7916248641fb88dd0316408c43343f791a24864463851522e21f543d4847b07b2229c1da8013003612cc43e808710e621b441685e518d60fdc03483bd10524aa44a5486da02621da422c86d108921ce41e887300ce3cb243ec8430a2a45c43e8901b202a19243ea87a9085e11ec1ec83b52666219c167882110fa1bec35785d518d60fdc032928324934aa4428487d9c4a1ac4158864310f9486690c88a6a47f374c708824d1d45486626488bc982b020c2114a418a3e2902362c6c51829039e1da83b70a4e12ac073521782de04bc977486d80ca018c4364f0f8a1a3c3a90ac7d122e134a616b8d291fa147fe3798820a3ef153c95547b584321ed2455c471254a22aa7a0c53d0a72142a635c51518d5194e30585970c5e3d0490546518ca215ac32951f386ee2a327edcfdb1f9a0ed42c4463b8c8218ea8f6c78d0ef547ae2c783f31ee93be635d88e71e164cac0118ef8a3d308542a451e7980207ac67b51dfa5f219f2522c18f14a615544d680c71489053e032814ea1472cf485151c7856e0e62848cf81034132b6059847f07b204bc8488caca35b470c8c95135a26a242c2438908a32f107425d518b86d245be35d9388a22f1ad488b86b2a2db30b460881e517fd3ef67de82a28dd300b4374516b9b1207cc6be414f824e053a228c06708a1410624790409dfb049c06444518a8e1142520c06302de3bf251cca3908f6290251cca3908ea) (ReplayFast.packedGroup 6 0x434592802f08f62e0c24e813116c207a42de804709a2166a098c13116ea0584944449d96ea04c40b0810d164a00bc23d8b8316de07cc01a81010b361d647b4921f16c20824929410d805e11ec5c1859302622dd427c84ef009203c40868161093a2dbc0f9859b0ec61f3c01a88b911a642cc0d483eb23c22d84919847d170e199c48b91a2893b2dd40988161009211ec10d88d2821b2dd409883091712012401784c1007243bc1f5810d08f62e0c2c98b6f03e6166c3b1849d0f9e2d8491988bc893f00e494a449d88f62e0c2de81e9026200e43b187cf0eb23da42608b6f24522c9424e83d307d6104423e867b16fd12762bb88b888fb164c0f485bd0bd111ee598886106122e220e2c3eb011504c627c84ef161e11f42618b7f093a2c94070851f0262167c2d18b8516fa108c21f83f1125d04c623e8b0f0262079c5b085c7035207145b788b508f60b1c24f447b8d361a3c46f41318a3e130c5bf8b0f093a2c94070804309f214ec23481c516de2dd423e821d026200ac2cd88fd12021d8423d934e8a3f22d40e282c916dd127658781c516de09fc5b081e700561272261c1c516de2dd41d3847d038a2dbc353849e897b0fac25d449f82621c445c5447d961e2e0c4648b83161e00ac0fa859b0ec61f3c2c981c516de22d423e8b870b6e17a4334893688fb2e0c23e80dd161e00ac0fa859b0ec21cbc0e28b6f02622dd427e849f164a010c037814d074e06741428186893f07145b78b83161e00ac0fa849d8b361d647b489c088fb2c3c01581f50b361d8439781c516de11f44648b0e88fb01b40218045164a09fc5b044598cde17a20e2cb0f005622d412381f10b361d6c3c181c516fe039422c8b870ce60b0a22ccb0f038a2dfc01581f10b361d8c3e787610e5e11645c185930cf60fd42f488c70b7a2c9414c8b6088b32c3c0e28b7f01ca00ac0f8859b0ec21cbc26085c108b2130c0d4801116c2011403683eb07e23dc45be4459961e07145bf802b03e2166c3b087a3098213e42778b85104e2df42d1803d258e0f4a0e2cb0f005607c42cd875b0f061d8439787591ed211f41f588c91706116424f8b250086037c03581c5093a2d820e2c14d116a091c5ba81c5057e0c2c1c68344893f2c3c23e88c91706116434683eb0262118407e84b888b32c3c23e88c917060fac01581f10b361d647b48b75170e46245b0820b0b8e116425e866d170911f658781f10056166c3b0872f118e2c943ac8f6902622dd407b847d1706127c25e84ed8d1a468a25ecb83161e00ac0f8859b0eb23da45ba8b8723122d845c5820b0d4628aa24fc66723462e1c8c4866d16c22e2c5c2820b24d511f60f8802b0b361d8439788c7164a1d8c3e787591ed2164c9198b87053206845b0413188fa2c3c5b78917026112763468b750416181a22cc59f0d32180a098c02b03e2166c3b187cf0ec21f043978555160e12f426084ef16fe15940988b8308b20fac1f88f2316f911665ba80e5005607c42cd875b0f061d8439788b5048e231c0368b25008a2d8410585c705322d245c38b850cd60b0a098c0e503e200ac2c9867b07ea231c2f485ed093a01b4038849f0b6e16ec2dc851f085e04c427687b908b111f6587802b116a2dd445f847d03c60874102859b17062d843b187cf122e2dfc44f893784de2e1248bc563171522fe0158667117e2e142cb8917170607d42cd87630f9e2e2c34986a9170e2dfc2db923c922f13bc35286a70ac911f649b8b8b0ac611f22cdc8b5048e166a23ecb0f005622d4123891708fa166e768859b0b262e244308b8288fb2dfc29d84f90eb21d847b4872f13822c94234804301c223f4481847d00d92706143827f170e49145b04937859222d248bcb0f09f213bc0fa81e717062d8430385c72192108a45ac8b5060a2dda464c4c1119120d61f98834916b2e2445a86ff171522fe277869f228522d645f88b516ed218626284c110c122fe5c4891716ea2e2c1d48b850b2e131426086cf0b4216b45c1893716fa00cc5c1891716ea27a4768821b040a1d6458788bf16c124de5ba81e303ea0d2c0b08b0e922f2dbc5ba84c116ee095448b8b8303e627a419f8a33071e2dec5ba84c705ee0c145b98b89062a3e1248bcb7704aa2e2c5ba84c50982245c5b081e513d2088419f8b0f005624dc5c391890ece1d6c76883050b161b3c5c449378d162914388491796ee09545ba820b13d207c4587925b062e0bdc5b944c3898a130c2cf911491a700d427c84ef0112020c082842091930fac1f990f116f9231e02180df00d922f614c8b8691770fc407288f8917300d426184c7012641c245bc8b516b2094c59f48b584b6093c5c248ad89de4c72455c1e71151126e070843f093522a62df864b245502ee915876b0e6e02ea44cc5b7005607d41fa88899fe63b42441c5df1549220635484ba90fb02d44e5487b892a12645614877952a2a6405a89c090e714a40408fb890e321c4248848d126921c649784991581118e2a884f908c61502436cca10aae0c541a142d790da3f4416b486d9fd634a2434c563097521862d086ce90bf3c4425d47bf838a3d7c3cd435f86be150224dc82707e23d243df849a90bb1b647bd485587e631a2428c3f3078521262c685b70ff2425c2f448458d2a468a41ec5091e1920de0728936906b00b444c482f8b3a288238bc02f0e2d))) (q (q (ReplayFast.packedGroup 6 0x9ca598d02f02ad251649f894508e624d2564c24705c12a665348e9c92570f640c7892a94e747e4564848915b124ae49585d703160f62495c92b07b1256e244893e8bb31764544492b831a062426791448bb30dd453645d7896e3a5c2eb8ae3129a11e457745d7896e3a5c0398f2a87b3175c8a19105207617641ec892b1d864024547492b832a3f1a1eccfef033206544c09379154629cc4958a9907b2122c2538e968bb317644e445dd9662256c03389568bb30664479819503320c2c7f78963139a019462f808b059e073c7088d970562279c0f18e5d0442085474e8d510bb217747a987670eb606cc7688e8d004e37dc83f4b3180c62cc281dd03b22090f66551892b15320f64554503b832a4512535d3511449297e52f80c714d50f661ec903a932f07cc6a8491d929e176e063893e8baf44548a189970bae176c0cc8ec31f8e24748048a8a923b247409782bd151e1d5e0b787569f8f2674761c0c70bbd176e9bc8abc8baf27240cc89e513ce3f1c4b18e5d0616220c47982bd092238441cc87910f261ebc3ef8fd51d8626ac10d821d040a083c62f8e9d1b2e354497a805f00ca01842ed85d720b6072c3b3862b0f3e0f0c198491da01224724c0c97d018e260255ac1270a26461a4cbc9e321de265c55a5145868a39728a1c19b2209448e1408d96a22b0654882c9e322072c0c877d02315cd437679c86469e5724fc25b8ad9090a3a5a25acf2b096a3a5a86cc9f11305433e4f291f3157543261238eff0e0e399440050c383d63402375c6db0dd527c64f888f700d224824f8c06500c627c2840c42b2101052606a8148a17f0e7c1d18df4922f1b6c48b50af8bfa089a7e8c6431fa2259a84dc60f2133011484bc5bf03924d94326508383a62f72840d15f06cd25b6032806712d921263348848a0f700f486350718b7e193a0e5c1e703952e1e5c391b8a0bf17246344b8b8ade4652428c0d91715126e016849a908b164442840ff81fe211282bc66f249d20f627e883c913f07bc44f4575876e15d2541c02b1505209e0168826a0ab00f499d474781461d1a22bc49708ad40d60179034a08307bc8a24fe18a063f821fdc14d07f540ee23c9216a05302448b450218b26433a80fc12720412c262db8b08a02b1b6c80a50179eee10a27dec6590ede3ef280ac5050db2426a809c44d1151319e6338f2c9fe702b46c44fcd8aa21b6c9c04f7988be142a6c4c42f1f9915d62ba85851ef127861db83b91b111d5e1bb8756932f265c4f09009150d3fae81992be9fa308e4787471f86f21c7a7dec6591f793f3623990809f8f0e2c2788e82987f30fc0414a23857a288a7e0cfc109c53efe23a91a121ba15727d2c46901cd3e0e0d481ab05393dee2948fa49ef319641dc914701cd3dd62f691a500e13dc62e58f169ebf024c1504f3d870e3c1a1ffc5e307fd3c8e2d484249e3b01e41134f1198d609ca787cf6104e53c3615e82b912013bee1808a449dd31abc2b186ac9d87178480f84eb25b53aa621b86229cc3122c7964e4da61a12da723c53f06c936c629f87029b5f395c12b8d349b431c3c8824d3b8a2e34ea6c4c46f01cd235636b88d49a773f14694cfbf061d348e15e90109a231c4474149678c863bfa4b2c96712c90d7e04e835e9a0702747f3417b8aa60bc40bd86bf0a8131c632d938698d700ec0df4bb598be35440fa8e9c97170e1c32f91b6963b149458e417382e62ed41278b8a976b2ed46a34c698d6e1b7260ac0450b7a469a533cc1505fa299a60accbf049232d25fcc24f04aa0c0c6584bf78de60da25eec659053d2eee6a0910318a1159e2b385690c9d2ed60b9824b1a3d2e2e6e482491c0d2e265fb8b8926aa38425c4ce4d0496349a5c3c3b70772119c073480190022e1c5c4824b04b234425c4cd2304a6340a5c3c8012332096c6d84b85842e3d425c1c3b70772039c25490c296ff02545becf8d1cca1c125bdc65d0be21aca5bbc0950489291e0d58658947f19643564a398dde1b2c3814a379472291c51f8487146d196632f80e70cb12dd632191bc96df14945b745598a2e15625b7c80716dd2dce01b82011e892dbe8d68fcc96c3460c3024b55a0ae091259fc5a50c012cc603289a092df12644b78ed88d0312643404b2586c63e0c1b3496992d2240c24688fa92d312642478a1092cf259c1de89688f7704f43dd4b1b9bf607c469d474d9dae04bc83d46358e9a18d2587ce551bf60e3c730481582de0ddc40a83928a3b051c1c490ea87f314743d48fd507f12c263349098960f24ec56680b313991d96035876524892a0e2c981f51da128ae2b7926e863f0c7c2854a21808a06841fa80291f3527ee12680df0f8e457416149cb8b7a24ca49bce83126e391a4e0c1a903560a7a49bc3591ba521e643c8c12922f075c19a48df8672448a469c339265923267f487d4917f003c043487990f2364245ec2991b2d22d62d591a890f307d467b4861898e27ea3e0cda101cd1ee61728e348b77058404545b996762fa42658bdc8b37166c0f981f11635166e58481f716a9147e0f6921e89a3089426489e8879b130427c84ef252a0f3401c842889872eec2658bb4893b00dc10a887888f7049c4a542fb81f24cc2086c53d098a131c086836706d20bc418a8b748263085c0df410d96ee131426382f316e6043459f84c105f646045c4410d9662) (ReplayFast.packedGroup 6 0x28045618ba10d5508c66a8859718be15543fa8e97021610d422a82310eb21d8c82a803d0f9a1f3c74e93271ba622f41f58f0d1d4a03fc64c8dd9224522f674b8555097612cc333869508963bd475244359aa2317c5e78bd103c62ed40f386a71b2e397425b84bb0b8e392441e83df0a160c9421a91e284633a341d98e970216165c62f802b0aaa06cc3ac87610ec61cbc3e7889f09760fac4158231015227a45d08e9d1e1a3a9407f827b193222f46e94f0d8cd248c25d0c21d1cb908c67468e970216155462f859703661d8c3e7889f09760fac99382311ba522f6021912d00de047c67242319056449c3ee874103661d6445e8231136122f67a782a9117a365c13f8f59193122f66ec80ea913f199c35386951d3a3a941f992308feb354462f8bcf17a211c43fa8e8d007a227c0f18bb503ce455c2d184130806365c72e92c70b8e20f47b783250c024c2c16a82cb1741227e01e859718be00ac22a87610ec61cbc39287cf117a3cac2d18e9d07ea19d444f85e91b2e16dc7864f2b98be43141f5806d0463010c0228230917b03742478499264e22f431847f59aa2165c62f83f1087e209c37087a303ce1fd46cb8ead1e1b0a047524df784223d9a68dc1e317e909b62d5826d1a3530fe34391a2966303fc1408c991b2e07a46ec8759036529563e792331d4928de1498ea493e348e46e94997848e45424b2c0fb010d251601b8049239e086404348bd8c1a374a322c28b19310f661ec848d25f9044608884ba8bb30b3c47c43d99282124c49742e19d2e3a8c35a843f05c10efe2d490c486bf0fd41f88e9d05c3455c74642c181e6326215fc6470c322e22118cc9904fe365a0efc3170681033e0678199019e06541ec82bf03be199c7f7808b18be08c41af8e110bb227a41608755171206540458c5f0bb24af401e880d1d1a066c1df896513e20c4417045d983e207dc6a88e5d170a3a72160cea31c220d344f4894505810d7e0ca8fef0116317c95786a10d363a5c74e83f514161d545da4233887e3a32118c1951fde022c62f834d059608e47088dd306be08c40f887551aa108c6123866704621d643c082c301ca3a5c13886991aa22a0c74e42319ed23d3c8b2823104663264002856b0c1e072425ac8bd1d490d7e6e98e11048e06547f7808b18be199c1a68ea304e61e6c3068f550ef63a3439285950c6219140ca808b18be20341df83bd14150b8647d83bd11f1077e0ef819b05c2056470841df979e2f442ec92af03be4cdc79c83018de6306a0efd2af1c2206540458c5f03be07c40f581f71aa2365c74e85ab1fc5077e0ca808b18be12d49578e110472374c123834d03be1bcc7e99161167a1aec3aa8eeb06be16d418087588c8b07dc7888e9c8bb308e41a682c704de374c1238195179e2f44751879b0eee1d742ec852704d635440548ce5005e153454b8e5d1f3a0d045da831b187d1766123808b18be09ac6a884550c0e2ed21afcd51036629547464301979e2f442a0844b1e9e1f348b28c9908ca11747528e970c1e19cc32742bf819e0f6415f82cf03360c043228a3306be2e242ec803b256d0d7e1678e11033628cc4a28ea317a22f3c1af81ab14ca1bcc7e9854106ca1aec04e902d0be645024a2c2571aa200ec95e464587b2033c15f8301059e176432287738de60d9a322c2cf1c2217647f78a4505624af4672880d007a252c74684cb1d4e1bcc8b783648bb32f3c5e8838306be17647e9877317ed17665c48a4486bf0a3c148835f094e454a160cea31c22374c91f879b0eee3d3c3ae878105860b046a8908b0076317c05580df0baf024c64c42c188aa3caa15fc0cf07b2175c2ec8f0904720d3415f8ea3179e2f4479c86f31fa6458432285410d76028c21e9337101a1b3a15fc2c51c22374c12381e30c4a1e6c1398f4f0f020afc16086770cda3a747528219053646fa2ebcbcf17a2175c1c18f0921691bd61848ce48baf065406944539d4a365c30588a881a70e348a240cfa20a062c2eb910507b2265c0c49051031a47f406980cf08a62cc48fe83850616199c0f182cf039e38446cb86f5128a0fac2fe8e9d0b7a3d4c3b687cf08fa17a46a88591100f201c746494589663a5c51b82b112891bd616791310aea3cf411c89af0dea197432c863b1bed2cc61a58e5c932f265c8824ab387d612ca511c28b1711265e0c4818d2289175e88283d9132e062c8fe85d6932f0f64882818b0bb2175c1c380d904723bcc59245138a26412a4bfc07f204a17f48c7492b9256288c55982bb13f124ae4a68f0d124d17665e78bd121690f661ec818f07b2062c1ec85d912a2062426789991cba039c0a38bd1119e2b9c5798b0308f24bd474b8afb0966455429184d70a3a100408d831b1edd114e1858667153e249c55384791d2e12cc4958e1112fe078c0e785fd1b2e3a742de8453048e02ac01d8f1c92ff25fc49389f900c6317c20e80831d3a00dc4cb492b859e0b2c81745d987b224ac81d905b0bb23a0c0c289511932416c8188e110cce0adc07180df1d2e317c01a8a271662021425981d10896197c6cb8ea5054222a47c6860b1d452cc68188e1101be317c82d85d901c63a5c2088fa1133229b457d81330a262cc282dc18d156d40ee0c483d8a0630b3c1698189206140be49389f912fe018c62f8ecf1fed3f1e01a93309e57422c62f4df7836a)) (q (ReplayFast.packedGroup 6 0x150c8938f691e9e1cbc3e988c70f5e32642238c3f08663a9491c91890256374a003c0cf000e08cc8fd803502063a8c5e78bd11aa2114c0f186311d3a07a472e8d9721a64a2402681670f464c2a318c5551aa2175c74b81e3006a040c9938dd304a2165c30691ef1d1a00cc21f863107d618d41e04631a3de3a3421f803502064c9c6e9860d07b21394333868f193218c479b8ea48baf078c0818035179e2f442038e9d03d239746cb90d3251201340b3808726161024192c3250a15114e751803502064c9c6e982510aaa114c74b85d713d20b2c4b445d784363972229c03502064c9c6e982510b2e18342038e9d08a60fac2088e8d166206cc75287630f9e3c32229c4071d3a00d408193271ba6044434a8ea50b6e114c2728087193201344998d9688a700d408193271ba6081c16c8d97015624cc2eb44078d4e10740884233800e00d40678e11080e08cc0f187b51d3a07b46cb8e5d009a12740538f4485c3434c04384090836452a119ce111d4615542298e970cf20b8405392751d3a1ad438b807f1e8608cc50847179eaa3a3421f8c0e85c33a8c708855508a63a5c33c80351ff2374c91f860d05c20fac38b8e9d0d6a163432289690402365a38bce971d4647bc10c8e8d12d210fc35888fb0906197c50642e18aaa114c74b83d90d6a0b8410c8a01092a23ea229ce11006a3a8c08292071d1a16547fc8dd3247e114c1f5841d0e2e3a7464c8677227e365c026849d1cb9114e0828ea3097612cc225894519321edc3338219096a1a340268452880f38440038d51080e07cc0f28e5d1d3a365c92d87a3862e2a5a25ac035020a49a2203c00702023a8c7088d5104ae001c067840707d612d474b86790f463a348f786b50fc2290c24789108fc33a8c6a88e1104ae101c1f58e970f463a348f786b51d3a19e413987e11932038c73984bf1b2e0a3478d47e19c22095c74b87a31d1a47bc74e86790fc2250423a8a370b2e182c2db927324651f862478b09146d1e8e21f86e0896b0fac12b8597082210747468e9d036619dc3b187250f9e17a42b5862e880f3a8c7088d5104ae101c74b8679096a1ad41ecc3d909db123c43d44b58b2e47bc74681b3087e1fdc3b144079d4638446a880350aaa12ec259844b0f6e199c12b91ef0d1a3a3475281b30c161d643e690711b2e01347c44007800e00ec203826b096a078c7a244b598be041c75187751d3a09ac01d93270156374c049860d193212d42768d97220e201a276c26b007607f47a244b593d207f44e58d96880f001c01d8c5f019e384420381e303ee06fc74e4407880e091c91f92af16fd101e7088c5f1d4615542038e9d0cee13b474b86b501ca12d421290e10a463ee425f80a70ebf290c23a8a48897f12fc4a044ed9d463a742c68e110cee317c27683eb0e2e326406f8e7313f6365c6e9828d1d4a48cc7b184348e2f3a8c74e858d1c2219dc01d809301ee02ac1328dd30c1a19146cb82991d4a1ab491985b7096e1f94225911e8c8b16f42f487cf1b0513b67088ea31d3a19dc62f8f5514d213b464c80df1ce61c5c4fd8d97014e374c14686ad147513b607b91d10975101e7088c5f1d4616942038e970cf2039425a84ed193227ec9848dd289db03cc74b84ed12d2085c72e44ed9d2e1ac42fe88fb08ea197c47e44b59eaa0d7c746843f146a029c49744079c2200ec62f855520aa3a340168109096a0fac2038c99118e1ca47a787c70c89101e2aa8c5f096a106420390551d1a165401d84ed1d4a1d7c6cb820313251d7e305866d0e2a46223a1c7e10c5d12d625a8c990e2f00ec25d866713f619167fc8dd2896b169401d80f7097612cc276866708963a9430580711b2e080c5fa4071a3124d94838400798be3a8c0678d510056165c0388e1103e2095c22a87610ec61cbc3e7800707d6231c64c86451d3a19dc919847d0969191612b81f108aa1d6c3c186451d2e19e491746458056095c0f884550ec21cbc1f588c71932155407b84ed1d4a19b43294231a31204ae1458d96800f317c7518d51019e01c4708825703e211543b0872f0f4600ac2aa8231000e3a8c6a88e1104ae07c422a875b0f0638447518e9d0cee48dc89584ba800f033c6a8802b1c2207c4751825708aa1d843d1872f0462155400388c7193203dc25d86670d1a194c7524007a2ae3a340678d51005638440f88ea304ae11543b087a30e5e1d6c3c182310ec61c943af87430eb23d3c2cb85550c8a374c30687c7193203dc25d86670d1a33943188ea5077a48e400382c300ca04aa322c1091c22095c0f884550eb61e0c3ac8f69019e155425d86670d1a3a948c48d970c8a10d606f82c2846338447518e9706be209c4638e8d1932455c74e86b501e620da038cd5118be3a8c11882511ba601c40f387f480e33a8c6a8823104a2374c13d8ea50552165c62f802b0aaa10d41f5889f1d2e042c993803d19ca3a344178e9d1e1a1f9c3f590350f3e1c5c3978043078225dc038482f82164c9c01e8e8d07d609ec75286a7096e112c305827904ea32646cb88ab245620bc3b3489f87d609446e9827b1d4a00ac13c8c990086038403687291ed248ac3fac2751b2d10d6751827b1d4a182c2cb8555086a3a5c0859327097612cc01e86670d4e112c7468e9d113e16dc939443584f610d4746803d020e4c9a21ac35f1d4a3a8c3358471087e) (q (ReplayFast.packedGroup 6 0x175e18b8f8487a30fac1e8423187e608c22a6c3eb07e2455c7444453813a1502219c0e501be3252203c5bf0c9649121afc1ab08563992160c0350206434a136c59d0066079c02283f1112a48920e4c3f52081000600081c8841b16bc32c411180922592069c1e504ae165c75687ef0fe63da43ae922500021532067c04d041a12d2064c20318d5023e2078f54800f033c00380d3011e03241368d5081932f445e7808f04de034c01a81030156044474e809701264c9c6e980c91d2e0b0434483d91456421c78b42c18b263a5c64c8ea50cde11343078ef50ffa1fa416081e31d9e058472e42c18b6e22a42f48d9707d6081c65541118d36167c3a340c9811e09bc0698035020602ac0498c99012e4c9c6e982a90c4a15545e78bd108e21a8420385d70582044425b8e9d0b16169c67983eb261a3a9c7468649050200cc6cb85bd227e3cd433e87670eda200c3cf87cf0bde0c241e180c90bd5023e8bd808e8467112c559408f81a60404069808f1d2e384401a82331f9202ac5c48093012e44d464c80e3121611d4246890d21822442119c0d3011e3a5c6a88e11048e09a46e982331d3a19ec0f984330c26114c1f5835f1d1a0ed494b85a90bb2365c0d485cd1fba3d2a2ecc1f308b3164c2de847d0fca1f9c7b4875b03920004768435f86be3842229c1f30cf6400c74683ef06bd10ce74e85931c2207cc74b8ea50d660f641f592330fca1f9c7a7875b2472000c768423384d2374c12391ef1d1a08cc75286830866078c465443387b20fac8f78e8d0dc212341af4233806a2f3c5e8867304660fac205841f06be078c0f28e5d1b2e3aac869850a86bf3f64370875b091e4902119c0350466078c0f28087009a365a119cfd90eb23da47a78d331f16365c64c820d09c9023e6a88e11006a18942aa8471020a08cc74e81f308a63f240558dd31712023c1af8ea50d0e434425d8cf307d610ca229c555020a08cc74e81f308e2189412382691ba60d7c7528687234612ec64c83eb08220244219ce8d1fb220ac37087590a86449c7a787d3046a1ebc308844686bf08cc74e859303e60d7c1f5841124663a343f3875b1fb10d7e1198e9d0ce207cc259900308963a3477a90071fb108ce34c919681a72f3c5e880d304de08cc01d87550eea16ac0f181fd1d3a456c75282c11d2e19bc0838ea51b2e00ec7fc80ab1ba6024c307901319310b06137810b0d421d1c055423381a609bc62f8d5100560b0474b82331d3a2ed41fa859306be037407a8c99008601b439587310f3e1f3c2198e8d0b52456c75285b708b110ce1fa88451dca17a42f685b70d923a9475385a722b50d7e6a882331d3a164c5da82c11d2e317c069826f179e2f445328dd706be109401e85a90c5a42841f0903286bf0fd42aa83d9077e21c43448e8d1d4a16dc2f487e70f3e1ba424785d8846708cc06942c19aa2034c35082c10b4e1bd475342c184de2f3c5e890dc846709bc5e78bd11e723e3a069d17b01a508c601685910257231c8d2923281a7384462f8bcf17a2354401581f102560374052809f014e08c474b80d31d3a19ec1fa8593182a365c0d48233084a0ed494b85a90c5a141c1f08f771e963ce408d86bb0b1108ce0698e9d0256037462f8d510056029405382311d2e0fd470881f10b2619ec60a8d97077e3a3421982c114463262069c12b014a029c118809f01ba35447088c5f17a2167c0698233171206ac30c84450c8e17c45c1900f1a0508ce2cf8e970466191c86886171d4a43d4339875e81a7167c09580a5014e08c474b809f1aa2317c2aa8bcf17a2455c1af8e8d05822e2430c84450c8e1a0c5c186f3032e150404e818b019a146c0c880d310ed0b0674b835f01ba38440f889b100860b02118c0dd18be38446a881f1005603dc64c82311d3a164c21985a921fe0fac25788c721a2295439844339aa2164c62f80431c2207c40158e8d14d2231c4d887290e622e247b487cf0a3e48cc6cb828d1d4908c66a88e110b3e1a6482a864721a23a3430c8ea50b3a374c5c4925d241904ae62f8e111aa207c40158bcf17a204ac74b80e504623a7433d83f50b2630546cb81a9086610941da92970b5218b41f08f3914721622219ce9d1c22317c74b80e507ea0f6449786b308ea0afe32f8930846338446a8859f04620afc1238b891bae299404a8619088a191c7e985f1205a1aec54b42bf87d6167c74b80e503e208cc4b485f5057e434405484331d1a0ed41ea8a391dd620cc246883888672f3c5e886e1136212340218839107632648198464857f3a5c07282331d4a19cc4a9423387d607c401586670d0617f475289e904d2374c90282c3000a486a118ce111d2e03946a883d922ae0d7c3418e8d125e3a9423a8939126208c41238b89012a111442880b511d108c62ce81f1241626c44848759000a09a47a789f08257317c7088d510aaa04ac74e823107d608cc54182471712375c7e48a65012a1864222800f19ca2a5c1848e5d1d4e3e142d386bb062e0c6c3238fe50cb2295a119c59303e200ac3b087630e5e1f3c4639233193230fc75242319aa2164c62f8e1103e200ac25d86871d4a0efc7468a6924661f943f387eb1ed21d6c39781b3118e2e241188c9882573544708859f0d3204ac12382be82574154746859d0aaa1a6425d83eb08e207c40158625241620ac37087590ec2) (ReplayFast.packedGroup 6 0x2a49ab42338466193a092c9e508ae273208fc125023e1c6a1cec42b004a0d94176908086af46d4602875e868f1394152412d814e063409641519be60d4c6da412d89aa42a438686430e121bbc096833f0d9a0d1c432886702a10d1e0cd834716060ec4096833903362ecc1a3c12d06720b6e0c983b1016a1e844aa4151a06617cc391412d833605444f1819309aa066c0a890a90e1a190c38486ef06ae0b6c1a38f0f03560e744b188050d9a04b44d488f113a6218c031848f1dae40cc3ee874101d2291c056876e825b1b0c4b185191d4e23cc43389d520663b5c71086db0faa04b427587df0dca17542f286ad139a172c7b748058e121b0c5ab86cf0ade452488b847120d2277a220c5451ff5054626a90a90e1a190c38486c30dde0b6c0c983b11e1e06ac4028999123a05443668a89160614fc51388d1148240cc05680b315e619642204151825e212c5128af915ca018c093854702a1212e0978ae7206e2bea402c193016a1b564aa86d51d4d14c62a2854315c10d1e0c9834689ab064c1d884d5067e0ce40cd853113ce23cc4f18517136e258c4f28fd71c9623244e645318a62255458187a1951e26745758a8714e114c605a89bb20b223ba26ac19b09aa278c26a88f3032626ac1c689e70a621d3e3e589d08a631c9c4b144d58336064c26a83b11282440c1c68e870a621b564ce8e4115d514c629886818f962ba2298c51702de126415d85e119463f1427586d50da61f443eb874f1e622014427884b131a442c3d085310d0125061c689bb13de25045458ead12f125067558ca309d61d3c4bd44d58336064c1c6894f12aa250448388e3128604bc81b85452602252c26a87d512761f7c291908925cd253e2ed894e92831f2c4a048ef94be26ca2edc5db11dd2a1e8928ed693772a1c90189ba9d5b04bc3a7c51900c61d3c76c47279db2328c3ea84eb0e4d3aae3e58a7c9c973b648eb88ea9193148c46448af915e392a651c5170bc240ac7e24c1d983a3aac65190c295872b0c4ce4c1d9d5630340f28c1c9d5730e46518d2694d729ac4d24ea793563a1e05a8a2c8bbb17744724e4992c602d44ce4e41825e388271fc7cb142138862a2848f222120b64ea882d11e51d463a887d49bb3350c17e8e3e917f3c2c0b48017117d374685f8e5c87ff019c1ff4925924a3742491c4991245371675783511bc535e63348e209a673bcc1794d0396fe2e22655c4a30849235609988d4839319bc0e4464b83d6192a28fc1ed0a3d0b8610482e088b307a422c497f85be25fa524c0392161176612485d88c67079c3194a3b94762922438c0dd10e1272e08089ca97f3131c2a0423183ee08c25bac58d1e1920f61658b748a2b0aa428a43cb8d9a0f2a3a3c2010e8d03c60788fc68583086c16045878a0620f22bac5870ae927867c18fbc8a37278428d4a6797f2299a60ac1ef1829234e1c088d298a7218430d4c3f8a8a3efa510c1ef144114560e18514981f036407390e88def1bdc88643cb8796136a490c48712412f3632c86ae9783272405a8abc976b120c54e4ba18b9a1aca5c1c1ab229a061a1c9c37507252cc60e98226952312542478a9088af125c03287df0f523f548468456931f031c4c74b09a3be0e62565c1e918392afe80489ce809f13c455f404b8096013c78f4ac3a682258a4acc959157917fe2b885fe957f490c52d4a95892e01946234987a012247a4c0c48502510c7e190831e92d7151c2234959a6f2272249cc98112b12386470806300ce261a470c93900d223820bfc17f12d52a4e4b68a0a9247123449148f9891e23e2521c8bd148529ce5a08f38864b028c8d7432386460c92534c4bf129927ee54f89fb090e11d45494845805a211252bc479091e2a9a52ac269144529265658ad115c611cc5774a439d1e31541f98e8494772afc5394a37876e0ee47d24a3588ba0272511c0951fed27ee54a8473154d200e1a682f28c23200c3088d7e91ef27e447b89f1891e27ca323c6471be9272e0b091368c6318c468c8c2f03ea38223fac4330fea30ba4a2c203083a00dc9874637a3da415a319c251128915a631985690c6d26c6305909692cb325c1268c828feb1fd470349459bb21d6422a48258096209228fcef70a3d24c62cc90d32305200e30888031a31244630d85c90cc924366de8e5704a234d2438c49710e1242e6c28c4103ce34d2484c34d11cd23a66a682511b9d22f645e8e8707ea314a45ec3ef07e2315a455c48b091e281241dc83b1d3122a66008c5904a2308244fc1ad1df121ee43d8d84906720cc74848959b8a350c1288e8090f707a469a48798f8a061a41bc83710f120be4178d92907735241288dca906f20dc0f481ef180120e663d8251190520de6a48c5703ce3642419cdc904a2351a417ccf704a235e2415c3f32041201e30d8c1a9007079c61747f79f423bbc26d47f581c2322a3f5c16302b6142a3f0c0a71eb508360d3820c8f4739046a382fd19bd1da62a9906e8ebf41e40c344e19e921382219c43318aa038c5f74747806e494a37ac0db0dea1da238bc60b20251bd602880da8dd306140ce46e191ca240405a89048d6b2f345e084cb166d19f67a78d328c973bdc8c446479caa07dc620463584ae3a62170c04d006a041417046318c6230040fb8d488c6307cc0f88c568c23479c0f881e5182517b62db85bf1b21)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x136a010c0210046155446e80c71181008e00d857d0a62004c3e08021114e0e3444d40218036219a009c013003606642be835510cd006e0c5801b1085004e0098021024a02aa00dc18f14ca04943e080e707720edc2ba80d9099e1c442378a370976229c46c82bd0046039c1db83b901b211bc0c48575076a004c00d82c5050a4c1c04188788047161401182f51c2237cc44d8151069e0a44709457d90522332164c2c90481157e37d85408a5b133c0ce44b984b6349a227c4b9247e36d41298e30872714c42ae435b8a2e0b961ba839305ca1e3c3cb878b1f960d6c2ad43959a463b621c6c36b102909061c68241031225c2187c375061d04761b5811c84830e5436a80dd04820534296855503390c468aa8fec8483090418883850aa6113c52686f321260d9c267809c889f14b498d8a52872b294c18882410a5a244c05a80cb13590c4618886d514650e3635589ac8623113c518855f062240244d6431186d609040a3838d0a5a0e2426785b5030e292c18880ad090615f41ca45b5848214b42aa83890dca34422afca31089e244c0c589ad025e3c4a227c44f06ee28c2227c44f031626b2227ca31135a244c1b9852d0482051c0c380ad0a32133c52584830afa157c3ee87410b6a1b942278a508dcb090452981cf0a5a14642678a4b0906157c3e985ef028e061c05682cf1dfa293429685190906157c3ee87412696429c0748a3d00ba42ba371c0df01ca2d12120c6d5145e294c519852d04824c6c52642418a5a0904489818b0f1226b2120c52d1fae28f42918fe923a6090236ad10f0d5714b405a8a528cdf1bcc866460987061bac7f245438a1a150c694855a8a5b2914527443d8de6154c21e909286b714bc296835a8b6b27a4188914e8afb1e3c3cb901b1f96487228fc2a90b6a1732268c259049a36f225cd23f049609646f643a198c20e846b982531a290e86127825b1bd90e061b3831517ed01ee03d8381067604fc1d086ea870312e41c092bb07c215ec2be85790afe41f403d86db0ade147c2688695207d147e36d8689207d134632c86aa897315ec03d92bb07c20e042be85790afe41f436d8693207d0e061c0807b04de28aa1c0c4c10a4a04fc95d82e320ca14e4382433598e6079c6d143338cde19ac6b482c79b3e079c63741cb86d63972061c8ff1c663b3433d8ec480f71b6c2bd8579027e149426081cb16de030c0ed8335066601ec171918309a20b1c1ae8b54858f149440083bf09ad01ee36d813f098214940ed8333066a3f342a78b65058e27a426882230be617d403d890f09722f941c08710858f2d6c5a0835d1f19030e0ed833d0676072c5b785250a3e182416380c316c6493420b84d6818715ec2be857f03962dbc19d833d0a3e18242a7856f09da27a45a0928f1f1a0254388888507062784061917c858f2dbc36a89e9251e0efc16346d5963a2d8a304c5390a9e2d6c38289e90e22058458541cb89b2072c09286db0afe15ec2b784ed0a3e13fc29c870520ca182437183170daa049483285250afe15f42bd857909da41f483a46e3867a3c3c09f86db03b60cdc08d857f012a15f401284ff051e4e1403a84ff0afe15f40128b1d2709182636d813f0c12076c199460983b6147c09281cb0a721c1483286db0afe15f42bd8579027e149419a86090be641f4788835d117e04040b446098db6147c09281cb0a721c1483284ff0c111b5632c85d28a3f1494260813f09da147a32ac6551c3a389c3358e288cab195433a866f1c5919566bc8e1e8b9b360433986791d9116d6338867b1d81072e1388643024a13b409f8525098209a40e591190daa45fa0e5c64309da04fc292814d09821bfc0e5851f85c643e20e5c269048e16d41858bd116be2e9c5c681cb17d6183c28f85c716da07947a989330ece1dac596875b1eba1cbc91a81b3046a2c845ef8003000a45fc1f5806e8a3f13fc36d903e83972e9c5af85b5244e17345f3924d16da164c0e586551642245491a929b165a2f941b5867b0a3d1b56171853920ca1c0a276c5252355044e0898563110113ae49289fa87b3270c05a8aa28763094c63c437d9b5e37d216dca93120d0b1e37f9118824b029c092426789d60f6449a895b129904b629e8539230640ca092c12d05b636840c6812482ab40cc8e04125824a2c0c09289e7024a0b6c0c9812d22760ec4724851907024124163895511ba2a3c36a8b0502de3c9c0e78ed915d61d3486d87d5015a2bdc7ea9061053a198c330815504ce06d444f837d0e0d055609788df26fa01748f781550fee2bfa092d105016a0b6c096913b071a1d3c37282db09da179428b80b5076204b47e281250fa90df637790330db6234a092c51722764c6c4ef812506fa1b4446986cb1e950df63ef837d0dc51b960c980b512c513b616d8193025a44ec05a85e512c63a9c39384ec8bcb02d447945cb8a4a3d9c8e1854922310b6e0c682db136e066c16d85cb031a279a2e5c18d0bca172c1d882db058e04b412389e310ca219c4df8fd7139a1b944f2870d0c8642a43848e7b1c0214fc37886ef0d864b0483e908f13aa20b44ed8e7501be212461f46e582661b5c84a8ed913561f443ea87870fbe3f5446a82e52211179616d818d11e5172e0c982db031a258a16dc2db0762172c0cd8b028b97066c5d944ed871a1d3a275c4ed10e22b442458ae289ab) (ReplayFast.packedGroup 6 0x6724a0c31d054124fe08d8024927b48244a546558cbe4c522e6c38722e5147e32a851f0cee1732499c2910ea124962d286ae923b174c1fe49158b220fcc60a405580aa0092340c6811609244e2ba84810e0d212e0ca8b01160a062405a89e48f972a843e58ab8848f091c425490f848e2df2337c24716ed1356123866e8623091c188424189aa09023b4c76904810e761ce82409217467c1204125824a0902482c2471fd923fe1238d02864b0c9412048f1848e4a02477c24714452396123897e86bf091c1af474f8e9e0902470c9670481237e7e882408e471c8c12048dd9e7a090246dcf1104812366787824091ab091c5c2483d907a0902469c24716fd23461238a2a919f091c5b94159848e0562222c247088918ee31d8240919b091c7c748c9848e4342461c24722252306123912e917f091c86648b1a08e09020e3c247038d229e1238f56914b091c4c2489d848e399244dc9af0481224e1238dd69123091c8c9488f848e4b42446c247176d222e1238e6c910b091c7e445898b120902440d161048121fe12392d690f3091c93a4875848e3d42438d24b04811336266824090d749b41204867848e4792432c2472265218e12390b490c3091c7a1485d848e3cfa25fc247097d216e784824089031204120463d8c7a0902138c27104810996132824084d709ac120426f84de0902134c269048102a6054824084c7098c120426184c2090211ec23d048108ee11d82408377091c0dd41bd848e06f216cc2d904810b2e1658240848b091c12241b5836a090242ccef1048119063208240836f06dc12040a181420902427c14705c505560aa8240818b03145c3484d92a60664580484b96fe4abc7e98a2b176e18643d0c5a707f90b3616687a0908f1e2c2688e56908713142c086ef1835205e40b824090633e5c120482da5ca09021adc36b06b520a6158836d0731208e0c489e484930434411824b04922d2a411cb91049e2d0a40fd0c9012a008240ac18f009d201648282b51451200605a88e48fef02d44d347c18b8e2cfa0bfc8e102fd1eae37981251f4645ca3d0c1251ec91e2e6fe8da904a637d233ecf690cf91dbe7488d4704ae381a304c61f07f9004e009860889ab004c26a412d802604b23b4c01319cd05560098154873b004c1ce40d1802603421abc01306ad1d7e0098b82864b004c192435f80260d7a3a9c0130ed11d46009875e8e9f004c840474d80264052393c01313c11c8e0098fea8dcb004c875451d8026147236ac01310b918ee009863a8d57004c81640c580260312321c01320f118d60098fe08c07004c85145e180263f9a2dac0130ea51626009906a8b0b004c411457d802644722bac013206512fe009881e8857004c215448180263baa1fec0130b11009600980248773092c6e043b784b6312c0f38d8a876b0ed46b4824f1bc90ed612d82531a1d0ea673a8d4103ea31421d1c3a31a9218d470443a38746095412d8e26874735a412c8d20873f16cc5e6439b9a9e35c412c8d24847308e4120435587d6180a19dcb950f562cca19bc8610a810c362a884b700e62f92139cb5116a61502039c07304e60c3423c848315c50c36534807380e60c342408485127d0c36039893d058b126456c427395de12fc2478ada82a314d460740e78c86090200fc01f1149006600f80191149029e28c91f0803305f4073814d04e6007c0d581a7002206a400c836b02a20904053918d05b20d2c041890b10e90546073900910ca0544976818b108105460a880e70a321e5c7e5855b0a8a177a073c0e7058a2192168c4d91295039e168815101ce02d444942d191b60dac0a888150a6233fc36184d910990b160c4884c853b04fc19b427382a2007c2aa81a7035a1c4454b41b18dfe001a0bec0e7112d05c66918fc482af0b141204151803e233c0c78865114a3b0c46d402184e62004120401f803e06ac0d3815105520e8c1cd802082a3049412081ab034e20045c481a7035a0e7c0be40e78de62cf200fc0e70356049412081a7003e0b4c400401f832e004400f917c81cf06ac0d68363024a09040a880e702ae094c1278e6d024a09040d581a710020e841d48d3c82af049412081ab034e06b40b88d0504aa06c40ab8da682e322440d581a7035215fc2bb82f71a0e342c678830d10fe0ce443588930c02178468740e7835606b41b18891024a09040d381a901ce4ad414e89c1019a118441881730336126444640e781ce06ac0d68363024a09040d380110352006416882cd106221ac0d88d4319ee0c3443f90490676211c04180631801039e0d581ad06c6049412081a71b6e34ac07381b102af0b344354151824a09040d581a7035a0dbc0a8815702e234ac1288db9126e0ea40bec6ff05ad05c60ab812504820dbc1ac8e4f07523a0a0abc12504820dbc0d581ad1b7a0ea449b4151824a09041b781ab034e06b40a88a671a1105460d581a701ce0d6446182491a85039e0d381ad12c1028e051824081573c1c1204023814e0902010c125048235046e8824f1b85006e28c812f06f205dc0ab40138026006c011802111ba02d442d402382fa234401088dd03362272010c7c111ba0084011888f031e222c0638858804702ac00d900910cd008646e817110860ed401080230d8602ac0738fa11161039e46e83fd0ea207e2055c021076a4922011c021076a)) (q (ReplayFast.packedGroup 6 0x1dca45dd2af0e16067245cc2d505960b4c1678195031222e445d92af1dfe1aa4352932f121a225413a88ef076e23da45dc69f1fa60b5437982cb14d237bc13b8f8517ed22e6027838b1c9e22e4731869f1ccd22e612d82531a6e435c6df4835a1b2314240ac08b21b23cb2409ca9125251f1e6b68d0103de3032393c9f113f10a761a1829d06951c9646182a68e3333f46b481ef181118be5e08ab68c473a6441a8e888c3f363c74291071d1d12fe25f861f166a0c0c5a3461f85f20bdc59745b9827a04e47af80248b17345c8068d7c8987187c3098020897f2ea45a582fd166d0ebe409894a874f0124012433b801a4aba168c6c905a10ce626284f909f61a242e986aa86230ecc0188845225a1e7203ac0750537130487040f7840621d2060c0a30049023604682b705762aba046c9f7057a287a03ac4f909de01d43ba826b21ca109a03ac4f909de01d409281b9114e1694213807f011901d68bd803b034e14f429d84c509f213bc03a84270846264c2fe85a5026215f42fa8203114e099431180c101ee028451140c1898a131c27d80c10126468c012829b0e9e1c6440a8bb08183028c511407589f213bc3da8421020a023486b810d034e22e402e917b0076131c0518025008201d499c8f6117ea162c060856306962ef2060c4fd033a05d40c380c10b721ad419d833916722c8c33b831086730c1c17c84c317560c541a040c181822ccc5c88307174503060608bc916760c1c5f440c189820304333831116462c9c1838b2a862318343e3877b0e4a18ba060c94b08e212dc495844b0a6215743ee874101d21f1c0488d9b0181023686b8a2a801b0ebc1d383af22f6049425f81ab253a3e3404a818d22e61bcc0cb83ab11e236b44778007048e3f4c01e800d0c7e1aec19c83170e4e4e241889221098215442a08a35183a02346b38d271aba22ec606408d84aa02323d5cb5d04aa2e9225fd17b024a0ebc1d58b88875f45ec2ab81250b4e1bfc37e8ae7032e0ebc0cd818d253a1eac5498af315de12fa579c893098a196225fca93024a169c37f86fd15ce065c1d7929d1126201c60b84bf001e00ec35d8bf715e52a4e37f8ae7075e4a74092818d032e224c2d386fd03361eac5498aef182e00ec5c44aefa2f62d02549c4fb09f2131412486ab23761d523d5c8f111923c943d58a93244224142a8803b04921502549c7ab1c9a2a4c74b8aef1e722e641258b8095df04341258b9695cf1bf437f8125020e224c169824722f61eac573854115de2f3a579cf0b198d2bbe086824f16b92bae36d91290ba52b9e2a885370a9e01cc5b58bc504e6093c5c04ad995b21bfc5714ae59e723c92571c3ab0aad0cae19586dc95b30eb40104a8b896e2a2a568c423043e10824f4c9e918812a8e6378c5704a6309a549c47100e63c6c133496992d22c04507849112012096412808294a7357c12d8eba944713f427c84c7144522567298e6b04b634e241cca5311290ec663f883904b60ec2545c073106720cc545825304b63432545cddf049e3582543cbfb04a630221d8c3b118fd20ee6f48e9f049e35ba3d5c6171b62169c79243b5876a20ea006c00f001a18e49908f850f5529a600e800f1b59299688081bb001e3dfa52fc25319e1293e5278b8894a7294c129824f1aa5294e685825b1ba929067e9870901ce18fc5204a5188ea410a527d17b089d2936056904c94970a340104a47813a1dca522c09d23660082520c8a711fd28ae124917b145528f630c8f248ebf15147d542e7828e0e14828836706ca0124173875e946f23c481e43818de60e021ffc49707fd245601689148cab0b5432a4a338d0e48ea438c12510e128c600c85748c1306ac30449cb8412272a452c8a502491bde1c1913108560d9437b82e907f928be0d686bb07f919160f68644864b02a41924931844224c23a7d1310e9d1c9e1c1872692f30e3c7124473877a11ca32dc65b12f128962b284ef213a153c459809d0de6462c7e9463b8596073c5128bdd0c7606d40104a2b821a28ac1258253173d28ae5c8824d1791289e1738344944b15ec2b782cf210526164c28c309447016c01249fb8b8e2e824f4cc4b04a6307a486c90d13d2341c12d8dc093d3093c1298d3c93c327445a189d396b209645a549d193a2095412d8b9e93a32f2412b8b90916f22dc0868bc904a22d2a4ddc85d0a8126ce0338e608133129c32f80990e16454a4d7d359068a08b22dac5b51c3d26b6796887b97da038c616454b81c232421dbce0310f626b41db854a935b0edc5ff496797fe0954616496192c2259c4d78bfc92cf095c12c8c0092c330dc604825518b116d612d8d1e813309e44d68967094e0a3c04c81ab0b6a25824d7c25b185d16d630c84450d2e167c84e85b50a7e391c7978702935b1c2c8a049a784aa35624c2c255180525fe12a8d5692f30f944b8c5f32175259e11c82790cbe3e344ad49618cbe09e44adc4a70e161ac2492c5ab124908de3078091046d25360228f9b231118262e086089283049c0374929842a439a172c36b05c911ce2398eb48c3b116c30e40bb808e02ea044c3eb0111213e2a9884e924f2c6c49381f51a2d117e18b8315053d0fa64a082a281f7117c1f483e101f612ca493c1f716352486664848f1241248e4918929124e12445804929891e12344944923953e248c55049439f5e) (ReplayFast.packedGroup 6 0x91c0a583ab1029052e1238197031a0ad415787f710020aa43df802116b61f2c1bf88b30a7e391c477818d0326066c0cb82a90f7e00845ad87cb04860edc88d937d044608b4146883705aa305c00784bb029615f435e91849003200440247f7856a091c0c6819b032e253a123c2470aaa06641ec833f1099091e15483b700421c4412347cb812a217444e8540867f0ab419f81591452066c0c687f716010cfe1548021110a23bc4b082b101ca0b5441d9155007a1f2c3e28f1d045a0a24145833f030e2ae45509023138d1f2e154802111de2584158883b14d21efc5ad8095107e17d42fd835f0a82217452286f709421f2c0108b5b0a8221743108095114a20ac7c28efe907f0ac415681591452066c71f483b897620fc0ca806513351dbe3b7825704b2353241bc6790ce61dba415c36513752056003825908911efe4e889d28edf3a7c12a8d6e8d570c5c0ff8a64887710ec84945df81fa1ba203dc6cd0d9601ec1fe45b5802228fa2b2c01115910d4e1a987be89db2f4c5eb866917a90f6615a82b312590ede0d381ab00410b563b785b504b209546b042d38e0e1c0c3558710859f22ac353848712010b2e931808280230b3c16581b9002101a60688b86802700ec482401180261a7c1ec82cb05a60b3c008834312190046009869f05960f6435486a500220b5416982cf00d20a0c1d8886d0df20edc0b0890c876f0ed445b883305b60fd4070893b0a52109421484ff117d01a60088189076e0f64009869f05961a941da88b70d5220cc349806905aa0b4c1678839054e024c46185df07ea1dcc27685650a523ee421485050de9159643b837123ba20dc4d043b785aa0b2c534801105a60f6400986a90d3e09fc13e818910720ec441986930aca187c1db83630e33498449645658aae331c3b98f0a876f03840b082da80270edc2b28011027e004c350869b07b201a416a82cb059e29a438c9067252e10941d48e710d4e20541b888bc90430e0c3b947198e322a5c392cf0b062a1dca38ccfd31aee1d143814013876e1594008813f0e320b5416580190aae169c6638a6900263c2a38cc1610021187e18a8317054d15961ec88ba865f1ae41978a3087b30b2c04a872507b21a9427544ed9616491a1ecc7250e3209d413c82d50596199c1ec88f710550f660348095076e0044392871904ea09dc16a82cb059e1aa4344870709da15942d6842507b20dc441b861f117a1a9a30fce910c3e3cb21ecc7190d520b2c04a806900220edc34487250e0e09dc16782d305aa062427685650b5a10949a386c310ee0f6445c89f713f220844f943d985a60b5449083d889db0254337902709da36b2392c01105960b5444284ed012a0edc7c6863f0d3e0b2c37b857b0d124e2238cc27504ee09ec16a8725059515961b286f70d760cbe03d86ce802301a416a82d3033a0edc1658147107615941d08553028e0e24169883b030e0044167828704fe0d2c19743399e72306a197c69b0aae2bac19785a706723ce451740118126159416a82cb002245f41d0456585a6159416782cb0d3e0d2c48645658aca00f416982d500d206ac13b8279012a1d440ce46898de622722b2c56500ba1aa43528425059e0b2c16a80690d3e1a2413c827f10660ed41fa86a703ea1c6441b46a7940a23e4500468985a60b5403483b7209a06722efc2790bbd15961db869f059615940a3904d1076177e46182da8acb01a416a82d3033901a63858068858f1554163893900c6267c4f983fb13f90b1e2aa85df1586018c4d583fb145901a616782d505960654478903d031e3fbc2b286a1094e488416383b105b601a458342db91522a1c12d824f185101a616d896d00d2238a163c5650d4e1a8416582d51fde203487882cf032a23c481e827511d21a2416d82c7106d1a2662f825b18e915961db819505a60b3c2b284f509ee1a241a592ce8d130b2c1d0819505a60b3c1a5868893d313d4279903e8d13153c2b284ef1e721a241db85570dfa306c8a9827f05063d324c9ca150916282a1ecc3d9153d24ae1a185568e4b23bc392490f9f0a331a415c8e911ea096c63a8c9f1b4a3b2c4158eb891ef00f499348f59d463a747468d97220e317a474cd6d1aba340460691071ae50ede16982cf06860eda163c25b11d209d416381f503d23062474c25b049e06bc1da81f5185122ee1d082ca8e3309e413f83b50e3207bc52f48b9906609d4633483b84ee09e40c3481585aa0b4c16788f689e323a441d43b780320eda275d2af121d0ede1db869f09d60b2c1b88e5c876f13ac16582cf03720b54165890d04f609dc13c88ef264e20542ab83b709e2154c0c384f709fa46ac45c86f3255e090c35491b7183522e681387f089e322ec27843b78596243413b881504ea09e413d82d5059e06540c490e309e24abc35486a5112a11b41db8a1b106a23d424189ea906b0de44d548159c9e398c12d8d3689d722e4495818f09d618fc350869b0d3e154c16a82cb05a60b3c51b8835084a0f343169297117e13cc1f08a390dfa3f6a275c2d505960b3c51b899309d61c24957932f11a62432275c2d505960b4c16786930d521a94212881521b213ac4f4827719b5264e430803d110a2432495c8b905aa0b4c16788bb009e0e2c4959019033924ae04590d9188522ee16a82d311761a7c34486a1033a289404c91530506))) (q (q (ReplayFast.packedGroup 6 0x3a7c70580dd1b2623e62a6894c8c73082c72b412b8b06352c02b810118b200ac0f181ef1d3e382c0798c971d32164c4e9812a80af160c6a581ef1d3e382c0798c9700ae18e474c81f302123a442268a19094a281c1fa89a08c7307bc31c810118b2042474f80f3192e015c748844d143212942a68a068c73160c6a58e0b03e226822c1ce0b0c72364c2c181eb03da31643da8e988b07382c0f78e9f0b061f6e33989d08cf721d4132458381e6325c0f78e9f245616fc70580dd0fb63da43c081010b06235472b458398b203742c146399c1618e474c867b03ee268233dc1ef0c72134474c80f3192e382c74f867b11f2249c62c82311d121e8c430492780ae04141008e91140e21841f78e8891f307bc31c84d10cf63a6474f8e0b01e6325c02b84a50f46218450c8e89089a08c4748810518b119ee0f78e9f1c1603cc64b80dd04ca488c6e64639840621d401141ef83de364c31c80c91d32382c0f78d930c72040462c81f700ae0424748867b07ea395c0ff8a07124e008a31cc1ef1496364a0f7c02303de170431c8021098619bc04a829112421d9675088ab19c119462d08a2e8c7343b40f745839c163a640f682df8dee0b0a0f7ce99134203740848e911442338207ec1eb008a1d9202bc8f90202316402b8e8901fa3a441f8802d05be03740798c970b0607bc7514617822a1c6a2c1cc591d123a441f88e99084a07dc50541ef8086199c3458e9f089a185c46387290f9a194207ec0571d12040462c89ad1d463a6435486911c163a7c11880fd192d01660fb81f11d3221d46a54057802218e474c810118b207bc16f8e0b03ee395c02b81090d5e2e3c14b828d062e0d8c6dc89ee80af040431c81ef01ba016402b810918b22f2c48a8d4b0b06008248acf5521c222e47b7463997922f2c0f791570806104c16f863924ca0c8c72b46399d4607bc16f81d91cae0eac0c883488c2f07c472b8d4b11aa099471d8dcc83df364c4d0861703d607bc70586391d31185e16f89bb0c2e0fac48a8e8922ae3a644e9c3f513a3042474849158cce037448a83f11d3226b474849bb805a00ac4dd4617808a0b7c33380dd00da1cc43e786171d32245423e89bb9d123d9c6a546178c2e18e63528ea28c2f0374705894d0c2d0b7e0f182df1c1618e46a589bb1d3217e42fe89ad218a3a447448033020231641f880f3192e231c3948f691cae082c6c991890c2d26ee08089ba938f08246c949bb8baa0b7c31c80211a96037462c81090b0526b63518ea28c73008c31c89a18202316231cc6390cce037437b88879b261e8e0ff8e568def3a6448a90f31d1118e616f8e0b03c603742fe88790406455c62c8d931d1201140168ea30d161a8c74f8e9123120fc47cd46179d3e1a2c751458380563a443338e990d5e0fd42c98c150b0518561458d928b070a346c940f9809203e4856458188c63c922bcc01907f913ee27d8886897f3a347088c991d3a3a941188c5e88c7031400686390c2a16042c185790ae204245b58f3910021c0c2b182d2818b45ec37b80c50c2a184c30b84630a9e12fc19c46f78c2a185c062854f17f216042bc8571066e1bdc17840c58c2e18f430986390ae2031487a88a71341091e12387a2934318644d08073020e092453949a18c2e186430a82731ad64a2c79c44b180e62b240b940c5a2f626842c186390c26185430b85710c7a18642588bf9018a2b94139824f021926862c186390c26185430b85710c7a18642588bf9018a2f0c2a040c5818a0294133446388d6118c23340c59476031413344b18a9e15442588a3b114e4a3247dcd671d2e093c6f146a780221a9c04f80230c7e13aa353ca4f00450b3e16786a711f612545074965944e155a4a7c965191521fe01d887f126742ac77f492790c21092490c5a106be28bc1b2491d8e8a328247cc0111c1523a6008881e91af15d438348c38a4a46ac31a451583e2145467a486d924e21b245ec491091e2c021d3c03501260e9a31bc6371f1522ee45d8ecd1d9619b471548bb940638c433486771c65098e95782630ee522e627a90f68f1700f4442470d8742049205fd045038102f605e8005017d19d636586cd07f919c62b881ba874b09641298cb0832f0e940cb460981261bd22eeccb90496330a268ce0b1d3219c474f43b98f1613441dc8e56832f2dc40cb8e2e874b2dc412c824b1bd5065e1298db2832719d433d8e0a82ff2b8c37f8125075a27840cb8b5b15b21f2c1b088bf0a82090c0cd83a515c61aec0bf85a1145e18242e382a5146a0b540c98fa10e1a099a0c9cae3031b1684797417f95c6066c0cb8125075a27845ad8ad90f960d8445f88ef12c2064c0c683ab0d76235c493817f1f420eb40928961031a066c1d586cf0b42249c7538a6a82ff05fc53580b50bb90e6e1cd8e3c91570c1c1848d4a87370e6c12d82571c1d22a601b8996914b15447bc483f923e20fc48d489d8c1a1912443c4f9098a247243bca57153d21b6624920f17fd20fe28c82e490773dc415048378436159240ac04507e600b4530806c900b0a4c49948018982221a3fbc15700223e4a3e0c6a5043a2b22376c015002e1bb412247bf935a037c0728c9286ff080c3e0433fa0a234ca17bc6a51ed90abe18a922c80ab14d43a880550ea5091e1238ccd060634ba123c2f905ee32a20a5c247032e052c19f92fe8297) (ReplayFast.packedGroup 6 0x33c64b8bc91796169443a89311f1633645b087771d120fac27040cf80d6033c62c81e300ae03f4705814b8c7209aa07ec1e303ee31ac74c40cf80d6015c0f1803701f24cc205dcc6b00d7352c05d806b019e03f462c804903c62f245e584b51d3207a417b40fd83e2079c07e40f982c2395a067c057017601ac06780210296316447780491c16352c5248e890b3a06cc3b187cf1cae058407c83eb083a48cc74c414b83ca364c05d80cf004201ac6a58bc91796052c67082fd1c8608dc16080d904361f2a160c02100ae2f245e5922108ba09762a083610f9508de06b86ed04370d8422941e58176033c0e4c28b0041052e0678e0b00d6352c8c48f810295063623892de819f395c6a580cf18b202ec13f8d93248a1d9c3ad805700d609e40a5812b0eda1f3c3b5872f1b9a183c2df8ea31d120ecc3cf80450056067c02b83ad0f823a642c9862307e621142a387c900de17ac369901e825700f448240cf9cae160c03580bb1a96015c10d883719c200bc067866704fe09e46c98dcd0cfa39a43ac906d1d31033e6a58ce1005e015c2c1883700d6033c1f5841d1d32164c2db8888819f086c02b85ba80d702ec6a5864900ae3a440358c590092395c067818d0b06086c095883719c23a6469f802f0b2616dc83687630f9e17a41f583ef010e00e4744418d817601ac62c8e57031a271c05d8e9100d6316472b8e0b0ce607246a58e99006a024c02b816121660fac6d68458839308840c6c16101e1033e6a580cf1c1600840f28614819f078c6a5812b1d3207a4067412b99c2015c5e48bcb006a24c475186a51f2622ac75040fd9c16033e13f8d9280d7352c07e80cf00d6395a067ce910c923a6469f8593113101ae07e80cf1c163a4405d8d4b04fe364c03582791b9901ae0f38125005601ac0a68f9c81fb033c70580fd00ae395c10e863880d749143b5872f0c1e0114037806b08fe125c20340fd819e382c6a58e9100ae3a642c985830aca07244e840cf80ba3a4405d8d4b0c92015c15480e50ce607c401080cf0d5e475448140cf81760aa401086151a9607c474880e5005623e205dcd4b192e02ec7058021019e316401581f101fa3a442268673025610d43c287810eba1f342b3920a8257382c7488c9701be395c0958d93129a0fd42a68e988257382c7488673192e113406f864900ae2f245e5812b08da11ac1f3853f051220ac45f83171d123edc1188e988257251c93e88fc81fb325c05d8e0b019e316406f8d4b03e200ac021812b029a03f40358d930e561d6c0a5818d1cad04ae64b80bb1c16033c62c80df1a9607c4015802100ae238c095878b1d1208c474c8e57031a364c4a683eb00ae3384093894b23b23a8c102c6a30975063605d8e0b192e033c62c805700421e2c74482311d32037c6a581f1041606344d68902831b015c333815907563a8a095c4711c1607c4015805702961d843ad872f0f06231c21a83eb0cce04aa0a5ca8303663a6482a8e88819f052c06780bb192e26b474c85b7006a382c6a581f30042025402b8ce1005e06346d6906c831b2f245e587591ed248a417b414b819e02ec0108e0b076e325c6a586491d221abc0718667012a015c47791ef029601346678d9282973a2401a8057004a052c954894b19c23864265818d1d41052e01a80850bfa40f2067c0350176382c64b864900ae033c74880e3089a19cc4a38f1b08da099c1f381950109033e067814b0412395a0a5c0cf03c600d405d8021012a325c6a580571b26011c91287670eb636b4238805703663a24208812ba5be12ea067c0350176382c64b8d4b00ae033c6c9804703ca48943b3875b025606cc744841120f6022a095c0bb0042025402b8dac819f00d405d8e0b1a96015c067930f1d320fac208859303e648cc74487e700661d6c0a58ed08177325c6a58bc9179602ec62c820504c237347c587770e3a08dc748825d02560b0417bcd93040f0b8472b412b83c6081c09542c1a45607a47348e9884bb1aa47514237802202ec62c820504c2373464b8f8b0ef61e3482b8e99043e00d402b8bc917963a8c11b85c724b64c44205841f06463e4c73c42378c92015c5e48bcb054e395c160859905ee3af43ec4205817631642c180bd80ae20dc72b40bb80ba325c2c18d4b18b200ac021819f017603847488ce1017a09846e680911f161ddc3bc875d1e922a0c74c90551d120ecc2ce81b30e42019c09083c2817b160c02b8565017a087472b40bd9a96325c62c85830176038402b8565017a33841028d4b1b9a078c64b86491b2608a4915876705fa22ac7ae8e431d4208dc30f8908817b078c67082a900ae2f245e5822f11ee1f2c12e8e890efe09d43a48d9324560bf43b38e431cae1e7c1b0821d0a823a64311842d12d6211205dcd4b0056325c02180571d461f6c4d0856503c602ec493804300ae09d46c9922b0ed61cbc39b806b017a05340ba819c924f015c49340bb992e373404881e3137602ec4e8cd93040b081472b49bb80ae112c2268a8b0d523a424d0c05704c2373471d89278896113474886a9096d1f6e02180570fb615941308dcd1c76113496f47dba5be338472b821d040a3a645108d928c7315942c1c3ad1d4507be265831080af041c02b412ba456364a02bc1ef1d3e382c3ed8057025618e42c18057025604247488d4b0202316401581e303de)) (q (ReplayFast.packedGroup 6 0x28bc52040bb916a1a9c47740b98cba2dec4fd834680e31eac5e7406b9146389202bc867152d00a60cd892d031e155403540059d26182c62a8e931b1e01c470340038006155400280571d461c3c496802900d7255476188f28053063c001c14b000a015c496800500ae254401480b91c160acc0358ea3000a000c74f80570176238c41186910cbe3a440c480f88177000c74f8bc91796186c01480b91c160edc7518711055600140018e9f00ae1a44345865f0cba3a4474c80bb11d21c1c2ba85b11d12484472b81ff042a364c40a8c5881771b0c33a80c9075d01ae02b8175033a00a405c8e0b07b2212c0018e9f01763a0402b80051d460a5c6c9817519c20674348868b1d223a64510806a8177015c0ba819d0172382c0148ea3000a033c05d80bd1cae05840b2890712be246a067c057000a033a05dc92d0566254a05cc0291d4600140018e9f00ae0a14740827b017205d405d40cf86f224b205cc0031d3e015c1438c9704f637341408d930aca078c00290290b7a3a643e08e56805300140018e9f00ae033c0ba80291c160a14143828104f63a0464b8d931b9a011c04880b90e6a1ccc38e8f5d0fda45942b581cd06ea24b2014c0cf031200a40f18ea3017a000c74f80fd1d3213740888c5903d607c46c9837f1a950446750800500ae022c8f78e8907ee252c2658ce081fb015c0f981f703da03f205ec0031d3e015c349868b1c163a640fb81ed03e602f407ecc591b261d1c6a540cf80523a8c0018e9f00ae067406786930d16382c05e8e98819f015c0ce8029000a000c74f892d10960ae4705828504f63a0405dc7730e3100a60018e9f1d46033c02b8029033a3a8c23880bb04ce25a4039919110e502ee02b8029033a3a8c00280031d3e1a2c74c80bb0152431c87c8e8912960fbc4978935239a0afa05dc0031d3e3a8c3458e990cce015c0ce814d000a0fac05d80fd1202176c0408f7518b103f61f5814d000a015c908808118b23dd405a80f991da11d447540bb833a3dec370402983123a8c0018e9f005202ec067ce910d221c4205dcc9700063a7c05180a900ae001475180bb076e382c3a887110cce1a2c74c8e73052e364a064c67508f502ee349815712d100a60018e9f00520a1c705402980063a7c751871100521a2c74c40299792015c75180031d3e2f2c23280bb1d22395c67082a9019e3164014819307ea00140018e9f0df23a842c78c150191033e0788215004d032614c8d92817b07dc035c0f918b1001600280031d3e01ac751869102961c4205dc691234501ae0c6800580063a7c0028e0b1d22038c64b80e518b2012402b8e57093a009e1498020800b160c72b80031d3e015c02c80050b8208742b287f70ec900160138c5900ae01646a580031d3e09ec0028d931d3201ac5348ce106123a8417e8e4300db1c947c2406ba1222a0a02cc20f019d009e05e81571cae05841a5400580060a0474f400380ae01ac001800500b201b40134059800a000c035805700b201b60fe863880b301b402c8e0a80db0014001811100d6192407b86ae80b304447488673000a016403580570f46240a002c00302223a440358d9301fa382c3398005004e01b462c8e57042e1bda036cd93000a059c03540279c16000c0888e9100d6015c013400581fa382c0888e91000601ac02b8005004f038c0098c96800b01ac00188611d12044474880fd1c1619cc02c864900ae240c357892510f206f462c802707e22532001c1111d220164035826b04ca382c6e686730006325c0719222800701ac13581111d2200ec02c864900ae000c62c80050d5e059c998819512d1001603582190175000e035826b1c1609946e681111d2219cc02c80e5240a0b0c00180050f0a1e04396867d00da364c1fa80c91d31044603581b9110e044462c80fd1c1606cc06f8c9700d6015c00980fd1c16044462c81c3037201ac0d9803b01be325c0a58471034e192402b826503be0794325866709a2085c96f86e90b72217a0f2c11118b203f470581b300d609946e68059057a426a0efc0fd038619240358265053d06e60888c5901fa382c0dc8d9323121d9c3cf806b19c200ec0df8f671ec23a6474491eb1d4106e6035803b0a923a840dc814b00b243ec6708f6713ee132c74441b98222316407e8e0b0366037c64b805700d600ec0298093029611c40d38bc917960ac472b92df0372067432181df064906e60ae816526160c5c19241b39cae044462c80fd1c16016403586490366085c0ff84d11b2646247b4878105bd06ce02c8057120d052e75183ab1cad044603581670372364c0d9804901fa382c0a58dcd0c1e01ac01b864900ae044425a83eb08223a642688e890b22004c32241b997922f2c10341b381fa052c6e6806b006e382c02c8057192e02449c18d9304024c3c4a283eb08223a64744859124661f947a788cf2471052e035826500d6052c0b3c2151cad052e873806a81fb01ac07e820f1cad03f62c1806b00ae033e2b2826a80b301ac02c81e300ae052a02cc1e300d6382c0678c5903ee016474c826511b5033e035803b1c16078c3248057019e1d1c6c981ed1d3219ec16540cf80d6078c06781b904c9033e72b816703c6015c035803b21a6382c067864917922f2c6e680fd1d3207b46c9804d07d24c2a07ece5719c2059c0f1805700d600ec86985491d42) (q (ReplayFast.packedGroup 6 0x27fa15fc00d12f90ae60068982856700341a54297801a1c42139c00d1391092e006838a846f003455e4231801a2aea10dc00d156d03360068a748133197c008895b001a129c10d86970d06454c066802901324cdc065869b01ce004c0b9848b1105086e3858011228108260068344840f28bc08d40578d2e015a0f5c4250195067611e867483032a6434e8a428197060406582088303081c0658ad3032a26240ce900914ed032e0ce8a77040e032c8ee836b03023f0c56741818196081c0ce8a772012262426c86c319fe2b5a065c9cd0196062c49d40cb801a081c4e68189131215540ce8a7701962b5406e821b0fa21f7480d87990e8207ac414837501ce2974296904d159a02b424181811416073c1b58003158e12cc3148c3f1b1e0f744d841eb83d6081a10dc189131214649818ac683d706747768a76833b07ac0ce80cb15a907ae0068ac7032a262456b83fb043504760518a44819707ac49d8207023a2b4c0ca89890462032c52e8379057a0e5c0a98ad684630474104c21b15a5047608e898903d624ec10380cb14ba062438f89cc823b07ac49d8207057a04740658a5d1db21c7c3ee89cd0f320e5c1ba883114ed07ae011811d81962974103811d139a07ac569878915ad07ae103888f033224ec103811d139a032c52e837905660e443c787911e621ebc76e852f0a6640e4563411d823a063c569411d840e223c103818b031224ec1ca89888197047453b8209019607ac4e64209840e24ec10489cd023a29dc333838310b6223c97687931faa08c40ca89890a2620345674231801a05fc6884209840e24ec15e811d14ee063c0c4905115a608244c4411d823a27340c5893b15ae08c45698171040d0476103823115a60ddc0b781eb023a24ea0f5c1eb15ad08c61038231057a066449d4231843606544c48fdf040d086e0c789cc82e3145c1b58170833b067410342178a9e158c4314209815a25ba103c00d153506761038ad681371bcc2a99093033a1884828809b099e10f2103cad3040e082449d86f311ba4bb43cb8fcb101e11c424188511599081e1038ad684132b5c0c5820795a602d44e640c1815203020f5c175016a031c0f5420192f23aba0cec38506cd0526006819d071200340ce81490b5e2004291884f04ca3d840d3800d0d961da431d871082933d840a385530b5e069c7a386cf064a052442140e9949a03a20fbc6970d32070a0f8ce07185e0fc470241ef801a08241a441ed8d7e1ae465041eb83322b1443e8ac083cb0c5c7b981e083bf061414f41c39d1a317c1f88e96837b00340ce41b9801a21dc2478bb4824300341a0411f824232fa037c0210076000c6d58091034630bc021806f197e4b2c08f87771122495a0d2c1c7051a1aac7078dab1be232fc08b81ee82ff05fc8818377033702d4547417f801a440c1bc83730de606e4538819b102e03740bf888305560acc2a28a2d160a073c32a88e515ee2b5c0d291f50c921f4426f901b1fe506e605a910283370034379910306f229c44aa881711063fc4271417f801a0dc488180b5110625540bf8191133905fe8089300824b01ac0b2400d824a00340bf83ab198d003619d800c82cb06e40b2819b1aa105960b28448837338440b28e308297052c32341b380063a743348ea4824b003409290ab2039066e12b8002801b04940cd88d3033606cc006870c83670b340cd8125149e066c4698124833704941d6819b15b23e340c9419b87560eb4092917b114e42ac2b8866f032e06341838846832700844f08b5b0f9506360c68003196a093465f418d874a17720b3c6710cdd052e0a58253049637f20b2c2590971052e6d482591b8104467478ddd049e357a082c9ff26be26aa07ec139004903e66b58272819303246ec8cdc819f01ec1a140c98192329c17c8d2c81930c0c66540bd863a0c9c66340b998160ccc63340719a720c0c72940018b7a1d7438e800120d901ae02b8b891f1a4a3c038806b0d66197c05c40bb84ba3282035c06b00e22e247c6928f095202e604e88b280d72e247c68057017a02ec9478a55183a02e42d38ca106ba0d840358687054a28d4038854080d72e24442803d00d610941678993005102e65c48f8d0c323f4c05c82910cba28bc8b940b9971218647c686f300ae02f40d5928f0d6602e4663835d054a28d427d854081732e247c686f300ae1acc05c8a5501764a3c00680c90052063c0ca84a7058e2c7c19c40c9a51e01c425988b308ba146c1a140b9a51e128c038833880af02f405d8b891f1a186400686990d06167c03580b91fa6033c52a8c1d019217c43288056819f03cc0c8851b069103261678099144901ae0358e9681732e247c686190de61a0c34c80bd01764a3c54b8e7106ba0a942ab865117162dec05c84c1213a306c60e80cd059d02f605d8b891f1a18640d5800d017a167c2e383fd00ae0ba435d892a817b2e24145828d0d66032406780bd097d033e1df84af0f1502f65c4828d0d66032414580bd1c022e24145828d251e199c3128e1b25a62e946938c8f1c66167417085b7187207d41f980430bd240d466240bd84aa35746068d6d1aea08c464040bb971202ec34c80bd044e032608288ee817b2e2430c8a97039e074c05e857305e21a9c53440bb9712186454b91c901760a34359820b0ca2155a05dd1c9152e2e2430c80bb017b) (ReplayFast.packedGroup 6 0x108202ac0351d9e45f200ac0a5002a00d402a856102c63b3c8be829680ab005405283cb017a08bc02a84e526a6005405280550116065414b40558a3601541ef90b70842056e37f905280ab02941e5875500aa038c00a822f02b6065481e8ecf07c611ac1e6809a82b702941e5875501c608bc226807301462f0c04d40e38a9e15440398bc480ab0fac05e80a507961d543338055169a2e4c5e385d916cd015600a80350eaa029402a84211e2a141427c83e10672209479c81ed02c200643d0855680ab0054293849e802b08bc05283cb0eaa00a4205801500aa038c21980a708523ee404983cd09fe026a00ac0a508160f2c3aa822f17262e4400a840b0052038c3fa8fb90126026a071c69d0ac614b486a40bd845e02941e58755017a2e4c5c88d1901c6102c02a800b0a5a1f1202ac0a5081600562b08523252e029c34e82968017029420581a900aa002c00a80170a36405a02acf99014a102c1e58f3903524c2c0ad8207031e41341c484cf0126015434e84b680ab029c45c803d252e16a402a8a2f20c5081e01481bd25e6158c91087f482b706a40b4831714ce0c92071c0a50796272c6fa40bd835208bc0528207006a0134987903d02c6056c05e869d081205645b580c1064a131c7c3930a817b08bc10389cb1ca608bc10380a5009a40f40ad818902c600a40718549009a40f40ca8035261e0f2c3aa854d08420f7c7b5807324421a1405e82a28a9b01340d483cd093e4c2c79c807b20c5152691a8b28840f06a405280290816152423880e50866029c58b8b190126014c01e82068a93029420583cb0eaa00a428d81a9086605cc0538bc51786024c02980a9040f18b494b85a91e72009428383e1040e418a296d2970a4f1bfc831451b8d3a13862b182968817032c1df818110d2029a0c8c697006a102c99840a58202041c0c88023014a146c0108b4104923ce400c84e08a372184252c109014d029608381910046029428d91010949146e0d5861909c30424053862d077e4a5c1f0867520c5129601181930332042421ec29704862d6c4f086af0cbe0c020c8c02310ea138428d819300d3008c43a851b16b627840d580a503320644079810904860a5c3458301094a1ffc63880692532141c21e811a8a371a5c289c59f147913860108b4104921a5c2cf8ae489bf13dc2c28d3089b7136c33c866b1c19136e26d8e0689bb371c24d8c8289b719b474944d192c20e8c1f98d44897f0b5412b83f11a8912e62c08022896b0fcc702440b89ca14a491a803516924c1437d863523050f2e1a4826e818b16a401180c51e4907de0f5818183ee0602168cc5b1d160fcc74d419d982636341f98d90814f109452180ca81370084522855e8053255401480a70de60b442a9818911c6102c04d820922f20f2c4a584c1096a0dc472e8297268e004426a88a7033a136a25ac2d11062029a04dc09b11c511d67e988e1052d026e04d84bf129511162a2839487974c6c84f81331231026e04d80a685a317942ed4245a1561c1a11fc445048a409c38340ed82ae0aca053c0a70816255448f836b01d9029e26e84b911c6102c4aa82d112a2146425a88f3123e078c1b583cb072a15142ad80a70fa21f4c1b9901b0f5e401426780ad129230fc6c4842f047e11d422384e707b721244ca43cb8816247c16884b511e612e4268894b09ba0dac0a384c111c6254428c855310821f2c1ca8a690a8a156c05387dd06e61e6437284cf039e4d741ed83cb1086254c1548bdc89bb12e4471840b05a220fc4a844d18972238c4aa82d1097f4c6c4a844b9896a062447944b585a2247c4a8840b24be12d4471895506d633fc7e1893c85a3102c0ca88e3130e0b4225ad00908150b460c788f285570f7c06540ed896a0aac07686c305a206f225ac0ed0d862bb480042ab831203b436182b30d92155c87d894a81db241c20582ab0aaa03b4790884c855703b40e3c297000d067637f837c81db06741a18e5b01da0d0c72e80110dfe071c46f81890496013c72741c7838e0df2076c40b033a0d0c72e8e5b11c60aac37c91790dfe3b8c40d879901da004401481bd123e02ac2e68a6506f90aae72d834d11ce1ee448d419d881600a400884b511c60acc72d8e5d1bea06f40a383890dd600644a889070dfe3ec4155894b033a236225ac18911e6062405a80290bb512c629380ca8953334406544a780224a7a24ec1a900160054029875088bb371c6e483f107de30846e588790d2e117223dc321024111ae293842088bb040c010400d801a177a067c00d019d01660068058889b00342584449801a204a21ec00d12c90abe00682ae886b00348c8442d801a1f02046c00d01190a76006829c883f003449542d3801a0b4a20ec00d0e4d102e006892c87f7003431743f7801a289a1f3c00d135d0f76006925487b3003449143c3801a250a0acc00d02b1013e006804e820b003408243af801a25621d6c00d12710eae00690ce874b00347ff4395801a220a1c8c00d20c90e2e00688c086ff00341fd4361801a32121aec00d24fd0d0e0068342869700344fc4349801a15921a3c00d14b50d160068aa48683003454e433b801a270a199c00d15410c760068a9e85ef003455442e9801a2aaa170c00d13e90b7e00689c4859f003455342cd801a2ac2165c00d15590b1e006899e858700344fe42c1801a))))) (q (q (q (ReplayFast.packedGroup 6 0x35340178d45011a02440028c01014a02ee419838b043a2432052c003104e126c3ce8c7b1ed203d413f8349105e078c9224091805e351404680031a12300400280a7076a042c1f985b70cd20d240f18b750fca1f34307864c811b00bc6a28c01000a0aa4312806b04be1dfc3be8fcb0f2202340538d4908e2042c1f985b70692160406581e30b4e402c6a78ca50e96132c40783991aa2158c165408d811a00b46a3408d811a31ec07a8349043a34d2046c0e100df041c014406b805e0014350869b014d00be879803d008a24144428005005200bc16d83b101c220cc00884e1007a0114442802f074101160838004805f16a4009c00500221602002c005002616a42c083bf252e45ec03586ff1e95005621380ca8027001400980150972167c2524015802600140c080cb095e22840469025014e2d2409240138026029c002859f005200540028045005e2e4c5c88ae4808b001458b8b1915c900be0728bc517862b9200ac029000a1a5c7088e9701ca317a009c029000a005401680bd0026001468c84631e4a169c7078309197d00b62cf86990b0100568bd800480271a740174005800a005400990d70059004e00a8005002500b60528dab129e02446178043000a068c05d8e05002a011407b8e0911e2063406f802d03c6052c0dd81a50ade0fa40f0402d814a30bc6d580bb1c0a00b41d98015008a03dc0ad8e0900de0c446fa81170d5637c206fcc2f1c0a00b41d98e090e521cac389879f023e211205dd0f30029029600a804501ee001401480bd02561e2c4a780df02c501160228015014a02ec8798e091afe000c07191071c0902ee8768014814b000c0718015000a00a406f894f025643b405e4045802a001486b4015800a00a400189610042005415a82ad04ae037c63d82930ede182c145909919ed00560ce89e116b600840228cbf0176029468c8419002a171c2d081910c0a082c663419d800a008465f80bb0f16135c0ce41918b8e1944310825c8177000c0108045051a383430580050f1638141d98d190b2e25840cf815b074618c42db8b750fca1f9c2b6879f108a1b1c1cd8a69197e0bf46f885d706f90116052800500421e2c02280cb02b6025468c8021197e0c241cd819123b20814275404592c235fc0228611000634642cb800500421e2c702809507d636b48aa8cbf206a02ec315847d033a38220c8c5a11a320bf40c8419d9a320c241cd82fd0b4206467978df0817700ac1e08ae10f4a1cc44a040a5800a00a43fa80bb000602944f08b5b12c200840c980e50526346426d8e0d0516182c3088d7f080e11e413684d51c0902ee16a80a5a1e643b40534005800a001c0cc8296800b042400280bb0d621abc2fe80a481770644010809516b627840028109076e130c337900f0cba027405d80a70bee0d7c40340bb817616b42f04191800a0424879808c81c730bc1268c20811b029c8128874800b0424065808d1eaa00140e1408d8196258416a808d07ea455c1d1408d92c2000c25f81f0800b199c06580a500060edc25286a30d1617e42f981f10aea095c126845d011a00146a288d51ca1001600183f1178a2f0c16a8203000a112c229408d84ae078c600820301e6023205ec0e30179058e0018961049a435c61040e381ba029c0718b171632317c34e800312c2093401d8c21012a1a2460b40e3855a037405380df000e002c34e800304ae038c00981c881c7253c86b8c7a817b001c15a82b10d02158c053402f8052384462f812501be004c64c400b8016042400586a901c61a740108003005e2d6c1d18961032627843c58243060232ac06584d107e6095c702402f80161aa4348869d01c6089c2b180030cce00bc6098c571802316c2de860b000211643fe8232805f000c0178e091b223a6c6a491891f021152017c003005e36543298cf6805f000c02280bd005e3532071c00b0ac6038a0adcc2f096a38220accdcb07e6371a071c03b00161a7400186910d52199c86b80e307d605640ad8d951b22182c2f68b750fca1f34326415b82b63824706858d2081056e0b1860d02b5058e01480df1b96373c64189050179056e022809b13623a6a04dc24d013505666178c1318ae30842c6824d1139038e0658f5509660674168844b0c1617b42038c2f184241c43c6824d1b0502f6305858d0e2a0682005c0110016029c05282271eaa2394011409b8b1a1912005c011014e00a43fa803d0126002c8bd81a70b621abc7aa90e10a4610a480b850702363d2c35d86588017004401487f5044e002c01386ae811b304c62d8c550e2e2fba045c60d0e8500be02a802b005e2fcc65f867708b20fac2dd8cd280ab16f40f487c2802b0c241cd400b814a002c34b859f002a01540458ae50b3e1a5c1e58755014609a437f809b20a6232c3038f9503223c12045c697014a0f2c01484c117224a5c04686ff0d6901560058697052d00560528b6b01c5002e05283cb0eaa00a400a800b0a9e15445a68b93178e2de40f9826902b20ac434e834b05c2120c5e2400b80aa002c14b4055814a0f2c014818f0ac2158c02a840b0fea22e497980bd0c1101560ca903d01160f8c23590b702b5002e02a86850d3a005405283cb0eaa00a420581f70fea00f43168905079a13cc28383df07c609a49108d090016077a02ac0a50eaa01540b086ff0aad02f627c84c1252e) (ReplayFast.packedGroup 6 0x405c8d98bf880d304040848045005a45ec02c4013884a032c034806b002630ca035c3ef07ea30c2034c42500d2032a02cc42501960014035805900e60fc461a8255180d01ce4d38e1680d71094065800500d601cc1fa897f002501ce4c2800480d70fbc1f98f2c80d3387461a83f11c2d01160398069019600b40848101013e001403c81af21e601140e0801304b201aa022c02d019601e4879887f008901e616a896107ea0e8a039c069019600b40848101000a455c87682d5017a2582034c073005a43b40cc80210326059421a806880e706640168109020210948798021032610f40b2406f9682092476a86fb171101666af82551c3900b6083802d012a1a24037870709d6025c0028059069236b486b803d00f20244352839104ee09e403982431242038c60d8b5104b62f82039c7f10f9601cc2ff4079805a02546d6803d0d1201bc38384eb00f21fc442e81a523b2409a03cc02d012a01bc275827904ee09d43548dad007a435c1a486890e0e025c0d5824306ca1aec2b181130afa069425b8b0d07be1f14114853b0a6e0292037c02d012e129c7c685a71fa601e42b1806e812f040c4774079805a129c2d48619119a01640028f2d084a032c083802900ca01bc2aa8195031e0dc41d6406f805a06ac04a84a70ae6169c344856f05a500b602c802d00f20044081806f08c6233425c80c50b56029a037c079020600b402c883300de025c0dd40a7800a044421281c280f30d24016805900f220cc03781bb0422025e09580cb1eaa029a03cc349005a0164231810b11f61bfc37d869f20c64a5c03c80351b5a0d7404b80f9182d01e64668111000a01e40e1cf2d01960fcc612824f1aad042e23188cd00b206bc108812b0b5607040658f550b021a7c75f83f31d69029e0538004805b070c350810b0b02169c2d485ab005a0d2483181f1097612dc1ef8701037a133c14b852b233507c6350810b0b02169c2d58a69111a158c0efcfd303930bcc65041c780220a5a0e1c01109c21c2485583a08377377475d82531d1d01be3ba883280b301bc02c81bb0022099a0ddc47100de032c02c802908fe122c0ca818f037602643858a2513160d044e78add1e3229e20ddc06f01960164014848b092e2ba202cc103000a004403780cb03320164580848706e20cca02cc48909260dc418e4045800a0114551805907e2094c6ed407389de13e4568406f80e601ba095c77521e6109203ccf25119a3c8a039c0dd002201e4039818f01c22c1406e80730aaa03840958479072904ae56d80c713b10386248839480f303742388079025611c40e180dd03760f7c00880e1050603643b983ab107101e60088079069104ae23881c301ba00441a4812b00f3222c1ef8a690b02167c2d4842500f20e9c7d98dac82571264248847101ba06ec1ef8a691126038409583a7050600147ca83d90ee60db453d40e1916e154406e847108d20ec429f80e1182e00d416d41c384f209ec78d41bb87be15441a481bb0422084c48a84f71f7106ee1a48211042610920d2c6a9096e09e413d930c83431284065419d8be617e407388d681ef08f407b41919882039496c4085a17a0fe203ac09915ed00de0248037010608640429213266e12841ef846b21c23d2c37c805d009200dc04182190422484c04284a107be11ac0d390e11e9645ec04c80750a9e424c23284370a3e266c3618675217629bc8478b0483030a5c061416394d6268c05a8a1282b700443db41598a52032a0a5c29f05420e1c910411fa2620e7208bc209198d03de231802081eb36a46448dfb1bfe18dc6fc40e38b8a170423640df87e60fc41d186a305a902fe28a858a817b0fc405dcd1d04b2347412a8d5a80d701ac75d40a7984a094c0354091884a032c529806b04b602fa035c8551d65016663783f11d6d01161fa83ef18ca094c611402f86ea0dec16340139c2a0fcc70e4005812200bc00280450eea029c0858059069207f4009806b000502460028045005e1dd4053810b00b23102009c0450b56004a046c0970c3901ae72a8e51220e3612022c005008a0a04002804504f60234347809101760014022827b011a1a3c04882db005e000c03583f10196041c1a485fb000a011413d868f01220b6c0148287076203844198091112617042ba84e10e0902462cf88c8811b0014022827b0c9200bc15480a708e2042c34a828700520a14046862511a2184c464877314d222342d3866508b6071c7808555032a063c06580bd00ca300462e82ff012102f64cd8b09075902360178005008a09ec00182db076a20bc883806b9a8a09446e34045808a001413a808c808b011403540a589ea061c1e1406b80d6001c14b802f014e158c003406b800a00bc053810b0692078c035800b11e901160028045069208746208005008a02340088349043a09e40528557198e2eb45d786bb03561f2c121857d042e12ea052c029014a144c00140a58c4a152c44a409185e630f2046c091011a00bc053859f002502360468091000a042c03585810b4e223453480a51c8a0bcc4108864814b01ac2708ce481230234017800500060b6c27882511b8e374c048810b0692078c05e83b1008602946e5815916ea40d465a40a58216029205ec00304fe20bc88383b5014b10b4486409180060944002802f05b6371c6e4843f09ba09fc136882e811b)) (q (ReplayFast.packedGroup 6 0x5ce21080ca82cb108c065415d8792032a0aac4a30195052e20780ca82931044065412b8826032a092c4090195045e20280ca8227100c06541118802032a085c5fd0195041e2fa80ca820717c40654101878e032a07cc5f7019503d620b80ca81e7103406540e58836032a06fc4150195031629180ca817b0f8c06540bb87c2032a053c01117b9029601681548047008c0de401b803608c204ac3e507ad006e4f2802d1096266c04a8a6f00363b0c582401b86f204bc28c92850036027e3718058812b025404bc02d105902564f2884b26de266a048c02d00b1023e3e3833503ea2b2a040c1431f4d01fe27c931880f3032c256802880e712ac0654059804600a2020c02d122500fe016827100f2010401680730412438401f85b102623d5429181a7006e0164040807f1efa15d43838023029102068708f550a4616c414d81a7005a1da412082e280ff01e414b8f55080201e4020802d00e608242d88f67034e12bc34889710aea05243834059807e0104870813100e63d54291803709fe14e42148705072212bc02c4079806e16c48708f55007e01cc02081311ece07fc1078079005a099497990190a9e0824291829b034e090401180a3031e142c37a883a80f300b410481a711721b6c2b1876880af15541ca8ac3137e0dfc5474041806e069c7aa805700fe3d9c2fe82030bea00b487086cb090216c41fe8a310ed2099403c808105360e4476a81e30c360a7c8708f550a46100c14d83910a160994047803f034e0a5c19591e302360c2c0128041259203cc0148cbd0122064417c8cd719660d4c65740919876039471b40818b6228c413281a707fa0a6c1c88ed5007e069c321850921c23d54291861b1d520a843f086f480ff015c2d88f55034e00b47b385f50aea09c4383407d8cf219ac6ff40578b6243840d3802d00ae1da403c803706263d9a02bc1a721c200fc7aa852300f20a6c01b802d00ae3d9c36586f9045601f47be84290cea141c27f82651daa405c03f811b0fc2073c014802d05de1dcc14a87bf01e901fe27f861a80fb00dc03c80571ece43840d3803f1eaa01cc14d840100fa069c2b18523005a0a5c25780a30ea606f203ec22b0b9e19d428085090df210ec63481d5065a24fa03cc03f0b622fd4016815680e700b4135803721c23d5429181a7005a01cc0b487bb00ef04e40604073806e00fc14d90e11eaa16c42e581ff21f61b9c8bd852312be069c016826500e606540c480f3005a01dc14b884b0ed20c3445d83e10b923eba03bc6cb233a48842da8bdd002e1be41258f8506d101ce016826502ba172c0ff90fb0dce45ec365852312be069c96480730ed2069c01682650d96148c3f08195064a0bbc36e82971f7608340a540738a4600b47be8109032a0c9417792af052e4674348814a80e30e445f24037806e01c48708f550102172a038c03702c200dc01c90c7082201f40c48029032a012c1ca848f220901be0b1848f14d5012e0388cd4808b0b643578805004100de022803900960f542d683cf080a105400c8037005a028c0378077004a00b438385390a7a3bfc2b98ca102320bbc7a0806b065a055c42c406f808a00e402583d50b5a01cc77f8573006e413c00b81c8809700dc8f7803900e601bc2d6907309a6101403c904f0566005c0258cc71e163e1437982e707b9012e00b86cb098200b42a7804b00fe3c2c7c286db06521d3a03fc2b3198d01e601680a3003201dc012805900f2046c2c2811680f3130401681190a1601fc7d383f718d23e6403c407f8d96130401682ef00d60cb403cc157044901be0398045006e1c1c77f8f4b00de42e2039c02d004501be00b891c80d70c6c57e4045a00610142088039093e00dc02286ff268a1bfc84e802d0c7a006433a852309820acc104807f109e06f2022c557008a01fc1594045803200b4104858900b23dbc0518584806f00b41388f550b6200e40228df71eaa101401c85b1240e438414d81a723de00b402b8f6700ee00dc37986f9213a06f40a480c111ce14d201bc0590d961d1c0168265034e1c1476a806b031e00dc150861b100e198c1fe406b8a46069c0de81490ea60a5c82f86ae80b3154c2a781bc80af43ec870404580fe2fd2016c02d00ae0114477402d80b200b401080571252016401683b880b3015c0228a55008a015c01a8dad005a01bc4548057805a015c035807300f202442c0859f0b52158c02c409180d600b4010809500f2207c37c89e100e6153c02b8045110a00f48ec9027171608fc10b8c1b00b23e54777407980d600b40b2806b005a23fc02b807880e701ac02b802d00e62e24469816500f31bcc38185a70b0101ce02b829680d701ac8bd90ab005a065c0028307031901ae04a868922f6091202bc02d00ae01ac38286f10de619bc227406b80d600141b78371019901ae0358057126501ae02b8045005a207c4f08b5b0df2064c45f802d00ae258400280bb01be032c3858021103e1be45ad89e1008a090c60d84a307be3c0c95181bc80d317cc2da4057a2f618fc02b80990e1640642a7804514d2203442186cf03bd015e002837122f6011401681250d2e1a7402b8173110a00f402c4057805211240dc842523964a5a022c04522f601a4022802d0b3e015c25c4069808a04240808069077e4a5c01e85a90c5a0f3427f83df07c2006429185751daa) (q (ReplayFast.packedGroup 6 0xfc08d814901e604440a58b1310da0c8c0f1834283d70c8c1a141e98b3607565cd8b4303ea2c420bdcbd9169e0c145df415b9de605ea08dc11b00b1050653581630a8a15743e987af03aa286a08dc10f023608140f4814120aa047c320815b03d603647e784f3219648020f5c4d9037907a6101811b823605062d6811f807a0f4208dcaed021f00f40c840d38282046c779838711cd026e23081fc81330374087408b8aa60b42029c02d004e09ac179403b8d52006a013cc2d004e0b64626803b188e07a4625866d05aa006a01dc02705b23134616867300360b8c048887b00760084029828b22d9014e01d8021012221ec145805300762ffc6168c4b004e0b646268673003602441118c1101a611e420e809905c1014e01d8021185a3104048887b071e0a3c621403b804e0b646268c4b0c1630b462082590ce6024443d803b04ca307c0298c110b7e022c33e8d830fde1e3432784790ad1022e01385a51a35014e1328c1f0b4a00ec0498c410b8e014c14a811f045e310a013cc2d0122022c623887b004e0ab443684e904e20a640cd4027811607ac6168091188e21ec6248c4103d2312c0cd8229004e310412c8265183e026c14c8c108453096401e8229045a06d41e841eb988e312462283ef03d507a662082db03d209c2045cc2d01220bcc04582e500360ad4138408b85e6312404582e7185a078c625867700361634620825918a21a4462685b705fa1fe43f987e90bce3d9c62283b304ca3d8460f8c4f03461b1217ecc4b185a19dc00d8c510d22313430585b7012216346208259040a112c978864e85cf158c628408b985a3124625867700360bcc04582e70d223142045cc4b185a024433b801b18a21a44626858d188209641328c1f01161f9c3fd92331dea112c10242f398820b6e16d8bfe85cf30b46248c4b0cee3ba400d42e58d3a31420f4cc41185a07a412c803b132e312a171c69718a10b6e1818bf085b30b6434684e118a10b666168c4705b2006c33c8c4b18a21bfc1718c2d05b645ec17242db989e0b6c62042e5989619e416c801a85c7313c620877505b70c145ff42d98d16314216ac6a318a10b4e039801a85a3153c0de42cb809a020a164c057058f04cc49b429b8ba615e2099c29b02650b16242849914c50ac642d80568547006c45e849906d60c7214dc8af06a20d3c6dd426d9cf639d43348e7c84cf399c1a88dc284a7094c02b4263803622f424282c4805f00bc02b4193896214840c9407d9cee01f46898df884bf331c1358cbc80d31b3403481c284bb0564292819281d31c2c074425b8242013c1258e5e84af12c4155821084ab026400d4253870e242a128c23900ad085e1488020827b04f410b41a5834a015a03ac18f13b6031c03a4077827a01da127c4370ce9093605d80ca849300f43014245915a1504281854f02d206f2121c8bb0d5a006a11fc48b092a0c72119c37306a208c63b98056845f0d4402b42298cf2122c24a847f0036283c04c8a0c8137183404d413f806a04fc2c28083014107962b9856f03c9066e28f81778d5e006a099c36300ad033626080c502aa0aac285809f01f21d3202bc057019903a603984a8813f05cc01b80ca80af027c544819b029a063c02b409f833600b4547809f137e062c2aa813314b214641ca8f29091e1f743a080e90336146479487dd0f3205dc0cd818b00c627bc032805d0a323ca43ee87410fa2406c2478555026629640a38373030e02b407582a9071e0af400d80e70216133c0e78a81001608a20bbc19b0316018c4f7806500ba154c2aa813314b2225c1cb8d3b0552006c08584cf07124d6442182650c75027e28c8555025e05fc40e8177072e027c7cf4229987e3624324810b0d5900e601c8190810f0134043419b92f6066c0ca8a88844b00dc954419b833625ea0cec19d0035066e0c4819b137d008e0168022834f069c3668708843b149409f895f02d213642e580f7019d086632f801a842f02f42854133812204cc5478a890dae3ea4542413382662a24185818909b24aa436188e7042e26f428b931310323f2c27189b8842f0c2c1bc803f04960322099ca8912f604cc0fc8a8f1dce03145448a8f1fd21f542718a7e8427004400d420f8f2a1cf4077420d85b2006a004c447088616541d9800884170aac236401b8462083c580884b1336146400d8a6f04160b94546401b8036069410b8213005a006c1078b01041a133c0ab8af5052e120c0fe8e24842f084c00d904d099e02b4425899b041a083c58081fd01e225dc56d8a110906018c79642138036083c14b83890036083411882a9041e001c1b58a7d099e22f40fe82008423032c9628164841f063c00d420d8316006a105c1a50035081e155846881bb03743d9408781ba021a102c0dd1565080e06e84bc8107037404141ff81ba36b20fec0dd096d036e06e80da838b03740e241bd81ba06f2014c2c9005104260848028821f043c0144199833200a2050c0a10051062e0c5802883ef00b423a409b8cee026a0f9c1ab100907c6487855683d3259c002400183d200020efc02d04c507562a28a50839300b439141c3805a1da20b3c16704c90706016883c837700b444041af805a216a0d3c02d090106960168830832f00b477d40e7805a039a043c3eb010d064e1f583d283230fac1e7418d87d6181a065c4290195) (ReplayFast.packedGroup 6 0x10ac176824880b70dcc082842b015501562d485a3033500be0068563005d010e1428216805f0154017811b001a01cc00d814b02220524079803f00b6010c03c809b011e09f413a81b30a9e0ea40358132813701e4140808e80f3006c45d8021051a1f8a021c055005e046c00680730036052c0a4803f008622ec0108239051a089c04d4043805e01540ab811b001a01cc0a5804300360acc136404382ae0aa408d800d031e01e40d084710c920a1413d804310a60b74437404382360444079800d0a9e068402d880700e624447a0824112223d0478b857b013a2c940218056813b04641b182c880b7027408d800d098e13f402a80730036052c0888149007e063c06983b7117600840608293051a016a069c53d0982015408d800d00e6006c0a5814902ae03fc01e80a3264609842bb8a2305060a1c06940ff8a7a09f413a828101a713b41b38104813b015429e811b001a01cc00d80790296052401f82bb03aa027413e8275050213b41b3810d045e06ca04ec11b007e05240a5808e8137015c15981cb058102361338e5c80ab046c006808d0342153c0798054811b130494b406b80d6082202ad29706721bf47e7404385ea0b1a017c195001900ae03b9066801b0034134802b007e00bc992811b02960034021829302920a2c113823903d2016402a81890566155a02ac24308e20a5c082815514d60e4c3e889ab0252286a021c11b029200fc017814b00864cd4006823b035600f401284c7001a00fc017811b0292052c021822705122cc49ac802b047208ec0d5811101e60f543a885ad009e05ec2b986dd0a1601dc01140438056016401e804303fa015434890fc80ab003401f802b023608e401e83d50b5a4a5411d81ab0222052407980550512288c046809b0a721c1a04dc31f06520b5a046c24b0aae062423d875280ab00fc017802b007a0f542d682a5194207942ab404382360554015803d07aa0a5c679402f84c20032015c00d04c2046c0a5803f029201640f4800d047608e4080815d005609a4121829702360574080800d03d201640a58111029203cc01f8155047608e40158011047a06ac134802f00aa0a2c11380430ba6140436d913d068607c202ac02f002209a404e84c1047a06ac02a83fd166202342e985010a81023604e84c1047608f40d582890ea206f412280cf1f9d01560d5857b008719d4383402f802209a4121823d03560154017828900850156008823d03560a2c021c227008615ec2ba404387fa174c36d86f9083d00be29c8011098208ec11e81ab0ea20a9437783fd1f3201dc0de402b835609ec146829105261874113875100561a4432c810517b607b4849402b83fa198c0a2400d801a00fc02c802f03fa198c330811b01e600ac00c86751f9d00be0088042805700fc02c800d00aa00bc08d814b029201fc0088281050a023414b8d9900563ac464d8c630c663552046c03f04de01fe94b802080ab026c07f80438d0e0082006c02f03d2016423883bb001a0aa40ab8011008602b40f5805501d61cec39e87af0fae0e4c50789a5143a3ccc2a38fac80ab0164006801103fa010c06b81eb0236044442b8157029203cc260815d003200940de80771c3222940b4831b0685010e00c811b02220164006801103fa11bc29f8157029605240798043054e0154991826f00fe4b34461832502d20c541a1407f803606f48268297024209b202ac11b02220164006801103fa015423740438236044402c800d002207f4237804300ab16a42d690ca8087046c0888059001a00440fe846f0a7e09f403f8a090aa203cc991815d008609640de404389b2230c7cc850b0d6e0ff2006c00d1fea0a8401f803d00424a5c2d480f70236052c0a480f30146010c99a81d3004a0ff47e786bb1c320f9a021c03f004216a4829803f0146008431280f703d211c41dd80430aa615440a04043a52e130401e8059023603cc37e867503b63e645ce80d30c6a06f2006c019007e046c079814901ee008494b814b005e010c14a8227001a3f3c03b80cf02d1010e0108fcf0dfe1b7a017c03f023603cc02a802f00424a5c0d88fce805f00440ab81e906e601643b9802f03d60412017c3730086016400881fd0036055c15482a700fe06a4017404380aa0dcc01f81e900b2010c0108687252e02340fe8007098215442af405586e600fc02c820300aa00842d4868714664a5c04681fd1f0602540a2c5510aea424a02ac20306e607a4021c157050e00643b981051de6061c0a280c0805734546158de7190e35ec015804300a9080e11982030032016400881fd0036055c1548373021a00be01e825900b207a408d811110ae00f42a8814901e611c40de80770a1605a41148101005e02b406b80eb127e1cf418d87d713da0e4c1a58379134900be2a88373054e11bc191853f13da02ac017422983d2016408d811101e608a48294259802207ac1ab42298d8615440de80770a161b44535816319f60b0c0bf89a8840700fc08d80f300424a5c7e786ff1a2a0c0c65d41f593da20d416041e9807e046c0a5814903d21f8c04786a9052d07ae06c81fc83d306a40f4827f04fa07ac779849d018107ae0fa81e9023603cc0a4811100b20a0413f80110352078c0fe855108de14fc01e81bd0c6a07ac0b441f583d20164140827f002201fc0fe41e98236052c0a4803f03d2)))) (q (q (ReplayFast.packedGroup 6 0x125c089802f0a7e119c1314001804a004414b8025008e09e4141804d0022055c017803f17c62f946b38e971b3a3b1475781331bc63b4c3bb80011d7e39c479d83051d8d01560b0804a808f00dc023804d007a0094008815700fa01ac02a82a700e2154c2d1802f0306180414b8be31dc101c601481bd003200440178071258a1304008815700ee136477087f680fb00941378047009a0094008801b02ae00a4017803f017201f403f84850932285a03fc025005e004400d8047052e10c203ec03d005e01f2023c03d005e011c03ec46d041613cc0c883d100e716b47e74047831e0134012804704c20a9a023c02504ee01ac0268157005e00fc039807d1ac631f467c8d0d0b7e011c7c587770e3a0734185808f1a7101f6035854f009a00f4012801102ae00bc03e85a30c02063408981930b8603d479681e716d2361c18f8faf024101f601f802f009a01ac01b8c6680e700940ab8a1b004a00a40ab837300d6004400d82a913562604059873880d70094008801b005200bc24b8491090a082c56f405584c20092026c055004a09fc0178011003600a4026849704160654131405580d6015402b802504fe00bc008801b0052013424b820b04fa00f40ab807304c6006c3008497090a124416584b1005e032c283818706822afc4c5407380aa015c012827f005e004400d8029009a125c1058485092216a42d18d3f06d60d02035c05500ae009413f802f0022006c014804d092e082c13a827d007a055c15481db00d60b2c03984b1052e0484046406b80d604ec0c3406b803612642428195059e275c09b82c4809b009413a827d035200f4008801b02ae00a4017826f00d64a24026808702b203d408b807d00ae21ac1b183670a7a01fc92c813f1f0d01fe94481a900ee3e62035c02504de09d413e80110036055c017805500ae01f42d185c706aa00bc0128011003609f413a826f00aa015c03e827f02ae01ac300407d9a7e0fb41a88ddf1bba19a46f0406b83b601cc27b8159030e096a02ac02504ea09f43b9404f807e05e46774025807a00bc035819b009e01f404d85d10c5a00fc027806b00fa026c0ed807f03ba078c0178055004a037c12e808880ff078c1a18bb8804b00bc0358055009e078c03e857b007e026c0ed807f0b9e07742e8857f0a16027401280a10fd6020a04ec139023207bc663407f807e131c26084cd00fd026e01f80370fc5023e0ca812080fb00bc035804f03c6015401f80f700fa49343f184c9011e026c090825d02be027400c84fa813b142c1e88116813700fc03e802f00aa03dc2bc84c5007e01ac02784c90fc64934017819b00aa4a5c13483d1053e031408b831e811f01541a183210db227041fe407d805e01ac0cd804f03c6015401f80f703520ff403e85050db24964316407d807e00bc027806b00fa023c00d805501ee06a41fe84c50336078c04d819319c6030c2ba86ff006e1b0418b886c8137060400d408f8036153c0c0407d805e01f4035c04f03c600bc02a803f01ee00f48f783d507a21304095811300d6023c0d483fd01360274281858709be2eec11d926b004102760d484c103c63e447a08b1505660d0c18b80cf0d81026e36a86bd0d6e0d0c16b408f83c6044c095803f01ee2d8c60e8b49076e00841fe85750476023c28586b70e0d023e5b185090b0a023c09e80fc811f078c09080bf00a501ae01e802f00aa0f448f7806b009e00fc2e38103052e3072035c06b005e0154047811f0205023e01f804f00d647bc2e3801b03c606540cc82bb0566162a037c103003501ae02781e3005e015400c81c90c01013e027806b053e00bc0378269033501f6073819a80df00fc07b802f00aa01ac4e08edb023e414c0378079820e19d2037c02f00aa414c01f80f700d6270476d811f23de013c14f826900de0ff42e181030036226c4e0807905de227c10e82b280f30a7403e406f8d6e1aec14e8cc680d7013c0178055007e03dc0358553014601bc260803d023e03140c28ff50542082c3218269183604b40cd406b80d601be0178055264501ae01b804f005e015401f806b00b2047c03c806f03360edc010811300ee00ac14792cd055e0c92037c195077618940b18a6b00de0cc43d884e280f300bc02a811f20a60164260803f01ee06f4045909d00f21bfc0104079851e082c37c8c1a80d713040178055007e03dc1138223023e03140838113021600640e186750722136418f820880b704648c18a2e809f00dc01f802f007a013c144807f00aa0f4406280f700b6028c829806b00e7171c126406b898206a41fe806b145e1adc0ec887119c501ae0d480c103c2050c193893e80b70a54017803f007a015414483d1041601fc26081a901ee073c0e983fd023a414c35c8a2f10e21502027c02f00aa00fc02780f720a6016c0e9806a80b700bc02a905307aa130408f80c500b2013c01f80f700b601ae51780c880b717442e785c7049a066c165826924ce1faa027c1a9005e015401f80f706e6013c02d81d307fa06a4051803d20a61d4435d815080b7013c2a98373035200bc02a803f01ee028c24e885b00ae016c03583fd03c213142678c1a80d7076c4f683750581016e2a981a90a7a414c01e811f264a1ae432180c51f320ff2027c04f03b6074c0fa404f86e606a40178055007e03dc1fe805b039e0744027823906c6) (ReplayFast.packedGroup 6 0x534017809100de01c411f801780ca0714796400f81961c1c37886ef005a00bc048820d076e067400780170af202cc069817701ae081405d4017805a06d42d9803726b1003e01680cb041a0edc00687070dde00040a6800f008206d410482d6801f00bc000814d012206f402d81d3019600b410683b701520034650815104ca0a82006c00b0002024400b805d00c60b0400681ad01961c1c37886ef005a08340ce800f045a08ac0da81d70af1005e00681ad005a0074010820d033a448400681ad005a032c05087070dde008412080a9003a014c37885390a7a002c000814d005e02440da80fd0af2005c48b80d301ba06e405d832901ca39bc66a83071ca5008600e80530002053404880cb0e0e1bbc050802d0152020c00b8802803b00040a682b3001f003c01680cb0e0e1bbc0068315062e06b4106819d044e0994068400f805a032c38386ef014602a40178001029a008c0068319062a061c18d8317035a1bc43848091006e0124041819d042a01142d9806b01f60a6a006c0cb0039002e065800b001a003c00ec0a10e0e1bbc028400f80160034000814d005e008c48481a4801b00040a6809100160824065802d198e00fc13280bd1c720dac3dc8e351ca2334c6de8127024618341ac800d078a123c05b400b812600ac0a1800f003a005c0008019005a0534048836b127e0bac01082b3010639740298065001603e4037807d037e010407b8a2e80170004048814d005e0084159802b002e003c041805300ca03341b58e5d0032050c00e893f05d6008c0658003005a002c72a8327065a212419f83a51cb100860158019001e050c00e8017127e0bac0178001029a008c065802d041a00e401081b5039e0e240534039805a08340158019001e050c00e8017127e0bac0488001029a022c0178023019609940f984cf01ee44f401c86f9048619440348b8a807300b4000814d00560074007802f004607cc0088265041a00640a18017127e0bac065819d0b6603d49ac80410132049485d402b805a02a4000801901220534017851d037900360178a6c800b327474b81850401000600282b9000206240068001034a2674015835b12e900ae0068091131a138c3ee87990fa61ebc3e8901b133a00040d2802d091e1514267904d132202b42178c3f0c5236241b5844709ce04141ed400d805e2664002c189000300e403a808500020dac05c803a8003000403a80050056003201dc02f012d0036048839509c61f743cc8105091e032c001802d005e39747e08e5306e601c4035803b001a2c3c72c8e51109201ee1de89de805700b400c82250055001600089e7003203240b080b9255200bc002800d007e149489c84d90002024403a835b13aa26dc247807b065e091c5e280db017e1884109845e8193000406489de812f025c07940c98002024403a850d1dbe49ec3ea82b70fbe279c3649313136e0cf44d54001803200bc01680c92552136429291390d9602cc00040b9a55200fc05c40c980ea14c4064838d012f02e47a38096819300bc1c680f2810b00bc882407f86e6023a03ac02f07f500e604881bd005f15540c78195158602440178075195a03a2017c18f13aa03a4017818f00ea024423c806500fe427463689df007211ca03ac18f04aa15540428075139d021612a8af704aa15540638ade805f06540c782550aaa00bc04280c9131e2572064c02f031e09544ed80c92012041a042c02f04aa2b7a017c18f021627540858195031e258c169809100ca041c238810d0a4202143c992ed005e135a086c10b05a6063c048814f13bd042e169855501220e540638cad032a2672083c2d3032a063c12a8091020e0cec1a08cad057d041e12a81070aaa063c16f80c705ed041e0c7809105a6041c6468272820f0b4c0ca818f0aaa1ef43a0810b020e0eb2085c18f04e5041e048806521bd04168e3809082070a1c00840cd80c6014a00dc0cd003501a6034801a80eb01d400d40ff8cce07f207ec34d0e89015e5238056808b011400d40f981f2006a07ac39f003503a6074801a81e707dc02b400b8016006a073c34d02cd037e0ef805681b70d3419b40d792e2006a069c65b00350206040805681a318ec00d40cf91ba015a065c0e70035032602b81970035030e1c08056817f0d3462940bd97ee015a05cc0570382006a053c0a7003502ce32c801a8157199c7c940a19dfe015a04ed2af00ad026e32b801a812f06ec02b4093812e015a047c0ab00ad02368288056811306bc02b40878de6015a03fc70b003501f6352801a80e31a8c00d406b8d22006a02dc65d003501461a682ee809b199c14b40478706015a01ec38700ad00a61c28056804b12c40b24011800200f400883d1032216b457640118002153c0128047007a00440ab8029005e12c40268195031e0bec03580cb0422130402d85a300a23b84300406b817a016e04980da809b0094023802f0556119c00084b1086e14ec06b803d02ae00a40ca80830196095c2d18001032a011c2a78025007a00440ab82a915da4c1406882b300b6097a000c025009a004400d8157005200bc01f80010922126403585a90b46283c01b80b880d700bc0128011003600a40008497007a01ac13183d50556031404f406b80d60094023828301560004008802900e2071c012407180ae0a8c003406b804a004400d80290002)) (q (ReplayFast.packedGroup 6 0x11c400880130006275c00d8af0800f01ac0034005829a00060138001004a258a000c18f031600140158001004a25d2002c18b0002009400f89728003063c267800f000a051c0c580010712062c0058e97002a38940c382791b8900160c5800b02fa00740468029000202b406f8004804b009c0c4819513c600cc0498091031200944f3403381220624016802b136a111401a87dd0f32005401280490019009e019803b00721f743cc8091002a009c006403b8066440a01bc1a1000500ce0ca855502ea2b0a018c00b002a00be03592e0803f013400f402b80c6007a002c005003d00260048394804f05fc00f402580b6007a011cab5072900861bf83948037031c1ca40199ffa007a00bc44707290056017801e8027008c1ca401180420e52006c397003d000e1ca801f0122005c001800d037a00b405482ab003600bc03485d50022082c10380270c9214fc21b80151012055c39f80ef00ba009401b8031002500460018091001a005c0de8069003e0e5400180910036003400b81bd005e175405680eb0e82202c00a8649005a0aac00c8011004900661ca801f003600bc0788221043e37e200bc0d9002e00b405440178122000c103843903fe063c007801f072a006c0178e2519de09ac0bc400d8122000c1558159001a05940b987b5072a006c02a400d80060564155800d1db6027a006c02d0006040426c84c102b20aac2a8809f003201dc8c1812d049e424a001c395012200340c481950036000c00b92a9001e013a00bc395005a006c087802b06e6007c1ca801b005e00cc1de80511c2a055c00b89a480670e5400f801b005e41744ee402b805a0ac400f839506d601ec742400d872a007c0018091006600b400d802f007a00340154033872a007c01d802d003600bc019800d012500ee1ca801f005a006c01782091bf200ec623804100ce055c4ab403b872a007c00d8209005e37e40168157038900ce1ca801b038a3cb44d9806512ad00ae1ca801b038a25b4796402781c6232c01d90ca8007000c0484013876e01e438340038056000c009802d04d5004e00f8395003600bc7038e1f1982009c01f80a9060e37e471181310f4e004a015d17b000700ac016826f072a007c00d802b005a000c0088103008600cc29f808f06ee0dac73f4033840e11a408f810f09e601ca015c395003e006c017802a8063007c1ca85a9003600bc82986ff1c49000e1ca801f003600bc001802b9a3e381c1818cc0800700b4022826f072a007c00d802d005e00c47428d47192a000c1d9819f006602c4057802b04c2337c6e482350eee1c6c1848115026a091c74a8f850eae024a018c395003600c46ab839500360c0c6744031872a006c0358071016202bc0188d61060633aa018c02d04a20e5401683b30036012c1238031033e00cc182830319da32dc35d879b01861ddc30b82f080630e5400d824700960ecc0298d0d19521ddc0d18031060e1c6c6b2811500d901c663e830318ed01ae1b5801e808b007c1ca801b015a00bc022837702de3cca029c395003622c4130879b1a1901161418088807b033c06c853f011a00f40ad82528073014c1ca401f846e00e405a801e8073007c0ba83ae803f08dc0388273072a062c00d806b0436007c00785450ab206243ea82b90072011426080c514723fa41a381471f9a069c0524045872a086c0c581890572006c84282cc80730e543d48065008a00e416640718aaa063c1d7406b80d6063c0358555075d01ae048839507f6000400d806b0312003c1048e7080d70ba41ca802307f6003c0c5802d00023a5c1c481a500d63712037c1a5037901ae677826502f10126043807e806f068412b4017802e019c28783bd08a200dc02483090f5a1dc40fd406989620684155809e809b018c0d2837500d201340c7878f0f0e06248bb899880d3063c5814063872a014c3ee8799005e0e5c016837306ea0ac200ec02d011a035400e400181fe000202dc1710001014e3af800080a3150c000404d861e0002024c3ff0001011622b800080832a54000403b8156000201cc511000100de7da8000806b4564000402f857a0002015c6270001009e3158000804711dc0004021891a000200dc4910001005e2f18000802b19fc000400f809a0002006c15706d6381a005c0e100030244000814d005e06f400a8001001a1b0c7d8800d001600bc0488019002e006c238823f03720314155809b0d96003c04f401b8016006c1a2401d8102030200dc019002e006c0058236803700542a28091000241dc3ea87df0fa61ebc2a9800d0d86002c220881106c207e40a380c50036135c85282e8802f002c1664015805e002c10d400f81f201bc1fe400d801e032c38386ef0e12002c017809104260edc00a8041001a03e4038823f002d003600780cb0e120074035800b005e024410c81b9001a00040a682b319aa38dc17c8e52802f00040a68017012100760658213076e1c1c3778015008200b400885b3001e00040a6802d0196084c1db87070dde005402082b3036e0284048801d00c6009c0118082803b002c1604015801e002c0008091002a018c16040158196432c007821300b61c2400e8177004200b4008800d014200040a68091002a00d40418ca10047039c9314015817600544f4812100a500860178001029a0244102809501b2008a00ec00b0002) (q (ReplayFast.packedGroup 3 0x11c4db4009800e0004002800306e60054005812f0042003400c800f0f1e1e44107852f0a6605ac0b6862502521ebc2f7806500be018405080370d8623140118008801f000409780150016003400c87910a5e14cc3d78016800b001c007800b000a004a007c031000d000e0168007001e00540058011010e08c41348261013a158c0018b9700ae1502008c007002a002c008802e800b001401680ec8023001401680ed0022001c005801380d64b62008c02d000e0054005823104d2098404e85631bf1003e2a78007800a001c104800f1cba01ac0098011021239c2009c00500dd00460c58010800f024c00780068023) (ReplayFast.packedGroup 0 0x7031e00b402c800913ce000400a800500060dcc006800902a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33226 : (runProg 6 (evenMask 217) (s33226,get4 s33226 0) p33226).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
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
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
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
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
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
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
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
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h63 h64 h70 h78 h80 h87 h90 h94 h102 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u77 := (R u80 (R u78 (R u70 Z699 70) 78) 80)
  have u74 := (R u80 (R u78 (R u70 Z708 70) 78) 80)
  have u110 := (R u80 (R u78 (R u70 Z712 70) 78) 80)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s33226 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3825,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1018,(R Z5382 u102 102),Z1018,Z1018⟩,⟨Z1864,(R Z6784 u94 94),Z1864,Z1864⟩,⟨(R Z2676 u124 124),(R (R Z7651 u28 28) u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z187,Z4492,Z187,Z187⟩,⟨(R u87 Z1181 87),(R (R Z5737 u63 63) u127 127),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2057,(R Z7081 u64 64),Z2057,Z2057⟩,⟨(R Z2866 u64 64),(R Z7772 u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u80 (R u70 Z390 70) 80),Z4794,(R u80 (R u70 Z390 70) 80),(R u80 (R u70 Z390 70) 80)⟩,⟨(R u26 Z1317 26),(R (R Z5865 u63 63) u127 127),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2236 107),(R Z7410 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u126 (R Z3205 u110 110) 126)⟩,⟨⟨Z750,(R Z5018 u124 124),Z750,Z750⟩,⟨(R u87 Z1603 87),Z6428,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u113 Z2515 113),Z7507,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3870,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1035,(R (R Z5407 u63 63) u127 127),Z1035,Z1035⟩,⟨Z1884,(R Z6809 u94 94),Z1884,Z1884⟩,⟨(R u113 Z2726 113),Z7675,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u70 Z276 70),Z4564,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u87 Z1197 87),(R Z5764 u102 102),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2080,(R Z7191 u74 74),Z2080,Z2080⟩,⟨Z2882,(R Z7792 u94 94),Z2882,Z2882⟩⟩,⟨⟨(R u26 Z469 26),Z4859,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1393,(R Z6028 u64 64),Z1393,Z1393⟩,⟨(R u107 Z2269 107),Z7429,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3325⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5199,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u80 Z1659 80),Z6480,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u113 Z2550 113),Z7558,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3635⟩⟩,⟨⟨⟨Z88,(R (R Z4046 u63 63) u127 127),Z88,Z88⟩,⟨(R u87 Z1082 87),(R Z5483 u102 102),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1964,(R (R Z6839 u28 28) u94 94),Z1964,Z1964⟩,⟨Z2773,(R Z7699 u94 94),Z2773,Z2773⟩⟩,⟨⟨(R Z326 u23 23),(R (R (R Z4648 u63 63) u102 102) u127 127),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R Z1223 u23 23),(R Z5791 u102 102),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7232 u74 74),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2942,Z7837,Z2942,Z2942⟩⟩,⟨⟨(R u107 Z551 107),(R Z4879 u102 102),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1460 u90 90),Z6300,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R Z7452 u28 28) u64 64),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,Z3399⟩,⟨⟨(R Z934 u90 90),Z5268,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1754,(R Z6574 u94 94),Z1754,Z1754⟩,⟨(R u113 Z2602 113),(R Z7593 u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3694⟩⟩,⟨⟨⟨Z152,Z4240,Z152,Z152⟩,⟨(R u70 Z1124 70),(R (R (R Z5686 u63 63) u102 102) u127 127),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2032,Z6857,Z2032,Z2032⟩,⟨(R u87 Z2829 87),(R Z7743 u28 28),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z360,(R Z4748 u124 124),Z360,Z360⟩,⟨Z1253,(R (R (R Z5827 u63 63) u102 102) u127 127),Z1253,Z1253⟩,⟨(R u43 Z2214 43),(R (R Z7261 u74 74) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R u80 Z608 80),Z4932,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1510,Z6350,Z1510,Z1510⟩,⟨(R u80 Z2480 80),Z7475,(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3495⟩,⟨⟨Z986,(R Z5304 u124 124),Z986,Z986⟩,⟨(R u107 Z1818 107),Z6658,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2646,Z7620,Z2646,Z2646⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3831,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R Z5387 u124 124),Z1023,Z1023⟩,⟨Z1870,Z6789,Z1870,Z1870⟩,⟨(R Z2680 u124 124),(R Z7655 u94 94),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z191,(R (R Z4512 u63 63) u127 127),Z191,Z191⟩,⟨(R u87 Z1185 87),(R (R Z5746 u63 63) u127 127),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2061,(R Z7108 u28 28),Z2061,Z2061⟩,⟨Z2870,(R Z7778 u94 94),Z2870,Z2870⟩⟩,⟨⟨(R u80 (R u70 Z394 70) 80),Z4804,(R u80 (R u70 Z394 70) 80),(R u80 (R u70 Z394 70) 80)⟩,⟨(R u26 Z1327 26),Z5970,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2240 107),(R Z7414 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨(R u80 (R u78 Z804 78) 80),(R (R Z5028 u63 63) u127 127),(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨(R u87 Z1615 87),Z6442,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2521 113),(R Z7526 u28 28),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3976,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1039,(R Z5412 u124 124),Z1039,Z1039⟩,⟨Z1888,Z6814,Z1888,Z1888⟩,⟨Z2746,Z7679,Z2746,Z2746⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R Z4592 u102 102),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1201,(R Z5771 u124 124),Z1201,Z1201⟩,⟨Z2085,(R Z7196 u74 74),Z2085,Z2085⟩,⟨Z2886,Z7803,Z2886,Z2886⟩⟩,⟨⟨(R u26 Z479 26),Z4864,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1398,(R Z6136 u94 94),Z1398,Z1398⟩,⟨(R u107 Z2277 107),(R Z7434 u28 28),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3351⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5205 u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1669,(R Z6498 u94 94),Z1669,Z1669⟩,⟨(R u113 Z2554 113),(R Z7568 u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4092 u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1096,Z5490,Z1096,Z1096⟩,⟨(R Z1969 u6 6),(R Z6843 u28 28),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2787,Z7708,Z2787,Z2787⟩⟩,⟨⟨Z333,(R (R Z4692 u63 63) u127 127),Z333,Z333⟩,⟨(R u87 Z1230 87),Z5797,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2155,(R (R Z7239 u74 74) u94 94),Z2155,Z2155⟩,⟨(R u26 Z2962 26),Z7843,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4888 u63 63) u127 127),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1464 u124 124),(R Z6312 u28 28),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7456 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3434⟩,⟨⟨(R Z959 u23 23),(R (R Z5276 u63 63) u127 127),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1772,(R Z6586 u94 94),Z1772,Z1772⟩,⟨(R u113 Z2612 113),(R Z7599 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3719⟩⟩,⟨⟨⟨Z161,Z4268,Z161,Z161⟩,⟨(R u70 Z1131 70),(R (R Z5697 u63 63) u127 127),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2044,Z6870,Z2044,Z2044⟩,⟨Z2841,(R Z7754 u28 28),Z2841,Z2841⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z4775,(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨Z1293,(R (R (R Z5834 u63 63) u102 102) u127 127),Z1293,Z1293⟩,⟨(R u43 Z2223 43),(R Z7272 u74 74),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R Z615 u74 74),Z4946,(R Z615 u74 74),(R Z615 u74 74)⟩,⟨(R (R Z1517 u77 77) u94 94),Z6378,(R (R Z1517 u77 77) u94 94),(R (R Z1517 u77 77) u94 94)⟩,⟨(R u49 Z2491 49),Z7479,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3501⟩,⟨⟨Z993,(R (R Z5326 u63 63) u127 127),Z993,Z993⟩,⟨Z1833,Z6694,Z1833,Z1833⟩,⟨Z2651,Z7627,Z2651,Z2651⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3859,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1027,(R Z5393 u102 102),Z1027,Z1027⟩,⟨Z1876,(R Z6796 u28 28),Z1876,Z1876⟩,⟨(R u49 Z2700 49),(R (R Z7659 u64 64) u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u1 Z206 1),Z4538,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1189 87),(R Z5753 u102 102),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2065,(R (R Z7128 u28 28) u94 94),Z2065,Z2065⟩,⟨Z2874,(R Z7783 u94 94),Z2874,Z2874⟩⟩,⟨⟨Z398,Z4809,Z398,Z398⟩,⟨(R Z1384 u28 28),Z5982,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u43 Z2245 43),Z7419,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R u80 (R u78 Z814 78) 80),(R (R Z5041 u63 63) u127 127),(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z6458 u94 94),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u49 Z2525 49),(R Z7534 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4006,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1063 u23 23),(R (R Z5463 u63 63) u127 127),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u45 Z1898 45),Z6822,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2757,(R Z7684 u64 64),Z2757,Z2757⟩⟩,⟨⟨Z305,(R (R Z4620 u63 63) u127 127),Z305,Z305⟩,⟨Z1215,(R (R Z5778 u63 63) u127 127),Z1215,Z1215⟩,⟨(R Z2096 u102 102),(R Z7215 u74 74),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2890,(R Z7814 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u43 Z521 43),Z4869,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1408,(R Z6182 u74 74),Z1408,Z1408⟩,⟨(R u45 Z2306 45),Z7442,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3359⟩,⟨⟨(R u26 Z894 26),Z5252,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1678,(R Z6538 u28 28),Z1678,Z1678⟩,⟨(R u113 Z2558 113),Z7574,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4120 u63 63) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1102,(R (R Z5505 u63 63) u127 127),Z1102,Z1102⟩,⟨Z2017,(R (R Z6847 u28 28) u64 64),Z2017,Z2017⟩,⟨(R (R Z2811 u23 23) u63 63),(R (R Z7734 u28 28) u94 94),(R (R Z2811 u23 23) u63 63),(R (R Z2811 u23 23) u63 63)⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z4708 u63 63) u127 127),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1235 87),Z5807,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2178,(R (R Z7247 u64 64) u74 74),Z2178,Z2178⟩,Z2999⟩,⟨⟨(R Z587 u16 16),(R (R Z4897 u63 63) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1468,Z6326,Z1468,Z1468⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7460 u64 64) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3460⟩,⟨⟨(R u87 Z968 87),(R Z5288 u102 102),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R Z1780 u102 102),(R (R Z6600 u64 64) u94 94),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2617 113),(R Z7603 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3758⟩⟩,⟨⟨⟨Z166,Z4296,Z166,Z166⟩,⟨(R u70 Z1140 70),(R (R (R Z5706 u63 63) u124 124) u127 127),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2049,Z6875,Z2049,Z2049⟩,⟨Z2847,(R (R Z7758 u28 28) u64 64),Z2847,Z2847⟩⟩,⟨⟨(R u70 Z380 70),(R Z4781 u124 124),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R Z1304 u90 90),(R Z5844 u124 124),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2227 107),Z7398,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R u45 Z637 45),(R (R Z4965 u63 63) u127 127),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u26 Z1530 26),Z6404,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u113 Z2507 113),Z7484,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3515⟩,⟨⟨Z1001,Z5373,Z1001,Z1001⟩,⟨Z1850,(R (R Z6754 u28 28) u74 74),Z1850,Z1850⟩,⟨Z2660,(R Z7634 u94 94),Z2660,Z2660⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3863,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1031,Z5399,Z1031,Z1031⟩,⟨Z1880,Z6802,Z1880,Z1880⟩,⟨(R u113 Z2714 113),Z7669,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4551 u63 63) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1193 87),(R Z5758 u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2069,(R (R Z7144 u64 64) u94 94),Z2069,Z2069⟩,⟨Z2878,(R Z7787 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z446 65),Z4844,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1389,(R Z5996 u94 94),Z1389,Z1389⟩,⟨(R u43 Z2249 43),(R Z7425 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3320⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R (R Z5050 u63 63) u127 127),(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z6472,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2530 49),(R Z7545 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4034,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1070 87),Z5476,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u109 Z1931 109),(R Z6828 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u126 Z2762 126),(R Z7693 u28 28),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R Z321 u23 23),(R Z4632 u102 102),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1219,(R Z5783 u124 124),Z1219,Z1219⟩,⟨Z2100,(R Z7223 u74 74),Z2100,Z2100⟩,⟨(R u113 Z2924 113),(R Z7829 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4873 u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1444,(R Z6214 u74 74),Z1444,Z1444⟩,⟨(R u109 Z2320 109),(R Z7447 u28 28),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3392⟩,⟨⟨(R Z930 u90 90),(R Z5260 u102 102),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6552 u28 28),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2577 49),Z7584,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4212,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1110,(R (R Z5662 u63 63) u127 127),Z1110,Z1110⟩,⟨Z2022,(R Z6852 u94 94),Z2022,Z2022⟩,⟨(R u87 Z2817 87),(R (R Z7738 u28 28) u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4720 u63 63) u127 127),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1240,(R Z5818 u102 102),Z1240,Z1240⟩,⟨(R (R Z2204 u74 74) u110 110),(R (R Z7255 u28 28) u74 74),(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,(R u107 Z3041 107)⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4927,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1477,Z6334,Z1477,Z1477⟩,⟨(R Z2457 u16 16),Z7469,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3488⟩,⟨⟨(R u87 Z979 87),Z5294,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u43 Z1789 43),Z6624,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2636,Z7612,Z2636,Z2636⟩,Z3762⟩⟩,⟨⟨⟨Z183,(R (R Z4365 u63 63) u127 127),Z183,Z183⟩,⟨(R u87 Z1177 87),(R Z5725 u102 102),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2053,Z7069,Z2053,Z2053⟩,⟨Z2856,(R Z7764 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R u80 Z384 80),Z4790,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u26 Z1313 26),(R Z5854 u124 124),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u107 Z2232 107),Z7405,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u126 Z3185 126)⟩,⟨⟨(R Z746 u16 16),(R Z5009 u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1578,(R Z6416 u94 94),Z1578,Z1578⟩,⟨(R u113 Z2511 113),(R Z7492 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3524⟩,⟨⟨(R Z1010 u28 28),Z5377,(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1859,Z6779,Z1859,Z1859⟩,⟨Z2667,(R Z7646 u28 28),Z2667,Z2667⟩,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3827,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1019,Z5384,Z1019,Z1019⟩,⟨Z1866,Z6786,Z1866,Z1866⟩,⟨Z2677,(R Z7652 u94 94),Z2677,Z2677⟩⟩,⟨⟨Z188,Z4496,Z188,Z188⟩,⟨(R u87 Z1182 87),Z5738,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2058,(R Z7098 u94 94),Z2058,Z2058⟩,⟨Z2867,(R (R Z7775 u64 64) u94 94),Z2867,Z2867⟩⟩,⟨⟨(R u70 Z391 70),Z4795,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u26 Z1324 26),(R (R (R Z5867 u63 63) u124 124) u127 127),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2237 107),Z7411,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩,⟨⟨(R u80 Z756 80),(R (R Z5020 u63 63) u127 127),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u87 Z1609 87),Z6430,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2517 113),(R Z7511 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1036,Z5408,Z1036,Z1036⟩,⟨Z1885,Z6811,Z1885,Z1885⟩,⟨Z2731,Z7676,Z2731,Z2731⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z4568,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u87 Z1198 87),(R (R Z5765 u102 102) u124 124),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2081,(R (R Z7192 u28 28) u74 74),Z2081,Z2081⟩,⟨Z2883,(R (R Z7793 u64 64) u94 94),Z2883,Z2883⟩⟩,⟨⟨(R u26 Z473 26),(R Z4860 u102 102),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1394,(R Z6102 u74 74),Z1394,Z1394⟩,⟨(R u107 Z2270 107),Z7430,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3327⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5200 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1660,Z6486,Z1660,Z1660⟩,⟨(R u113 Z2551 113),(R Z7560 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4048 u63 63) u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1083 87),(R Z5484 u102 102),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R Z1965 u6 6),(R Z6840 u28 28),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u126 Z2775 126),(R Z7701 u94 94),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u87 Z329 87),Z4656,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1224 u23 23),(R Z5792 u102 102),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7234 u74 74),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2946,(R Z7839 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z554 107),(R (R (R Z4882 u63 63) u102 102) u127 127),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1461 u90 90) u124 124),Z6302,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u45 Z2330 45),(R Z7453 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3417⟩,⟨⟨Z936,(R Z5269 u102 102),Z936,Z936⟩,⟨Z1755,(R Z6578 u94 94),Z1755,Z1755⟩,⟨(R u113 Z2603 113),(R (R Z7596 u28 28) u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3708⟩⟩,⟨⟨⟨Z158,(R Z4244 u124 124),Z158,Z158⟩,⟨Z1125,Z5688,Z1125,Z1125⟩,⟨Z2035,(R Z6862 u64 64),Z2035,Z2035⟩,⟨(R u87 Z2832 87),(R Z7744 u28 28),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z363,(R (R Z4750 u63 63) u127 127),Z363,Z363⟩,⟨Z1254,(R Z5828 u102 102),Z1254,Z1254⟩,⟨(R u43 Z2216 43),(R (R Z7263 u74 74) u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R u80 Z609 80),(R (R Z4936 u63 63) u127 127),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R (R Z1513 u77 77) u94 94),Z6356,(R (R Z1513 u77 77) u94 94),(R (R Z1513 u77 77) u94 94)⟩,⟨(R u80 Z2481 80),Z7476,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3496⟩,⟨⟨Z989,(R (R Z5306 u63 63) u127 127),Z989,Z989⟩,⟨(R u107 Z1819 107),(R Z6670 u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2647,(R Z7622 u64 64),Z2647,Z2647⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3832,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1024,(R (R Z5389 u63 63) u127 127),Z1024,Z1024⟩,⟨Z1873,Z6790,Z1873,Z1873⟩,⟨(R u49 Z2682 49),(R Z7656 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z192,(R Z4524 u102 102),Z192,Z192⟩,⟨(R u87 Z1186 87),(R Z5747 u124 124),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2062,(R Z7109 u94 94),Z2062,Z2062⟩,⟨Z2871,(R Z7779 u94 94),Z2871,Z2871⟩⟩,⟨⟨(R u70 Z395 70),(R Z4805 u102 102),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1360,Z5972,Z1360,Z1360⟩,⟨(R u107 Z2241 107),Z7415,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u80 (R u78 Z805 78) 80),(R Z5029 u102 102),(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨(R Z1621 u127 127),(R Z6446 u64 64),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨Z2522,(R Z7527 u28 28),Z2522,Z2522⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3984,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1040,(R (R Z5414 u63 63) u127 127),Z1040,Z1040⟩,⟨Z1889,(R Z6817 u64 64),Z1889,Z1889⟩,⟨Z2750,(R Z7681 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),Z4596,(R (R u70 Z296 70) u102 102),(R (R u70 Z296 70) u102 102)⟩,⟨Z1212,(R (R Z5773 u63 63) u127 127),Z1212,Z1212⟩,⟨Z2092,(R Z7200 u74 74),Z2092,Z2092⟩,⟨Z2887,Z7804,Z2887,Z2887⟩⟩,⟨⟨(R Z481 u14 14),(R Z4865 u124 124),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1399,Z6162,Z1399,Z1399⟩,⟨(R u45 Z2299 45),(R Z7435 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3352⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5207 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1670 80),Z6526,(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u113 Z2555 113),(R Z7569 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4117 u63 63) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1097,(R (R Z5493 u63 63) u127 127),Z1097,Z1097⟩,⟨Z1996,(R Z6844 u28 28),Z1996,Z1996⟩,⟨(R Z2808 u63 63),(R Z7711 u64 64),(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨(R u87 Z334 87),Z4696,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1231 87),Z5798,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2175,(R Z7240 u74 74),Z2175,Z2175⟩,⟨(R u126 Z2978 126),(R Z7845 u64 64),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z559,(R (R Z4893 u63 63) u127 127),Z559,Z559⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z6314 u94 94),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7457 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3436⟩,⟨⟨Z960,(R Z5277 u102 102),Z960,Z960⟩,⟨Z1777,(R Z6588 u94 94),Z1777,Z1777⟩,⟨(R u113 Z2613 113),(R Z7600 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3733⟩⟩,⟨⟨⟨Z162,Z4270,Z162,Z162⟩,⟨(R u70 Z1133 70),(R Z5699 u124 124),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2046,Z6872,Z2046,Z2046⟩,⟨Z2843,(R Z7755 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),(R Z4776 u102 102),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1296,(R (R (R (R Z5836 u63 63) u102 102) u124 124) u127 127),Z1296,Z1296⟩,⟨(R u43 Z2224 43),(R Z7279 u74 74),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3105⟩,⟨⟨(R u45 Z631 45),(R Z4949 u124 124),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u26 Z1520 26),Z6384,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u49 Z2495 49),Z7480,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3505⟩,⟨⟨Z995,Z5358,Z995,Z995⟩,⟨Z1837,(R Z6708 u64 64),Z1837,Z1837⟩,⟨Z2652,Z7628,Z2652,Z2652⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1028,(R (R Z5394 u102 102) u124 124),Z1028,Z1028⟩,⟨Z1877,(R Z6797 u94 94),Z1877,Z1877⟩,⟨(R u113 Z2708 113),(R Z7666 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4542 u124 124),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u87 Z1190 87),Z5754,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2066,(R Z7131 u28 28),Z2066,Z2066⟩,⟨Z2875,(R Z7784 u94 94),Z2875,Z2875⟩⟩,⟨⟨(R u80 Z399 80),(R (R Z4812 u63 63) u127 127),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R Z1385 u28 28),Z5984,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2246 43),Z7421,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3317⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z5042,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z6460 u94 94),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2526 49),(R Z7535 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4018 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1064 u23 23),(R (R Z5472 u63 63) u127 127),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u45 Z1899 45),Z6823,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R Z2758 u62 62),(R Z7686 u64 64),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z309,(R Z4624 u102 102),Z309,Z309⟩,⟨Z1216,Z5779,Z1216,Z1216⟩,⟨(R Z2097 u102 102),(R (R Z7217 u28 28) u74 74),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2891,Z7819,Z2891,Z2891⟩⟩,⟨⟨(R u43 Z522 43),Z4870,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1410,(R Z6186 u74 74),Z1410,Z1410⟩,⟨(R u45 Z2310 45),(R Z7443 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3384⟩,⟨⟨Z906,Z5253,Z906,Z906⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6540 u28 28),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2574,Z7576,Z2574,Z2574⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4190,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1104,(R (R (R Z5507 u63 63) u124 124) u127 127),Z1104,Z1104⟩,⟨Z2018,(R Z6849 u94 94),Z2018,Z2018⟩,⟨(R (R Z2812 u23 23) u63 63),(R (R Z7735 u28 28) u94 94),(R (R Z2812 u23 23) u63 63),(R (R Z2812 u23 23) u63 63)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4712 u124 124),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1236 87),(R (R Z5810 u63 63) u127 127),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2195,(R (R (R Z7248 u28 28) u74 74) u94 94),Z2195,Z2195⟩,(R u43 Z3002 43)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4900 u63 63) u127 127),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1471,Z6328,Z1471,Z1471⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7464,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3463⟩,⟨⟨(R u87 Z969 87),(R (R Z5289 u102 102) u124 124),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1781,Z6610,Z1781,Z1781⟩,⟨Z2626,(R (R Z7604 u64 64) u94 94),Z2626,Z2626⟩,Z3759⟩⟩,⟨⟨⟨Z167,(R Z4304 u124 124),Z167,Z167⟩,⟨(R Z1143 u94 94),(R Z5714 u124 124),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2050,(R Z6877 u64 64),Z2050,Z2050⟩,⟨Z2850,(R Z7759 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u80 (R u70 Z381 70) 80),(R (R Z4783 u63 63) u127 127),(R u80 (R u70 Z381 70) 80),(R u80 (R u70 Z381 70) 80)⟩,⟨(R Z1305 u90 90),(R (R Z5846 u63 63) u127 127),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u107 Z2228 107),Z7399,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R u45 Z638 45),Z4997,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1572,Z6406,Z1572,Z1572⟩,⟨(R u113 Z2508 113),(R Z7485 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3517⟩,⟨⟨Z1002,(R Z5374 u102 102),Z1002,Z1002⟩,⟨Z1853,(R (R Z6755 u74 74) u94 94),Z1853,Z1853⟩,⟨Z2661,(R Z7642 u64 64),Z2661,Z2661⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3864,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1032,(R (R Z5402 u63 63) u127 127),Z1032,Z1032⟩,⟨Z1881,Z6803,Z1881,Z1881⟩,⟨(R u113 Z2718 113),(R Z7672 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4552 u63 63) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1194 87),(R (R Z5760 u63 63) u127 127),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2072,(R Z7151 u64 64),Z2072,Z2072⟩,⟨Z2879,(R Z7788 u94 94),Z2879,Z2879⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R (R Z4848 u63 63) u127 127),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨Z1390,Z6010,Z1390,Z1390⟩,⟨(R u43 Z2250 43),Z7426,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3321⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R Z5053 u63 63) u127 127),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1656,Z6474,Z1656,Z1656⟩,⟨(R u49 Z2531 49),Z7552,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4036,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u87 Z1071 87),Z5477,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u109 Z1936 109),(R Z6829 u28 28),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2764,(R Z7695 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R Z323 u23 23),(R Z4636 u102 102),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1220,(R (R Z5785 u63 63) u127 127),Z1220,Z1220⟩,⟨(R Z2101 u102 102),(R (R Z7226 u64 64) u74 74),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨(R u113 Z2928 113),Z7833,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4875 u63 63) u127 127),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1445,(R Z6218 u74 74),Z1445,Z1445⟩,⟨(R u109 Z2322 109),(R Z7448 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3393⟩,⟨⟨(R Z931 u90 90),Z5263,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1731,(R Z6562 u28 28),Z1731,Z1731⟩,⟨(R u49 Z2578 49),(R Z7587 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3684⟩⟩,⟨⟨⟨Z139,Z4216,Z139,Z139⟩,⟨Z1113,(R (R Z5671 u63 63) u127 127),Z1113,Z1113⟩,⟨Z2025,(R Z6853 u94 94),Z2025,Z2025⟩,⟨Z2819,(R (R Z7739 u28 28) u94 94),Z2819,Z2819⟩⟩,⟨⟨Z348,(R (R (R Z4726 u63 63) u124 124) u127 127),Z348,Z348⟩,⟨Z1242,(R Z5819 u102 102),Z1242,Z1242⟩,⟨(R (R Z2206 u74 74) u110 110),(R (R (R Z7256 u28 28) u64 64) u74 74),(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u80 Z596 80),Z4928,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1489,Z6336,Z1489,Z1489⟩,⟨(R (R Z2458 u16 16) u64 64),Z7470,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3489⟩,⟨⟨(R u87 Z980 87),(R (R Z5297 u63 63) u127 127),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u43 Z1801 43),(R Z6628 u64 64),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2639,Z7613,Z2639,Z2639⟩,Z3763⟩⟩,⟨⟨⟨Z184,(R (R Z4367 u63 63) u127 127),Z184,Z184⟩,⟨(R u87 Z1178 87),(R Z5727 u102 102),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2054,(R Z7073 u94 94),Z2054,Z2054⟩,⟨Z2859,(R (R Z7765 u28 28) u64 64),Z2859,Z2859⟩⟩,⟨⟨Z386,(R Z4791 u102 102),Z386,Z386⟩,⟨(R u26 Z1314 26),(R (R Z5856 u63 63) u127 127),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u107 Z2233 107),Z7406,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u126 Z3186 126)⟩,⟨⟨(R Z747 u16 16),(R (R Z5011 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1584,Z6418,Z1584,Z1584⟩,⟨(R u113 Z2512 113),(R Z7500 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3525⟩,⟨⟨(R Z1015 u28 28),Z5378,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1861,Z6780,Z1861,Z1861⟩,⟨Z2670,(R Z7647 u28 28),Z2670,Z2670⟩,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3829,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1020,Z5385,Z1020,Z1020⟩,⟨Z1867,Z6787,Z1867,Z1867⟩,⟨(R Z2678 u124 124),(R Z7653 u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z189,(R (R Z4509 u63 63) u127 127),Z189,Z189⟩,⟨(R u87 Z1183 87),(R (R Z5742 u63 63) u127 127),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2059,Z7103,Z2059,Z2059⟩,⟨Z2868,(R Z7776 u94 94),Z2868,Z2868⟩⟩,⟨⟨(R u70 Z392 70),(R Z4796 u124 124),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u26 Z1325 26),(R (R (R Z5870 u63 63) u124 124) u127 127),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2238 107),Z7412,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩,⟨⟨(R u80 Z758 80),Z5023,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1610,Z6434,Z1610,Z1610⟩,⟨(R u113 Z2518 113),(R (R Z7522 u28 28) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1037,(R Z5409 u124 124),Z1037,Z1037⟩,⟨Z1886,Z6812,Z1886,Z1886⟩,⟨Z2734,(R Z7677 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(R (R Z4586 u63 63) u127 127),(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨(R u87 Z1199 87),(R (R (R Z5767 u63 63) u102 102) u127 127),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2082,(R (R Z7193 u74 74) u94 94),Z2082,Z2082⟩,⟨Z2884,(R (R Z7795 u64 64) u94 94),Z2884,Z2884⟩⟩,⟨⟨Z474,Z4861,Z474,Z474⟩,⟨Z1395,Z6118,Z1395,Z1395⟩,⟨(R u107 Z2272 107),Z7432,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3328⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5203,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u80 Z1661 80),(R Z6490 u64 64),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u113 Z2552 113),(R Z7563 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4060,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1093,(R (R (R Z5487 u63 63) u102 102) u127 127),Z1093,Z1093⟩,⟨(R Z1966 u6 6),(R Z6841 u28 28),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u126 Z2778 126),(R Z7703 u94 94),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z330,(R Z4661 u124 124),Z330,Z330⟩,⟨(R u87 Z1228 87),(R (R Z5793 u102 102) u124 124),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7237 u64 64) u74 74),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u26 Z2950 26),(R Z7841 u64 64),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R u107 Z556 107),Z4884,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1462 u90 90) u124 124),Z6304,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u45 Z2331 45),(R Z7454 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3432⟩,⟨⟨(R Z957 u23 23),Z5270,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1756,(R Z6580 u94 94),Z1756,Z1756⟩,⟨(R u113 Z2604 113),(R Z7597 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3715⟩⟩,⟨⟨⟨Z159,(R (R Z4250 u63 63) u127 127),Z159,Z159⟩,⟨(R u70 Z1127 70),(R (R Z5692 u63 63) u127 127),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2038,Z6865,Z2038,Z2038⟩,⟨(R Z2834 u127 127),(R Z7745 u28 28),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z372,Z4768,Z372,Z372⟩,⟨(R u26 Z1255 26),(R (R Z5829 u102 102) u124 124),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u43 Z2217 43),(R (R (R Z7264 u64 64) u74 74) u94 94),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R Z3076 u28 28)⟩,⟨⟨(R u80 Z610 80),Z4943,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R (R Z1515 u77 77) u94 94),(R Z6364 u28 28),(R (R Z1515 u77 77) u94 94),(R (R Z1515 u77 77) u94 94)⟩,⟨(R Z2482 u110 110),Z7477,(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3498⟩,⟨⟨Z990,(R (R Z5309 u63 63) u127 127),Z990,Z990⟩,⟨(R u107 Z1827 107),(R Z6672 u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2648,Z7623,Z2648,Z2648⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1025,(R Z5390 u102 102),Z1025,Z1025⟩,⟨Z1874,(R Z6792 u64 64),Z1874,Z1874⟩,⟨(R u49 Z2688 49),(R Z7657 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z193,Z4534,Z193,Z193⟩,⟨(R u87 Z1187 87),(R (R Z5749 u63 63) u127 127),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2063,Z7112,Z2063,Z2063⟩,⟨Z2872,(R (R Z7781 u64 64) u94 94),Z2872,Z2872⟩⟩,⟨⟨(R u80 Z396 80),Z4806,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1371,Z5976,Z1371,Z1371⟩,⟨(R u43 Z2243 43),Z7417,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R (R (R Z5035 u63 63) u102 102) u127 127),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1625,(R Z6448 u64 64),Z1625,Z1625⟩,⟨(R u49 Z2523 49),(R Z7532 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3988,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1041,(R (R (R Z5416 u63 63) u124 124) u127 127),Z1041,Z1041⟩,⟨Z1890,(R Z6819 u28 28),Z1890,Z1890⟩,⟨(R Z2755 u62 62),Z7682,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z300,Z4604,Z300,Z300⟩,⟨Z1213,Z5774,Z1213,Z1213⟩,⟨Z2093,(R (R Z7201 u64 64) u74 74),Z2093,Z2093⟩,⟨Z2888,Z7805,Z2888,Z2888⟩⟩,⟨⟨Z512,(R (R Z4867 u63 63) u127 127),Z512,Z512⟩,⟨Z1401,(R Z6168 u64 64),Z1401,Z1401⟩,⟨(R u45 Z2300 45),Z7436,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3353⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5221 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1671 80),(R (R Z6534 u28 28) u94 94),(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u113 Z2556 113),Z7570,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4118 u63 63) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1099,(R (R Z5498 u63 63) u127 127),Z1099,Z1099⟩,⟨Z2006,(R Z6845 u28 28),Z2006,Z2006⟩,⟨(R (R Z2809 u23 23) u63 63),(R Z7732 u64 64),(R (R Z2809 u23 23) u63 63),(R (R Z2809 u23 23) u63 63)⟩⟩,⟨⟨(R u87 Z336 87),(R Z4700 u124 124),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1232 87),(R (R Z5801 u63 63) u127 127),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2176,(R Z7242 u74 74),Z2176,Z2176⟩,⟨(R u126 Z2989 126),(R Z7847 u64 64),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z565,Z4894,Z565,Z565⟩,⟨Z1466,(R Z6316 u94 94),Z1466,Z1466⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7458 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3437⟩,⟨⟨(R Z962 u23 23),(R (R Z5284 u63 63) u127 127),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R Z1778 u102 102),(R Z6594 u94 94),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2614 113),(R Z7601 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3735⟩⟩,⟨⟨⟨Z164,Z4280,Z164,Z164⟩,⟨Z1134,(R (R Z5701 u63 63) u127 127),Z1134,Z1134⟩,⟨Z2047,(R Z6873 u64 64),Z2047,Z2047⟩,⟨Z2844,(R Z7756 u28 28),Z2844,Z2844⟩⟩,⟨⟨(R Z378 u16 16),Z4777,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1299,(R (R Z5842 u63 63) u127 127),Z1299,Z1299⟩,⟨(R u43 Z2225 43),(R Z7281 u74 74),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R Z3127 u62 62) u63 63)⟩,⟨⟨(R u45 Z633 45),(R (R Z4951 u63 63) u127 127),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1521,(R Z6400 u64 64),Z1521,Z1521⟩,⟨(R u49 Z2505 49),(R Z7482 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3506⟩,⟨⟨Z996,(R (R Z5362 u63 63) u127 127),Z996,Z996⟩,⟨Z1847,(R Z6738 u28 28),Z1847,Z1847⟩,⟨Z2653,(R Z7629 u64 64),Z2653,Z2653⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1029,(R (R (R Z5396 u63 63) u102 102) u127 127),Z1029,Z1029⟩,⟨Z1878,Z6800,Z1878,Z1878⟩,⟨(R u113 Z2712 113),Z7667,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z4549 u63 63) u127 127),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u87 Z1191 87),Z5756,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2067,(R Z7139 u94 94),Z2067,Z2067⟩,⟨Z2876,(R Z7785 u94 94),Z2876,Z2876⟩⟩,⟨⟨Z406,Z4838,Z406,Z406⟩,⟨Z1387,(R Z5992 u28 28),Z1387,Z1387⟩,⟨(R u43 Z2247 43),(R Z7422 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3318⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R (R Z5046 u63 63) u127 127),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R (R Z1649 u16 16) u64 64),Z6466,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2528 49),(R Z7536 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4020 u102 102),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1065 u23 23),(R Z5473 u102 102),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u45 Z1905 45),Z6824,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2759 u62 62),(R (R Z7688 u28 28) u94 94),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z315,(R Z4626 u102 102),Z315,Z315⟩,⟨Z1217,(R Z5780 u124 124),Z1217,Z1217⟩,⟨(R Z2098 u102 102),(R (R Z7218 u74 74) u94 94),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2892,(R Z7822 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u43 Z525 43),Z4871,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1411,(R Z6190 u74 74),Z1411,Z1411⟩,⟨(R u45 Z2312 45),(R (R Z7444 u28 28) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3385⟩,⟨⟨Z922,(R Z5255 u124 124),Z922,Z922⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6542 u28 28),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2575,(R Z7577 u64 64),Z2575,Z2575⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4206,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1106,Z5654,Z1106,Z1106⟩,⟨Z2020,(R Z6850 u94 94),Z2020,Z2020⟩,⟨(R (R Z2813 u23 23) u63 63),(R (R Z7736 u28 28) u94 94),(R (R Z2813 u23 23) u63 63),(R (R Z2813 u23 23) u63 63)⟩⟩,⟨⟨Z344,(R (R Z4717 u63 63) u127 127),Z344,Z344⟩,⟨(R u87 Z1237 87),(R (R Z5813 u63 63) u127 127),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R Z2202 u110 110),(R (R Z7251 u28 28) u74 74),(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R u43 Z3007 43)⟩,⟨⟨(R Z589 u28 28),(R (R (R Z4902 u63 63) u124 124) u127 127),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1472,Z6330,Z1472,Z1472⟩,⟨Z2435,(R Z7467 u64 64),Z2435,Z2435⟩,Z3464⟩,⟨⟨Z970,(R (R (R Z5291 u63 63) u102 102) u127 127),Z970,Z970⟩,⟨(R Z1782 u102 102),Z6614,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2628,Z7608,Z2628,Z2628⟩,Z3760⟩⟩,⟨⟨⟨Z176,(R (R Z4310 u63 63) u127 127),Z176,Z176⟩,⟨(R u87 Z1175 87),(R (R Z5716 u63 63) u127 127),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2051,(R Z6880 u64 64),Z2051,Z2051⟩,⟨Z2852,(R (R Z7762 u28 28) u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u70 Z382 70),Z4787,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1306,(R (R Z5849 u63 63) u127 127),Z1306,Z1306⟩,⟨(R u107 Z2229 107),(R Z7401 u28 28),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u109 Z3150 109)⟩,⟨⟨Z724,(R (R Z5001 u63 63) u127 127),Z724,Z724⟩,⟨Z1573,(R Z6410 u28 28),Z1573,Z1573⟩,⟨(R u113 Z2509 113),(R Z7487 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3519⟩,⟨⟨Z1005,Z5375,Z1005,Z1005⟩,⟨Z1856,(R Z6758 u74 74),Z1856,Z1856⟩,⟨Z2664,(R (R Z7643 u28 28) u94 94),Z2664,Z2664⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1033,Z5403,Z1033,Z1033⟩,⟨Z1882,(R Z6805 u64 64),Z1882,Z1882⟩,⟨(R u113 Z2719 113),Z7673,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4560 u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1195 87),(R Z5761 u102 102),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2074,(R Z7162 u64 64),Z2074,Z2074⟩,⟨Z2880,(R (R Z7790 u64 64) u94 94),Z2880,Z2880⟩⟩,⟨⟨(R u26 Z462 26),(R Z4856 u124 124),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1391,Z6012,Z1391,Z1391⟩,⟨(R u43 Z2251 43),Z7427,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3322⟩,⟨⟨(R u80 Z828 80),(R (R (R Z5055 u63 63) u124 124) u127 127),(R u80 Z828 80),(R u80 Z828 80)⟩,⟨(R u80 Z1657 80),Z6476,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u49 Z2532 49),(R Z7556 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4040 u124 124),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u87 Z1072 87),(R (R Z5480 u63 63) u127 127),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R Z1939 u102 102),(R Z6830 u94 94),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u126 Z2769 126),(R (R Z7696 u28 28) u64 64),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R Z324 u23 23),(R (R Z4640 u102 102) u124 124),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1221,(R (R (R Z5787 u63 63) u124 124) u127 127),Z1221,Z1221⟩,⟨Z2102,(R (R Z7228 u28 28) u74 74),Z2102,Z2102⟩,⟨(R u113 Z2934 113),Z7834,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4876 u102 102),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1447,Z6296,Z1447,Z1447⟩,⟨(R u109 Z2323 109),(R Z7449 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3395⟩,⟨⟨Z932,(R Z5265 u124 124),Z932,Z932⟩,⟨Z1742,(R (R Z6566 u28 28) u64 64),Z1742,Z1742⟩,⟨(R u49 Z2579 49),(R (R Z7588 u28 28) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3688⟩⟩,⟨⟨⟨Z141,(R Z4224 u102 102),Z141,Z141⟩,⟨(R Z1119 u6 6),(R (R Z5679 u63 63) u127 127),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z2026,(R Z6854 u94 94),Z2026,Z2026⟩,⟨(R u87 Z2820 87),(R (R (R Z7740 u28 28) u64 64) u94 94),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z353,(R (R (R Z4728 u63 63) u124 124) u127 127),Z353,Z353⟩,⟨Z1245,(R (R Z5820 u102 102) u124 124),Z1245,Z1245⟩,⟨(R u43 Z2212 43),(R (R Z7257 u74 74) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u80 Z597 80),Z4930,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1503,(R Z6346 u64 64),Z1503,Z1503⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7473 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3491⟩,⟨⟨(R u87 Z981 87),Z5298,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u43 Z1802 43),Z6638,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2642,Z7618,Z2642,Z2642⟩,Z3764⟩⟩,⟨⟨⟨Z185,(R (R Z4368 u63 63) u127 127),Z185,Z185⟩,⟨(R u87 Z1179 87),(R Z5728 u102 102),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2055,Z7076,Z2055,Z2055⟩,⟨(R Z2864 u64 64),(R (R Z7767 u28 28) u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u80 Z388 80),Z4792,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u26 Z1315 26),(R (R Z5859 u63 63) u127 127),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2234 107),Z7407,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u126 Z3189 126)⟩,⟨⟨(R Z748 u16 16),(R Z5013 u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1599,Z6422,Z1599,Z1599⟩,⟨(R u113 Z2513 113),(R Z7502 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3528⟩,⟨⟨Z1016,(R Z5379 u124 124),Z1016,Z1016⟩,⟨Z1862,Z6781,Z1862,Z1862⟩,⟨Z2673,(R Z7648 u28 28),Z2673,Z2673⟩,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1021,Z5386,Z1021,Z1021⟩,⟨Z1869,Z6788,Z1869,Z1869⟩,⟨(R Z2679 u124 124),(R Z7654 u94 94),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z190,(R (R Z4511 u63 63) u127 127),Z190,Z190⟩,⟨(R u87 Z1184 87),(R Z5744 u124 124),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2060,(R Z7106 u64 64),Z2060,Z2060⟩,⟨Z2869,(R Z7777 u94 94),Z2869,Z2869⟩⟩,⟨⟨(R u80 (R u70 Z393 70) 80),(R (R Z4798 u63 63) u127 127),(R u80 (R u70 Z393 70) 80),(R u80 (R u70 Z393 70) 80)⟩,⟨(R u26 Z1326 26),Z5903,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2239 107),(R Z7413 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩,⟨⟨(R Z776 u77 77),(R Z5026 u124 124),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u87 Z1612 87),Z6438,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2520 113),(R Z7525 u28 28),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3572⟩⟩,⟨⟨⟨Z35,(R (R Z3970 u63 63) u127 127),Z35,Z35⟩,⟨Z1038,(R (R Z5411 u63 63) u127 127),Z1038,Z1038⟩,⟨Z1887,Z6813,Z1887,Z1887⟩,⟨Z2737,Z7678,Z2737,Z2737⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),(R (R Z4588 u63 63) u127 127),(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R u87 Z1200 87),Z5769,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2083,(R Z7194 u74 74),Z2083,Z2083⟩,⟨Z2885,(R (R Z7796 u64 64) u94 94),Z2885,Z2885⟩⟩,⟨⟨(R u26 Z475 26),Z4863,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1397,(R Z6134 u94 94),Z1397,Z1397⟩,⟨(R u107 Z2273 107),(R Z7433 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3339⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5204,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u80 Z1668 80),(R Z6492 u64 64),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u113 Z2553 113),Z7567,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4078,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1095,Z5489,Z1095,Z1095⟩,⟨(R Z1967 u6 6),(R Z6842 u28 28),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R Z2783 u102 102),(R (R Z7704 u64 64) u94 94),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z4672 u63 63) u127 127),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1229 87),(R (R (R Z5795 u63 63) u102 102) u127 127),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7238 u28 28) u74 74),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u26 Z2956 26),(R Z7842 u64 64),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u107 Z557 107),Z4885,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1463 u90 90) u124 124),Z6306,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u45 Z2334 45),(R Z7455 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3433⟩,⟨⟨(R Z958 u23 23),Z5273,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1771,(R Z6584 u94 94),Z1771,Z1771⟩,⟨(R u113 Z2605 113),(R Z7598 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3716⟩⟩,⟨⟨⟨Z160,(R (R Z4252 u63 63) u127 127),Z160,Z160⟩,⟨Z1128,Z5693,Z1128,Z1128⟩,⟨Z2043,Z6869,Z2043,Z2043⟩,⟨Z2840,(R (R Z7747 u28 28) u64 64),Z2840,Z2840⟩⟩,⟨⟨(R (R Z374 u6 6) u16 16),Z4772,(R (R Z374 u6 6) u16 16),(R (R Z374 u6 6) u16 16)⟩,⟨Z1292,(R (R (R Z5831 u63 63) u102 102) u127 127),Z1292,Z1292⟩,⟨(R u43 Z2222 43),(R (R Z7271 u64 64) u74 74),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨Z611,(R Z4944 u102 102),Z611,Z611⟩,⟨(R (R Z1516 u77 77) u94 94),(R Z6368 u94 94),(R (R Z1516 u77 77) u94 94),(R (R Z1516 u77 77) u94 94)⟩,⟨(R u49 Z2490 49),(R Z7478 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3500⟩,⟨⟨Z992,(R (R (R Z5311 u63 63) u124 124) u127 127),Z992,Z992⟩,⟨(R u107 Z1828 107),(R Z6688 u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2649,(R Z7626 u64 64),Z2649,Z2649⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1026,(R Z5392 u102 102),Z1026,Z1026⟩,⟨Z1875,Z6794,Z1875,Z1875⟩,⟨(R u49 Z2694 49),(R Z7658 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z194,Z4536,Z194,Z194⟩,⟨(R u87 Z1188 87),(R (R (R Z5751 u63 63) u124 124) u127 127),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2064,(R Z7117 u64 64),Z2064,Z2064⟩,⟨Z2873,(R Z7782 u94 94),Z2873,Z2873⟩⟩,⟨⟨(R u80 Z397 80),Z4808,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R Z1383 u28 28),Z5978,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2244 43),Z7418,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R Z5039 u124 124),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1627,(R Z6456 u28 28),Z1627,Z1627⟩,⟨(R u49 Z2524 49),(R Z7533 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4004,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1042,(R (R Z5453 u63 63) u127 127),Z1042,Z1042⟩,⟨(R u45 Z1892 45),(R Z6820 u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2756 u62 62),Z7683,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z302,Z4608,Z302,Z302⟩,⟨Z1214,Z5775,Z1214,Z1214⟩,⟨Z2094,(R (R Z7205 u28 28) u74 74),Z2094,Z2094⟩,⟨Z2889,(R Z7807 u64 64),Z2889,Z2889⟩⟩,⟨⟨(R u43 Z519 43),(R Z4868 u102 102),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1407,(R Z6174 u74 74),Z1407,Z1407⟩,⟨(R u45 Z2301 45),Z7438,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3357⟩,⟨⟨Z883,Z5251,Z883,Z883⟩,⟨(R Z1673 u94 94),(R (R Z6536 u28 28) u94 94),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2557 113),Z7572,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4119 u63 63) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1100,(R (R Z5502 u63 63) u127 127),Z1100,Z1100⟩,⟨Z2008,(R Z6846 u28 28),Z2008,Z2008⟩,⟨(R Z2810 u23 23),(R (R Z7733 u28 28) u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4706 u63 63) u127 127),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1234 87),(R (R Z5806 u63 63) u127 127),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2177,(R Z7246 u74 74),Z2177,Z2177⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7850 u64 64),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4895 u124 124),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1467,Z6320,Z1467,Z1467⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7459 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3439⟩,⟨⟨(R u87 Z967 87),(R Z5285 u102 102),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R Z1779 u102 102),(R (R Z6598 u64 64) u94 94),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2616 113),(R Z7602 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3756⟩⟩,⟨⟨⟨Z165,Z4286,Z165,Z165⟩,⟨(R u70 Z1137 70),(R (R Z5704 u63 63) u127 127),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2048,Z6874,Z2048,Z2048⟩,⟨Z2846,(R Z7757 u28 28),Z2846,Z2846⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z4779,(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨(R Z1302 u90 90),Z5843,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u107 Z2226 107),(R (R Z7282 u64 64) u74 74),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R u45 Z634 45),Z4960,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u26 Z1524 26),Z6402,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u113 Z2506 113),Z7483,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3512⟩,⟨⟨Z999,(R (R Z5372 u63 63) u127 127),Z999,Z999⟩,⟨Z1849,(R Z6739 u94 94),Z1849,Z1849⟩,⟨Z2654,(R Z7633 u28 28),Z2654,Z2654⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3862,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1030,Z5398,Z1030,Z1030⟩,⟨Z1879,Z6801,Z1879,Z1879⟩,⟨(R u113 Z2713 113),Z7668,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4550 u63 63) u127 127),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u87 Z1192 87),Z5757,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2068,(R Z7141 u94 94),Z2068,Z2068⟩,⟨Z2877,(R (R Z7786 u64 64) u94 94),Z2877,Z2877⟩⟩,⟨⟨(R u1 Z414 1),Z4840,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1388,(R Z5994 u94 94),Z1388,Z1388⟩,⟨(R u43 Z2248 43),(R Z7424 u28 28),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3319⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R Z5048 u124 124),(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z6470,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2529 49),(R (R Z7538 u64 64) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4032,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1068 u23 23),Z5474,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u109 Z1930 109),Z6825,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2760 u62 62),(R Z7691 u28 28),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z318,(R Z4628 u102 102),Z318,Z318⟩,⟨Z1218,(R (R Z5782 u63 63) u127 127),Z1218,Z1218⟩,⟨(R Z2099 u102 102),(R Z7221 u74 74),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨(R u113 Z2921 113),Z7823,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u43 Z531 43),Z4872,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1412,(R (R Z6198 u74 74) u94 94),Z1412,Z1412⟩,⟨(R u109 Z2319 109),(R Z7445 u28 28),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3388⟩,⟨⟨Z928,(R (R Z5257 u63 63) u127 127),Z928,Z928⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6548 u28 28),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2576 49),(R Z7579 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4208,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1108,Z5656,Z1108,Z1108⟩,⟨Z2021,(R Z6851 u94 94),Z2021,Z2021⟩,⟨Z2816,(R (R Z7737 u28 28) u94 94),Z2816,Z2816⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z4719 u63 63) u127 127),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1238,(R (R (R Z5815 u63 63) u124 124) u127 127),Z1238,Z1238⟩,⟨(R (R Z2203 u74 74) u110 110),(R (R Z7253 u28 28) u74 74),(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,(R u43 Z3009 43)⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4921,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1473,Z6332,Z1473,Z1473⟩,⟨(R Z2456 u64 64),Z7468,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3465⟩,⟨⟨Z971,Z5293,Z971,Z971⟩,⟨Z1784,Z6618,Z1784,Z1784⟩,⟨Z2633,(R Z7611 u64 64),Z2633,Z2633⟩,Z3761⟩⟩,⟨⟨⟨Z177,(R (R Z4312 u63 63) u127 127),Z177,Z177⟩,⟨(R u87 Z1176 87),(R (R Z5724 u63 63) u127 127),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2052,(R Z7047 u74 74),Z2052,Z2052⟩,⟨Z2853,(R Z7763 u28 28),Z2853,Z2853⟩⟩,⟨⟨(R u70 Z383 70),Z4789,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u26 Z1312 26),(R (R (R Z5851 u63 63) u124 124) u127 127),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u107 Z2230 107),(R Z7402 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u109 Z3151 109)⟩,⟨⟨Z738,Z5007,Z738,Z738⟩,⟨Z1575,(R Z6414 u94 94),Z1575,Z1575⟩,⟨(R u113 Z2510 113),(R Z7488 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3521⟩,⟨⟨Z1008,Z5376,Z1008,Z1008⟩,⟨Z1858,(R (R Z6763 u64 64) u74 74),Z1858,Z1858⟩,⟨Z2666,(R Z7644 u28 28),Z2666,Z2666⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3868,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1034,Z5404,Z1034,Z1034⟩,⟨Z1883,(R Z6808 u28 28),Z1883,Z1883⟩,⟨(R u113 Z2720 113),Z7674,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z4562,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R u87 Z1196 87),(R Z5763 u102 102),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2075,(R Z7169 u64 64),Z2075,Z2075⟩,⟨Z2881,(R Z7791 u94 94),Z2881,Z2881⟩⟩,⟨⟨Z463,(R (R Z4858 u63 63) u127 127),Z463,Z463⟩,⟨Z1392,(R Z6026 u64 64),Z1392,Z1392⟩,⟨(R u43 Z2252 43),Z7428,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3323⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5198,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1658,Z6478,Z1658,Z1658⟩,⟨(R u113 Z2549 113),Z7557,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4045 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,(R Z5481 u102 102),Z1077,Z1077⟩,⟨Z1955,Z6833,Z1955,Z1955⟩,⟨(R u126 Z2771 126),(R Z7697 u94 94),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R Z325 u23 23),(R (R (R Z4646 u63 63) u102 102) u127 127),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R Z1222 u23 23),(R Z5789 u102 102),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7229 u74 74) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2937 113),(R Z7836 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4878 u102 102),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1456,Z6298,Z1456,Z1456⟩,⟨(R u109 Z2325 109),(R Z7451 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3397⟩,⟨⟨(R Z933 u90 90),(R (R Z5267 u63 63) u127 127),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1748,(R Z6572 u94 94),Z1748,Z1748⟩,⟨(R u49 Z2588 49),(R Z7589 u28 28),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3691⟩⟩,⟨⟨⟨Z146,Z4236,Z146,Z146⟩,⟨(R Z1121 u6 6),(R Z5682 u102 102),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z2029,(R (R Z6855 u64 64) u94 94),Z2029,Z2029⟩,⟨(R u87 Z2823 87),(R Z7742 u28 28),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z359,Z4745,Z359,Z359⟩,⟨Z1246,(R (R (R Z5822 u63 63) u102 102) u127 127),Z1246,Z1246⟩,⟨(R u43 Z2213 43),(R (R Z7259 u74 74) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z3073 u64 64)⟩,⟨⟨Z599,Z4931,Z599,Z599⟩,⟨Z1507,(R Z6348 u64 64),Z1507,Z1507⟩,⟨(R (R Z2460 u16 16) u64 64),Z7474,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3493⟩,⟨⟨Z982,(R (R Z5302 u63 63) u127 127),Z982,Z982⟩,⟨(R u107 Z1815 107),(R Z6652 u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2645,Z7619,Z2645,Z2645⟩,Z3765⟩⟩,⟨⟨⟨Z186,Z4470,Z186,Z186⟩,⟨(R u87 Z1180 87),(R (R (R Z5731 u63 63) u102 102) u127 127),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2056,Z7078,Z2056,Z2056⟩,⟨(R Z2865 u64 64),(R Z7770 u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z389,Z4793,Z389,Z389⟩,⟨(R u26 Z1316 26),(R (R (R Z5861 u63 63) u124 124) u127 127),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2235 107),Z7408,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u126 Z3195 126)⟩,⟨⟨(R Z749 u16 16),Z5016,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1600 87),Z6426,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2514 113),(R Z7503 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3533⟩,⟨⟨Z1017,(R (R Z5381 u63 63) u127 127),Z1017,Z1017⟩,⟨Z1863,(R Z6783 u28 28),Z1863,Z1863⟩,⟨(R Z2675 u124 124),(R Z7649 u28 28),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33226 ok33226)
