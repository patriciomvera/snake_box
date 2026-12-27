import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s38846 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8255299647) (lf 57349) (lf 57349)) (node (lf 1342130965958639626) (lf 14227767331) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 15503843527) (lf 9297978751853001097240) (lf 15503843527) (lf 15503843527)) (node (lf 7986815079) (lf 1004407181514620964) (lf 7986815079) (lf 7986815079))) (node (node (lf 110511187370117) (lf 3195173) (lf 110511187370117) (lf 110511187370117)) (node (lf 1080969475564863656) (lf 878307492667850806) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 44535523139655) (lf 9150485867354883948574) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846250155) (lf 127558314950716) (lf 16846250155) (lf 16846250155))) (node (node (lf 12282159251) (lf 3375437) (lf 12282159251) (lf 12282159251)) (node (lf 66524279021593) (lf 138548666662936) (lf 66524279021593) (lf 66524279021593)) (node (lf 134154915848402) (lf 1080987067414872160) (lf 134154915848402) (lf 134154915848402)) (node (lf 141303419363565) (lf 140747018305550) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10847144912192706764834) (lf 3309941) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 4228341815) (lf 112163608428616) (lf 4228341815) (lf 4228341815)) (node (lf 137453853360330) (lf 8855392028460266979400) (lf 137453853360330) (lf 137453853360330)) (node (lf 8121147447) (lf 1062953972912341052) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1597575) (lf 1157563659344281824) (lf 1597575) (lf 1597575)) (node (lf 11879686309) (lf 16912769148) (lf 11879686309) (lf 11879686309)) (node (lf 99135164195684672269221896) (lf 8265096191712208519192) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9076870068535266164902) (lf 1044957720237375526) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624270987) (lf 3326251) (lf 13624270987) (lf 13624270987)) (node (lf 16443187379) (lf 900827140743299136) (lf 16443187379) (lf 16443187379)) (node (lf 8191291231262545068174) (lf 1080958479844114472) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057873101) (lf 1062972121565462608) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 2080595987) (lf 3473751) (lf 2080595987) (lf 2080595987)) (node (lf 12416524441) (lf 102265856147496) (lf 12416524441) (lf 12416524441)) (node (lf 1777815) (lf 8855301946572114755638) (lf 1777815) (lf 1777815)) (node (lf 141303419314353) (lf 140748494700580) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 26940786663461) (lf 3539325) (lf 26940786663461) (lf 26940786663461)) (node (lf 35738222010417) (lf 136353267253326) (lf 35738222010417) (lf 35738222010417)) (node (lf 15101272273) (lf 1004380791356112904) (lf 15101272273) (lf 15101272273)) (node (lf 13872496543863466033208) (lf 140753326932028) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1351813) (lf 3350935) (lf 1351813) (lf 1351813)) (node (lf 11476983951) (lf 819741997224189982) (lf 11476983951) (lf 11476983951)) (node (lf 7969930299079227113608) (lf 837764099294576670) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835915945) (lf 1004400585250062384) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10671480971) (lf 3178809) (lf 10671480971) (lf 10671480971)) (node (lf 34638307581975) (lf 927853686511222860) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709085573325) (lf 7822320299542938452008) (lf 123709085573325) (lf 123709085573325)) (node (lf 9298240007368015970476) (lf 8560027915313891016712) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1581215) (lf 3162467) (lf 1581215) (lf 1581215)) (node (lf 34638576115755) (lf 14228488276) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288969) (lf 7379562422871689527354) (lf 6510288969) (lf 6510288969)) (node (lf 16577880243) (lf 8707718980185845383210) (lf 16577880243) (lf 16577880243))) (node (node (lf 31339370061833) (lf 10940039198) (lf 31339370061833) (lf 31339370061833)) (node (lf 1597507) (lf 7084261376612771282968) (lf 1597507) (lf 1597507)) (node (lf 1876163) (lf 1099000913752653832) (lf 1876163) (lf 1876163)) (node (lf 9445854497302812360888) (lf 1153055658985029712) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 11208417415) (lf 3195157) (lf 11208417415) (lf 11208417415)) (node (lf 62126769446953) (lf 1135014319085289502) (lf 62126769446953) (lf 62126769446953)) (node (lf 59928551710789) (lf 9297978755151535980574) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150666052579047833768) (lf 122607895019576) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 46730922074117) (lf 3506497) (lf 46730922074117) (lf 46730922074117)) (node (lf 7010591510958326464662) (lf 1117024662070427760) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 680003) (lf 1080963977670688822) (lf 680003) (lf 680003)) (node (lf 1974385) (lf 1062924286098374664) (lf 1974385) (lf 1974385))) (node (node (lf 1351717) (lf 3342701) (lf 1351717) (lf 1351717)) (node (lf 137451705688234) (lf 109963645616186) (lf 137451705688234) (lf 137451705688234)) (node (lf 761939) (lf 9150666026733141884986) (lf 761939) (lf 761939)) (node (lf 16712114419) (lf 140749434224690) (lf 16712114419) (lf 16712114419))) (node (node (lf 128104984289445) (lf 12482797626) (lf 128104984289445) (lf 128104984289445)) (node (lf 117111478853765) (lf 837764098891923480) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693605) (lf 122606686879764) (lf 7315693605) (lf 7315693605)) (lf 16846315707)))) (node (node (node (node (lf 155655) (lf 210014909087806) (lf 155655) (lf 155655)) (node (lf 15772000427) (lf 15033172003) (lf 15772000427) (lf 15772000427)) (node (lf 57729259987013) (lf 8264979098121896673304) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 1062972118612672548) (lf 7449927719) (lf 7449927719))) (node (node (lf 900812293645844612) (lf 3326245) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11289920813158002606098) (lf 1008913531129298998) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 61028197556239) (lf 9150503881753393463326) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129722712141) (lf 134154579509308) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 6715326495144419672198) (lf 3490125) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416639145) (lf 102265185058846) (lf 12416639145) (lf 12416639145)) (node (lf 729111) (lf 1135039059036438640) (lf 729111) (lf 729111)) (node (lf 132507192074449) (lf 129749620326420) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12282306727) (lf 3408249) (lf 12282306727) (lf 12282306727)) (node (lf 12953575611) (lf 131954818023496) (lf 12953575611) (lf 12953575611)) (node (lf 6241820749) (lf 8855446073854818779212) (lf 6241820749) (lf 6241820749)) (node (lf 974903) (lf 1062957271447273532) (lf 974903) (lf 974903)))) (node (node (node (lf 1597587) (lf 1157561459784024256) (lf 1597587) (lf 1597587)) (node (lf 1062946280693907620) (lf 94568939978776) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 128106595147973) (lf 9150593950447406153752) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642281) (lf 140752454991910) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13758734475) (lf 3260721) (lf 13758734475) (lf 13758734475)) (node (lf 134152768077988) (lf 1080971125838446656) (lf 134152768077988) (lf 134152768077988)) (node (lf 1712209) (lf 8264961092519480180776) (lf 1712209) (lf 1712209)) (node (lf 139104396091621) (lf 1071984269629177960) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3959644171) (lf 3391835) (lf 3959644171) (lf 3959644171)) (node (lf 136902151184537) (lf 113260972589096) (lf 136902151184537) (lf 136902151184537)) (node (lf 1827015) (lf 8265042165009354391606) (lf 1827015) (lf 1827015)) (node (lf 9445818464107210014896) (lf 1153055656032239652) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 31339370061863) (lf 3441023) (lf 31339370061863) (lf 31339370061863)) (node (lf 1441187619047669808) (lf 136353669906516) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 843877) (lf 1004396184519131144) (lf 843877) (lf 843877)) (node (lf 136905775554793) (lf 1153029269497610302) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1006706695) (lf 3178761) (lf 1006706695) (lf 1006706695)) (node (lf 16040419471) (lf 837756396002107422) (lf 16040419471) (lf 16040419471)) (node (lf 8560262142083443753096) (lf 1080958479173025822) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789388457) (lf 1004410480854859824) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 113810124955783) (lf 3391803) (lf 113810124955783) (lf 113810124955783)) (node (lf 93696104730988573316399126) (lf 1117004870861127756) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 132506252353743) (lf 9298059825442386935848) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584211051) (lf 8560036922513145774088) (lf 7584211051) (lf 7584211051))) (node (node (lf 1581209) (lf 3309923) (lf 1581209) (lf 1581209)) (node (lf 67623924949035) (lf 16912842876) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973286937) (lf 8265006138411358617658) (lf 5973286937) (lf 5973286937)) (node (lf 68727597867123) (lf 855780690384879664) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 97318121824421) (lf 11274838056) (lf 97318121824421) (lf 97318121824421)) (node (lf 1614019) (lf 8264852997332330070040) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 1004393985898496014) (lf 1990891) (lf 1990891)) (node (lf 9445854496202495295672) (lf 1153055660595642472) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 22541666164743) (lf 3375385) (lf 22541666164743) (lf 22541666164743)) (node (lf 167133284139057) (lf 107214598930486) (lf 167133284139057) (lf 167133284139057)) (node (lf 12249052440094493458500) (lf 7600896314765679738910) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 8255283307) (lf 950373882933149752) (lf 8255283307) (lf 8255283307))) (node (node (lf 1243039678253408260) (lf 3195205) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 9076653869361651826838) (lf 92369177608216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728707) (lf 918836590108311610) (lf 1728707) (lf 1728707)) (node (lf 62129856913489) (lf 1153025967338799112) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10773348921001831055364) (lf 3285391) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1423205656265465914) (lf 123157785346106) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1007699) (lf 7822338327135587500096) (lf 1007699) (lf 1007699)) (node (lf 139104933028069) (lf 882806686598266936) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 101716705222793) (lf 12885450816) (lf 101716705222793) (lf 101716705222793)) (node (lf 8412670172896167502018) (lf 954857689203769368) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906709733) (lf 14160461844) (lf 15906709733) (lf 15906709733)) (lf 68727329366077)))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304224751841) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15772115115) (lf 16107044899) (lf 15772115115) (lf 15772115115)) (node (lf 57729259986953) (lf 7527136356769936703512) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 1004396186532397094) (lf 16577798375) (lf 16577798375))) (node (node (lf 1138699) (lf 3260711) (lf 1138699) (lf 1138699)) (node (lf 16308953267) (lf 954870335869190202) (lf 16308953267) (lf 16308953267)) (node (lf 12322920481182758551566) (lf 9298113863140357341214) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 68727060930637) (lf 1004410481794383934) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 31337759285257) (lf 3375445) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288719513) (lf 113260301500446) (lf 106115288719513) (lf 106115288719513)) (node (lf 974919) (lf 8264979114614571089974) (lf 974919) (lf 974919)) (node (lf 132507191877809) (lf 140753863868436) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 127005875314855) (lf 3539321) (lf 127005875314855) (lf 127005875314855)) (node (lf 105015911309471) (lf 116561923440716) (lf 105015911309471) (lf 105015911309471)) (node (lf 1827023) (lf 8855392031758801862734) (lf 1827023) (lf 1827023)) (node (lf 16577880247) (lf 1062963868517138492) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2483101701) (lf 3195139) (lf 2483101701) (lf 2483101701)) (node (lf 16040468651) (lf 900827138058944536) (lf 16040468651) (lf 16040468651)) (node (lf 114912455598217) (lf 6715371534432717832222) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807456308923179341512744) (lf 1004407181917274154) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 112161729888388) (lf 3227955) (lf 112161729888388) (lf 112161729888388)) (node (lf 1499191) (lf 927851487487967304) (lf 1499191) (lf 1499191)) (node (lf 53331750412361) (lf 7600896320263237877800) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104396091565) (lf 140753327874156) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1288063580369010710) (lf 3318163) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 34638710399027) (lf 136350717116456) (lf 34638710399027) (lf 34638710399027)) (node (lf 1630359) (lf 9298077847537477845046) (lf 1630359) (lf 1630359)) (node (lf 9445818463007429755056) (lf 1062940778772791334) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 57728185999399) (lf 1597475) (lf 57728185999399) (lf 57728185999399)) (node (lf 141300197744825) (lf 138553498501216) (lf 141300197744825) (lf 141300197744825)) (node (lf 942183) (lf 122604673794056) (lf 942183) (lf 942183)) (node (lf 141303956283625) (lf 1153055657777070142) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 2617434119) (lf 3326217) (lf 2617434119) (lf 2617434119)) (node (lf 16040583311) (lf 878307491057238046) (lf 16040583311) (lf 16040583311)) (node (lf 5167996939) (lf 7084369466302363254814) (lf 5167996939) (lf 5167996939)) (node (lf 136905372803273) (lf 1062972119417978928) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1204243) (lf 3244349) (lf 1204243) (lf 1204243)) (node (lf 135802505339063) (lf 1117005970372755534) (lf 135802505339063) (lf 135802505339063)) (node (lf 132506252353737) (lf 9150539916047970631720) (lf 132506252353737) (lf 132506252353737)) (node (lf 7449927759) (lf 8560081958509419560968) (lf 7449927759) (lf 7449927759))) (node (node (lf 303139) (lf 3228009) (lf 303139) (lf 303139)) (node (lf 94905178124558541550600218) (lf 112162400469046) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711885013) (lf 8265042167208377647162) (lf 16711885013) (lf 16711885013)) (node (lf 68727597867093) (lf 140749300006960) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 101716705222823) (lf 1409091) (lf 101716705222823) (lf 101716705222823)) (node (lf 46734412161093) (lf 6862945483724127797272) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 122605076447246) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 8389615723))) (node (node (node (lf 9740205152082650513412) (lf 3522841) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16174686381) (lf 116561320181844) (lf 16174686381) (lf 16174686381)) (node (lf 12249124504285802504260) (lf 9150422816960100646942) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 7181262891) (lf 1071979319209607224) (lf 7181262891) (lf 7181262891))) (node (node (lf 2080563219) (lf 3342661) (lf 2080563219) (lf 2080563219)) (node (lf 35737953558553) (lf 105563317338136) (lf 35737953558553) (lf 35737953558553)) (node (lf 51132995510293) (lf 1080969475228827712) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129722695729) (lf 8560226073697495678984) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11342749829) (lf 3359091) (lf 11342749829) (lf 11342749829)) (node (lf 1564735) (lf 109964048269376) (lf 1564735) (lf 1564735)) (node (lf 1007643) (lf 9150593972437638709312) (lf 1007643) (lf 1007643)) (node (lf 16712114389) (lf 140749836877880) (lf 16712114389) (lf 16712114389))) (node (node (lf 6789194545579406164104) (lf 13422362691) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8412670172895966150788) (lf 1135001674298916888) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443613413) (lf 129757338238996) (lf 16443613413) (lf 16443613413)) (lf 141304224768245)))) (node (node (node (node (lf 1335429) (lf 141304224555201) (lf 1335429) (lf 1335429)) (node (lf 130304007577771) (lf 16643981347) (lf 130304007577771) (lf 130304007577771)) (node (lf 48933166948361) (lf 9298059816646293913624) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 122606687060006) (lf 16040911047) (lf 16040911047))) (node (node (lf 5033517067) (lf 3195179) (lf 5033517067) (lf 5033517067)) (node (lf 102816619585683) (lf 1135014320964337722) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912858300559) (lf 9150666011339979096094) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429734148749317144652) (lf 1071979319612260414) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 101715094462601) (lf 3490133) (lf 101715094462601) (lf 101715094462601)) (node (lf 136901614297241) (lf 136350046027806) (lf 136901614297241) (lf 136901614297241)) (node (lf 1777875) (lf 7379562420672666271798) (lf 1777875) (lf 1777875)) (node (lf 141303419347153) (lf 8560081973902582349860) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 15503515783) (lf 3391869) (lf 15503515783) (lf 15503515783)) (node (lf 1581121) (lf 138552156323916) (lf 1581121) (lf 1581121)) (node (lf 1585320401323098192) (lf 9298276022413756923988) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 66528306077753) (lf 1071984262045827132) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (node (lf 12819243151) (lf 1080971123154092056) (lf 12819243151) (lf 12819243151)) (node (lf 119311039013001) (lf 7822176178857304195102) (lf 119311039013001) (lf 119311039013001)) (node (lf 136905372803303) (lf 1062972119015325738) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1215988393071165446) (lf 3408183) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 34638441930775) (lf 1008916280780783688) (lf 34638441930775) (lf 34638441930775)) (node (lf 62127843418185) (lf 7379562412976084877352) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127393965) (lf 936823494652624904) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10671546511) (lf 3473761) (lf 10671546511) (lf 10671546511)) (node (lf 33539064487979) (lf 12886310976) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510288981) (lf 8855446061760190873654) (lf 6510288981) (lf 6510288981)) (node (lf 111830139851395719213236274) (lf 8560118005998136262698) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 57727649128485) (lf 10200834072) (lf 57727649128485) (lf 57727649128485)) (node (lf 12953526449) (lf 6198817661073102192664) (lf 12953526449) (lf 12953526449)) (node (lf 106994141370981130044981282) (lf 1004417075240370184) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141303956185273) (lf 1153055658179723332) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 11208302727) (lf 3293455) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176731369614) (lf 1008895937332641822) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 15772278987) (lf 7822239229252087496734) (lf 15772278987) (lf 15772278987)) (node (lf 9150666052579048063176) (lf 1004403883919212594) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3422773267) (lf 3375425) (lf 3422773267) (lf 3422773267)) (node (lf 135802505322675) (lf 1135023667417153620) (lf 135802505322675) (lf 135802505322675)) (node (lf 1080987069898670284) (lf 864791195556511798) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507192058063) (lf 7231952413996934955016) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1351843) (lf 3195245) (lf 1351843) (lf 1351843)) (node (lf 138001528610987) (lf 131953610063926) (lf 138001528610987) (lf 138001528610987)) (node (lf 16711885001) (lf 8265096210403906191418) (lf 16711885001) (lf 16711885001)) (node (lf 13724918087124272316500) (lf 1153051258790969392) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 128105521160359) (lf 12214362166) (lf 128105521160359) (lf 128105521160359)) (node (lf 97926681079912863791333380) (lf 7822176175558769311768) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 1044957718626762766) (lf 7047258181) (lf 7047258181)) (lf 1007675))) (node (node (node (lf 92919001325703) (lf 3473695) (lf 92919001325703) (lf 92919001325703)) (node (lf 106114751766697) (lf 131954482970736) (lf 106114751766697) (lf 106114751766697)) (node (lf 15906513101) (lf 9298023791147809767454) (lf 15906513101) (lf 15906513101)) (node (lf 15906726059) (lf 116011630624828) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671562903) (lf 3457353) (lf 10671562903) (lf 10671562903)) (node (lf 66524279136281) (lf 116558433779736) (lf 66524279136281) (lf 66524279136281)) (node (lf 102762089264516544363790356) (lf 1080976072298594380) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488510992432) (lf 1153035862943596552) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 15369281669) (lf 3178869) (lf 15369281669) (lf 15369281669)) (node (lf 35738356211743) (lf 123158187999296) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056415) (lf 9298276011418640646208) (lf 2056415) (lf 2056415)) (node (lf 16443547861) (lf 1153049060304551992) (lf 16443547861) (lf 16443547861))) (node (node (lf 8560118009301034107016) (lf 13691805772) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5302181895) (lf 7527091320773662916632) (lf 5302181895) (lf 5302181895)) (node (lf 16443547813) (lf 1004399484933111844) (lf 16443547813) (lf 16443547813)) (lf 140754468946164))))) (node (node (node (node (node (lf 90117) (lf 7986864191) (lf 90117) (lf 90117)) (node (lf 10994736881380117200906) (lf 14228414548) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 13893165191) (lf 7084387477402337886232) (lf 13893165191) (lf 13893165191)) (node (lf 7047274567) (lf 1004410480049553444) (lf 7047274567) (lf 7047274567))) (node (node (lf 110512261243017) (lf 3227941) (lf 110512261243017) (lf 110512261243017)) (node (lf 1466419) (lf 900827140072210486) (lf 1466419) (lf 1466419)) (node (lf 44535523106831) (lf 9298059819944828796958) (lf 44535523106831) (lf 44535523106831)) (node (lf 15772246187) (lf 129756532932668) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671546503) (lf 3391821) (lf 10671546503) (lf 10671546503)) (node (lf 11511056563710617518104) (lf 92369580261406) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 134154714497220) (lf 1117015864433901664) (lf 134154714497220) (lf 134154714497220)) (node (lf 132507192107217) (lf 140748494503956) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10847144904496058220550) (lf 3342709) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 4228341791) (lf 113263120072776) (lf 4228341791) (lf 4228341791)) (node (lf 6510321749) (lf 9298113886230101524552) (lf 6510321749) (lf 6510321749)) (node (lf 974963) (lf 1071961172301299772) (lf 974963) (lf 974963)))) (node (node (node (lf 1204363) (lf 1157563659344281792) (lf 1204363) (lf 1204363)) (node (lf 130304007577765) (lf 16912449603) (lf 130304007577765) (lf 130304007577765)) (node (lf 99135754527523827993837576) (lf 8855392002071987912728) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1908841) (lf 1062972118746890278) (lf 1908841) (lf 1908841))) (node (node (lf 13624500363) (lf 3178801) (lf 13624500363) (lf 13624500363)) (node (lf 16443138213) (lf 918841539252813888) (lf 16443138213) (lf 16443138213)) (node (lf 8781650092566125297806) (lf 1135001675372658728) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057873069) (lf 1071979320820219984) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 2080595979) (lf 3490135) (lf 2080595979) (lf 2080595979)) (node (lf 16711622825) (lf 105564391079976) (lf 16711622825) (lf 16711622825)) (node (lf 1728711) (lf 9150449851752004452406) (lf 1728711) (lf 1728711)) (node (lf 132506789224625) (lf 1153025969217847332) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 31338833174565) (lf 3359103) (lf 31338833174565) (lf 31338833174565)) (node (lf 11806208975238779568176) (lf 138552290541646) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 17248821465) (lf 122604673466376) (lf 17248821465) (lf 17248821465)) (node (lf 113643491687329514818043960) (lf 1099009158747635772) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1613957) (lf 3449251) (lf 1613957) (lf 1613957)) (node (lf 16040419495) (lf 819744752982736926) (lf 16040419495) (lf 16040419495)) (node (lf 8560226109437932765320) (lf 900814494077878302) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108608430249) (lf 1004403883784994864) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 113810124955787) (lf 3211577) (lf 113810124955787) (lf 113810124955787)) (node (lf 93696104730989123407855638) (lf 954875284275494988) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132505178595533) (lf 8265042157312772997160) (lf 132505178595533) (lf 132505178595533)) (node (lf 9298226494919463764140) (lf 1153011673687425032) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1843359) (lf 3195235) (lf 1843359) (lf 1843359)) (node (lf 34638576115739) (lf 15033794656) (lf 34638576115739) (lf 34638576115739)) (node (lf 8120967257) (lf 7527136375461634375738) (lf 8120967257) (lf 8120967257)) (node (lf 16846315699) (lf 828759092486406192) (lf 16846315699) (lf 16846315699))) (node (node (lf 57728186064937) (lf 10603749406) (lf 57728186064937) (lf 57728186064937)) (node (lf 565315) (lf 7379409281792660979736) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 140751649439752) (lf 1925351) (lf 1925351)) (node (lf 9445854497302812229816) (lf 9003074085033454960744) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 13356032135) (lf 3227925) (lf 13356032135) (lf 13356032135)) (node (lf 167130062790696) (lf 878307491728326696) (lf 167130062790696) (lf 167130062790696)) (node (lf 59928820162629) (lf 7084387480700872769566) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150666052578913616040) (lf 1004407182856798264) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1243006692703223812) (lf 3522881) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9076653869361651925158) (lf 1135039060579942512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942163) (lf 1116992774689718326) (lf 942163) (lf 942163)) (node (lf 62129856946281) (lf 140746615652360) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1315073083908046852) (lf 3162479) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 137451504287914) (lf 112162668904506) (lf 137451504287914) (lf 137451504287914)) (node (lf 761931) (lf 9298276008120105762874) (lf 761931) (lf 761931)) (node (lf 139104664576213) (lf 8707718984583891894322) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 101716168319113) (lf 13087752250) (lf 101716168319113) (lf 101716168319113)) (node (lf 125908377247941) (lf 864785696656195608) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564549) (lf 122606955347988) (lf 7852564549) (lf 7852564549)) (lf 16846250171)))) (node (node (node (node (lf 548871) (lf 210014640652350) (lf 548871) (lf 548871)) (node (lf 102815948431499) (lf 15033720928) (lf 102815948431499) (lf 102815948431499)) (node (lf 40136939708425) (lf 8855274908481676066840) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798631) (lf 1071979317867429924) (lf 7986798631) (lf 7986798631))) (node (node (lf 7379454317793297612932) (lf 3162407) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11289920815357025861650) (lf 864793393975787578) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 61028197523471) (lf 9298077834343338311710) (lf 61028197523471) (lf 61028197523471)) (node (lf 68726792478797) (lf 17180549180) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1253401) (lf 3359055) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 105563719991326) (lf 12416639129) (lf 12416639129)) (node (lf 680007) (lf 7084387493895012302902) (lf 680007) (lf 680007)) (node (lf 132507192074417) (lf 17180360724) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11342766215) (lf 3424633) (lf 11342766215) (lf 11342766215)) (node (lf 106115691405471) (lf 136352864600136) (lf 106115691405471) (lf 106115691405471)) (node (lf 8389369941) (lf 9150593979034708475980) (lf 8389369941) (lf 8389369941)) (node (lf 16712130803) (lf 1098986069003108412) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 7158066364012550996100) (lf 9482761497348356702400) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879669927) (lf 107213927677976) (lf 11879669927) (lf 11879669927)) (node (lf 114912455614601) (lf 9298167903037351002136) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129453998121) (lf 1004399485335765034) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1417349) (lf 3326257) (lf 1417349) (lf 1417349)) (node (lf 16376070322) (lf 1116999922857476160) (lf 16376070322) (lf 16376070322)) (node (lf 44535523156041) (lf 9150404808059149271080) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057823949) (lf 1099005867393450088) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1302559) (lf 3440987) (lf 1302559) (lf 1302559)) (node (lf 136901614182553) (lf 116559507521576) (lf 136901614182553) (lf 136901614182553)) (node (lf 2023647) (lf 9150485880549023481910) (lf 2023647) (lf 2023647)) (node (lf 8892402629997261095088) (lf 8560081975002093977638) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 26940786663433) (lf 3473791) (lf 26940786663433) (lf 26940786663433)) (node (lf 1441187618913452080) (lf 138552693194836) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 876645) (lf 1004399483054063624) (lf 876645) (lf 876645)) (node (lf 141303956300009) (lf 1153035866567475262) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 2617319431) (lf 3211529) (lf 2617319431) (lf 2617319431)) (node (lf 12819161231) (lf 837759151492251678) (lf 12819161231) (lf 12819161231)) (node (lf 1663051) (lf 1116987276192055326) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 950373882396278832) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13892706439) (lf 3506491) (lf 13892706439) (lf 13892706439)) (node (lf 105015777091763) (lf 1135019269370642508) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085556937) (lf 8265060171711282511912) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584211047) (lf 1153012773199069192) (lf 7584211047) (lf 7584211047))) (node (node (lf 1843353) (lf 3342691) (lf 1843353) (lf 1843353)) (node (lf 94902964506261946789871642) (lf 102266795671606) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8120901657) (lf 8855301948771138011194) (lf 8120901657) (lf 8120901657)) (node (lf 66528306159701) (lf 936845484885508144) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 101716168335525) (lf 13087604776) (lf 101716168335525) (lf 101716168335525)) (node (lf 1630403) (lf 9150296712871999160344) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 1004396184921784334) (lf 1925315) (lf 1925315)) (node (lf 2056315) (lf 1153055660864077932) (lf 2056315) (lf 2056315)))) (node (node (node (lf 22541666164741) (lf 3424537) (lf 22541666164741) (lf 22541666164741)) (node (lf 1369155863667154984) (lf 107215270019136) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 12249124497688531386436) (lf 7822257243650597011486) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315742795) (lf 1004417078461595704) (lf 7315742795) (lf 7315742795))) (node (node (lf 1237015) (lf 3227973) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 11543969816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990867) (lf 954865387127341114) (lf 1990867) (lf 1990867)) (node (lf 62129856913457) (lf 7674728314962298044424) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1315106069256880132) (lf 3342703) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1423205656265465914) (lf 131953878499386) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 679963) (lf 8265060184905422045248) (lf 679963) (lf 679963)) (node (lf 139104933028053) (lf 1044936275599523896) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 128105521225897) (lf 13087801408) (lf 128105521225897) (lf 128105521225897)) (node (lf 7822338331541218279556) (lf 1008900884732313624) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443580645) (lf 122608297689108) (lf 16443580645) (lf 16443580645)) (lf 14020088513050675347548)))) (node (node (node (node (lf 1106053) (lf 141304224751809) (lf 1106053) (lf 1106053)) (node (lf 8633913990596238000266) (lf 16107462768) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729796874309) (lf 9150449835259330035736) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 1004399485067329574) (lf 15638257863) (lf 15638257863))) (node (node (lf 2885804043) (lf 3309863) (lf 2885804043) (lf 2885804043)) (node (lf 12550824083) (lf 1008908582051905594) (lf 12550824083) (lf 12550824083)) (node (lf 12322920481182758518798) (lf 8855446048566051340318) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 68726792429645) (lf 1004417078864248894) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10330573011789929414664) (lf 3391829) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 136902151184567) (lf 116558836432926) (lf 136902151184567) (lf 136902151184567)) (node (lf 581655) (lf 8855274924974350483510) (lf 581655) (lf 581655)) (node (lf 141303419347177) (lf 6494001601647080685604) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 127004935774343) (lf 3187075) (lf 127004935774343) (lf 127004935774343)) (node (lf 12819325087) (lf 123158993305676) (lf 12819325087) (lf 12819325087)) (node (lf 1826975) (lf 9298276019115222040654) (lf 1826975) (lf 1826975)) (node (lf 16577781943) (lf 1071971067906097212) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (node (lf 12819243175) (lf 918841536568459288) (lf 12819243175) (lf 12819243175)) (node (lf 128107668906181) (lf 6862945487022662680606) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807751456828358694338600) (lf 1004410480452206634) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1171471) (lf 3277107) (lf 1171471) (lf 1171471)) (node (lf 34638441930803) (lf 954873077803057187) (lf 34638441930803) (lf 34638441930803)) (node (lf 62127843434569) (lf 7822257249148155150376) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057627309) (lf 140753462091886) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1288063580369010702) (lf 3375457) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 34638710399019) (lf 138549740404776) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023575) (lf 8265096208204882935862) (lf 2023575) (lf 2023575)) (node (lf 1990771) (lf 140748628918310) (lf 1990771) (lf 1990771))) (node (node (lf 57727112241161) (lf 1335363) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953575601) (lf 136355548954736) (lf 12953575601) (lf 12953575601)) (node (lf 843843) (lf 1004407179635572744) (lf 843843) (lf 843843)) (node (lf 141303956283577) (lf 8560226106682844512324) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 4765048839) (lf 3162383) (lf 4765048839) (lf 4765048839)) (node (lf 855780697633505422) (lf 900827138461597726) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 99740291179273090748661770) (lf 7379517371482252951582) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803241) (lf 1071979318672736304) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1543675923) (lf 3277117) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 1135020368882270286) (lf 101717107859607) (lf 101717107859607)) (node (lf 8855446076609906966728) (lf 9150593959243499175976) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13503521126143666995278) (lf 1153018270757289992) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 319523) (lf 3309929) (lf 319523) (lf 319523)) (node (lf 94905178124557991190806554) (lf 113261912113206) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564368537) (lf 9298059835337991585850) (lf 14564368537) (lf 14564368537)) (node (lf 66528306045013) (lf 1153025970023153712) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 97318121824393) (lf 1597612) (lf 97318121824393) (lf 97318121824393)) (node (lf 55531042054213) (lf 7084306412609045069848) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 1004407180038225934) (lf 1876069) (lf 1876069)) (lf 8389615675))) (node (node (node (lf 79791760605869319544422404) (lf 3359007) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12953460905) (lf 123156846370912) (lf 12953460905) (lf 12953460905)) (node (lf 13758980293) (lf 9297996769550045495326) (lf 13758980293) (lf 13758980293)) (node (lf 16040960235) (lf 1099000916973879352) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080563207) (lf 3375433) (lf 2080563207) (lf 2080563207)) (node (lf 66524816023607) (lf 109961363914776) (lf 66524816023607) (lf 66524816023607)) (node (lf 64327672045589) (lf 1116998272247857216) (lf 64327672045589) (lf 64327672045589)) (node (lf 62129722499121) (lf 8707800026287440527368) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 15369314469) (lf 3391859) (lf 15369314469) (lf 15369314469)) (node (lf 35738356244535) (lf 112163071557696) (lf 35738356244535) (lf 35738356244535)) (node (lf 12765696388744587329562) (lf 9298167925027583557696) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 139104664461525) (lf 1153025970560024632) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8560118009301034123428) (lf 13423370312) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1630279) (lf 6863008534118911098904) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 17181696020) (lf 15906676933) (lf 15906676933)) (lf 139105067245805)))) (node (node (node (node (lf 1597573) (lf 141303956250849) (lf 1597573) (lf 1597573)) (node (lf 11611234469) (lf 16644333688) (lf 11611234469) (lf 11611234469)) (node (lf 57729259970569) (lf 8265060162915189489688) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 1004407181648838694) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171595) (lf 3244331) (lf 1171595) (lf 1171595)) (node (lf 133603213631667) (lf 900825483422728227) (lf 133603213631667) (lf 133603213631667)) (node (lf 131405666967695) (lf 9298239963929923944478) (lf 131405666967695) (lf 131405666967695)) (node (lf 13429788191944845590604) (lf 1099000917376532542) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 12416393353) (lf 3359063) (lf 12416393353) (lf 12416393353)) (node (lf 12953526441) (lf 138549069316126) (lf 12953526441) (lf 12953526441)) (node (lf 1827033) (lf 7527136373262611120182) (lf 1827033) (lf 1827033)) (node (lf 141303419347121) (lf 1153018272636338212) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 127005875298439) (lf 3416479) (lf 127005875298439) (lf 127005875298439)) (node (lf 35738356260921) (lf 116562057658446) (lf 35738356260921) (lf 35738356260921)) (node (lf 193520556802136) (lf 9298240000213807661152) (lf 193520556802136) (lf 193520556802136)) (node (lf 66527500640313) (lf 140753058463804) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1122437) (lf 3293443) (lf 1122437) (lf 1122437)) (node (lf 16040583345) (lf 878294296917508126) (lf 16040583345) (lf 16040583345)) (node (lf 128107132035209) (lf 8264898036627138740254) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789404873) (lf 1071979318270083114) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1216014781350232070) (lf 3424567) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 31339772698647) (lf 1080973874818842696) (lf 31339772698647) (lf 31339772698647)) (node (lf 62128917192781) (lf 7822284270745919422504) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368016167116) (lf 6125057697579801018376) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12819095695) (lf 3490145) (lf 12819095695) (lf 12819095695)) (node (lf 33539064487963) (lf 13423181896) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973385289) (lf 9150593966940080570422) (lf 5973385289) (lf 5973385289)) (node (lf 16577896691) (lf 1062942977796046890) (lf 16577896691) (lf 16577896691))) (node (node (lf 31338833158153) (lf 10939990040) (lf 31338833158153) (lf 31338833158153)) (node (lf 17248559289) (lf 774706007527112728) (lf 17248559289) (lf 17248559289)) (node (lf 1892581) (lf 1044957718224109576) (lf 1892581) (lf 1892581)) (node (lf 141303956054201) (lf 1153049061915164752) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 13355786375) (lf 3326223) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176731336846) (lf 1008913529518686238) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 13893197963) (lf 8264961087021922041886) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052579048063144) (lf 1004407182454145074) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 82814444134824463330082835) (lf 3408193) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 100617327796375) (lf 1080987068958376032) (lf 100617327796375) (lf 100617327796375)) (node (lf 1080987069898670280) (lf 927841590339813430) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16175194343) (lf 7674674271766769500168) (lf 16175194343) (lf 16175194343))) (node (node (lf 1368227) (lf 3244397) (lf 1368227) (lf 1368227)) (node (lf 138001260109995) (lf 136351656640566) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564270233) (lf 8855446063959214129210) (lf 14564270233) (lf 14564270233)) (node (lf 13724936101522781798484) (lf 1153055656837546032) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 128104447402121) (lf 13087719478) (lf 128104447402121) (lf 128104447402121)) (node (lf 97926681115941660810297348) (lf 8264898033328603856920) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 1062972117136277518) (lf 7047258149) (lf 7047258149)) (lf 16980599027))) (node (node (node (lf 110511187370119) (lf 3490079) (lf 110511187370119) (lf 110511187370119)) (node (lf 132503030833321) (lf 138551552737404) (lf 132503030833321) (lf 132503030833321)) (node (lf 15906480325) (lf 7822320294045380313118) (lf 15906480325) (lf 15906480325)) (node (lf 16846282987) (lf 122608700391484) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268893319) (lf 3490121) (lf 10268893319) (lf 10268893319)) (node (lf 35737953443865) (lf 123155503644696) (lf 35737953443865) (lf 35737953443865)) (node (lf 102762974726248130400632852) (lf 1008922876307046484) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488510795824) (lf 1153055654153191432) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 8412490009117514285188) (lf 3195253) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592311) (lf 131954281152576) (lf 4362592311) (lf 4362592311)) (node (lf 1728715) (lf 9298077857433082495048) (lf 1728715) (lf 1728715)) (node (lf 9298276040563618513108) (lf 1153051259327840312) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1400875) (lf 13825064995) (lf 1400875) (lf 1400875)) (node (lf 13893181639) (lf 8264961083723387158552) (lf 13893181639) (lf 13893181639)) (node (lf 15369543845) (lf 1004400584444756004) (lf 15369543845) (lf 15369543845)) (lf 140754468946156))))) (node (node (node (node (node (lf 155653) (lf 210014909153390) (lf 155653) (lf 155653)) (node (lf 12550774955) (lf 14227767363) (lf 12550774955) (lf 12550774955)) (node (lf 8486430125394151096454) (lf 7379535382582227583000) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274535) (lf 1004417077119418404) (lf 7047274535) (lf 7047274535))) (node (node (lf 756688309476966532) (lf 3260709) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11289668611578869858322) (lf 927848737836482614) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 61028331806735) (lf 8265060166213724373022) (lf 61028331806735) (lf 61028331806735)) (node (lf 9224444023324234301610) (lf 129757338239036) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12282224791) (lf 3440973) (lf 12282224791) (lf 12282224791)) (node (lf 11511308769138242404392) (lf 11544018974) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 729159) (lf 1135030262943416416) (lf 729159) (lf 729159)) (node (lf 132507192107185) (lf 101159096746004) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 88859811120682653817520134) (lf 3252619) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4228309023) (lf 116561655005256) (lf 4228309023) (lf 4228309023)) (node (lf 6510321741) (lf 9298167929425630068808) (lf 6510321741) (lf 6510321741)) (node (lf 7986896951) (lf 1098982770468175932) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 1335435) (lf 1157563659344150720) (lf 1335435) (lf 1335435)) (node (lf 15906250925) (lf 16913031292) (lf 15906250925) (lf 15906250925)) (node (lf 99135754527527676485877768) (lf 9150539907251877609496) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500738633) (lf 1071979318001647654) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1417355) (lf 3211569) (lf 1417355) (lf 1417355)) (node (lf 16443187365) (lf 954870336271843392) (lf 16443187365) (lf 16443187365)) (node (lf 8781650092566125265038) (lf 6863008542915004121128) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104127639757) (lf 140751650029648) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3959676955) (lf 3539287) (lf 3959676955) (lf 3959676955)) (node (lf 16711622809) (lf 109962437656616) (lf 16711622809) (lf 16711622809)) (node (lf 2023635) (lf 9298023804341949300790) (lf 2023635) (lf 2023635)) (node (lf 141303419117745) (lf 1153029267752779812) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 22542605918217) (lf 3383707) (lf 22542605918217) (lf 22542605918217)) (node (lf 1441187619047702584) (lf 123159530176596) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17248821457) (lf 1004392885984198664) (lf 17248821457) (lf 17248821457)) (node (lf 13872496543862660726840) (lf 140753461166140) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 13221798021) (lf 13221798021)) (node (lf 12819193999) (lf 819741998096760862) (lf 12819193999) (lf 12819193999)) (node (lf 8560262138234951729288) (lf 954857689606422558) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803301) (lf 122607358148656) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13892706443) (lf 3277113) (lf 13892706443) (lf 13892706443)) (node (lf 93696104703966975552176150) (lf 1008918479804039244) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709085573321) (lf 8855337967672552390696) (lf 123709085573321) (lf 123709085573321)) (node (lf 9298240007367613317292) (lf 6494001586253917896712) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12953313433) (lf 3228003) (lf 12953313433) (lf 12953313433)) (node (lf 67624193450027) (lf 16107536496) (lf 67624193450027) (lf 67624193450027)) (node (lf 6510288921) (lf 7600923351756606799930) (lf 6510288921) (lf 6510288921)) (node (lf 9224480056519836713138) (lf 7674674293757002055728) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 57727649128457) (lf 13087522846) (lf 57727649128457) (lf 57727649128457)) (node (lf 581699) (lf 7526983234382605828120) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 140752454746120) (lf 1990887) (lf 1990887)) (node (lf 9187586568371679461560) (lf 1153051262549065832) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 7305658333200028598407) (lf 3277077) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1369155863667154984) (lf 1008913530189774888) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 59929625468997) (lf 7379535385880762466334) (lf 59929625468997) (lf 59929625468997)) (node (lf 1925227) (lf 950367285863284792) (lf 1925227) (lf 1925227))) (node (node (lf 10182981044251920580612) (lf 3547567) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653869361651925142) (lf 1135043458626453624) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 679955) (lf 1135007173199233078) (lf 679955) (lf 679955)) (node (lf 62129856946257) (lf 7231979435594699227144) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1315106069458231330) (lf 3211631) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 68723839311931) (lf 113262180548666) (lf 68723839311931) (lf 68723839311931)) (node (lf 1007709) (lf 8855337980866691924032) (lf 1007709) (lf 1007709)) (node (lf 16980549875) (lf 1153051258925187122) (lf 16980549875) (lf 16980549875))) (node (node (lf 128105521160357) (lf 12885426211) (lf 128105521160357) (lf 128105521160357)) (node (lf 117111747289221) (lf 900814493675225112) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564517) (lf 122607358050324) (lf 7852564517) (lf 7852564517)) (lf 1135045111048913082)))) (node (node (node (node (lf 155659) (lf 1720442135784570942) (lf 155659) (lf 155659)) (node (lf 129205167038635) (lf 15033172035) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729796874311) (lf 9150422813661565763608) (lf 57729796874311) (lf 57729796874311)) (node (lf 6912794663) (lf 1099000915631702052) (lf 6912794663) (lf 6912794663))) (node (node (lf 900812294652502150) (lf 3211559) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12550856883) (lf 878307492936286266) (lf 12550856883) (lf 12550856883)) (node (lf 12322920481182758551622) (lf 7822347315643144585246) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 68727060930661) (lf 17181597756) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13745439023113) (lf 3457359) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622839) (lf 109961766567966) (lf 16711622839) (lf 16711622839)) (node (lf 974931) (lf 7379535399074901999670) (lf 974931) (lf 974931)) (node (lf 141303419363537) (lf 140750642249748) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 15503532199) (lf 3449251) (lf 15503532199) (lf 15503532199)) (node (lf 12953575607) (lf 138551887888456) (lf 12953575607) (lf 12953575607)) (node (lf 8389369933) (lf 9298167931624653324364) (lf 8389369933) (lf 8389369933)) (node (lf 16712130791) (lf 140750642249788) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1089541) (lf 3162371) (lf 1089541) (lf 1089541)) (node (lf 12819243179) (lf 878301993096364056) (lf 12819243179) (lf 12819243179)) (node (lf 128106595147913) (lf 9298239960631389061144) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500509225) (lf 1004403883382341674) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1679493) (lf 3162419) (lf 1679493) (lf 1679493)) (node (lf 16376021156) (lf 1135014321366990912) (lf 16376021156) (lf 16376021156)) (node (lf 53331750412365) (lf 9297978760649094119464) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057823917) (lf 140753059438696) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 34636696870927) (lf 3490139) (lf 34636696870927) (lf 34636696870927)) (node (lf 9150449853405433495704) (lf 123156577386536) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1826967) (lf 9298059833138968330294) (lf 1826967) (lf 1826967)) (node (lf 9445818464107209818288) (lf 1153018272770555942) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 57727649128487) (lf 3506559) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115691389105) (lf 131956428636256) (lf 106115691389105) (lf 106115691389105)) (node (lf 942181) (lf 1004400582565707784) (lf 942181) (lf 942181)) (node (lf 141303956299961) (lf 1153049060707205182) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 2617368583) (lf 3227913) (lf 2617368583) (lf 2617368583)) (node (lf 16040583335) (lf 837756396606275614) (lf 16040583335) (lf 16040583335)) (node (lf 5302231115) (lf 1135001674701570078) (lf 5302231115) (lf 5302231115)) (node (lf 136904835899561) (lf 1004417077924724784) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13892837519) (lf 3178813) (lf 13892837519) (lf 13892837519)) (node (lf 101717107957927) (lf 954876383787122766) (lf 101717107957927) (lf 101717107957927)) (node (lf 132505178579145) (lf 9298086847040151207976) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584211023) (lf 7674611221371986198536) (lf 7584211023) (lf 7584211023))) (node (node (lf 1843393) (lf 3178857) (lf 1843393) (lf 1843393)) (node (lf 94905178124558541550665770) (lf 105565330604086) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101272277) (lf 9298023806540972556346) (lf 15101272277) (lf 15101272277)) (node (lf 68727329415253) (lf 1062946276330930224) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 92919941079177) (lf 1409059) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663171) (lf 9297870665461944008728) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 1004399483456716814) (lf 1990851) (lf 1990851)) (lf 1024123))) (node (node (node (lf 40134926082057) (lf 3473689) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686313) (lf 109964250415176) (lf 11879686313) (lf 11879686313)) (node (lf 12249124504285802504266) (lf 8264979101420431556638) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7315742763) (lf 1044957721445335096) (lf 7315742763) (lf 7315742763))) (node (node (lf 2080579607) (lf 3260741) (lf 2080579607) (lf 2080579607)) (node (lf 1515577) (lf 100065759117336) (lf 1515577) (lf 1515577)) (node (lf 1728659) (lf 1008908582655885370) (lf 1728659) (lf 1728659)) (node (lf 62129856716849) (lf 9002893888271801679880) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11611218085) (lf 3457393) (lf 11611218085) (lf 11611218085)) (node (lf 173731159187514) (lf 136351925076026) (lf 173731159187514) (lf 173731159187514)) (node (lf 1007691) (lf 8855355995265201438784) (lf 1007691) (lf 1007691)) (node (lf 16980582645) (lf 1062950674377441336) (lf 16980582645) (lf 16980582645))) (node (node (lf 128104984289417) (lf 13422362659) (lf 128104984289417) (lf 128104984289417)) (node (lf 8412634141899923931268) (lf 1080958478770372632) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 122608700391444) (lf 15638241477) (lf 15638241477)) (lf 14020088513050675216444)))) (node (node (node (node (lf 1138821) (lf 141304224686305) (lf 1138821) (lf 1138821)) (node (lf 97318390292645) (lf 16107044931) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120437257) (lf 7822320290746845429784) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 1004400584578973734) (lf 15638257831) (lf 15638257831))) (node (node (lf 5033287691) (lf 3326247) (lf 5033287691) (lf 5033287691)) (node (lf 16308986035) (lf 1008913531397734458) (lf 16308986035) (lf 16308986035)) (node (lf 12322920480632667160590) (lf 9150593953745941037086) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 110016824881924623630630988) (lf 1044957721847988286) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10330573028832560988180) (lf 3424597) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 101717107875993) (lf 123155906297886) (lf 101717107875993) (lf 101717107875993)) (node (lf 974871) (lf 9150422830154240180278) (lf 974871) (lf 974871)) (node (lf 132507057856721) (lf 8560036937906308562980) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12282290311) (lf 3219847) (lf 12282290311) (lf 12282290311)) (node (lf 12819292319) (lf 131955086458956) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 9150593983432754987092) (lf 1843297) (lf 1843297)) (node (lf 1117028513516142774) (lf 140751447654460) (lf 1117028513516142774) (lf 1117028513516142774)))) (node (node (node (lf 2483200005) (lf 3227907) (lf 2483200005) (lf 2483200005)) (node (lf 11879637135) (lf 954870333587488792) (lf 11879637135) (lf 11879637135)) (node (lf 128106595131529) (lf 7084306415907579953182) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751488355205487591464) (lf 1004417077522071594) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 43432789794827) (lf 3309875) (lf 43432789794827) (lf 43432789794827)) (node (lf 31339772796967) (lf 954873077803057219) (lf 31339772796967) (lf 31339772796967)) (node (lf 62128917192783) (lf 8264979106917989695528) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127590605) (lf 140753864745076) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1288063580368977934) (lf 3408225) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 34638710399003) (lf 12215222326) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076798002143725928598) (lf 9150539923744552026166) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8255348851) (lf 8707664936990316838954) (lf 8255348851) (lf 8255348851))) (node (node (lf 31339370061861) (lf 107212584542232) (lf 31339370061861) (lf 31339370061861)) (node (lf 141300197744817) (lf 138554572243056) (lf 141300197744817) (lf 141300197744817)) (node (lf 942187) (lf 936823494854443016) (lf 942187) (lf 942187)) (node (lf 136905641238713) (lf 1153035866970128452) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 9597689991) (lf 3211535) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176731369638) (lf 927848736225869854) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 13893214411) (lf 7527091324072197799966) (lf 13893214411) (lf 13893214411)) (node (lf 132506789159081) (lf 1099000916437008432) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1812111379) (lf 3326269) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669479) (lf 1008922877850550356) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008921229322191048) (lf 9298167911833444024360) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 132507192090831) (lf 7674647250169005228040) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 352291) (lf 3342697) (lf 352291) (lf 352291)) (node (lf 105015911276715) (lf 116560447045686) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272265) (lf 8265060181606887161914) (lf 15101272265) (lf 15101272265)) (node (lf 68727329300565) (lf 1153029268558086192) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 128104984289447) (lf 12214255651) (lf 128104984289447) (lf 128104984289447)) (node (lf 55531042086981) (lf 7379454317788934766616) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315726437) (lf 1004410478573158414) (lf 7315726437) (lf 7315726437)) (lf 1007731))) (node (node (node (lf 9740205152083657170950) (lf 3408159) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 16174686377) (lf 123158389948512) (lf 16174686377) (lf 16174686377)) (node (lf 15906480331) (lf 8265006123018195828766) (lf 15906480331) (lf 15906480331)) (node (lf 16846266603) (lf 140752455139384) (lf 16846266603) (lf 16846266603))) (node (node (lf 3691241495) (lf 3408201) (lf 3691241495) (lf 3691241495)) (node (lf 31339772715033) (lf 112160387203096) (lf 31339772715033) (lf 31339772715033)) (node (lf 64327135043605) (lf 1080973873275338824) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129454063665) (lf 8781587002582412951560) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11611185285) (lf 3424627) (lf 11611185285) (lf 11611185285)) (node (lf 35738356244511) (lf 113262583201856) (lf 35738356244511) (lf 35738356244511)) (node (lf 1827027) (lf 9150666030031676768320) (lf 1827027) (lf 1827027)) (node (lf 16980549861) (lf 7674728341350577111096) (lf 16980549861) (lf 16980549861))) (node (node (lf 8560081976655523119240) (lf 13691543628) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5302198343) (lf 7084369463003828371480) (lf 5302198343) (lf 5302198343)) (node (lf 15906676901) (lf 1004393987374891044) (lf 15906676901) (lf 15906676901)) (lf 141304224719085)))) (node (node (node (node (lf 1138823) (lf 141303956250817) (lf 1138823) (lf 1138823)) (node (lf 130303739125925) (lf 16643981379) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729796874249) (lf 8855355973274968883224) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 1004410480183771174) (lf 16577781927) (lf 16577781927))) (node (node (lf 1400971) (lf 3260715) (lf 1400971) (lf 1400971)) (node (lf 8929061901273685835922) (lf 900825489529700416) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 131405532717199) (lf 9298275992726942973982) (lf 131405532717199) (lf 131405532717199)) (node (lf 13429788193594314358860) (lf 140751649882174) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 119309428007049) (lf 3408215) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953526425) (lf 11544100904) (lf 12953526425) (lf 12953526425)) (node (lf 1777863) (lf 7822284278442500816950) (lf 1777863) (lf 1777863)) (node (lf 132507057660081) (lf 855774093315112996) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 8486322021408760414342) (lf 3441021) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35738356260913) (lf 123159127523406) (lf 35738356260913) (lf 35738356260913)) (node (lf 193520556802128) (lf 9298276029010826690656) (lf 193520556802128) (lf 193520556802128)) (node (lf 13872496543863466164312) (lf 1071986461069115452) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 11074084997) (lf 11074084997)) (node (lf 16040468623) (lf 94568603475998) (lf 16040468623) (lf 16040468623)) (node (lf 128107668906121) (lf 8855193846986918133790) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789404841) (lf 1099000916034355242) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1216014782356905990) (lf 3506487) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 65424767508519) (lf 1117002671837872200) (lf 65424767508519) (lf 65424767508519)) (node (lf 62128917192777) (lf 8855301938875533361192) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007368016167084) (lf 6493992579054663139336) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 999903581552427150) (lf 3514795) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 33539064422427) (lf 13691617356) (lf 33539064422427) (lf 33539064422427)) (node (lf 8120901717) (lf 9298167919530025418806) (lf 8120901717) (lf 8120901717)) (node (lf 16846332147) (lf 1098971775351881770) (lf 16846332147) (lf 16846332147))) (node (node (lf 57728185999397) (lf 10201096216) (lf 57728185999397) (lf 57728185999397)) (node (lf 17248559281) (lf 6715326495137909162008) (lf 17248559281) (lf 17248559281)) (node (lf 1925349) (lf 1062972116733624328) (lf 1925349) (lf 1925349)) (node (lf 136904835801273) (lf 1153051260938453072) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 11208351879) (lf 3424531) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176328683662) (lf 1080971123556745246) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8634004080183119200394) (lf 8855256897381701435422) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8855486620552901755048) (lf 1044957721042681906) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 115460667523219) (lf 3440961) (lf 115460667523219) (lf 115460667523219)) (node (lf 135801968418983) (lf 1117015865977405536) (lf 135801968418983) (lf 135801968418983)) (node (lf 1080987069898653896) (lf 954863188104085558) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16175194319) (lf 1153022668803866632) (lf 16175194319) (lf 16175194319))) (node (node (lf 1400995) (lf 3260781) (lf 1400995) (lf 1400995)) (node (lf 104466155454634) (lf 138550679928886) (lf 104466155454634) (lf 104466155454634)) (node (lf 16711884953) (lf 9150593969139103825978) (lf 16711884953) (lf 16711884953)) (node (lf 13724936103172250566740) (lf 828760191998033970) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 101716705222821) (lf 12482723875) (lf 101716705222821) (lf 101716705222821)) (node (lf 97926681115943859833552900) (lf 9150341748868272947224) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 1071979316391034894) (lf 7852630117) (lf 7852630117)) (lf 16980599019))) (node (node (node (lf 110512261111943) (lf 3522847) (lf 110512261111943) (lf 110512261111943)) (node (lf 132504104607917) (lf 864791188308672547) (lf 132504104607917) (lf 132504104607917)) (node (lf 1062963875027697860) (lf 8265042151815214858270) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16040943819) (lf 116012436029500) (lf 16040943819) (lf 16040943819))) (node (node (lf 12282175639) (lf 3539273) (lf 12282175639) (lf 12282175639)) (node (lf 66524816023593) (lf 131951596797976) (lf 66524816023593) (lf 66524816023593)) (node (lf 1098997070630109380) (lf 1117009267364134996) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 13577312604388730732592) (lf 828740400788733966) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1368103) (lf 3228021) (lf 1368103) (lf 1368103)) (node (lf 4362592287) (lf 136352327729216) (lf 4362592287) (lf 4362592287)) (node (lf 2056403) (lf 7822347338732888768584) (lf 2056403) (lf 2056403)) (node (lf 2023543) (lf 1153052358839484472) (lf 2023543) (lf 2023543))) (node (node (lf 1342104577679573002) (lf 13825065027) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 15503794375) (lf 8855256894083166552088) (lf 15503794375) (lf 15503794375)) (node (lf 1892455) (lf 1004403882979688484) (lf 1892455) (lf 1892455)) (lf 139105000128748))))) (node (node (node (node (node (lf 90119) (lf 210014909153342) (lf 90119) (lf 90119)) (node (lf 11611234443) (lf 14228676692) (lf 11611234443) (lf 11611234443)) (node (lf 1646665) (lf 7527109335172172431384) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 1044957720103157796) (lf 7449927751) (lf 7449927751))) (node (node (lf 900803497552822404) (lf 3309861) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11289920815357227327522) (lf 954870335600754742) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 43435743043599) (lf 8855355976573503766558) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941613) (lf 130856849883196) (lf 1941613) (lf 1941613))) (node (node (lf 12282159239) (lf 3457357) (lf 12282159239) (lf 12282159239)) (node (lf 12953526455) (lf 100066161770526) (lf 12953526455) (lf 12953526455)) (node (lf 974937) (lf 1117024660526923888) (lf 974937) (lf 974937)) (node (lf 141303419363561) (lf 104457765879828) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10847144912192639614982) (lf 3375481) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 106115691405495) (lf 123158724870216) (lf 106115691405495) (lf 106115691405495)) (node (lf 8389402717) (lf 9298239987019668127816) (lf 8389402717) (lf 8389402717)) (node (lf 974951) (lf 140750239547452) (lf 974951) (lf 974951)))) (node (node (node (lf 1597579) (lf 1157563658807279808) (lf 1597579) (lf 1597579)) (node (lf 15906218149) (lf 878288798956634136) (lf 15906218149) (lf 15906218149)) (node (lf 99135754527527676485861384) (lf 8855446045267516456984) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642313) (lf 1099000915765919782) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1679499) (lf 3244337) (lf 1679499) (lf 1679499)) (node (lf 12349489316) (lf 1008913531800387648) (lf 12349489316) (lf 12349489316)) (node (lf 8781650092016033906830) (lf 7084369471799921393704) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127639725) (lf 1062977070374420584) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3959644179) (lf 3359067) (lf 3959644179) (lf 3959644179)) (node (lf 136902151184553) (lf 112161460944936) (lf 136902151184553) (lf 136902151184553)) (node (lf 1728663) (lf 7822320307239519846454) (lf 1728663) (lf 1728663)) (node (lf 9445818464107210014928) (lf 1153051257985663012) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 57727112241189) (lf 3408255) (lf 57727112241189) (lf 57727112241189)) (node (lf 1441187619047702576) (lf 131955623329876) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1153045214564909264) (lf 1004393985495842824) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 13872496542763149099064) (lf 140753863868476) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 16040583339) (lf 878301993499017246) (lf 16040583339) (lf 16040583339)) (node (lf 8560262142083443769480) (lf 1008900885134966814) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789388489) (lf 1004407182319927344) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10671480967) (lf 3359035) (lf 10671480967) (lf 10671480967)) (node (lf 93696104730989123407757334) (lf 1080976073842098252) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132505178595529) (lf 9150485872852442087464) (lf 132505178595529) (lf 132505178595529)) (node (lf 1957999) (lf 7674593206973476683784) (lf 1957999) (lf 1957999))) (node (node (lf 15100797081) (lf 3260771) (lf 15100797081) (lf 15100797081)) (node (lf 32439015923739) (lf 16644407416) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120901705) (lf 7822284280641524072506) (lf 8120901705) (lf 8120901705)) (node (lf 2007157) (lf 1153022671488221232) (lf 2007157) (lf 2007157))) (node (node (lf 57728185999369) (lf 11275624488) (lf 57728185999369) (lf 57728185999369)) (node (lf 614467) (lf 7822131139562495524888) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 1004392886386851854) (lf 1892547) (lf 1892547)) (node (lf 9445854497302006923448) (lf 1153052362060709992) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 1122313) (lf 3293461) (lf 1122313) (lf 1122313)) (node (lf 167133284016168) (lf 1080971124227833896) (lf 167133284016168) (lf 167133284016168)) (node (lf 100344827939109294114947140) (lf 7527109338470707314718) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976939) (lf 1004410481391730744) (lf 7449976939) (lf 7449976939))) (node (node (lf 1243039678052057092) (lf 3178821) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 9076626847213796245654) (lf 86871619387416) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1745107) (lf 864793394579767354) (lf 1745107) (lf 1745107)) (node (lf 62129856946225) (lf 7674701293364533772296) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10773348921001831055364) (lf 3244399) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 173727132655674) (lf 116560715481146) (lf 173727132655674) (lf 173727132655674)) (node (lf 761883) (lf 9298059838636526469184) (lf 761883) (lf 761883)) (node (lf 16443662549) (lf 855785088431390776) (lf 16443662549) (lf 16443662549))) (node (node (lf 128104447385737) (lf 12886237248) (lf 128104447385737) (lf 128104447385737)) (node (lf 125908377182341) (lf 927836091439497240) (lf 125908377182341) (lf 125908377182341)) (node (lf 6778560549) (lf 122607894986772) (lf 6778560549) (lf 6778560549)) (lf 2072701)))) (node (node (node (node (lf 548875) (lf 141304224751857) (lf 548875) (lf 548875)) (node (lf 12550758539) (lf 15033983072) (lf 12550758539) (lf 12550758539)) (node (lf 44535120453641) (lf 9297996766251510611992) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040927463) (lf 140752454975524) (lf 16040927463) (lf 16040927463))) (node (node (lf 900812294652502148) (lf 3227943) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12282388627) (lf 900822190994817082) (lf 12282388627) (lf 12282388627)) (node (lf 12322785372643846045710) (lf 8265096195010743402526) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 62129722662989) (lf 17181696060) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 31337759301653) (lf 3539279) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288719529) (lf 112160789856286) (lf 106115288719529) (lf 106115288719529)) (node (lf 679959) (lf 7600896327959819272246) (lf 679959) (lf 679959)) (node (lf 141303419363505) (lf 140753326931988) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 100616656707719) (lf 3506553) (lf 100616656707719) (lf 100616656707719)) (node (lf 12819325111) (lf 113263388508236) (lf 12819325111) (lf 12819325111)) (node (lf 1843423) (lf 9150666036628746534988) (lf 1843423) (lf 1843423)) (node (lf 16712130743) (lf 1044949469739221052) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (node (lf 11879669903) (lf 878307490654584856) (lf 11879669903) (lf 11879669903)) (node (lf 128107132035269) (lf 9298275989428408090648) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205487820840) (lf 122606955495466) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1679533) (lf 3195187) (lf 1679533) (lf 1679533)) (node (lf 16376070308) (lf 918844288233209928) (lf 16376070308) (lf 16376070308)) (node (lf 62127843434573) (lf 7084387486198430908456) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091597) (lf 1071986468652433516) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1288046537603203086) (lf 3539291) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1531963) (lf 131952670539816) (lf 1531963) (lf 1531963)) (node (lf 2023623) (lf 8265060179407863906358) (lf 2023623) (lf 2023623)) (node (lf 9445818464106941382832) (lf 828753594928267302) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 31338833174537) (lf 3539327) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953575609) (lf 136354475212896) (lf 12953575609) (lf 12953575609)) (node (lf 876647) (lf 1004403881100640264) (lf 876647) (lf 876647)) (node (lf 136905775456441) (lf 1153051259730493502) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 4764852231) (lf 3293449) (lf 4764852231) (lf 4764852231)) (node (lf 16040386703) (lf 878304192522305566) (lf 16040386703) (lf 16040386703)) (node (lf 7181279307) (lf 6863008537417445982238) (lf 7181279307) (lf 7181279307)) (node (lf 128108474212521) (lf 1044957720908464176) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 927828394254614662) (lf 3195197) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105015777091751) (lf 1008919579315667022) (lf 105015777091751) (lf 105015777091751)) (node (lf 132506252353741) (lf 8265096200508301541416) (lf 132506252353741) (lf 132506252353741)) (node (lf 7449960527) (lf 7674638242969750470664) (lf 7449960527) (lf 7449960527))) (node (node (lf 123158188507288) (lf 3211625) (lf 123158188507288) (lf 123158188507288)) (node (lf 94905178124558541550665754) (lf 109963377180726) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564368585) (lf 7822320309438543102010) (lf 14564368585) (lf 14564368585)) (node (lf 68727597867109) (lf 1098975073886765104) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 128104447402149) (lf 1409187) (lf 128104447402149) (lf 128104447402149)) (node (lf 1613893) (lf 6715371531134182948888) (lf 1613893) (lf 1613893)) (node (lf 1597603) (lf 1004403881503293454) (lf 1597603) (lf 1597603)) (lf 8389615731))) (node (node (node (lf 9740061028098481635332) (lf 3490073) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12953460909) (lf 112163273670732) (lf 12953460909) (lf 12953460909)) (node (lf 12249124504285601153092) (lf 8855274911780210950174) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7449960491) (lf 1062972119954849848) (lf 7449960491) (lf 7449960491))) (node (node (lf 3691192343) (lf 3293509) (lf 3691192343) (lf 3691192343)) (node (lf 35737953558569) (lf 102264782405656) (lf 35737953558569) (lf 35737953558569)) (node (lf 1744981) (lf 1080966176693944378) (lf 1744981) (lf 1744981)) (node (lf 62129722695761) (lf 1153029265873731592) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 125905692598437) (lf 3482023) (lf 125905692598437) (lf 125905692598437)) (node (lf 173731159212093) (lf 138550948364346) (lf 173731159212093) (lf 173731159212093)) (node (lf 614427) (lf 9298077853035035983936) (lf 614427) (lf 614427)) (node (lf 16712114405) (lf 1071957873766400056) (lf 16712114405) (lf 16712114405))) (node (node (lf 128105521160329) (lf 13423108168) (lf 128105521160329) (lf 128105521160329)) (node (lf 8412670170696942895236) (lf 1116987275789402136) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 127558314950676) (lf 15638241445) (lf 15638241445)) (lf 14020088513050138345532)))) (node (node (node (node (lf 1204357) (lf 141304224686273) (lf 1204357) (lf 1204357)) (node (lf 11879686315) (lf 16107724912) (lf 11879686315) (lf 11879686315)) (node (lf 57730333745221) (lf 8265042148516679974936) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577847527) (lf 1004403883113906214) (lf 16577847527) (lf 16577847527))) (node (node (lf 2885902347) (lf 3162411) (lf 2885902347) (lf 2885902347)) (node (lf 16308920467) (lf 1116999922454822970) (lf 16308920467) (lf 16308920467)) (node (lf 131405666967755) (lf 9298167906335885885470) (lf 131405666967755) (lf 131405666967755)) (node (lf 13429788193594314408036) (lf 1062972120357503038) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10330573028832560988168) (lf 3473749) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 136901614297257) (lf 131951999451166) (lf 136901614297257) (lf 136901614297257)) (node (lf 12618104419557378146326) (lf 9297996782744185028662) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 132507057856689) (lf 1153012775078117412) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 15503646887) (lf 3375485) (lf 15503646887) (lf 15503646887)) (node (lf 864796144299327646) (lf 136353133035596) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1585320401323098192) (lf 9150666041026793046100) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 2039929) (lf 1062977062656868412) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (node (lf 16040468647) (lf 1008913529116033048) (lf 16040468647) (lf 16040468647)) (node (lf 128107668971721) (lf 7379454321087469649950) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807751488355205353373736) (lf 1044957720505810986) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 43432789794823) (lf 3359031) (lf 43432789794823) (lf 43432789794823)) (node (lf 34638441930791) (lf 954873085252239432) (lf 34638441930791) (lf 34638441930791)) (node (lf 53331750395977) (lf 8855274917277769089064) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127590573) (lf 7674485120582419595272) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10551816850382935736334) (lf 3440993) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 67624193466427) (lf 12483657786) (lf 67624193466427) (lf 67624193466427)) (node (lf 1777753) (lf 9298113876334496874550) (lf 1777753) (lf 1777753)) (node (lf 7852679219) (lf 828755793951522858) (lf 7852679219) (lf 7852679219))) (node (node (lf 26940786647049) (lf 107212987195422) (lf 26940786647049) (lf 26940786647049)) (node (lf 17248559295) (lf 138555109113976) (lf 17248559295) (lf 17248559295)) (node (lf 876611) (lf 950373879711924232) (lf 876611) (lf 876611)) (node (lf 141303956185305) (lf 1153049061109858372) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 10134560903) (lf 3244303) (lf 10134560903) (lf 10134560903)) (node (lf 1071953479747289230) (lf 954870333990141982) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 15772262603) (lf 7600878300367170224158) (lf 15772262603) (lf 15772262603)) (node (lf 136904835670185) (lf 140752455073840) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 3422724115) (lf 3350935) (lf 3422724115) (lf 3422724115)) (node (lf 105015642841255) (lf 1080980471888609364) (lf 105015642841255) (lf 105015642841255)) (node (lf 1080978823360118984) (lf 9298275998224501112872) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16175194347) (lf 828737102253850632) (lf 16175194347) (lf 16175194347))) (node (node (lf 417827) (lf 3178861) (lf 417827) (lf 417827)) (node (lf 138001528610995) (lf 123157516910646) (lf 138001528610995) (lf 138001528610995)) (node (lf 16711950553) (lf 9298077849736501100602) (lf 16711950553) (lf 16711950553)) (node (lf 13724936103172250681444) (lf 9002947953457562779696) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 101716168335497) (lf 12215148598) (lf 101716168335497) (lf 101716168335497)) (node (lf 46734412128261) (lf 7527028270378879615000) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852597349) (lf 1004417075643023374) (lf 7852597349) (lf 7852597349)) (lf 1007723))) (node (node (node (lf 9740205152083657170948) (lf 3440927) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 16174817457) (lf 131952938975299) (lf 16174817457) (lf 16174817457)) (node (lf 14027432133) (lf 8855301933377975222302) (lf 14027432133) (lf 14027432133)) (node (lf 15906726091) (lf 122608297689148) (lf 15906726091) (lf 15906726091))) (node (node (lf 10268893331) (lf 3424585) (lf 10268893331) (lf 10268893331)) (node (lf 66524279136297) (lf 113259898847256) (lf 66524279136297) (lf 66524279136297)) (node (lf 102762974726248130400632900) (lf 1008918478260535372) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510992464) (lf 9002947931467330224136) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 15369347237) (lf 3506547) (lf 15369347237) (lf 15369347237)) (node (lf 4362592315) (lf 116561118134336) (lf 4362592315) (lf 4362592315)) (node (lf 1827019) (lf 9298239982621621616704) (lf 1827019) (lf 1827019)) (node (lf 16980549845) (lf 1153029269094957112) (lf 16980549845) (lf 16980549845))) (node (node (lf 8560118009301034123400) (lf 13690830915) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 4899528711) (lf 7379517368183718068248) (lf 4899528711) (lf 4899528711)) (node (lf 16443547845) (lf 1004396186398179364) (lf 16443547845) (lf 16443547845)) (lf 1153060609606975724)))) (node (node (node (node (lf 1204359) (lf 141303419248833) (lf 1204359) (lf 1204359)) (node (lf 15906218155) (lf 16644595832) (lf 15906218155) (lf 15906218155)) (node (lf 99135754527527676485877828) (lf 9298077831044803428376) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15503777959) (lf 1004417077253636134) (lf 15503777959) (lf 15503777959))) (node (node (lf 1663115) (lf 3309867) (lf 1663115) (lf 1663115)) (node (lf 12416606373) (lf 900825483422752832) (lf 12416606373) (lf 12416606373)) (node (lf 8781650092566125297862) (lf 864785697729937448) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091627) (lf 140752455188542) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 972878684850667656) (lf 3424599) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 16711688377) (lf 100066832859176) (lf 16711688377) (lf 16711688377)) (node (lf 2023641) (lf 8265006136212335362102) (lf 2023641) (lf 2023641)) (node (lf 141303419314385) (lf 1062939679261163556) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1384489) (lf 3506557) (lf 1384489) (lf 1384489)) (node (lf 35738356228145) (lf 131955220676686) (lf 35738356228145) (lf 35738356228145)) (node (lf 193520556769360) (lf 122607358337072) (lf 193520556769360) (lf 193520556769360)) (node (lf 13872496543863466164280) (lf 1099008059235991612) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 13221568645) (lf 3326211) (lf 13221568645) (lf 13221568645)) (node (lf 12819194023) (lf 94568603738142) (lf 12819194023) (lf 12819194023)) (node (lf 8560262142083443769540) (lf 9297915704756752678942) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835915977) (lf 140752455024682) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9961593097067773902854) (lf 3522871) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 34638307680295) (lf 1135017070347386952) (lf 34638307680295) (lf 34638307680295)) (node (lf 114912858317001) (lf 9150449844055423057960) (lf 114912858317001) (lf 114912858317001)) (node (lf 8855504637150434525356) (lf 7674584199774221926408) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1302681) (lf 3539297) (lf 1302681) (lf 1302681)) (node (lf 67624059232299) (lf 13825835086) (lf 67624059232299) (lf 67624059232299)) (node (lf 5973385241) (lf 9298276005921082507318) (lf 5973385241) (lf 5973385241)) (node (lf 16443662515) (lf 140748897353770) (lf 16443662515) (lf 16443662515))) (node (node (lf 57727112224777) (lf 13087473688) (lf 57727112224777) (lf 57727112224777)) (node (lf 1153027620231119024) (lf 6862900447727854010392) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1990885) (lf 1071979315988381704) (lf 1990885) (lf 1990885)) (node (lf 9445854497302812360920) (lf 1153052360450097232) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 13355835527) (lf 3178773) (lf 13355835527) (lf 13355835527)) (node (lf 1450033) (lf 1116999920575774750) (lf 1450033) (lf 1450033)) (node (lf 1679437) (lf 9150404802561591132190) (lf 1679437) (lf 1679437)) (node (lf 9150634525732254580904) (lf 1071979318806954034) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 46730922074131) (lf 3473729) (lf 46730922074131) (lf 46730922074131)) (node (lf 135802505322663) (lf 1135030264486920288) (lf 135802505322663) (lf 135802505322663)) (node (lf 696403) (lf 1008906383632629814) (lf 696403) (lf 696403)) (node (lf 1080995317913796814) (lf 936823494652952584) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1466531) (lf 3309933) (lf 1466531) (lf 1466531)) (node (lf 137451705688242) (lf 105565599039546) (lf 137451705688242) (lf 137451705688242)) (node (lf 9150593986187708924056) (lf 9298167921729048674362) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 139104933028083) (lf 1062947375842558002) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 97318121808009) (lf 12483584058) (lf 97318121808009) (lf 97318121808009)) (node (lf 117111747322053) (lf 819749700382408728) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693637) (lf 140752454795278) (lf 7315693637) (lf 7315693637)) (lf 16980598971))) (node (node (node (lf 92919001325701) (lf 3178789) (lf 92919001325701) (lf 92919001325701)) (node (lf 132504104607913) (lf 864791194952532022) (lf 132504104607913) (lf 132504104607913)) (node (lf 1695823) (lf 8855337962174994251806) (lf 1695823) (lf 1695823)) (node (lf 16040943787) (lf 122609505796156) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671546515) (lf 3244363) (lf 10671546515) (lf 10671546515)) (node (lf 66524816023577) (lf 136349643374616) (lf 66524816023577) (lf 66524816023577)) (node (lf 118761551708356) (lf 1135023665873649748) (lf 118761551708356) (lf 118761551708356)) (node (lf 132507192107241) (lf 1062927584633257998) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10846928731713944436742) (lf 3277173) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 34638576148511) (lf 138551351017536) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056395) (lf 8265096218100487585864) (lf 2056395) (lf 2056395)) (node (lf 991351) (lf 936853181466918972) (lf 991351) (lf 991351))) (node (node (lf 1342130966965346338) (lf 13826023502) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 13490512007) (lf 9150404799263056248856) (lf 13490512007) (lf 13490512007)) (node (lf 7449944167) (lf 122606552842276) (lf 7449944167) (lf 7449944167)) (lf 140754468897004))))))
set_option maxRecDepth 524288 in
private def p38846 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x328c40b87308893112410d9074a0ef265445250758bf241ce0ac904a889317e40ac904b1d9a05541da8ecf1dbe11248298897054a20bc76d88cd07420d9a224cecd06721122838cef520df094475b496190822582836c993111541ae30787b10cb541a63808ef8a0cf20dc4475065a0c619b4450894b8b7221044a550638cda07fa830c6bb20bf19d433b8580a0bb222c4c988a2a0b71744015819b0ba200ac3c99059820e0ba282bc8a304cd41563fa8ef8a0a707fc33682271de54116446903d932a22621dac3b5208a0ed482a9053207941560aa8860a0a72184828c3331dbd40f611083b5039240ec77590511dee40f476d8159008205ec2f785f51de23bcc3cc8edf1d7213d42f18edb07361fa43ae897d106e23441b550519d72088481e8edb05463b5476f80d706620acc1cd8285209b4134456486184563b321dac3b51dbd211e06b8284876b218477383b51dee211c1988448908f088476388611dce211c766903d1db60e6c15b8153046208bc77a8eb70c1201340c3888b209b20bc4668366907320e44594847844240f476d88611dce3b1c15b83b51dee17e40a98eb902b20ccc020817b033e07841518ef11daa181406b884691874124466486180820ed477b8edf045a3b342fc8ec702a63ae4110903d1db605640bd819f03c20a8c7788ed50c0a035c15a8339108f0a144578833111a0602232c71b1df111261518ed4876b3b1c110815908920ed477881e120990ed6110903d1db60adc7738edf02a618140d883b50fce1fa47798ef90bea1c6c35e86650cf23b3411c8eb7012640b44468833113208021dac221207a3b6c0d886050f32175c75c88610c66101c461875d12f220bc110903d1db61e642eb8eb9036218144308633080e230c3ae897f107223b431782bd05760adc3a383b50e6a11947754735879201142fd83ec88cb3ae420388c3044240f476d87990bae1d1c6da8db707860f3c01b841708120f7428b891b123e211c42189331352140c82887351de611942cb8cff1df2204467d473592821b8430285d702a617d435f86650b721cd44035051844233f21daceb908be0ed477583c3006e0f721dac221207a3b6c15b8ee71b6e0f2402285fb07de14042a8854d0dc23be41da8828918713bc27a8eeb079201142fd83ee90c3088481e8edb0f32175c75c894f106625644bd875d0eae13bc27a85b51dd60f2402285fb07e2117c23d869b1de5112676381531d72088481e8edb20a2067c0f08ef10bae1e64302844909de13d477583c9008a17ec1f784070c66414c4a644499d8e41440f08ef10c0a088481e8edb0f32175c0cf87471d7236dc82b8eeb079201142fd84490c5e18cc370840707de14042a8854d10c20c14461883312f61d743f38ef9077a20aa430c6e11d8e3bc43028edb0f32175c0a983991df220ac3f390550eb911260a9894d129e20bc419888b10c211240009058a0af41440f08ef10c0a088481e8edb0f32175c0cf81531d7200dc82b86e10c5e25344a7882f1066222c430844920b3002407350579d7200dc82881e11de21814110903d1db61e640cf815320a60f0c2eb88e7129a25e41ee862f0eba117c34887e720b5414675c8221207a3b6c81d8eeb0786178c01b84f520a23bc43cc86050362415c3ae87e720b2222c41788e7129a0f74317845f0dc21a4482dc6c11de5416676d81b10c0a219e0a98180907b20f44335057836218140a9905592f2414e417888b03014146110904f82b241362f7904b808205ea824c993112d411e4468995115d41161198ee6a087002414450418a9e140281fc98511d540f60ee903b1dd640fc0168eb9053e0a9476a8ef71dbe055c06b873709ea039c81e885ea07f077481d8eeb02b205ec14f82a50ba617d475c8ed51dee3b7c77980d709ea055c39b87e90eb625e481ec82f115a0a2c19c83311d9a08b4773503b82b201142fd817aa073256c81bc985110540d62f0803502d540ce34180a30425251641b89450b7140c634c902f912e264c4ab46c58bfe18ba360c6c10b7a1b12816c155009a060a815c9a510e512ce81584b3097212ac5cf502b89662e242578b82a0530bf417982ff179d2fd617b830117e912ce5c78b9509662e02813c04b0c0a060a776c3c300720f741ec8eed082613d475c4eed9dee104c776502583ee07c42f78658a04705d415750218e7e17ac3bd501f8efe1e941d488f99316263446e466392de23e2330c6630b761982760c1ad03423b0280ec58f098211542504ffb8b223fea1a3c433085214d219dc34706763cda80dd0150dbd40661b190178fc61f842e844498c0a0612221c4490a3a110a80ac67d0cf61602809c55b023d404649a86379336244a31ac6370b5218d2807c99b126940362268468a017116c253500987263542803c515100d40162c883fb08aa12fc2505003840a09b412c50018fbe3ffe10283609ffb163c2628ffb87f612927fcc3fb0b1e13142504ff78b1e132c2d34ff58fbe1ff27f9c45508f93fc643989a510d13fbe09287d902663fb64038feb90f624f44d64fe98cda1a5a7f3c5ff0cde1b4a7f2c6a50d6a17427f1c6a70d6e17427f0c54b05f21e827efc3791fad3f7637486e51f2d3f6e190811e9fb314e42c1859a9faf03d40984fd59dea3bcc3738ece9fa715142cb4fd1813e16027e7c155066607fa7e6c15102cd) (ReplayFast.packedGroup 6 0x40148124837a10e03941da81f706061bfc2f78673115a183c14b8ec71d9a067c0ac8a6b0ba2094414a82911d6e024c026902d111e0e5c36f8837025611fc42b80be86070a5c07283b51db622b47638ecd033e3b3c77a866f060641fc421c1551116225c0c1800704010c0e1da8a691d9d0a5e072816d01ca05c476f8ec70c123bd42d788ad1d9a055414b81ff04024144049906f1dcd0a5e1da8ecf1db60e8414b80e503ee17bc76386091dea182c30685b10b5e16a44568ecd02aa067c6da8897113220bc41988c1111a0c14181817f0a96001c02885172086247c76a8843054626a475c8ef72146414419f8808852f056407283b503ee17bc76386091dea17f42d78edb115a3b340aa8ecf056a0adc76a82a31dbe3bdc1d0909300520a5c2e886731de61fa48528201112e42a641788cd06dd42967738ef5115a42947665093915a3b6c2d485af1d8e182477a82b71dce3b340aa9093105e225c853c201214b024c8375093876a3b6c07281f70bde3b1c15a8ed51dbe0a8c77b82b1119a253484950a3876a3b3c1d088ad1d9a05540ff8897105e23344a6897906d229dc072819f0ce64234362875aa1270ed476783a101ca067c0ac836706de0cbc3f4829d1de617243625043915a3b1c766815501ca067c2d785b10c0a080477888991136079441988371db6223445882b5208605fa684c89b20ce40b2678c66f1de929de3f48ef2905b20b400848ad876a3b3c53b8edb115a29a61d08ede915b22b47739093013a054c4568ee714ee3b6c072819f076a3b3c12382451d6e420c445882f1146233413286e1214a3f52456ca771db603940cf90a7105e222c456909b1d8d22b653488ad210e039467880e5039e3bc41da90a31d9d33c60c48ce0915b03940e78ef114d20dc40b9908714ee3b6c1da8ecf05663b541518edf1dee1e644568ef30de21fa46788d071a12204c1df50a384861bac77a4a69813a429c417888b21521b841b880e502e605c48438a771db6067c1da8ecf02b2084c197909b04ca3b1c45288a7039e062c0c48243031a20cc41b8ef10e56233c4a88a6905663b541518edf1dee0da42eb86c494d329a401585d10526428a854ca771db603940cf83b50cf219fc77a872b039e3b1c0a982b70c120602853c8a3214d42960728173210e056433c82130d7a0cbc3f390a4a14f03940cf83b504c63b3a852c3691dbd428e3f0835ea12f054c15a8286a10f05b40725083a13601347739087030541fe4c988a304c529de53b867f210529de07281cb1d8e054c0f28ef1076a3b3c77a86eb02da0a9414f8edf1dee3b542eb8737210619e4779872b0fd229dc83f5083a10603940b6832f02b20274109483190620042841d097210542862fa86bca13f218c4c288d0a12f425c07281cb1d8e054c1528ef71d721cdc06b828aa12f03940cf81cb1d8e07947788605115e20cc446909582a606040c182bf009a3b9c1228eb6a10f182484348ad9b6e027433c815904260cbc02080e5033e36e484b882f111622b484a8ed506b60a4c1aa8ee721363b1c0c5802b213b0f342c0509b82a60adc0c0817f0c12013477a82491d6d4266375862ea12b055c39b9095050d425e1da8ecf074236dc04e8679210a3bac2f1815904260cbc072819f119a25341b586c58fce1af477c86e10e021c4c77a8ef10f321b12842c041079211ec1f886c30eee421284ac2b3056a3b9c849c23f1d8d42464c2895a92f725ec4ca894ea11f417c361508d89de13d4775908b879211ec1f850898786178c27a83dca10b0f241f890410e69039602080e4a0f3264c4564871873a0ccc1b34845822e1126422887081cb112477b80e51db641e439b9082a0f3039476d907921070a7c76a5079a106112477b8edf1de61fa42ee8eb9076a3b3c0ab828301ae41e441788ad05160ce41988ecd1dce42142f785fb1de23bac37883c320fe421e1238ef4a10b3b7c75c80d702ae0a0c83c882f115a0a2c19c8ecd02b2086c0bd49818eb6039c41e8980a0f3112477b8edf21063bcc3f485dd1d72255c4bc875b09de13d477583c90bf60fc422f90790d3619b476650839d72039476d8edf08923bdc0ac85f502f6087414f8ecd1daa055419c873701ae0a2c82990819162261444d507f8cce17fc34b85b912ae264c4a047b78c2a067432d806100c61edc3d58534a0fb0f241f850798792112477b8edf1de61fa42ee83b51d9e05646db8db90d361a7433286e10de23f54778860f0ba2196c32e878b08521d142bf86df04921282650c8ed12d225fa072c0e51d71230e461836881cb0ed47678edf07420104650822708923bdc77987e902ee177410d8ecd0cda055407284ef09ea3bac1e483f108be1a6c4ab8959105e20cc44b88a520a6080419980931dce3adc13482511fa903961da8ecf1dbe0e840208ca1044e112477b8ef30fd205dc2ee821b1d9a19b40aa9079038606a47788ec720fa1a5c4ab895b105e20dc44b886312fa08043ae8003001a0c04072507d8c2a112477b8edf1de61fa42ee8155076a1b847ea865b0f2e1d744bc882f112e414c199907b849a3b9a83cc4491dee3b7c77987e90bba19b41da8ecf20ea1b843788fd51de2183c32d87970eba25f441b88d106dd41d634b8265194741dc4ac4ca1876a3b3c76f83a108923bdc0ac817b0bde17d47788ef30de2070c3f48ca1193e)) (q (ReplayFast.packedGroup 6 0x54411d8cf103fd41a619e80e51d7e05448348ef103d617a435f85c30cb61ed477b85e502d541be0728ebf02a21c5c3828ef11dea41a4337887f1326225c0ff506981ca0ed475f505382a205aa828c0b11b6e36e47e8504388ea1602812c7e906d911ce0498ef5047a3ada1f8c4730b010d1e0728ebf05423bdc2f28eb9006a3b7c19e815f02a205ac43f89931116225c1a383f1053a0ac416582cd1dce3b1c3998ecd013a414433f822f1dea3adc304897f809a061a399c33303fe07f42d78007030d0fc60728ebf02a2179401a816b110a25a4432815f01a2039c0118db71b721ccc1f88ecc8e67085c82890330d0216021f8c4f51dd6039475f81510bca00d40b58883130a23444ad83f10bda17cc7788ef30fd20db482183331dea08ec77343f189ea3bac2778029002e039475f85e507e2423422f8ef30fd219b434d434781ca3afc0a882a11dee179475c803502d6220c4c2895b1dbe0cf40af85bf0b92173439987431df20d1c8298ef312fe1f9c11286bc92ff057c19e8eb91dbe0a8477b85bf0b921734399874320a63bcc0728ebf02a2179401a816b110a25a44bf875b09ea4092829c0e51d7e05442f2803502d6220c4c2895b110a25a44bf8db71b721fa43ad84ef09ea3bac02183f108be1a6c7e8866d1d9a414610b8212a0871b8c534434781ca3afc2f286e10e1e1c6c1a348ad87fe00aa1a3cef51de61fa4534433d82be039475f81511b6e36e4767833d033e06840dc8ec71de20b3430a819d003e018c03088ad053a0a842df87411d723bdc29a80350bca05ac3de88870cbe24c4203834711de3bac535c3c309ea0f6a456cecf01ca3afc19e81a11d8e067c166815f03723bc430a819d00ba3adc0108151065e0a541508eb91dee00d42f287b71d9a05ac108887f110617444c989850bd2225c46888ad1de51ede0a8809303fa226c4c2888302d50cf619e8a6b1d9e0cf4166815f1b6e36e4121823f1dea3b9c76f90430dc23f543758ef11df217a40ec87b694ef19bc53b81fe9067024c4194a7791362614441816494d73b3476f8a6b10fe264c44b8a7701263adc127824b1dea3b9c7e7c66f1f9d410e535839d1b6b220483b826494ef039475f8151040220cc337833320f63bd219ec33d132621fc535c0e51d7e13cc1508ef692a3039475f8757806a3ae2279c1510bca059219ecec705da0a0c0af80e51d7e0544445889705423ae476f8ef7006a058c441898512b6254453b8ecd13060cfc199833d1dce29ac27987e71df21d5c45ccef51087182433788428eaf0ec4834882304a21ee475b8ef10c0a40b2279c0e51d7e054401a8163110a25a44bf85e51b6a410c10085af0b6a19c40c081830eae1d6c028878109e60b0c2b988b9133624a2821c0e51d7e17940a88007030616c4302875b1de213d42f490259dd6010c8464a6b81ca3afc2f281511de61fa433690a714d529de0728ebf02a23b7c01a8163110626144ad85e5204a19fc33c8a7714d5409676f80e51d7e0544767803502c6220c4c288d112b6179404e8213043e3bcc3f48a6b048e3b9c1ce836e94d73bcc77a8fd514d3199c34b495181ca3afc0a88ecf1d7200d40b18883130a2344763832f130625447664983912e222c0ff81fd0b5e001c0c14951865e0d54773839d06cd22b619780e51d7e05448318ecd06aa3b9c76f839d0fd20da2420c883130a23441b3483382a207f2417c54f0a691f263da8eda8f531bfc32e42db8c2a056c0728ebf02a236dc6dc816b02c6174c2f085e50bce067c7798ef71dd61cfc1e485d10d46196c32e87a9068e0b6c030819c8d8b178434b43b582a2176c0b5429780c60672072c0e502da3b7c4568ecd0d8a19b477985f50cde3bd433285b50b56039414b81cf1de2072c76d83b51d9e0e843e48ee7066641a435e8ef90fce1fd41b48ef711aa1e643ab884113051f2614b88ad1d9a1b14337824d1de91b160728297039e3bc441785ff1dea3b7c36288331dcd1f063e0851f0f9120be76f80e5052e073c77881cb1db6067c1da8ecf074220bc1518ef70bae1e643628ee710663bd437582650c5e23064538837930a2542419c24d052d1b164568ecd20a21b12417c8ad1d9a3b5419c86c581ca05cc1da8ecf052e072c76d83a1039e3bc44568ecd02aa067c0ff8897105e228c466826506d21b8437586f10fce3bd477986730d790ad61c4835c852f0a5c14f8ed51d8e03940cf88ad1d9a05541da829703ca3bc430282b5113220cc4468181057e3b9c8168eb7112e20bc4518ecf04a23bd43758266856b3b1c072829703ca3bc430288ad1d9a067c15a830386723b7a15ac15503fe07f42da8007001a060c823828a852f22b47638ecd02aa03940cf8edb052e0c0c76a82b5030222344198899115e3b7c19c90970b6a07fa181c2971db622b47638ecd02aa03940cf83031dce0adc0c0888d10662264362905120a51b16072819f115a3b340aa8ec7076a0a5c76d83031dce0adc0c0888d10662264445882f129a2334767839f03ee17bc15190511dbe3bdc0ff906306d216ac33286c51de50c0e1da8edb1d9e29a414b88ad1d8e3b34072819f1dbe0a8c77b83031de619b43f490a910850c0e6dc815901ca0ed40fb85ef0606183c33986ff210e1af453586bf106e23043fc4a6b8afe1f6c2e886df0796094425048c183ee183c40986df04a2) (q (ReplayFast.packedGroup 6 0x16c62f4865a800b05ac10c8ecf00c63b540728ebf02a2220c458906f03723bc430a80050f7241bc0cf85eb0cb61c4c4218ef288e7086476780e51d7e06d4131886120dd001677b85e50e6e00121a3c5eb0cb50c0e2f486be82d705a4773806302d63b5210cc1691dce018c76a816b00c63b5410c8ef70e6e039475f85e502a211cc76683031d8e08d42d88eb70126080c44d8985110622c4002c00505150c0e2398ecd00c63b5410c8ef70e6e039475f81691dce054415f8287116625a4448889d068e3adc11e8ef50cde18241814347812601341a3820288e7018c76a82191dee1cdc0728ebf02d23b9c0a8822f045608c475b8ec71dea0afc0268609050e411c0c3421981ca3afc3e484730ba617842ed8ef31de21c5c3ab82190cf2415435e47578f9211cc0b48ee700c63b540728ebf1d9a0d044478eb7046a3b1c3ab82bf113626142d6475782d23b9c0318ed50682039475f87c902a207fa2d6c5ad02a21d5a447c169111e039475f87c908e6176c77885e11de602cc12e898311dd223e3e484730b5205a477380631daa039475f8151046208dc11e8ecd1d8e3adc1a082bf009a024c0c3904504051f260b48ee700c63b540728ebf02a216bc2d88ec7057e1f2477a8231047a3b3475b8341009a024c0c3888d132a22640fe47c980c63b540b48ee702d6039475f81510b623b1c2d780631daa05a477382bf0cde3b341178eb7009a061c4468995115e16d414345b1845608dc6788ecc88e705a477380631daa039475f815108e616c415f82b31d8e3b6c1158237046a3b3477a8eb7068217fc0498ef104061ed444d88ef130a3bcc44188428b6317f40b48ee700c63b540728ebf02a216c477a8231046e08f47668ec71d6e0d04302804d01263bc410185eb0e16226c4c2888f02fe067c0d187c90cb516c62d881691dce018c76a80e51d7e05443048ec7045608d47668eb70682024c101889b130a1d5e458828682d70cc476f4005800a05aa239c9511dbe018c76a80e51d7e05a4773833102a205ac43f89931116225c0ff84731d9a3b1c11782bf12fe3ada181c187000e080a0b4c16906063b320b4c16901ca3afc116823f1d9e0684763430382d2039475f81510606261444d87571d9e0684763824d04964232421c0e51d7e054445c43038606220c42148b9a06a3ae2421c0e51d7e05444a8816a860722c40318ed501ca3afc0a885ad1d72035c181828a82d3039475f815102d23b1c11f824d04963b3477a8eb7210e226c4c2888320dd1cce0a88883111e059c000817e82d305a476680e51d7e41bc83d887f1d6e264c12888b882d3018c76a82471dea182484a90931115018e0728ebf02a205a476d80631d9e06d4399887f1326222c64f8ec717c63b9c4218ecd048a420c75b484397c63b9c64f8ec70e6621fc4c981691db6039475f80631d9e06d4421907b20e1327e5f18ee70e6621fc4c9889701ca3afc0a8823f049a092c8468ecc97c71ccc4408995114a05a476d80e51d7e018c76781b5073e098a53bc679013a087c1094861a0ee22020c0c2b70c120602399c1691db6039475f80631d9e06d4837406380c608b4766873301ca3afc119823920fe3b1a3abc23b19e2039475f815104721d5a399c06302d23b6c0728ebf034608cc7634473845611cc766406399ce018a16dc5590a69018e77382db02d23b6c0af80e51d7e36dc6dc873310c23b7c1cd8cd9193e0bd415b82f7037a2f8c7638cf31de2157430a819d00c6018429a87ab1df12186146886093071ec477c473390c20cbc0728ebf02a2067c3998ecd14ee3b1c849898294ef067c3998ecd10c20cbc0728ebf02a2075477885db046e29dc77a5093932621fc837486190c2339e1de8ef890c33b7c0b48edb1dce0e6c16d8ce706663b34430819f0e6741bc43f899311161cca430c1691db60b6c1cd80e51d7e327c67381a30666218476348ef8e2e17a430a81d50cb51d5e8288eb68e6705a44778eda85b70b6c10b8ecc85b318443a082d90f561e5216dc1691db6039475f82db0e663b1a16dc0e51d7e3b7c0a8823504663adc7738093066607f444d898511061d5c16d508d9dea3adc843c66f20a141be0728ebf02a241ba399c1a30e6608e483fceb720f701340a8907b030616a42d78165067a414283dc151111622344c9899510fe22640b285ab20a11cce0728ebf0346054477382b71dbe1ccc4c9887f20df25440b148d392d2234a828c09304010b6e0b48edb01ca3afc0a8816b02c6176c0d18ef105b63b1a776c86512d22212775c78f0ab2195c3e2418182a2068c0c048ef81ca3afc115822d1d8e3b9c0d1909a8e67222c44b873288e7039475f815108e50d1e2d7818682d3039475f875702d23bcc0728ebf05423bdc2f28347065e05440b58883130a23448128ede867b412443f4169867a05a2239cfcf08e607f219ec347067a039475f81510cea0d6c3ef83571dbe3b3477382a11d723bdc01a85e502d621fc44389931262225c4778fcf1dea1c1411280e51d7e3bdc2f286bd0d8217cc2f4845f1dd63bb477841699b6e36e4821816888cb24c44774169867a08948288679067a039475f8151045608c41178ec71dea3adc304804d08ca1afc2e985f30bd23bac7788039034e05a40c19069a0da21fa828d051005a3b341a3832f067a0d84837906910fe264c44b80e51d7e) (ReplayFast.packedGroup 6 0x21d28c7c067079e1102848c42d0a6923ae84888ea921324f4484518d9232267a867c58f219d43162f7865c92770c9407e90c490d73afc49d8937127a26344c7886b22af152c180806d0c5a455a889c5432225462e17b87810f4146264cc87eca25703b489551878a960c04036862d230b045c07287a4a307130423e5113a2261fb28c0c9890f3945fe0768130a2fb12c48a948f991f20e8a8bdc76d0f8545e63e483a8a2ef18b43d2517591b20e9a8b9c7dd0fb6174247bc98d11ed1a7e354869ea2e3152408b516f80da2cea8abd157022d1a7e34f85d0a21b1f64886516d8f4a261c4d1c9a51346201a458c985116145ae43787a4a1531e3c3b690a8a2d31f641c08789100d459e1c1908da11a459628485071fd9458e3c783190f8d45863b683250f81457e2a187d9070642328aec2f722b71e043d251598aa6453a27cc4df09f136de6db898aa2af14543d2515585fa0ea27dbc3d11f6d454e1fa842490e721cc4d289870f4944de2a89136a2a30bbc13083a8a25f0f4420f511786fa1dfc17e80ed0a9644bc88b483b802224c441d514f8eee42c28a6c0ed0229452e1c28fd6a2930e3c83b4919927a2462485c9a51215451e3ef876d0ff145161308b44a2872054877513789ce44da30fc4e70c3d450649f913f91c60eaa4b6c96f12d944f629085330f8544ee3c686390f7d44e631487a4a26f1dac280513591b20ea2899c80f1de544c60338446a25f269446c898710d20ea43d281c5022d44b62638ffaa2571f4c3bf9124a2531d9c2e851138f422666889899890870dd407683a51086327a893ccd911b544961c18feca24743fc3d0512185561d9c3bc85d0a23f164c082813ca23b14c429782e4a237205c13b83bea23311542c050e38b0e1f34871511790e6268c09891158ae2201a825d04b055617e4153511393362622171c35d04560b86170853305c53fb67f68130a12b0e1c83bc7df2129226644c907704c5444626f875109f5443e1b283a4a21b1dfc1bb8eb8a21704c442183a8a2131f241d351078efe1f6440351058efe1e82881c28d06160aaa880c79d100a1b8c3f550ff8c6e262287ec77f12a143ee2a188b38b0e22ca820c4e7208123264cd88c8a1f3137c1e884f6916f269445b50f5822a43d443450af9dea261a48dc9a51236145a472c37911ca42ba87bc283058543d64d2887313463f5c879c5711d9d43c627385530a0136de4c68db6a1df163c26885550b4d43b637587a49b6f24dc2cd48e590e60d946db48e391ca238a837c58706ca41ba875c9ab121b25bc48650e98d9a1232873c7770ff1432e1c290caa1cb1e043ec838121c7201c870cef70b35437e14182f9058543762a386270f49436e14682aa8b2f150425e8596a1b30e3c44b429ba02e0a6a766c4eb0b010a6e1c7835f06c20a6c76650d78c2a197286acfd100551fde31c87f70fb61fe2869c78f0f8543463e68ecea19f133c2d347f78c8a1fdc2e850cd8a26044a3fbc69f0fba1fda865c7cd217342e47eb50a591b223844d2893d10e624ec8528130a1933afc07690c7927e04c443ec8e510f94316146878f071e0b92861c2c31177263445d50c1926e42fe4c6886aa17b1a447e550bb8f1a1e2c2e85083874a1f64092908311b142e67f58ece90c3218409850b7933626643f750b58fbe1fe2859c8d911c2269449e8873127604c4853c5670b353ade1bd8eb71db51f263e489a292fb26144be5093a12621ca807d0a7026121ee43d900f074d42c62738500a15f03d464f50ad8b0e23644998997074e167437987ee89fb139c27e50ab927a24ea854c30d0f8541be837859aa14f3fc408a408f81da327a046c08d0026023a3d4c60f0bd21ea2852c5090b35428e3b0876f0ba1426e146835ca12f1f4c1b287eca12b0a341af5093934a24ca846c59b1266420e4d28873134622e283fc38f06bd412e82582a6917f239445f50719fb241be1d290559276403e49e88e09227156432887c691df23bc4894fd58f9a3f647678ef792663bd64d289a29de71abc3fd4ef18f1e041476fc28d061a0b9276dc78906f6201a76ac9331fb13b3e3c48385100d3b3610885d09d8f065c1754ebf8a8a166a75cc8071d6f268c6dbc9a511b20e92679c5870eae25444cc8507133633c649a859a99cf0fec2234cd99336266264fc375024a04c25f1c913133623d248ac98d1229260e26f853909f625fe8088fd892a31f343ab8807133223be4cd89a69173401c09848b38fda166c457d00f1331225e14682e4911f1d7c3b485d0911724f443d48838f4221be49d893d131d21861d2884390e61f264d288d88eaf1f343f641678072059a399c54f09fd187e1ef84fe8c3b0bfc2a581168b5b1f34404447380e20a5e44589931091086630f861d0a6905ae0ad861f052d05a610485d081cb263c031c93d10dd001600281691dce0864767839d1dbd00160b582191d9e05a477380631daa039475f815108e63b6c0028eb70b5a3b1c12782411dea3b3433781ff11322654452826304d2067c0dc86e11faa3bc43ab8ef88b5b0afc0d08263114e26142d68732800b086476781691dce018c76a80e51d7e05440028ec7057e0684026826320ba05fa002c4731db63be43e4898500091f262398edb1df205ac10c8ecf01ca3afc44d88a71066098c1348ecd033e06e437082431de23f543abc6150f72)))) (q (q (ReplayFast.packedGroup 6 0x4a1e3e98920a50b21744c7528381ea4344940c78924ff23fc4d4527d928a234293dc87d132149e6855859aa4ef0fec24f52758ada11b2939c94711ee439291dc6912476119a938c07901f64982937c04307d549b62ae865306561f1a8f0c5830a7212dc1e891e099e333c427d40c7827a030606080c7005549ae316915ca3d3130c22a91e89fe7130c7f95167824a459a934c51d0a62047a933c78923b5499632685d0a4c702b490052618aba0cac08f525f8bf641f2810c2a720420aba92ec90d1271496e2569064a4b30dfc0928fd6a4af3bd448587cd0d9a20142888492a4ab19cc35f525380b207ca928c57f0ff9493e1e78468a49b24344d5880aa497448c27d52498d8e2012923c38322fd491602183eca48746343f5524181de1e2442e89ad100948fe18490b109fe1de41f6873517ea07e291ec4c7240d4336213842509ea433291dc56d0fd548c63ef9230a39704948e5523980aa021a91bc9a901de23fa91ac3230f8d48ce8b98580a4631fec3fc85810be219dc35f522f8f9a2012916c6af1de6465c915c57f08fa010c1f751b9872a46e2914c791052213aa913c56d100948967e880b0a44740ac77a90f3a1e6452a910c54d229d487e2a685a6a43b02741ae521b8daa174290cc6670baa18c434c8949129d47ce3bf87cd11fe21744d4899d131e47ca90bc7cd242b1dfc40252139d9e42bc7f051d3884e2f8e5f184f6820304048e95211a3fa03947f0520f8d1a1faa8f8c38523e23b3a906c03b01620074043520b8a8a189c21384250a26144408984f50f3948263bf8806893b405424e845ca2b70be48ad520787f61282902c54f229d480e8b987f8a403029c01551ff87a2478a8fec0ef05f2045a8fdc77f21c547e631791f7924e253a8fac03f07d526560838994a3e720143ce87eb0d8e188c343872aa3e326b44458134a3df155c40d85a6a3db155c40885a6a3d7010c83e85f30bee1ff28f4c6dd0945479e3e687eaa3cb1d1c3fe51e38b061d447ec9011a02213da678c63719e143ae8758808a3c313e431b91df926a1662491c923135903fe07f802aa3bb1dfc8edc7cd100d47662a2859ea3af019c21051d58c461f128e9c28f01b947462fb83eca39f43fc27b51cd88aa127a8e5c7d906fe3fb26dacdb51f994726226848ea38f176c7e651c58b061d442cc901109f5470e07f80dc9fdf3fbc28151c1907624a28dfc7a5237b104448d51bb8bda0fb28dcc18905d141660c79058a1cb43943ce51b78e8e3f828c9c18903ed457e416885ea2571d447f050e58a22107a842c6270f4d4196226848ca0c710443d25051851a0b8281ac18905c1409e0b9817120f93fbe39a82ae906300bc06f80711062212a760c3fb087d2fd601f84fe80b7016c29a49a58e8e266e34387ea932b040401549938d22119a4c6c7e72325262e0aa90648fef203c3fb4985844e42124c1c125225525de092915e92eb160c4c149738a8643924b8c3831fdd059e2f3816692df054c828496b85fa2fd24b4c1ab1d81211e0ab884692c706cc813495982aa418a4aac151206924f62a98fda82ff054c0bf428982ae0a22143c157050d0a2e0ab828a850b055c142418382a6060a0c3c153030d08060aa820083fb05540fe41ff82aa07fa101c15504050f661e183d887b70f0c1ed43dd87860f720b2c15102c913ee26f84fa89ef137c27b416382a2058a491c93d1245217649e885c91f724f447d4835930a20d2431c98510c521364c2884c924f26544934831932a20c2474c99511d1233e4ca88ce910326544404949932a2562483c96f120d1ce64c6873891ff263447f40db931a036a4a3c98d131524b64cd892c923f266c48f49039336240a497c9a5125d24864d28920918f269446348d791ae25aa498c8d712a923c646b88f090b324c442c484f9262213a462c969118921964b488649257264c495482d932620b24a1c99312c5214e4c988528e7325d439c494192ee1ce2497c9710e7124b64b987388b73251c2dc492b928216e2494c9490b71249e4a185b88ae724bc2b94925925615ca491c92d0ae524864938572923f24a42b945179242145a48ec9250a2d23fe48f851690bb248c28b483f923a145a229c8ff08a5036e42e80da802320fc0084835906a00428b1c77f224b1f640929124830b054c0c24fe18f023f82844c55d22c51cce2738732a10f00dc844500b82aa421a775c3171dd51d162c8900a87d30f241f443ef87920fba275c4eb0e89037627680dc82f705640bd419d82b606722d3c58f0b4d140e273850289ff139c27f445d879a11721f5c3c907d50fb61e483ec89431644250440587961012109c15d0425128e2c884a2893f164424f44a58b221292253c591094d0a760af829ca36b0e4488f4a7782ba29da819c15d20653fde2aa8ff6a367156432887c4a36304141ca813d8b2604f23fbc76d0fee1f02280c5510a0146be2ac876d0f861f043fc878d0c9645ca8d6c6cd101146ae1fe8534a3530f44210450189ce14028d3c12f0ade123a280c7710a0143062a2811721823f4a8d2c5451fb2211449f513b901e1db489d87f9232e45ca8d1d0af0f41466e273919aa34300ec042519f8bd61dec8cec5c50cb5444e2c387cd0efe444a8cdc7470a01466607782c6a32f1aa43ba87fea32b16441fd8534a3271f3441387ed0ca21d1c3e251919192) (q (ReplayFast.packedGroup 6 0x438a8c8d191069d33c62c18cf0a6531e241615327815600aa992d29107b1220e441859aa64718c40389321909e254a98fc49b09b14c762268490a6371ac43fd5319840a0d7298bc7df06bd4c56366880a81ff040c07f50e9897211341fa90e8a62714f42a38c14a2471d4489153118d221f4c3f7530f8a96019c8fe5123a24613da986c45d0b014c2e1c0838518e14c062a19300a6131ac4114500f81da403a983c78917fd4c1685787a4a60715942cd53018a7a152c61052ff8c26184429a52fba5f6128297ec58309f5365661285451b294bee128849ea5f305540b352f78d5e1ac405852f58f124ade95b8598a5e7019c31181f4a5e303bc08a4c919a6e0e1464852ef9d621fa475a44f987a213e28c6d18d0ead4bb63e691a3100d4bae3d092e990de1662973c09303f94b962b385651fd94b8e1c48ffea5c308141b152df917e26ba925c53d0ea2162c92552dd9fc24b6e8579168a1871e2486189a8a5b340f445252d787f6131c22352d586f203d485983a4a5a74a942cd43e187c21cca968c4a50a3a169a51fca3f087d4b3e4b08698a5874124100522ba286133c357922b1de54aee189878f258d4ade4d18932a54f18e43e05299a126472a94bc6af08f9482e8b78b1ca3271d443d051678ab2194421f50a1861e4a72681ccd910e933f61399192802323c40084cfb819a129a675c92b11cd312633c90a097d30c4c86d468d967205343464a3d89921b74397468d8d1a2ce45f48a3c97c3205c3b683bf17c21ffa5f4c14119f6482c5f48beb188e340c076916697d305046248be917762fbc2c18977257531260a08c49188a33f4076909522c633aa624c141189233be1838d049893160c6248d0712ee4254677520b99f62d141898d05871a446a67dd2a7168533b67ec8cdda44624ca626c4c30945312e02c91a097c31c5c3e04a7387120d7a51fc03f20f928f694b868d1672050494c8a73147a2fa45f58bbb0b064afc66e8be0947b2ce40a08a3d1a0a311c681898319ba33b251ecb390282482c6228c4d147a28fc62584df0b061d448f1877f0f9a3f6487d90e3126624d449b8ef50c6e33644a3880509f61fac3d0879d0bbe199c180810f0bfe33ec48d8c4108120cc4318892d23ed482e5a08583258633ee59c8cdd870e0c1c146835f05562fc615387e10bf21dea539cb39028229cc5f48beb17e22eec7ea8bde94e74a6459c814114e633ec6828c4719be340c3e68751242529ce94c8b3902824a5c3468cdd188a31346258b350b0603bc4b98a7299bb4a6494b920b19fe33f466e8781256d29ce2c184df16723f644998935126e3bd45398cd9128e1d448f1877f0f9a20143ab891b0f421e7430383670602176420492cd8c6220dc46852cba1563f62895d12b10de3f6294ccb390d1a4a5c9659298a593207418992c8a5970c4c5a2881d259309dc94d52c3a57e2cda94ccb392532482c96152c7903a244a962c31f077d4b0e67f8cfb19ba1e2495bc38521c54ace13b92a987120efa905cb4316923f5459a51cb8b061662346cb39029a1a345a151678efe42548e550858c8245ca346c68d16724a9c8428be90b0605045dd92bf2575421659c92b30d1928a64099146939f19343e0468d9686273c5758b41252e1a347ec8935126e18dc4a388f7217e160c5a48b3b0ea212f427d90850222482a4e7cb390282273c5f48bf117762fbc2c18fd9126640ac77a90f30f9a2f7c514916717c128a65158a2925514abe14c802aa35f065401549cfa35e2d0459c8fd9126640ac4e7520185560abc147817124014aa61898387051a4aa2951c30725454aa61af82e10556412c3f181912145273e4e789d3168e4aa418992ab870e0a341af82e10fc6065c85190daa397449467651afa54e2ce286fc751220129ce9578ce28d1b1a3459c92ab256e29d45f58a730282311c07690df19be4254676812507061f647f6877f1a06204c8d750df8282311c0768a7314ea1e241c291cb19da1f7c96090df0ff21d1c8d78d031fc2484c4c385712056452a86fc7df076e204c1af90df1a054b0645e88bb11164af64d490f2a56f1a3459c8141256e2fa45dd8583257a2f8495fc12507061f6484652bd97d23f640a08bbb12663bd481590f3212a2f7a95dd09517c14ae60c481f2a56f2ce4959d2b3254d4ad60b981f28c9f190c32785d0a5672d047ec89332056425495452b1831607c2957cef5205643cc62552a796824a9c76a52aba5562d0a956c2a106bd4aae5a08fd912660c1c95352a9a532491c59b52a79dea40ac94c90f316694a964378fe08d1b2d043468b48a5470e1c171c28d05c60efa880c7cd0efe4402950c3010c521e9a625c14118954a7e1088360a52b24dc85f8933116e03bc08b8067055607dc141817d05891a3659c9297252a2bac3468b42a53b09cc1df468d96723f6449a893320564a7459a8b392532101c3e692470d1a1d1c94f468d99b218dc2c584f709f61fb43f5803706ce1a4434688d1207e0f6294fd0db166d491e0929246a53b3f5494c529b871a0efa94cc14116094a5e94b8be90a8a33ea94bc53f0a722faa94acb41252a2d0c7ec8937128e0bb4183831b163a18a43d3915d0ea2339294ac31f168d4a4e829929191e22222947c6530f814a362f983ec880b101429a528b81ea472a944c0b10026033a484c909135943fe27b90ff0f39) (ReplayFast.packedGroup 6 0x1f9c4138e3e90e30b2c4628c3d10e238dc2ed816510fe41b411e8dcb046e41d47084c5d809a060a438cc5d016641ec11b822510e219b47114c5d98ba089411e8dda996308947424c5d8d0e19b411b823d10e130f671d8ea91d0e08942ed83331d5e05943368c5c918b0b2c61e8e3b1d0e08941998eaf0cda17844624c5da69621fa61ec5910c1e0c1438586df04da08dc11e85bd0cca196c4388e391c22372c2f0804d02ca21fc836817f056e38b43dc8e3e90e321c46ed8dd10bc20ccc462c1ff067a0592438c09320f60804711889b0bc240dc0b242cba74615e461e8df710e20b2c70588c51bf209b411d8dff06c238041998b20918b0c1412f8228860b183c2c886730dfe1b7a165cdf705960e641378dff1bf20c149d98e009123419c0c1430591323f3a165cdf70b2215e41658e01060a37e413682711bfe0d841998cb10d9a32da182c6c70b22164c12f825904aa026c02e80ce859737dc2c98c5d1bf20b2c6ff93b9065e0ce41cb82d71bf50b2e6fb8c5d1bea18246fc8df70b1e164c6ff93b904520cbc19c93b7072e37ec15882cb10ce37f4448906d118a228c18282650f2e1b844148e0e98bb08cc62e86091be94ee66fb866f03fe4124451889d11a637fc2c7825f04524edc13283690dc21f9c4138e0ea76f163c1d08dfd1c1e1ee43898828a76318240c14e0381264e3a438d3a3187a37dc9d88e09044a380c05788710776383a438c3991bf237fc15785f1276638041df88710fea2334469904911523f3c1328e0b0dc24e129d9c3b71c1d380e9d18e091c064e8c704858f0b26383c0a78325104a381635888289c0708946fc8dff1bfa0e8405580af164637e46ff8dfd0742381c2c8858f0b2607e40a78083055e13542f88e0507da4ecc70153b58136033a9d9c41316e14ec67038687276237fa95cc30925714ec66fb8579045209b413793b306c238049d88333195d4ece11d8c5d0bfe382a9d8cdf70af2164c1b08e010666371e1be8c3298bb08cc11d82391bea382c6e3902d208a402a61ed3a30b1e164c10f82171bfe38246fc8205041230f462e8399073a0e847008dfd072e44a6185814e98bb087c7048e070baa085c6fc86f1041216442c78265114e229441b9067129231748948e0b0e56199c2ff86990c62117c9d6c40709a944a612482431b8e37d483ac04d0c0a060a62ece090de2099445388370baa37fc62e862f0f2e383c3788265114a233c2c788210fce0dba62ec5910bfa17fc36f8e0a987b05742c993ad1bea090c11f82410c2a382c7008dc70cce1b9c1ce82651c1e228c4528943119e41d436984851c0a1c7c894836907060e0461e818918b944a62c787e70fd220843d88e0ca0eb099445289490b1e16a49c4907508be1f9c3f48e0d0bd61ec4410871f1c0a118c70183c9008644a483e53ad8b224ec46e393ad1c16183c36f87071c1d4ec604e85910b2609141248e011c160e74373860904ca229c8338183008e033a82ec04d20b94ebe18382e8a747086c9d153ad809a1824373905ca7570e14652539b8b22163c5948b2d273612d43598b2ea75315e42c7852d0b26146c1b192e3053e047c0a753a58af24e929d3c7c70f8618e485151cb8a72472a9d2c28d06c54e8e0b685790b1e164c5818b2d015e2c9c9cd8585257e1674590893306c20e3c8158ef521e62c7a9cbd3971d2d4e86038884d114d4e7e4988894a73b0154067539b8b22163c5969399965212b459353979d5e0934711538d81264e341315395a72a39b472181b91bf90b2607a838525820b229cad3951c9e06f46fc5395836a070c703539380623f329c8c4310e694e3e3378267271b4b64100538b809a181482ec26720ba060a9c4c5a90b5e1a629c3c81322f54e0e1fa84b1091d363606691b49b0b4e0c6c684bb097236129c2c6730d754e0e25d84bd1af54e062a8876b09f91b6636c8401093d4dfe22a84c30d560f8c23e537d886a17b401f83ee8f7f17a42f887bea6f715042cf50c78a0a144c8638598a4bb12d4366937b100a141c288859924ba12329bdc9ab135a2434855848d0a0a16629bcc541097a4ada806c03f0bda10d41f64f138cf217d410e86be998718a43138cc29d8b17cc2fb87fe9d7b12dc8064ebb9d7a06e40d681c51d753af675e81bf034e3b1275ecf131d794dde0d38164a6eb150c25d92eaa53b0c6c94e53738dfe16c29b8c1730eea0aa29b7cadd0c4e2ae29b6c47909b14dae2fa817aa6d30c6c13c83bea53314e494c536785ee45aa9b2c58522d54d8e26085a6a5d34ba43d2536180f200aa789c1b31e2545ae2a1862922d6166a9afc6110f294c1e3bf9306a6bb2bf425d8af4a6b7150c2cd53598ac616629abc65525ad4d562c285988193161425d859881870324061802aa6a713549a8c73109361ca29a7c255031a405a972c0f50f02150c1c292e5269b33742cd515f805e45fc09a856b0246048402488ff01ce0f148af5345928e4d129a5d04903fd4d262c38598a68f152c08a5345a3363f829a1c56d0919242622686cd08da24244024905928e24129a0c20504514cfe3e687a1215e201222dc45b00554cf6298813ca6771e5430884468c3f153c30f53398a9e111a99bc04309fd4cd63e987eca3bf18c44988888a01b0f442c1900d1206477a999c7d9256d4cc62fb85d0a65f14842988444a65b205c779532b8f12))) (q (ReplayFast.packedGroup 6 0x802002d3a305960ae419f80050062058c43f906d209222044528345043e20fa0c2c04b030920ce2bc858f106520fe2bc858f04c6099c1cc86e1118a3acc419c82710521db43fe434580ce097c0a88229068a20cc438830503ea32c433983050b22163c13386e10dbe17f441f89630dea4db470f4cb184ce1b849cd85930b22026c06780470ce6163c36f85fd030636e470f48718b263a1c712804b02fe060c15885af03fe0cbc1998e99072e0e6413148339066093c12582631d0e0e7474c48338b2621c47438ddd1066098c197833906660e6472f8e9905ae0e5a1a2ce2f1c760c1471b89631c220934718839d04c5001619f82b904be0b2c9d183450452001471d8e871b7e24b46ee907b1c4a00ec2c8858f0b2632c475485db02ca21fc4409049114a20cc19783390666397c74c82d7072e0e6413286e10dea4db47514cb180b2076c044843b27363a8a496c5910b263332002c5910b260c140028e371b7624b46668dd8925b0c14740907b1c4209344388e9511460ccc8248832800b176c0b2887f11024124452892d1b5236c40028da120f620cc6d38333049a36ca002c58f19621b8437a80051b7311e498f4cb184ca0e741288db2925b176c0b28881114a16442c98871196224b4666c09b273932c62c8858f08f21c0c26c492d8bb6059444088a504ce1bd471a8dd720f6387a438c6730b22186c61e86de868b087c19f82b9059621c444088a50b22163c1a282650dc221c443f906d118a36fc75786f10de63aa4751843b09b5231637085910cfe090c36f82490bfa183c41f86f11bb63174711483f9c4231746ec4345868a0e642c98205107e21c41d0887f125a23148368245072e091c6ee82b1066d20fe74382471ced0d161cc858f0b260e74269883f1b610cfe16582b9068a0cfa496c58f0b26231411f83972252385a462c58f0b2636cc41f8e6290e3058c0b280350bc237c241fc11b029d134e1ce839f1cc10d1610f883f068a099c37686e71d410d1641f80af0b22163c61e84d8867f0b2c15c883f04be4e8c11488c510fe221c836904908ca213c438892d0bce00e419f834519621054666847909a5333671a8e7f0cde402c7e782011bae3a4c00393b10496387a658c3d908be134c13380710dda001c71a8c578cde0802269c5910b1e134c61ec6e104cd0d1603385910a52163c28d8441088a11e438a84d8867f24b401c85e70d0e20fc1a284071b8e0cfa1a2c2670dda30f423c85910b260d1261ec5910b1e164c37086ed09a60d1671a8db90cde402c1008dd701224e7219fc92d080e0f6c1ec84df0b1230f4337900b03fe08040038099012e4ec413386ed08da24044908345067e39dc6e8824b1c3130f66d48e37087632c2496cc3d0cde38ca438c8c5008611ec2f983ed080e315c6e38870918b058c462816490e317cc021847b07da3334337887f110a41244328201000624b44384c57880e371c666866f0062315c19e81629b8f176c37585ff23be059262bc4070062058c4438889109e24c462b85db1b471bac6cfc5ff0c61315e62b8ccd9c6e10bc658ce350dda099a62bc4070402001c0384c3d9c6639ec80582011f9e37540038e912762092c70e492d808611ec84583ed09de24b46d484351c6d24b6100800d01cd23162ed85e70ba600b401880351bda11ec1f688719b4610d46f7483f914e228c81b904902c6059400180350b5617846f8821f0402378a3cdc58f10420c7c41342b98f36085c165879b196221fc82482b910e224b441f907b118a374c11e8e98918b08ec11c8ddc907f231441f492d9c6208ec71d48c5812608043368225272d21c6658887f209241b4462866f2016080400393b1107f20fc11c82331b9120fe6e982351c351e6e15c82cb1c8e1e6c7158c3d10fe41b4824883f1ca609341288e1320f6373241fc66f201608046e6800704964ec4709479b8572391c165821f1ca217840b2887f20da091411f82471b9a384c7298739809a4ec2245c059005512261db8e56857315e41b88fff10e2085c15c4337809a05fa15cc8710596391410f8e510bc2059443f888520da234c15c8e13066e0adc7218381057e390415090251ca90cde433817f0c12013472982491b990ae6722821f1ca217840b2887f1112258404e815d02a216442c982430482394c6e68ccd1b8e062415c833707060e0462b433789120e0c6cf8e45066e0cc419a86670b260e0440186d10d9a291449586990d2e16343f4873912490ae633385e102ca2214469887f1b3e05442c885931bee29346348c4f100620041bd86d10d9a12142458e5706d2318c4958c6f1c9a1c7c3f4881d0636393c9858e430f360acc15c892d107d37de1c28b4a9b8f371c5908e450662390414783830b2628ec9934dc78b26371c6e5c381070630c2666ce510cce39142c88579003e06540c58dc70662390414e873f1caa1ff43f486970d9a33326e3c593275630ca438c2cb10e239147158333187a21fc83690491f9e394c0ff81fd0b5e001c04981831b9a093c7094c3d82c600d46f24871859630f44384cb182c6059401a85e1044a37c261ec59304da09bc4628c3d10fe05942f08cb1066632de6e38cae987b19bc836904920163f3c1008dd1000e08d49d88e18918b09c413785910b1e089471c85e10cce05944448961118a1a6c34b845f0dca136471a48c58b1e) (q (ReplayFast.packedGroup 6 0x6c47274c638e0e086c12a4a97833e391473081c3038206a47408db1225238620b4c17702b215e406c92e307320014295858f0a5a0e3474382e5077e065c1488dd30546318c10d81690ffa2a5c4108e61038607047408db10e0e2a66496825882d303640ba8177071a3a1c0ca852b0a5a0b9414882a3077e086c1cc8c63032e0564002858f153205a42e886a310412a662c88593004e172c1e48a990dbe033c12c4a99833e14a428d87190e26389421f8088952f15e42c787fd104237642e88a9915ca379c1998a9715222a543bf85391fb21d4449b8e73128e070c3ce4de79c7a1fa471c4ae59d361fa474b4a998b1e164c54c8ae515b229847548ade9bb315e42bb86d70d09318e7228e471caa230c540c21b1c55230e19982271ca21fa4458c8c312b1036654093a30b2603644588c631c8d22c606c8a81274600140cf85790a56164c458815b1c3e0c2c192811b072e39ec6d98615036e0674700802100ba05dc14f82a50cb613ac2e882090dae0962458c0d915024e8c2c988b118c74e5c1cb48b1800a386c0d58db3050b046c70f40d99c3e2a049d180051bb20a1406c8db9116204046f08c6305fa24b46f3815b032a37bc1d081b51cee37fc16b817505564e6c3d88a1e9bdf00149d18a811bb20a1406c88b11b723784631892d1bce06540ad82fd0202391472382d7047e0a9c1558e411c5605d43d88339152e4e6a6f3c0051bce4a2a631c00527462a046ec80d91b72378414288b11cc6318c945892d1bcf086c12b4de1860a1c1c4194c6385620b5c125823f049a379c65b48b18a5a146c08f40d981b2164c5854285833e164c1cb88b11c8d036600293a3150237640cf859301b20a141cb88b19cc606a40e09184850b0014295852d1162057c14782851cc60ba40da81c1032a38046d981751ba60a8c9cd937d154a3a6c6f584f51d2122c6296852b05ce06540ad858f0a360a9c080817527362a3455392bf0792160c27f8aa4850b0014296851b05ae477c6e982a31c4e047c6f0937d050a399c0d48e1c81b300149d18a811bb214b42c9851b1c8a391c1cb80d905ae4a2c6e982a31caa047c6f2937d1c920a1627a8b7681b3164c7238397056214ac2c7852d05ce318c720823f049a37347158e531d32402c19c889b1a9222c42c387cd050a03648464dd98b2637647228e471c86393c1cb81b10562384c125823f049a0b5c6e68e2b1ca639047028de49bb3164c6b98397056235e4125823f049a0b5c7388de703863a0472e8e371bde38146ec4de79cc2379c6e78e2d1cb2381606b900b067242041424d799af2385c0d68e6c9af306a40e18e209ae7398c0e18e94950315e4295858f0b26146c10293a506c64ee49d993b705462a043e28e05104a089c6f68d251ae631e49728d78950315e41028363276e0a8c6e9817702ea4ee4149829502be4e94002819f044e1ff40528e1f27524f1c540802b0ba2183c9dd4a818b1e164c5408aad154a2a9c7ea8a50a78f15e42bb85c30b961a1401586d700f619729dbd3b3276e387a9d9c579040a0d8c150829f27654f162e3819900554f0e6fc8dab037e393a9e0c05901094ef630a819ca76700142c793b2a75f4ebc9de53bf8a52146c30a87150882197a9dec58f104a395a9dcc579040a0d8c002858f27720a8414f93b3a766387a9dcc579040a0d8c9d28005033e14ac2c7852d0a36387c9db811f0546089c49693b90ffa1f0c3e288270e0e18e49dd819d04ad4eee02c805504ad4ee62c78e05104a36e66dc8e8ea76f08149d28005033e14b428d9395251618540ce8059023d4ece1928e05104a395c9d7ce0f023606dc6e253ab83723a029d1c57906e23ffc6e393a3272e134a9d1cdc706e214ac296934b272e0ba4172815b032a0a3c055939b814a00aa9cbc30b1c3d46be10391aea6db08241144e058af2163c3fc8e050ff905a62bc852b0a5a0ba4172815b032e0a447f187fd05461dd40b48228a697164c546838314a1371e2c98dc7118a371c2c98c5126170e0c68552ef913618240269067030d4b0e805889b206e255219ed00b067a414a945d1df1c8637e40d18e12a3bf477c6fa81b51c2d477e0d481a11bf9461670d8db322531854812c05903393f3e33682009d53160c4bb4de19bce06a46f04e719d52070c7384eaf81da4612755c1c51b493a9e817900a9d470eec72b4ea1875e391a74cd00b113a234c1b483330672391c16b8e409d2719bc9614e878a5614b49d74e279ce606a47134e5f8fd23942712ce5f1c4a36ea73dcdb3038a3a5272fc1c5038239b271dce351c2636ac0d28df89c6b38d40d081ab1b4938d66d381b71be938ce33386989c5f12147f34e25838607146d74e1f8b1e164c0a74e0b9bfe39140d08e189bf7388c3f48e269be33a9c3f48eaa9bdb4bbc7474de39bc637b46fa81b91c4137b60d681a11c0d378e6fc8e4f034e384a6eec5792635376e0a480849baf227446983669bab1e249454dd38a360a8c85844d389a639141cd8e429b93161c95f4dc78b2636fe1be837b06ee313a6dcce750742395a6d0c58f0fea209a666c0210ba132de7438e53074239c20cdc19b05cd32c62c192be986b164c65b859306ee0e0c61a4c638a5614b42c9839704960b9a462c3850702318a438c04b276120fe3e28824868b0e5c11982e6867f0adc43342cb9102229413342b98126) (ReplayFast.packedGroup 6 0xc7c183857925c60e64002830506d2391472a82bf06de1204723821d118638aa15fcdab033e37e49e181a51c260ebc7228481057e395a1b4c30501ca03640b483070af24b8c1cc80050d661a140ac817502ee0a7c10d8a97038a0da40d58e151c32384471183391bf622c21b4c52b0af213ac06c8169063e0c1c002819f06d23a0430a819d0cb600846ec85d086d314ac2bc84eb060a03640b48307000a067c1b48ded1be21e6c30a8dd9199a06721b4c52d01ba0c1406c8169063e0c1c2bc92e3000a067c6f38a99189e0da474d83b11d69313e74b83b11d610da62ee8368953315e406c92e302d20c1c6f383af1c610da61cc8a9906d20ce41d78e5a953319b446688d5209225844ac82011fd20ce404886e11cba4f1432d4a979b6237046d48dbd1b5a1fa419c88b08d0b38d4114823f0d0a06dc6d88db31b8234dc6de46859bfe1a1470046b381ca03640b4831f060e00140cf851b044e38d44ae86150bd2067432d8013277e1acc858907c92bb25746dd81b71c0d25760dc8eaa860b05a406c857907761fe215fc61509110396072816181b23a8c0b440e581ca03640b48307000a067c0b0912912ba2a5c6f682bf075e0c1254bc0d9077605a24aec0d902d20eec06c8169060e03942bc92e30ff2379c1d78e9e82c305841b7c169075e03620b0c16101ca03640b4831d000a067c1b781ad153225747008a971c352a6606c8169063a00140cf8dff1c322a5e0ba93c092bb058407280d902d20c1c2bc92e3000a067c496868504a6096402c88418c360672342c5790436087c70687fd1a6e38221b7c0d902d20c1c2bc92e31c0e3a0474a82270af237c43fe8de682c3001406c8169060e05841dd82be81cb03640b48307000a067c15280e51c8a382c6ff9129275503961b78169054a03641838005057e03921b7c169054a036418e8307000a067c1d8836f0d0a312c6f14685a2521c1c496825a86df05a406c83b1054a0c74002819f0f361dd44968c4b1bc641ac12d42bf833e383c0d081b91c5244a475640e582d20a84152874701b20c7c18e830705da15e49718399000a39046f28ea100ce067c2c9833106de188c8948e13057e34545f98c4f0efe152c076811701ca1e8a1b7cdf9006a393c2ed884120a505a62bc80d925c600140cf85910a5614b428d816906de05640ba86850f8a1f1c151881d12ba39147218e4f1c8206c40e38e131b5601641db82e51c8e067419882b30c36343c68986cd1ca5257629680dd0a3614ac3e3819f1af2389402c83b705ca067430d93c5040e2a62342c36f02b20364295851b02d200140cf85790aee25741c68a970c2a08fc126819d0042089c34290a3076e1f0a54bc0d912ba0edc72b800501b2318c4aec36f01b214ac28d8169270e15e497180050a5a0efc3d8895d05d22a5c18284811c4e379c73181a91c3512067238e551a6e3942182c21d060a09520d7c4811c8636ac0d78e1292bb03640b483bf0f6200140cf861512ba067400f805d01b205a41df881d06de15e4971859105560a742e486df1bdd34de3f48de6950311343e6925c92bb2574002819f02d203641df881d06de05dc30a865d02ea0564295852d032a0b941478dd30a52146c5408441079241f4054802a950316442c780af09b12576002819f01b20dbc0ba80591bb50dbe0b480d9000a067c9ca928b06de185402c819d071a0efc3d882ae82d30364002819f02d24a2c1b780590076376a244c7130b610dbe1b784891bf206ec6d54489838206d46d2436f9c8637f40db8dae82d3089c0b44269887602220b4c00502d22a5c06c839904d20a8c1b78e511c822a0433683391bae07fa1b7c269054614b406e800502d205dc0ba815906de12244ae8d371bb234f430a93c50c36389439580a9272134f61e4817702ea05642e88767015e41f269bc3c9000a067c2c78d37003a02a40ce907d0c2a1ddc4108e7503863ab269bc19f278a00ac32d80591c49257624483c906de09a4151852d01ba05d40ac8207047e090c70e802a8913001406c815902ee05a413482a30a5a03741b7851b09fe05d40cf85910a52163c2448059033a02242e28615278a10fc3bd80a909b2205c6ee4489800a05dc1b7851b033e14a471286150cb6197c220871f1cea07046e2436f800a05dc2408d79033e086c49682570c1e196c383836e890312040d481ab1b5d120670b81c11b4d09a628d90b1000a03640bb816912ba0dc42bc87fd152e4b8c24482691c0a34dc1db80050af2036497187fd090239d269bc58f0b26345c69e8d3719623182240c5910b1e164c17b8d63193a36746c98d9924b21f643c4812501ea160c29c84df10ea21dc48f88ff0902431a134c19f04d2196c6bc90251c49318e1db836e84d32a5c1cc83b704d10dbe73a81a91c5109a66f686e106de234c454826892bb15e43fe8a9725c60e642c783bf104225746318e2d1bce391c7318d7303521c1c70e8e1a9c5b38b472f8e549c5b389c02c8e1d0e0e3892713ce271bf61fa40d48e6e9c3b01746f7c21b04b1257637086db12ba37bc6f38e059c0a1fa473781c3035237c430a8e229c0b39cc71381c30c2a37c26f3c5931bce345c1c28c729bdf398c6b981a90c2a386a6f3c5931bcd25762c98e471caa394472987e90bba199c34b895d11a60da46f3c38307023182631c19f033a318c6bc8e431c26))))) (q (q (q (ReplayFast.packedGroup 6 0x37da072c0d9000a2ce206cc0e50aee06bc1cc80050b1e14b42c9851b01b236e41828161068a053c687811f051a0d5449682570d660a121a2c161035e03646dc8399000a3784142cc4f163905860b08285000a274a0b0c161035e03641828db901ca0e642c885790b1e14b42c9851b013a0d8c0a780a7023e020c26a8d93068a32dc1268de10e0220fc0f9428581ca15dc0d782851b3115de2bc857582be05741b143458d8e05840d780d9060a03942c885750b1e146c25483450e5615dc0ae809d0cf20e3c11f824503ee07cc69b803b0bea261424292f70c420a1427f8d99159a2a145678fd515a515de06c86c7035e03942bc8363274a15dc04d8d3704ae12140be8283000a164431082c919b518862c88593162115de072857906c60a4c141815f035e03649d28d990b22164c01080cf0d8e16442c98d3704ae12140be8a8514aa0b263c482c8868b12a40b081af01b236e40728399000a15e42bb8a970e26192431e87fd0eca0d141b18dd902be1744013801b079236aa1a2c399035e03646dc8a970af2058438987fd0eca18f43248653060a03942c8852b0b1e14b42c9815d06aa0a9c0e782e7042209142e88d37090a2a145688acf25ca29520b0c399035e03646dc88330a3614ac2c788290f8a14b42c9814f24c2079c15740d9835e0e642c7852d0b26146c0a7811f125a03640ef81d3055e09d44198161045a368206cc03b035e03941cc80050af20a04342815f052a0d1438d870f0e421c9406c862106c208cc61a8b1c8c4315dc294852b013a08ac10880b10c4211f41e49330868b001458e8005073206bc0b0823301ca1a145728280835f06bc19083448d5300e47e6448982a6258a142c52d052603720d7c489035e03941cc8005050a0a0436286a916391a162bc86848d8b15e414f86858d0a0d7a354c6a90e4238a470781a51b891aa63548df51c0e06cc6d246a98d52369c0d38dba8d5306940df8e20891306bc0728579046608ac1b041af8d5206bc6d68d7901ca0e6436282a1051a0cb408d83990af2257430a84890ff24eba244c5790b1e209424487fc92bb25749e146c58af21b126d6c0e50af20a7c362c35f047e0d8a0d7c005035e00ec0208e3b163906be0d786a9864a0d120d7c005163a039419783990af215dc2c786a9105220943f381af1bc6382c389871f06da1ff446a82a10eee25841b186c5013a38d49be8dab88fa02c20d7c29f054a06ba362c6e11bc637e46f087131ca6394433386c48d53001458e8e291cae06840d581ad1c1e37143cd8eac835f00142bc87fd055a1aa40bd40e58b260e640728397035e0c2c1a2c3991c3d06be2c9839901ca0e5c0d781891b560d1411c82751b43067c1cc858f0a5a164c28d814f023e077c15788331c52377c71f907b1c1d20ce6d08832868b36ac296852b0b260e640728397035e0624173858f0a3636e40a7811f125a095c6f08345257220fe151883e9b57164c1cc80e5072e14b429581af03120b9c147815f000a027410985cb1b330e642c7852d0b26146c0a7811f00764d820d7c005035e2c726c9ce4d1cfe0e847354d0f800a412a458c585257d0d16295858f0a361c0445841af8b260e640728397000a0d146dc81af05ae313c82782a6989f4e54020817b0bea17e441f41af9b72164c1cc80e5072e0014295852d05ce4a2c0d780410f3605ec15185f5107d0d162c9839901ca00142c7852d0a360d14119814f0502047c572c03b189e1c5c9b58ae4989f0e640028c351a1e1e6c6274d0f9cea38a40d88eac986b1c8406c82a315cb2b9461a8e070346388261ac1b1037a37d2572ce171cda069c6fe40e5800a30d46c98ae51a1e0c140b0819f07320014296851b1cc6387c140811f0e421c6c01d883f1d2a06f40728cff8bf205ea572cd93186a067c1cc80051b32387c08d8db31bd62b9470081b7037e391c74a839905021c8474f4ae5800a15e428d804120760a940bd84fd1d223a6c2fa84f50ffa2b9467f4da980824daa6ccc0051a1d364e0028d0f1ced30d61cc858f0b2630d46bc8321029d35e60028b1c9ae714e49a64c35873214ac2c7852d0b26146c182814f0216047c6b98dc7186a074c1744d73860a0014295852d163a074c0f682e91d2a077c6f58e01055e0a9c01a873f053a176c0688fcd09a73bb4071430589a60c126b1c2bf1f9934f68a08fd89a6f373c6e883a11b99343e2c9837d06ee3102666c66f03fd318e39b828a989f39d470781a31c512a66092917e952f163c4128653104d230e2a38ebc8f3717bc3cd48b1905236843e2479b83ce1e6a41fc5790a56163c28d87fd107d1e6e01e817a8d67076c8944685845a0d8a1a2c52b0a5a164c1a244818da6250c4a6436f86fa0da61bb8c66860b391c73183a11ced05860b08e9e857f213c44341698b861afa072ce01073637f206cc5790ffa14ac2c7851b104a209c39087c4800b0014138826f01ca001406c823b045a08e411082251d6238fc6ef8eb31c1e4b0c6f940d981b23a7c002826f04e2039206cc00504de09c406c80e5844a20ca06cc52d0a560364002826f01ca371c174815b032a0b9414780ab014a00ac9a581619cea0e6c74740e58af23ffa06cc00504de09c42bc858f0b26053c10b822506160d844198dc71d3d001600280d902d2039415f82a502c20eec6e281b71c1d0afe07280d902d2) (ReplayFast.packedGroup 6 0x37bc3d0879d07aa118c18086030fd618c43e787d123ed25de5aa85851e6a2c1c4bb8b4a9eff1d1c627868c9ec7345c4bb8c609e6b3cd42c285430b3624dc4a389331dea2c1c5ae8aed1e8a3a843a383710f420bb488d4f4b82da1a327a2c817216938962638e249e6b137c2c285430b3624d466c84070ea21c4c6f783d51e823cd43e987ed1d520cd495b4f359e6a2fca7a0c32f0b0a1d446f783d509be3cd478c8bbc9e6b150c2cd8937128e1e743d0893519b20c0408788ff0c0618c44a788cf06ce1d5a795c5430b0a12dc2cc8937217e23dc75d83d1219a10843cc8513218129ce539814116f529ce5398b7a9e474e6c59c4f198f9a150c2c2859b1bde3aac87d893507ae18dc75491111e2b04841b3909f01c53c4e1b890769da34814764c34508853b060e98ebd80b20222754ccd90c6e163429e875109ee3aa45f14ebb896e0f44808859894e729cc58b48838efe220a539ca7317593ad625184a707f61372758cef523b93abe13783be94e73a6c7578a7284f30c1c13c816d20b20a9c114828f013a4c9a755c58d0a86166c26f8def0ea23aaa757c58d0fce1e5c41092a3257e2daa743ce8721613ab69518b6a9d5724d466c89330b1a04943e989211d5311843f54e9982da408495c4e878a9e3fba539ca73176934e639a850294e705245394d1382b20a9a67ec4b717110c3e1878cfc94e72c5c7438a731d31338622584a094e73a1c68987df01da1dfc6708d3905f24b041c282c3050629ca670c77f1d3e4b944998ef51d420dc43ef8361040a338274bce1b008200ec0fc4e87a12a3a1c0768e970b0a25dc5b54e87a12a3a1a689cd131ab6375469c4d138b0a25dc9728d129d471ddc7f74ea18d0a201a74fc5851d7d3a6e9728b589d33309c9728bfc9d2f458c6ad4e95896e0e0c9994e918d0e4792743cc27181616144bb4e8184c22cca46fc96d11bd39fe3a88e229cf703b48924e778ffa3c4c1544e7586ca210a739d127074d39c62aa84c519cd39be2d28f7e9cdb0df44d18509203d39ae8a28b1c92cb249c4b24e5ba0563bd472d4e678fbe4b82430c37d10c215c475c4e6381de43d2730c12506ea442a72fc56524e939761c7900093471dfc1be83a9221623642b889a29cb70df472cd2090ae245fa72bc37722f2376a72acf510b4a3d2a729cfa10b4a3e42728cf450b4a3d1a727c37501da2a647f8861c9c9b40ac77a81330ae24822724c38f20a1391e2a582ff0f4939162a58eae9c870624136816d067210ec95c4e4193321faa71fc4b916e10ce6184816d03e10cce1998f411ec60ce47c0433386663cec1988f3486670d041998f5e89db0f2c27485348047008c276930c9c4314f47104e3d996e154c71dd1d1216138e61498e3781ee037271acdf5033938c67748fad037e3c8a716c15f02b60b9a715c447088217b483e4e2980aa00ec0444e27897612bc5ce4be389be162448f47a797c6107a03bc7530e960a2c41c85b880eb01d400080768f3f1e7c28387a69c4b1b7493b4e238b1214f431383d11c43473c3d34e1f824a4a1a4b1c53d12c538760628744948f098458e4a439486291c0154e1b841e08140584e1386ee0d947094e198efe0df44a84e178e8e1fe270ac6dd1ff5384e3bf85890ea22542708c58d07a2448a707c7471c1b15348584e0b86ee0dec5a54e09835a4e2a703c78126cd38163bf933e9c0316349884dff902a48aa6fec54b242137ee2a091fe9bf3152c9504df781ea47c26e9c54b1ba52a5e18d8a969beb056c9e248c586f623126f9c5eb20d537c62ed93769b2b4c046ca4be1863e2f826f7c53923c537b62a5915a9bd7152c8fe40db89ca036a497c4e3125d2506271894088a70f1c2294de78f9a3b6a6f2c1d31895378e30793729bc3152c9894167872241da0a8c15102cd377e2a684fe9bb71f641bb92089bb31f7c8734dd790d242fc2248ef511ba264440590ed0751364e3669343101126163e6837d2119232e1a788cb1192222c4d38d9288b71294251840308b505ce1468173130920be273882e893b40ac3e98c9f024a143c49040a18b02028424e4dd38f020be43d14dd18b262b026e7c3c909fd37361b293109b8f204c6e2c76d0ffd37066ea8a889b7b151429f8ad494f329ec537869114f136ee1e483cd230536e62a684fc9b670f2465b4db18fca16024b1c75112c536be2c88d0e9b5b0f241e684a9097611f44fc4dab8efe4cca6d3c1df02f536962c293749b434dbc56d4c359d7630d44b48f15036e3b226ccc26f2535364e0928d79870622e269bc5150261343e1e684e915831f7c2c04ab189522b9466d8ac1095a12dc5584ac1958212c45574cdb87920f3494b4cb78aa613fa627c6b10ffd30d675d8ed11e3206947954ae587920f2c8b34ad38aba42a2568c1e1209d2b360928acc959f157427483cb0f1e03f429a4acda53204c254bc16d04f207e2542caa307a22a9252ac2ff268d26161708191202e0d7a4b1c58b248613ea4aec4c71d8124b63bf8933126e3bd44a388050f3a1b1c3118728907f0814114883385460d721a6c189071e0ba21a5c34d0ae20d2a320c64124c91c6e307867b0ba11c4e2a191c48daf3bdc8b446c58c464ae2342c5650ae2432233cc87d135e2022310c54b25b6456a2bbc1490d190d5600e80b0868b010c2f9908a850b1b6c36b85d0835f062417341618706)) (q (ReplayFast.packedGroup 6 0x479a7becf471efa1bac7bc50c7844a1b02860c33116d141ee8088bfb05ee2f6a825c54b188a1f4c5b450258be217cc28145c98b7e172435d501185f20c046544ff19fde1e5c3f388209fdf0e6409586e1029a04327a2c4ad26a933561c28e62988b39043d04963813a02c23abc7cd0efe1634076854b09be1d44888924b12c6244431b891506021a4c3458ef5123626244ce88050c0e1e743ab836711a2233441b89430c620fd4369410d821a2c54622810d14e63d8c57d8fef05f2152c07a8781070a4b047a082c7128e42fc7958ded1fc2045c18d874703663d1466a4fef85f203d43c0845f070a43443e689a9242622ec3a3875105860a0c1568ba51a73410469c4f7f8be21dea7b1cdd516d13d0643b92bc9e570be43c0894711763f841618f198e8e3a8e14182aa9d3337546044e958806129a622c10d188a2c52362c6c50f3938861028258988b04346228afa9c2f081412a4cad8c5a16241e88e20988b04345ab845f1d562eee5b48a9781da458a4cdc18f005509fe065802a821b04345398c4525ca150c3c0827f1786161425b8599126e251c4cd89331dea117c54b8bcd102e3a8c5e38ebb1c2e45a43ef8bbe952f1e045e18937128e266c22f8cad23161e745dd8bb90c4609f40558a96995b1d1c3a88fef178d266e176831b133509fe2a1827f26aa12dc586427f926e251c7f087471bda188c17c87810a8609fc586862d160531160868a7325ca31145734c8d852600aa622c0ef05f2150c2c28c45195a37b47f086230e8e410458d88170ffe1a1c1a2859b126a24dc48190bf1bd64d1c03384430952131c238846d09ea11346464cad8b0a36da622c5430b0a4b4c3a3875120822c4a13fc27f06364a524cdd177177125de11480b0907f3cac0fc4279898e3852086c83f15ce29cc41f899b021a2c1c4bb827708be0c1c7f787470fb21dfc2a18585160a2c3425b8599256e21ac49b83711606251c13c497788be0c1c7518fef0e8e1dfc75585430b0a31cc4bb859b21c621ac49b83711866251c620827f04f31e743118278933704348208747160e09dc2a18585160a166c3bf8937128e1e841809025160525de2a1858518e61f342cd893519b21fac3498ff0907f29cc086854308be25dc41f8eab13361dfc2c28af31d2a2bba4cdc45f060e3fbc3a38ea31d56150c2c28e9f126624dc77a89470efe4afc86087a10f3a0dc41808623188909e61838fef0ece1de491f816d152e147c0f98019003609e40c886a38d46174241fc585257e2d2c3bf85430b0a24b42cc8937128e24d448189331dea117c74c92450a061d1c3bb87a10f3a0bb4311899b17ee300431690e304ee0dc441f499b8efe150c2c2892d0b3224cc77a8ea106e21dfc2a18585125a166449b8947126a1d1c3bb87a10f3a0bb4180862304ee20fe3a38cd91e3202ac54b8cad0f9a266c41f4a97952e05b4795d253010d3c6622f920d163a07e40b882a3243a02c274cc45f0ef23fbc28183bb07720f3c2f985ed08d21ca42b6924892ef0434820920512ee117c75585430b0a166c95f89331dea43041b88aef0efe150c3a385850b3624dc4a3879d0c461e8495f845f1d560c1c1808c45964209dc0c492b905460b824bbc10d20821d9c3bc8747240a153c6e783e1080e150c2c2859b126a24dc66c89470efe4afc3d0879d12ee3d8c5f987cd0fd617547f8497795da1dfc2c285430b3624cc77a845f1d420c041b889d7163e09fc1428e1b0f9f4d3c1b0410d8f9e25dc0868c7b18b2150c2c284b7060e2f1c22f87971d5631ac4358c3904fe1dfc3ec92b706e2446c74c8c44821b1f3c4bb8ae70b0a150c2cd8937128e24cc3bf84df161a4784795810d022246fa4bbc97720f6117c7558b549bf74afc5a549779e321f3c2a18585257e2d2c18389771bf6303c60288171efe3aea6fdc5850a86166c4998ef5257e1dfc7508371209525de4bb8dfb20213c662a185850f9e117c755892d0b3224dc4a3877f1e823c6417687a10e8e3d145ae4f1988be3aac8638f19102e4aca863c5430b0a24b42cc89331dea1dfc750837122362d727a0c77f0e2637ec7a0492d896e2d3a3e7c92d0f9d43063bf920923ba3a843ec8c0ea13f0e0c883492d925a117c755907b1625422e12d91af04b141ee2c292bf16cd41ae2568b9aa097446c5b74eab860e313e1c38fad060e0e1c79a492d8b0a150c2cd83071d561a3413e904b20d62f3440b90950d62313c5df87470fb224b2835c93519b224cc77a85850ea247743e6875706e23aa47d68335177d412e2c285430b3624cc77a84072022412c1b88387076e48243e587d9263631ca825c27d060e0efc40b8b1aa04b195480fc16d257140462c285430b3624d466c89331dea1d446f791dd0f9a1d5c1ea8ea9066a3fc2755ceab0d1a0e3413e83070b0a3eb41df881712ee4afc6074eab84ee1614183868d1d564a6c18383b7102e3eb495f8b6e9d5716142a1859b080e1d446f78eab07aa3fc649b8947126a33644998ef50efe1f343ab87a10f3a20141b383010bfe4b327d6c28d06ba086c1534f35851a0d74153809d008202c278ccc0112ef1d4478c47cf8efe1f3a3e8c389107d1f3e2c285430b3624cc77a8937080e25dc5838b5513aa276457680ed09be23fc3e78b5d1d420e0c1b88b4b0fbe3d14956911a8f9f16142a1859b126e251c49a8cd90ea2) (q (ReplayFast.packedGroup 6 0x152c5bb83f7153e2a6c3bf91491a320e147a090112582398c72c894701ae0b1c4808fe10f4a181427a80770d1211aa1fbc3d11c461d1c7fa877f0d0e4374482846a82e71e5c370882308be49bc1fb82ed06020be465d85890b92359c5508a9d1972346434887511d620a341b88173054d172617686e10f2e3edc1e8866120423c340b6879b02223bba1fbc54b16ee16241fb8d670d221d442e443f79cfe2dfa00bce45002e0c0417c875707ed13e62c4854b09f224445a68f131cb11d5e3ef82ed08be37649378d6514fa20543ab811123ee3c323abc45f0fbe3764937875723ef0f4465ed1491a3129f665e8d21133b0a34153836302da05c44b14757902a1fec77786b124190fde00b82f906020bb472283f715422a7465c8d19051a0a9c1c7817287ef391422f8dd9002e0bb418082f90eae32ec06f80e116fe1dfc1e8858909be0cbc076854b0ea21f3427b8911122e18dc48a8e591236241c4c4899d06e20f141fb879d0fda103459c836708d23eb4468845114fa20d26b2d1491a391d5e1978cbb0eae2dfa65dccbb23ee347200bce4508be37642a5801716ee49d46b288150efe42d43a387a1130e251c72c8f4106e241dc68c52758b120f4493a8747216a20545bd52758a9613dc31b89892209005e00b8e44a4cb0c248fbc1891c91005e22f8dd916fe2ddc3a880170f9a484c68c828d16720e3c98c40178a96005a6ecc54d266e3762722d1f7152e0bfc076877f222e268c7f88b2104be1d1c59b816d1c8a0ab45a582832021237e46f83aaa31f1dfc430490f8d9a4c74487890d10fa26ac738c12f0ae2485251fc4c507f6155451f8e7080c7152c3d08989131e18dc03184f7231e045a930c54b128e42fc3d281170c46019c738525fa3a2494e46e83a89fe30bfc2a5877f06fa3fc2925c0a5132948fe05986c71ff9407e136901ea45709b48ef521d8ea243e2908c26d0c46407a8ffc6910fd547f648f8874a3ef03b48b18b5ea3e31ac47fa51e58f020bcc3d051e3889a2f8a8f0cf4123a30bfc4a390bf117637b47f08a550c3a0b0c163873701ae47428efc1890671474614590470911473e002812b029d47161469318a37f1d443f651bb82da0a9a68fc3851a3d46be3bc90b0a33f20ec449518b85fe03b42a5877f06fa1f344038e59135226b44c3886911161e8430e81150ea2457a8c2c77f0a9639644c387a10e8e460e7bf87fc9cb340ac77a8e5892471f644918dda9a930e0c1be8d48a2ef0bfc73a4005829200128b3c2190339456e2e085c70cb536c62e685cb079a36c28a0c5c10b8e1962894c4a70e1a1282893c1df003d00160a68004a2370f445b04045808a497a7dbc6271f6d43d61f583e90e6a00fc2f681f8a1db0f440368eee924b23fc49250e78c5a41ea860cec507d141ee3bf87d9070645b2661c7df07760ebc95690b4800b2bec0028bbb19860e641c4904ba0021a32808d2c1070a0b0a7f8c7a1130e40ac77a911522fd39160c4816d06724ae403386231c893fbe21d86609f7705b41574cc399861d1c7068fba9f8b16f42df87e49f77330c3a3845f1f7600143ff83bb1d0d00160028bb09f77330c3a3845f1eff140c820902524893df63bf92090c524c12661c14d198537662a690b123a2377a5fac43117ea0fb21ffc3ff105d330e002845f19862ec478883bb1bb111ae235856308e137f61c183851a21330e0028f7d073204ac08686e10f2e37f418d8777240a330c33083bb1f913df6002845f1e222ec27bdcfe124f649627b2c6271f753c463bb8e869bfb30ac54b8d5e999f386c1ae4353824a1f4c1a946778cee17cc2c087e30d7510be21791ba984314f488846778be619dc35d43db8072179c1ed8465110e3f324cdc5210a3e0b9c716899a97d7015404245c98efe1f3462243b382b20ab2002c14d0009007e2fc822120e5005e3bf8e10800b00147f7858d0fce0e64095845f021a1a441d98beb05da0eec18d83b91eca3f2c7ad86c10b920c1c1138fa71e223ca41568035002e0cbc1b388d1206e058c0db8dfd15f5005e14e801f002e021477d81b717b632a43c0904a97d70ecc1cc812b021a1a440028fef0fce117c7f88beb055e3df47e58f7b0ea21e646108fc5060207846674f7d84461b025f5c399077e0abc7be8fcb17d63dea7bec7e70f2e1b042fa816d0d764e142e185b11efa0e3483d4beb8ea230841808f4b199d0ece1cc812b021a1a4400293011fde1f9c22f87970e8e1d3c1d982ed07760c6c1dc919f1eb23f143758e0487671e5c00287e708be3fbc3a78747073204ac08686910b1a3fc47bd90ed07663ebc5f58eab20212fae3cb845f0fce1d3c3a38bea9ecb1d445d24f27842e258a787c5f7008641f23a7c5c91efd00160a684ef1fde0e64095845f021a1a447f890e7000a3c3c7d08f65065e0ee47ac83071a723c9c01a836711a240dc431816320a603a40db874f1bfb37f45ab4f65873204ac08686911fe2117c7f790e7000a3e843cb83af1f5e0c6c7b29041198619847e24f65854243047b240058fce409435d86750cee1b0427380050b0134e61528d38a1cf3fc41cc812b021a1a447f7858d08be3a1c3a390f51ef62fac95192a907663ebc808d011070a2fea808c27320212fae3488f7b0b1a439c1df8faf04de09cc5f58301070632d287ac7e70d8209bc876c3bf21cf0dc4758ceb1132e) (ReplayFast.packedGroup 6 0x24f42388bb1174a2eb42c68751197524f60028b7881e7001400b810b199e2de42388b870ab62ec45048a0d174a16343bf87cd153a14f43a889a7135226ac4d68a9b0c6e3aa44a3890d111613dc27d812102461e741e7803708c6038c311885f12ba20b45ce80f307f202dc8d34471800a005c3cb8b7908be32dc2a990b11b6629f41f085f70e8e03643b38bb1141616343bf837d153a38644d489af06ca22ec4718b69168638e4052802b08e203ec03d8b5720260ffc49e82f301ea0b1c69c935f165a25a41d44ccf800a005c2038b7914fa2ec42a3858d06fa47744d38637243a2e9254fc58d212d29f622f89238aa64cdc71e490981fa0c2c08f49078eea1d942e8450b8e8e1a1c7fa441f8a8e16241e884f70f32107a284c2751ea9141629e90fe802f00148e78909002e142457b844d14fa1dfc1be890715e6450c57e84af0d9a202c4d5890d20ca142c6708af90b1224545778d1915f2162425786cd0efe202c4d5890d20ca14144d48947134e240c22687a10e8e3fd448bc68708d9241e1be877f15ee241c57e86cd249a43a2483caf70956151c226881524422be426f858907a2245457787df216a1d1c27b87fb122e1a1c4838466922b0494491450994fa005c48a8afd0a122bbc3ef845f0efe0df46708af90a7a333c5798d21130e2a7c17682f305fa2bb4574828d26e20d8c51f8e770c461d1c3ce4a9f87f613142aa8af90a7a1e843d287470c462a7c7fa4d218efe3bd4726923f1015333e6678d1985e645245764ce1a44229f2667c77f21ba251c5758f411cba2bb2284c1250efe1f646ed89a7135223dc89289710a12144c059922115f22f8c2258ff915e6189c25c912e922b29f400b845f228620542648af3243e169c2a3837d15f2147426f858907a2333c57790b521821d1c7d484f7122a3d041c78aec999f1dfc0928971124602cc6704909800a24248e74a7d802e29f45804cbd8aaa13142d343f78e6a0fdc1f6498989ee245c31b866313124392622c6290f3d1a0e341845c94ff405c2c04a7d94fa1634484801714fe2be43a88c4515fa32ee3488a9a988b1d4429e89bb0aaa1634268877f153a269c4d48aeb0c6e251c27b87a10f3a0f3c179862315da10fc05580a502021f3a54fca3f0be610fa53fca7d1212005c6228af7089a29fc57e86910b1a383c54d4a7f87c226fc4dd85550b1a163c370877f06fa1f3454e8a7f135226bc57789471176238c70691af0e8e1d9c54f4c4594fa005c4848797098a487c41183e1137e26ec2aa858d0b1e1b843bf837d0f9a2a744d389a9135e33644a388bb11c638348d787470ece425c5778a9f95d602942388aed05e603d46fb82c7075238243cf4a9d86fa477254dc37d1d6129fe24e89971c1e425a53ec58d1212005c53e8de115f22bcc1e8875106fa477447784f694fb117c6ec4909802e2bc23abc067121d018e3138dec802f005c722845f00c624243ab490f8aaa0fec262844092131f7c17f80ed0efe0df47f88e5b230a1d1c4c38869216a1ff4723861d0b4a188c0338ec88eaf018c00b87571c8924161c791c491eb05b419648ad82ee08a23e7c3cb11591d5e17f80ed0efe445c7f8874720821a240b9875702da0ab4141901116ba27548c54757969227348c54173851a05ca344cb2b0ea22cca238c28d0202265401583ff0f261744106901880c711c472280630fbe005c17f80ed0a96117c3bf837d13463fc472d8dd7230a1d1c4c3890114aa1ff486e8e470d0e2e1437a84f508d511c67228063002e03b422f8dd90efe3fc472d8747130e21a44808ff5216a391c30e8687102a2e9c5c4858907a210742384077902a4c6a031c01700ee03b42a5845f1bb2018c3bf8e5b130e21a4723861d17562d745c684df1e82109e20888fe80c7018c7f84077802e01dc72243f78be608a203bc28d1fe21d1c031911702e62cca031c45f1bb21d44500918a802f005c722806300ee0bb418082f907ee13e421345c98fbe0d8480082110d7d109e37085550f2e208c65d85a7095213142c4877f16fe2dd434887cd12110fde03b82f9002e39141f083f7169901de03180171c8a152c21380770efe101c076854b13d227945bb84df0b92251c85f926111fe1e9408a811716ea0fe43148831095e02d448745c99e8213e68a48b4c80ef1dfc37085550f2e208c2d384a916ee01dc5bf4063802e391422f806305da0c0417c84f90fbe450c53e44f986020be417684f90aaa03b42a5845f1976137c2c485c91a4a3484653875109a2195413a91f307e610fc8138f0f055d1726176828d08be172415344f98aaa117c1f092051c1a46bc6e787470ece0fdc6928d21194e29fc2c684d10caa386c13a82850e561a1c75883710f9d018e00b8e45084e018c8a18b7a82e70c24155406396ee162426f855501da152c0b9877f00c635dc69284d11e82251c85f84f911fd018e2aa80ed0ea21f34031921309a234820b9c45f051a2ce405581728b9301040b9406389be152c03187a107e64a1227cc3f30f4a045c3119130884f005c722854b1c1a1d1c213877f0f42251c7a08b4c884f0f841fbc45f051a05ce1c78cce80ef162434887510f4231144c489031cbd005e22f8e451bb2005c0b9807705f2359417c8e3f197a162417c854b0c4e0f4427c8111084e474c47a874712063fd4343846a80ef05cc71f832f01da)))) (q (q (ReplayFast.packedGroup 6 0x1f41de92cd0b0a2bd2873c3cf21cd3de60b6822884ff031413f43bd81da01f46fc84bb249e0ef47bc89329bf3458c5b143bd860e03b403e85430b3e24cc49b8e59128e0dc48b58df9061e09cc0c482e10efe1e7431192b905460ef28b5c0ed00fa1d1c95692d50b060c1c15783bd061e3d2e180877f22d50ef69568f4a80fb052403e8587077a4b3695f8aee877b150c03e8e4512660ef47bcc1611cb10ef603e830701da150c7228937128e1e5c2ca87e7104221e418783010c5237e47bc87510cc2187c96a407d829201f41de9215a5ca2bb21dec07d02922bbc58092bf0b06064457c407d877a01f27a5c14907323d2a03ec0ed0d1a3c3c076807d25aa06463bb819080fb03b47ec8937128e37e403e430fa2c62c8203ec101015a029c2a1877f22c61e744f189df1642188c313802b061e01f45b043bd877a3c3e07685430efe05843428e591e1d0f8e2b38fec877b1d1c07683bd0d1a064628183e32162148428f83070556057c157819105d20edc909c47b0ffd06461e4921322e602bc0c8521387921ff490986b90323064481d468da2c62dba1dec0ed25aa3f64499902b259a1a343e587dd071a3f644998ef502020c1c3a380ed05560abc0af80ad014e02bc1099215077a09cc3ff86b502f548568b192150d9a278c5b286c70056032c12c468d81da4b543a3868ca5ab458c5b3468d82920e647ec893320564b343fe86b90d194b4e0cb825aa59b491c5b7514d8d0e1bdc3cc914d09ea11e41a28f74a223161c2a184df222237bc48d80370bb2180c204863107b24b0e474894e919f233c4464ce5815e339295ec4e707e2140a60ec3990256043460e52ad860e3a1a82dc17720b5428622a84bf24ed21e61c690a0891f21e4815890d12664d6424752a98b221b647664a7fa6fe29fa766c5d1202e3b326c3c7771efe1ffa6bdc63b088534b66bd8cc91b0e34b42c28e0685330a6406e50d58a4e03ec86a52a182fa1b1c12b52999fd604da94bc6230ded4a56314915c9d8f0e3c763528ba2c63512942c5f320f949ee5398d6ca4eb1d1c8f2526b806249862f08fcca4b7019c0fb524f9d3e0012926c4bd0b3d48763a3921c9cff261c73f898ea47f41b482b4e3b91ae225227fce3b09fd107e25b841ea4770fd49bd89331216496a665c005199545b63638e21871e3882829d27911c136de3bf8eed0f4a15946db4eed8efe45b272dc0e31dda414a213c2ff01da151c3bf8e5b06fa3fb44c3886922fe15a43d2861d084e21da90ec6af1fe9484e9148fe50ff948362a188d911c239fe77a90ab1cfd47de4408fcca3e70f5c8e04e6d84c218a473651d38caa20a28e7c1ab10e147269728bdea38b1e94375880aa327057c0ae835ca3231ddc3fe518b996230528c2c3f509561082282c77f0a0945562ca8004a287096489fc05d033944c62f985f109f936460b693409b0311349274d7d9afa12f42588d909afb360425a8d7ca193161c86450ffa2c6350a874c53d2325237e3a888dea1cf163491d4e118a8e3842872c365166d43762a3926aa14f07ec12b5081a08a080a823d2e518013d565d58b8d07a22e6273fd303241125ee5d892e516b925e649589788e931d6c4bd8630851712742a18e45127e238c49b8947126622dc815878105e60de407a88bd1cca3f7c16387a5075204d43a48121009a18140d6828b208e060a24ece7f0a86391449a8cd91266231c8158587024a0dd41b2849c9baf034c06b8f54893b1f4c84b849d193e0d44099834f0fde1d2433580f10126375c14450639a06425a82ac20b06c5409e0028af49f6f179c829487b90f604c27aad191193d3c4e2a1837d0efe03b472d86851e1f24cc8538fec9e1b150c7224c218b1630821efc3df196d3b6629185809d93162c84b4eb185fe210a73fc2f311c939ce1b287d31ce61fb2731d0551c8922f63c080f5058622f4855888b1cc539de2b38fde9ccb47944c3898f205642ac731d0a71fbd39162c3859a9c7f235c4444e238b0e150c9754e1983d619826f0d13f1321375e84082009aef1e04179837901ea0b1c3d283a91c1204d26b3c6dd0e51245613083aa91bf12e448a46f991be1be26b2c4ad2391005e2a182f325a9001600b814b000935061c2930a9a67427c6a04d2185fa0bcc58f4d1987a2333a48ac58907a2189c48a4ce186423eea667c53d0b1213da1ffc0fb07fd32ee1e88d329537020c9ab4a7d8e8e440a4cec7932355266e10d896293131ac459c493d8be60fa248ac547131103ce07e8315023d001600b800501e624f48ac8ba509be16244cd855b122a2da44ce82f305fa2d5c4b48b2c933b2e9429e84df0efe1e5c54d87a10f4a1d1c3118ff5216a0d148a4882916ae1c6407a8f41087e0fcc47f491586fa1dfc6ed891512e237544d7844b089a02cc5ab88e3173a48f44b48bad165a09848aa499b81e624f400b9159174a162422f8b8707a229f45b487df24de266c17682f305fa2d5c4ce8b2c933738e43ef9159174a14f426f877f01b22a6c3d087a521ba1d1c3168bad1fea2cb435883211336399403f92249537251c7a0914916ad266e3bf8a0f0642399476c8fd113362d5c07a8f4111fe251c831499b864203f4146811f054e01044cd4a7d8a7a376c6ea89a716ae18dc18584f70e8e0abc5a1816d165a0bf4873496981fa020c18a901288e3376c5b440f381e6) (q (ReplayFast.packedGroup 6 0x33241f2874919861abc1be877f0a860c2c8a486250e8e1ff415780af0f9615fc40389ad015a42ac2cf84a908fa40ec2fd896907dd1896080837d0efe150c312859b1fb2167c2b385650952201c66d89a9135a251c44587a102660bf4059885f080e12c49168b9b14061154894840324c5217e5c28969165518961be877f0216117c2a18933126a24dc8158ef50c6e251c9048ddb10161e843ce85710faa1f5c17e85ff026203c4616862516ce25d461183c3006e038c42f89dd125530b60858cb312ea308c01b85d9185932ce6a789691965311617e8c4499930f946618cc911792fc618586d922060a345f84cc98a861dfc1be90e30d1a0df44998ef52412376c3e58b6f0db30a3483f468d9fb22eaa1f2ccc30e9222f4346915921e21d1c1ef86d881e70c2c0808cb707ca0f242a9828d014e02bc153903b02b203ca36cc5430efe0df487186d9171a49345da46d98a861dfc1be90e3126624dc77a89471bb61e843ce82fd0db2189c5da46d99aa64994664468d8e9245643a488bd198632dc1e783c921e217dc3a3855301fa150c3bf837d21c637e4726859b0b3e159c2b284a90962201c5108ba3135a115436c888b026602cc3468767243539362a1877f21c624cc49b902b1dea39344a388f72412202c05987a10ae21b1c17681310d1a047c2898067084212c45d14df98a861dfc1be90e307be2e326c2c9331dea2a726bbcd7716e103ce079802a9517427c54540f380f203ca6bbc4bd16f5351e18a834c9a5b1abc266847c9a27427c6a34cff92663bd484f4cef8e8e1d448788d46917b01f4187489182be344a439c07b20250ece0af83b289471154251474980fa04ac145c595029d005e3a482f30a8603d41bc90b30752005c145878104c222442cd859f0ace1bd44398fde91231e0407a8933126e40ac45b894724b204d416387a506da0134302889111a11d262a18e6505e60de445e873701ea42cc1d4828b0f0233bc2cd8fd90b3e159c2b08fdf10ee251c45d88ff0f4a0b1c20685d70c0606b43a44cef926624dc81588b7128e35da661d2e5183932363e98c4d8b0e391445787ee985b0f6407188ed90ca23b2611c58309ed30760578b34981716541be88290ff611e423a90430a463a9474e92fb16b212d45a94bfd969632c45aa43f189ce0fc465b497d87e6475c934430f815e2ce2171c083202504369728b4c80fb16540958399029201f4370810d061e2bd45fe82e312f92ff61878149242925f6187814912fa2c042c392cc92fb0524187836b24290c3e03e8149061e03b42ca839902561b840868df90b2a0e6409586e1021a3aac4be4a7f9f5a3cd24bed2e516a10c3e03e830f19de0c3c03e88171de61f7c78746c5a5ca2d2a187c59502920e64095807d0dc204341878a7f0d891d6e32a843e8d8b03b4972877f0dc2150c2ca897b13ae276c72287cd21c625f449983710eb640ac4858ef50d8a201413b8b530d8e187c05380ad1ce2461c25883f5163e469c18d80b304b609640c6818b042232348904a7f829201f4187836b870e0c1c932836a861f03b48b192e5169616541cc812b0dc20434187468d88aa31321dec189077a0b82187c0ed22c61dfc37085430d1a3914871893706e2251c13b897d25aa277c4f180ed0a860c1c30f8b61230e0c3c0c482e1077a42c4900851f20b125f62a18e45126e251c49a863712661d443ce87a106024442362c4e70b22115426186d914fd1aae2c8911886d70a347d682a7055602b467f42e399de01f20c8c59108aa130c36c8ff30d561a84766407d86d601f40a492e517fa1dfc2ca8c1d0a861e5c1718191212a308c6588c0a85c70c1c2ca8821185a161c87192bf06e20b8c605436b80fa3a6c2ca807d0f2e0dac3f3882113063ab21b5c07d06d62ed21dec74705461b121b5c0ed22c642545b54273a0861ff203ec1490f2e165403e827306d61f9c41092a324290dae03e814904e61e5c1de9047071240048e442738a8645ac1b582730b0e39144998935126e3bd466c894712fa44043cb85950fce20843a38f7f208213747de8ce48b6b0dc49b44273a2d6165413985b50eee25ea2dac27306d645ac03e87970b2a3a1c7bf904107760c6c7fa84dd1b0a19847b28d2c84e70dac8b5807d0b6a150c2ca877f0eb64b944bd8fd916a21f7c6618933126e369472c894706020dc43ce8b1f06c2188c1398e968b6b1d1c8b5807d02920e642ca897b216a0edc825436ba2d6150c3cb859506d61f9c7228821126e251c4be861f1f7a45347f085b4a29b1d1c281847b08ee33927dec4bd1ce34b945a74ce59f2a1fa47de497d8a86391449b8947126a33644998ef50b0e44043a8875ba5ca2d521b5d16b00fa0e64738861f0a360dac25e8b8c86d7146c2a187970b2a167c1b58937128e3f84672451b8fbe1ddc8a7851b257916d63bf8b4f0c4e1e721b5c4ef08be0cbc3a3850308f611dc7fa88211f2a3ef41b585dd11a223544be89610eb616d434d4e71a2d603b48a684bd096a4b945aa8b4f16a63f64850900512661b1c059902b1dea39c28a6d16b00fa05241cc85430b3e24cc49b8947229a3f8472c8371209633928a6d16b00fa1d1c2a1859f127225b449b90bf126603b42ca877f25ca25ec5aa8ff51986137c8a6891b0d8e1b341f98b5308f211d424f516b80fa1e5c1dec595212a2084951407d8292) (ReplayFast.packedGroup 6 0x2e9c5cd87891bee4de405990051709342e9118cb299ff03cc67f893b16fe2ed44c68b5c99ff24ec3e685870a020c3c4c2856f24ba2d647ea8ba681e72edc0798d0a97e32fc40788bb706d62fc4346c93b0d192fc61b58cff01fa03cc3c7831921b103ce0798bf099ff0dac0a480f11a16157428080af167238e4192889119fd342e2c38b5b1faa4d342a08ba907be2e2a346c5010d1904ce09981350ae2401a346cd0b12661a32685d22316b933fe05380ad166a1e2467f84cd0ca22b943e7802b00f6111a67fc37d21c6150429c8b84891f24cc247890b234d33be32987c6999f3f644998cc9a0563bd4404880b0ae234da661c37d11b223848598ef521564c0c8034cb392661672616d0930b3930963e687ee97fb1f7c9964bf587c634fa545c4b1175228a630f8b8a931b1e241be86cd096a202c4d690ab111639dc2ce4989a15639124bec3610b0208bc1188523094d24b6855888b1d7e159c8bf43e38a8a03b41c28789269a1a141f1436b86d604ac2ca814f1452425428d80f1125a2ffc6768c24925b1514076812b0b2a053c84a851b01e224b49a68b5a925b159c2b285831a6a0e143c48fec8c8f244c2ac898c85cb029c056899505d20b940ca92ae86d704ac2ca814f06d603c43238501125a2c0457c8fd515d924b607886470a021514496897b9c8a1a32496c93320563bd48798c1c92531d343aa892891870a54320447d8bee11f236ac81d06264aca2e4c7e30daa172245ec0ed0269191e57f8bb70c8e2d6a3bac5451c891d2640e92c48c8f161c2a2934c8b93164422a84c31db24732289c5431cfd119e1c792d30535107e17f82fd17ad043619082e281e3144c086849d01e2107c080874922b203f4185889108ce404c03d80810b92161495f89e30056029459b4467a2b217242a185850b3624d431b890312664afc5b38467096e2d82233c37d1dea48243e5856d2236119a2e4cb910b064afc5b140b5816a1b448e04467999e3a44233441f8a26043424e80f1083e456400b8bfc883f0df42a18017083e16142cd89331dea39646ed8bf28a27043403e849d01e21d2461684690fbe47ac2a187970b2a144c2c2859b126624d400b8ef51206191c45e8829216a1fec3ba86870b922d6490484bb1cbd17261b885c8917b150c2c2859b126e251c45e877f163e0bf43d0874723e22cd245ec321010619544bd46478a8616142cd8935120624b45aa8b4f07a23aec285c50b08d5144e00b8b5088d31ddc7bf8ff4883f3c4c5fc410d821a01f424e80e501e2150c3cb85950e9245645fa85850b3624cc77a8a8b1312344c26f8cb3020203f418586470afa1f2c2bf87dd0fb6107c2ad9013007601ec015809b133a45cc3ba8513055e17d43ff8829247a11a2289c44d124204945af4469a57e351220fd15917ea1614659830b0a86166c4998ef51a262624545893711ee24d4481902b0f2e1654699926f096e3aec1e888c30e8e11ac23482af0d0e15bc02087ff1052107c26a851312fa44a2289c0410166026c09980b106e2416a20fc7970b2a20a41e885850a863aec25b859b12663bd44c48a8b126e23dc49a863720563dd420f87990a263ecc097928b0e0e02cc22d4647a2b22fd42c28cb3061603f408085430b3624cc77a89891516191c809803b117932ce97292bf1a15191e68985430f2e191c6994bf59a8632c46b44989a13e2a32323c5850b2a3aec3a387f9105226243fe463b8c8e18ea086c74901e230b408649dd8082266a086c07d021925ee2ad932f023d25d63ef8ff50e321fe245ec07b1e45217e29082ea8c4b4c3c0fa449d80fa03c4312885f093a22c45cc463b8c76174242fc54319fe217a312c12b0b2a01f40a780f10c4a25ec2ca927b0a86217c49a8cd9117a30b46a68cef1a861f342c391fe917b150c42f8937128e24d466c890312663bd445e8975097627745fa90f1196e1d1c87349dd8b0a150c86f46258256165403e814f01e218944bdc97b185a1ad45b7497b8b2a25ec35ac5431b0a3912312c07d01e204ac2ca814f0a86217c49b8947126a33644998ef50c4a1e5c2ca88250a86353467785870f9a1dfc40287eb0f3a1b1c59c86870d69189603e80f1025616540a78625185a04ac2ca807d029e03c44ee4c2d86160e3c53f49dd8a86217c49a8637021622f44ba89dd0f962fd46f78c210ea20f5c7548f1521f52fd69728d1c93bb1dfc2a18b391ffe0dc48714975a5ca349245ed2e51a3518962a1862510bf39142cd85851add18963cb8595104a43c43b387470ef236cc2a18933126a24dc77a8cd9128e18946a68a8b0b0e1f343f582850efe1a1c3ce8b390d6b188c13887288c4b154c99b8e39126e251c3cb8595104a43c43b387470ef236cc65b85430efe1e843ce82ed0c4622441428b3904e20294397802b17ea03ec08f4401896a2e6a1f7c4e921390f9607682ff1cc104c62c387ee81e333241f28749117a330c03e83ef0f2e1654414837d0efe150c185914901e21d1c3fc87ff055602bc15787cb0afe1ad40af8807135a02b423c90ab111605ec2cd8fd90b3e25a42b38d7d026602cc2508a07080245ca078c37d0efe117c2a180f10b363f642b288071352251c3d082fd174e2cac9268969170903c61be877f0a8624cc49a893720563bd431b89472412376c3d0879d0ae20bf409880f1185a189c5b543ef917a))) (q (ReplayFast.packedGroup 6 0x43bc2a48b84a04b0c8c0b6864103e540465b38fad920a2d0279ccf3917523d9640891469cdb0bf47364f399bfe050c8aa8b129dbf0e4c8004e978982128a66ec78f1dbd25ee0ed8088828f2d541b99267135e238c4bd8b551d2e2be46ea8147162525ee5aa837306ca2e942c38b9b15f225ec7de8ccf074e0bcc1778ba9165633745c285411cbf1b5c2cd4cdd84be195c04181f902da2d025cdc5870a8a414c74b497b974a2d541768ccf11c242ac7228f0d0a8a2ea41928af8893b2eac24e8b5506f6397a24ecbab093a2d9c1bb8cdc893b2e945d5858707322e6c24e897a97370df458991b51b1a02cc5cd830f0d9a12d46d2c491126512765d2813f1eca2c4c6d2849d1751397e5d2858716aa499c4d690ab0b3a12ec6ffcdff168136963c783990dc2209c5d58a07140633745b3897b01fa0c648448d1d0bd60a341738b410c2a406410690a292f72eac3e68ba515f215144bd89331dea20243668b9b1b1a053a66ecba50b0e1f3495f836516263eb48564cc3974a262c5d487d920261a3c5c88cc3174e12ec2ce8fad1265330e5038a03140b0c343fb498b8a8643846ed495da2921a3a3d9c8d91986429477a850722291ec640791468d1f2e948098b910b0a2d543c4868f174e1ec457c854501de0bc41f1859b162624cc45b8ef5058645a4403828316ce1f2c80847b196aa404c5c88585027e1ec4589906b096e005c6ea934d170a2ea45b38537101e19443ef87fb25ae257404092848d1f2d545d290131722161425d868f05e21eca347cb551b4a2ea45d29013172212ec2c2868f0a8a1ece57c87b1827e167466e8b128d1f404c5c884bb0f12161450292f50b321f2c3ec87d5126624d45b38ef51206202c3658e5f0d0e1a3c3718ff50ff62d044c587b10f66081479c4da5974a404c5c884bb0dc21e241cc85850f2e150c179882925ea36943ec8747216a2d9a809c0af16813d961be8f64a0230e4c1af4ff38aae3f9640890a89f5b3bd47d688089cef0e5473b46118ff21f043e1861122e5045607782f902293f7e0c88fdb82822c4a75bc2f11d6d3ef63e491689f671dfc17f8eb89f5b1b341ca8e7717352a2e545819112653dd635c8dc49ecb04fc5894dff815e2e4223ec4cf0d5e20543fd87ff1bfe15fc23e4f358a4e14647ed4f2d8ede17a43e04d099a1225ba791d0250a0642c423d854f24891d762f1875c9e2b2be4595806d17090ae633682b89943118c20a83d88ebb13d45358ca10eb93c3e27a8a6b19421d62779c52105a6018273fc43d212101860b5819d00c214d23a0c38926310b4611c823b05a116c621a8e7e876318240d0905c802b007400a808885a30b4475687af0c2207bc1d885b10e2e095c3a0821d0f353b6600e801501090ec616887af03de046c19683ad05a21ebc30881ef07624d7c21d85bf0cbd0ec616887af0c220ec4396935f0b7e196a766c6e71c651e563728e328e831e5439dc73b0e820ab2756c2d50d653aae5f58055027e033a330c11d087a023221bc7bd086e19822f2c5e5006a3f3215fc033057e01c2752c093201602ec42c889e9d3b22544508e9b8306001c1004e9785e2333a748c2f125e139fe2f6865e9cef0414066813c9ce31e248084e6581ae038a72ec1a5036e3cb272ccee308363e32012c027003602c200cc025003202c22fbc5f7248939362ac855709b92e26440815090df1bd420e8b88857f0afc0a845978a864ba21bfc5430c4e165c437879c826f049407a837f026d37e62ea8605083a1bbc3184df38bb212241ec8dcd91d222326c2c1e91afb046c042433f83520cfa340c681042535e62c983ee9adf34fc6b4cef71bb534fe2a1859e8923242c77a84909a6f0df43e688091fd645fa69ac7511fe134ce2a582ff0f4134962ab85a69a3b15743e1440580b20734045421984321012163c789058d346e3ef87fa892709c414287288923124c2488511244d344e4998ef51bb624dc3bf80ef06f6474267fc41b07b1333e1b9910e98471d4487d4c1da15e379a099c37d02652fc607e878f17e1302e80290a1049e09441744bf1863238b2545c1250fb245942cf41339dea40ac099498d87060df46a249858d9a352a352c80f1225146e2c3859c88d3146c234468d8a724bf22e4c539184514ae3838df288ab152486643f18b0e26121efc54724e50dae2c68dcc869b0fcc2889249094d0c1613b874885cb0c4c94d4191824a3bd481587d91af103ce07980f106d605240c882e50b22343c1f842e581e603c41b5814903220c143ef9133069a0b941ef440186fa1b3466443df86d6052407980f103220d3489b87df22660f7c22a898d080111565cd8ced16a510065aa837d0d9a333a1f8c3050aba1f7c2ba83250eda02bc3fe82ab0f8a0abc35282950c82413a1efcb5919da2e9a182c7df0aea1494295878d0f1616046878fe508ae0c121a6d13713d62ddc29c8583269a2d343c7840083231f7c5be8a1f07be2e842c88191069a2ea429c8583269a452460543df87be24cc911914916b50f7e7ec8ba907be2a2c9bd8b8a869b1f7c1f8419188aa1f7c2ba86af098617240c887fd0bee4aa2182c88f0ff90b9618c80fd071e39741a682e505020c14687440186320b963ef8575071e0b92187c59d1fb21002079c36b01e205245f88cff01e61a3449d830f06fa14046898fd51839344e3e6858716aa) (q (ReplayFast.packedGroup 6 0xfaa77bc7d91ded4726855935a9def482477b935aa37b391428391daa3730dc49954f7d8fb23df28d3c6cd153915b625a86cd0ad945d696589ac9f1f189c7764bef85e20bcc5f7447d82860534582847d1692052c7c751218f020de407a91209f1f3e3c59a8b390f020de407a8aeb224337548f04f8f968e2cd440891471baa2cda72bcf8f022d33a617c80ef0f020dec72b925e88fb11f45a44a47829a2ce223ec14b15d646540a68b39148e20548ba9121243e2d1c40a80ed0b2a00147f891630e8e42d423e8ce8a243465452391750b2a133c8905175902a45d2523d1a722ea053459c919501da2d1c5a289a322c6291c9328b36a34f4654076881122922cdc8b18b46a32b050c58251758aae42a2809c765202533be3c7831719dd45c63c78653062e1f1a8b5c0ef0f0237b48de8dea9dab41fc76a516581ea4b04163513586f6488c178913499df155c40d8ceea2bf06448ba5129a25221c28aac4af0d221f3461286cd153a265a890d121167944ce1b2910ca21344244045129a0d24e4a890c005168d446e082878f23711e9e0ad815903e512ae29d83d109560fd43d35119967a12dc59d511588761372888c78d0c721f1a171c53305c533fe0198cfea21f0084014810909d94406036917084330b4c16a8218a1fb019c72750e7809a40b405c88591125438633987050d7d10be23b842ea1b317b492250d5822200bc03950cd8a6a0b548b350b38c0a18c49cf902ca15b1c8c140485192861b4a319c03b013638a411e8eab214202c20c2d06d12a621440c2863305f201ca535c03714d5046602b8119010942961859166a13b10c41f58086a12b075486b4c6381ae318a849c58f10510fb602183ed208241f2181c71706053ce63028f389b4f00f46d348ed807e4a32074c8ed01d1421636086bf0fba3f4210cc195043139be7378f869a8f03f46a3507f86fa33221f5ce3d07d5327e4d388750fb2401c64f506ba5220542832c37d199244d282dc2ff1cad416640b931aa09703fc29a504786fa06441b291749b4b1f64404456d9b4a472a2b1c5430962158c9c1890b121a24cc4d585990aca48222b1c5430efe15b42b192b6a087160c4c54e6386ca398c1d34ccf85e6333a819c53d0ea21dfc97650138fb648a26c3c7770a06484c6c35011a54a4d6a678c75119e137167f18dc49fdb1574192811e9fbf1df468e40f981f20e4c09e4fdd80fe047a7edc77121e13eb63a385c89f331db43ff87f91e5a42143e049a381da0bfc4d14f93928e43a233ec67d08b93e3e85f92529d3715648ca42e182be056c1704cff8bb233fa298c6090cde3a6a294d06d209240b42d7896e8a4714a428e85310a464bfc0f6842d0cb93ce60c1939f0c5d3bc63bf880a8b2f0bf4316877f0b2d39ae07880049c2b17a435d4dff8b161d4487e4dd7a0661602661c76d18170c8c9474bab9cd62ce25d4cb0b000a2dca542ca8515412e9e07d805a974b056c0ae8256972303dc86a4b85a02a125c22e4b7787223bc216dc65d0cb61e3c16d4b6796ce3f747c786e31f212d9e7c98f990dde3e725aacf711e42068c7994b4181ee0a72595cfa70f323e6a589d29307b12be60ec93bc953b242c77a90650a222012503c77f06fd280e2a290e28d4b0e2494e40e781ce2ddc7ed868f1752039c5bb80f10d4925e6105802a8d1f0c3c0738b77140e280c18f92ab16aa1a3c4bc8af894ab12ec2ce48978f1e0e1c19480fd112d25e64bc8ba501ce2ddc0a083e3162528064c4899e92f3039c0a68b76861f039c5bb830f0d4b05345d2430f861e1a3e073814916ed0c3e5b38af901ce2ddc8098fdf172224cc74f41478fb204941c188ca81cf0c3c0a380e716aa0dec347430f861e24cc0a386a506e20ddc83b8b6692bb1ac44078dc48d4b25e40a380e712ba2d9c0c88cc316250c3e4bc814701ce2e942ce859b0a8615142a08ba915f22e143c7831901fa1a945d3830f0976302c5c8497981ce2e942c28dfe913b150c8fd483da0a60e9a3acc50724f119ee4bc8758893b0c3407e855d054e047c173816d02ea3af20a3c0e7093a2e9c5d587cd174a161c0a38b13257e2d9c7d68b4116aa02bc9118df7269a2e4449980b30a8216745c284a91c2a41aa0a3c0e7174a2eac2c3813f15f215142cd893f11c619ec17681468cf72eac0738ba50b0e04fc57c85450b3624cc77a8de716aa19ec5d48ddb202119ee5d580e7174a161c09f8af90a8a166c4998ef51bce2d540828395127e238c3c782e903122cac17d8147828e2d9c1b283770749051e09f8af91756039c5d285870a8a166c4998ef51bce3eb45aa40e781ce2eac33d8143162616546ea8b5520262e440028ff31751039e33d836502862c4c1ba819111b20e941d3825f10d2051c3e9812502962be407682fb1fda2cac28380e70226019c8ef8b4081cf050c589867b06ea1f4c0a382b102962be454c8365024a21d446483511a6e232c33780ed1fda1e0c6eb8289116a20e441e889d01ce000c100467b82862c4c5008b671e722eac1be867b17521dfc54e814b135226b457c90bf1116152c076861d22be2952812c4c923dd19ee5b38f391756050c589901116aa43444d788e3135222ec85f878901ea1f341be8a07140637dc059814b15f20bc41d482c70586097c0be8283168208141b182570cf61f848128b2b22a206ac5d381171036) (ReplayFast.packedGroup 6 0x289428d893313a609c4911907f22da276a2a9c80f0036009c97b8d1a871703644f189ff13d6164c25685850b3a24cc77a85531a1e2892084c9ff13f2042451283058b0a2a02084c9ff13f212b406c89e30b2a0f249c0868f02120c1440989ea860b1b3476a89d31dbe27120a2ca1f028a271407984ca828b132c4ff83cd09d237445128145137e15143ad89eb1c8a24cc77a87cd07162ddc4ed8441060a285a3adc3cd09d237440a289bf0a8a289472289331dea154e5bb8de713b5051651285930792051456789eb13b61e241bd90e30a72154c07344cb81b2278a220c6cd0f122012187c0e51a1d036618780d8887f156c1e483cb087e1104041915a861f0c3c0a68a0f01e2132a267cad70ea22b8a265c9c502820c3e18780d9099e27ac3ad83c9079600141e9855513f2132c0a5844121fa26fa3adcee713890c3e06c89eb13fe0c3c6b784b5142d0c3e4ff89eb099e03643ad832f0792262451287d306ca43ec3a3875109fa0c3a4c4c3c9079a34b42a183770efe35bc4c590e3095a160c565920515851d6e3ad84cf09a2283a3adc14b141d13f62a784fc89b71d443ad44d18792006c1e580210aaa136c268898881b3036450f46af8fb20ddc3669108899f27ac06c89ff099e26d451689b715ba2af42a086af249926de4f584cf136a28c406c84cf228226d46d089b69467296c0028ac4946327fc06c8a2d0a8612d46b4859e945b2aec5708adb096235ba4dbc5cb0b8e2b6c4ff86df10521b347e346af92663bd435749b58286133c50b80d9143e27144f589f30a8e189c51382ff20f5133e4da858f065e13a44db84cf1b61289e0a589be936f03640a18a1f13f2165400289c4936b27ac06c89ff136a2af455c85431bb626b48558f4514da2aba4daca0f136a27fc4f580d9143e15046b48f44936b27e405789d287a70f4c5624989810a1102465c75115491f962a68dce8eb71fb466c918089b70f241e5855509a21d6a222c5391d7504264ff85cb0b8e1b8436686df09b23efa06cc0d913d60424210c1411389042626d8109141e0e0c0928545219245fc815887d126626bc4ff8fe51fb2167c222842089b726fc0a480d913d5042606c814d13d5036608489bf029603621e9c0af14e903661e98109146e1f9426d80d91b811f961e98109027e050c51b469585de09841d145158a7623fa276c58b1849136e1e98a5b0212052c51343d393fe0f4c26d84ed07921454530938114ae3f644998ef50d2a2974357c3771fc91a5600d8029004e0084407916915a6290a28ac37513fe0f4c2768a8b257e12d42228583084113b63e98587138a0dd4092908c89b70f4c0848a27024a0fc408483d3144e0dd42768a8a87a70cbc2e585cd09b60cbc2e585cd0fca04244ff83c907824e0409f89b5146a1f641bb85390b0613b48e592f5256e24cc51687870f063bd48ef8fe51012156451c86cf1462203c1ca8fa907a20f4c519892b0d5e255c34a8fae89db27fc25a8a39088b27fc25884a915622b9455f442187922b5c9c08ae2821327fc22284ed06ee0d943e98eb702121e3c55b898905da0bec21081251196064469b90c90506265c3668a6503120b9c56d85010a42194c56a91ef0f8910864c482fb05da1f4c1b28eb702120ddc3cb83c1136e296c51d85451c8a438c6798933126e24fc28a87870f061d1c77a88f7217e238c77588091fca0e9c52986cf14ba097c21081890ca6496a4c4c37706ca1f4c73a83a51d72296c470850713112ade27484450fce0cbc2c78db08213006c014802700420424521877d1cf52a0e2ab881b219d13b62e6832f0b96111426dc7e70fc9111619785cb0b9a13b422287e514c1111627689c507924e041bb89ff028636f422289af127e45a47f284db15062a2455c855923bd2a0e1e493811fb2443c2cf44db87924e040a18dbd13fe3b9c258859e888b27fc0a183c927020ddc2228ee709b62adc7ec89331dea45a47f28a8315760e544078ab11f561354536c0af14d9136e4ff83770962136c803442187ea12c4210500787924e040a18dbd0962167c4998ef522d2276a210d17d022e10842ec82fb23f1136e0a1810b003600841ca808709b601b418b89ca9dcf050c50744db9dd23b9c40784da889303bc9409168888b22fc22488e307924e040a18dbd06ee0cbc2e680290ab2477c14e8445151203bc17883a9022e0b1c0d5876d055a29d40b68a64888b0f249c083770fb227fc2229007135a42ac7ec859f096a2b5a803d1691fca2d62222c55907920f2c4078ab10ca2167c222893300ce3bd440390070efa045c1768912862f0c5c88d44ed93fe0dd4047887d135e13b47f2c7d9235913b6047902b126614042768dbd1fca3f642cf8ad9221f2ac456b4fe595be2b6c4ae8a7489db155c2c7808f10fa26bc095810b0fb213b48878fe514492e6e2ab87c289db1df41bb88068213042c00d8029004e008408484ed23f6290c5cd8a5aa3f70d941ba8125108643241788a88922b0bec48a51ef8e8e3b221f7c58f07dd47ae3ef8d7899b70f4477747e58fca35e23b8c2ff0efe43a2267c4cf19b5036606c8ace8aa71dc42a951e18b1e343a678c54319e1154e2a984fc89db163c2ab84eca3bf1e3c2c9810509d945f62a0917ca073199c2f0869720724e4a351c6ad0d45475e46b88a0a3a3175c20d8a6a842b08546d351cd88ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f5e190817100ff01fc0f84fd38bde17e43e24fc78d8e385a7adc4a700f9124625a849090270c1c409876d227a3d6a7dfc32303e13eae06682589e8b0dec2a283a51e8a3ada7adc30710261e3c8548be10eda371c3e083bf05d2156479690949e8b15948294f2b9bee0b24059817d04a53ca635180d894ff0e3c1868a7e8cf71f347d985870a8a33cc72290e3126624d43c187871dea33644048c250bba199c33d4bd79db60bc48bc4bd597ae2f52787c0a314e93bce1c18fe49dd7028c2c04831a0d620c215ac15d02be0ad2763cddf08ee487a0dfcee31e4206fc7cd4ebb9eb63ca40db8efa9d73012c30293229d671f7c1b14e71918209aa719c6ff04ad38860e78615227d37ce14282549ba316a42d586d29b830f2c1e6849f00f92a2e0f2904e8e7737f462d838118d913ae3ef82950eca1cec27547b586361ed432f45898b122a2a6dec15d050936ee3ed87630ff1144e2899104850b1b7403e82849b6f1ac49a04db18eda4a9a6d7c78f05d136a697f865e8c7318e44474da18bde196a6cacb2f164e1a445994337a5ce411419b4bd9965e12ec5934bd797ae0f445ec487381f621ca406c49f09421b1c0599299101936461bd92f49b0b162c3e682ff0efe1d448c490e89afb0e9c46c88e119c73bd485591bc97ff0bcc6f087a497df2f4c8148bfe95a32b445f78ce297ff0bec1778bfe9af30c847ee4d69820a0e540634cbf920e480a655c55d064a45ea653c6e31c652f76371921897a7329c5e9902917b9329e6558ca705f232fa655c2f1205232aa14bc06f052e21c2696c5db037e3f320b4c5bb02d134663af84ea9a1f17bc0f0865c996717bc0f0865a9943069415f4c8f8572312696c8266985b365498085390a7e30a260ec6051a110d067c38f6106823cfa5fec6e7216d22be45787ea97bf0dcc7c34ba5849e3cca572ce8117692b8e6d7807c95b70e4c06347598fb20ddc1d28eb90eb2238256ac43123e92b4617f8bef17bd2b2e0d690748f3317fc2eb81c30f324262433c60910cd2b0e0bf82f100dd2afe01e81e31af92af6232895f12a64e243184847a58618c2198c4f501cd0ace1598331209a211a55dc5db034e18143184ab98076361255bc709263d2ac64468881238d298620d8a60955f01240384aa78c121ce471d86d2951714ec87c4a89826624ca543c55b0106339a540c947217e455a53dc3a90f92202253ac3590b0129c620985be94df1d4468c4a6d88fa2d143488b3c94d71c4498f47b386fa1eca3aec0370eb929962998ef294c300cc6f94a5386ea2a2a521c5431b6d274e2c589d28b7f00e42df41158a960452255c589095528ee40d90ee946f177c65044458b0a1112418c5e7106128d610e8c4889a3052c268466183de19822f1c5e314d5101601e8404946308845684683844e36a2051c0a30d0528b66dd807c816b1b3c05a43bd86120ef2323d2c70c8d119e5d2846694572e9484549ff81de3caa4e9c53d224526de07a8e7089d313a46d849b58a8249324d8c7931d8d26261be8d40906300e41ee41f383e6046c0fa46d5832e0ba22dfc5e7264a05422cbc043068a11ec99c928c8aa7178c78744cb895a2e7a1f7d35d15f50f4e6478c970ea232521c5c5bf233903661368d90819f05b4810407d80fa0364067814d0b2d0c3e3a880e680fb27ac2a980d9019e01f400283d280fb154c06c80cf000a052c3f2807d015e27e203ec07d01b2033c53d8a2b1a6a29c203ec4cb01b2033c03e830f07160fbc0788aa687df2ff41e08e6b14dd0f063ef92e280ef1f7c03b430f87320c3c265438ba3c2132a03ec55309961f7c03e83ef15b501f62e585c70dbe01f426580cf13fe1b341c587972126343a03ec0d9019e01f436a85cb0b8e1b7c1e0814d15b50f0626583c113fd1b5606c80cf1032165e03e8a0e8aa7036407880ce85d71dfc47f40d9938a03642a982eb02862a52175c9c502821b542a989c50b26343c56f80cf0b2e28dc2a58aa705fe0bac544878110622b5460e90e89063164c6878adf0792140c3a38c1d23c90bae06789c50b26343c0828391236a20c46e7851f051a0d7412082ea90631e5c00d85cd0b821dec146890524ca05ec156475b8ea2381236ac1431389154e4e28141138a154c2654597827e27122a9c9eb0aa6164c06789ff1a1e373c2a78a2513e6161c44e84b10b2e0dec4e5926513b5154e8f589eb144a033c2a9889d06f62a1c4828a708aa735e43e580cf0ea2161c3bf85430b36227487d893707363e4a1e0c6cd0715033e06785531389033e06783c113d5033e0a680ce8d1f02bc35e43c1878203644f1890513a50f064ed80d913c6033c1e091e114490f06067814b1bce26bc47189ad111626a485f837901ea287c4ff83c1229604d42b58123016e26c44df850101ce0bc429f916507524a0c748811707ea06ac41840cf819e283a2a9c0cf1dcd146e2488cb287173acc687425b8b0a342a0a2d07f1265033e0a280cf143d06761388e20821309f43a440cf93f2042450b838b028227e44ff84ad0b0a30b44fc8109142e0e2c4ff84ad01b2278c4e2881d0b0a033c363819d13b61e241c28fd70ae24acc4068329135a26fc8558fd2833b12b495d923b13e5033e13b80d913c60e240108027019e096c40e85c700424acc36a832703390e2e4ff84ad01b2278c013802113d60e2c4e280cf0aa6) (ReplayFast.packedGroup 6 0x321413b814917920c4c7b883bf071a316c8b482f5134e30ec66c928f0fee1d1c64b858d26690c4e189915f0702316a409c14d10262a4c0928149184a0e0c3ec90b91319204e6368c9502922f24409887918b60e0447e4813979230ec1808f71076e0e041838c5a8f93023477181c11659037606e8c031026053c3e48cf519263fcc67cc3971a823e1a649cc9319eb3fcc87c4c939fe631a23e4cc0310261f246048c93152a2db4421814705da0bec5a3828323762cc243dc12510f5324e3bf8a9501da0bfc4304c09981203b45be800521fd1f2658584d79632135c17f910d1611135e5df83771bb61f2426b4c69872e31444628f8698233ac47358b62981330440028c12952b409c57f4a939aaa00146ae4813829a300c06e8c6915260e344094a9398d22c546fe83b718f22a545498c091a220bd45c88cb498f337545ab4c77846e3cca634cb15184a35746ea8383131930967358d55152e306a601c14b029203745e0855d162a35247c390a9072d2f0658a8b9b975e26767358b92931b3e1c1c68d3a81bb03740a58c93175926163608d011f4123f617c83b68af70dac681808e89af0e9458c82ff15cd12ce25984d71f2903766ad88fd01ba15ec3dfc37d178115ee06e836996160e0c5af40dd81ba0da458b8fa11d1a3a3c5ca80050f7e2ed21b4c0dd06d23d442bd8fa08f7f1f344b889971dea06444038b6d0efa155c3df906092e316346124427811a3b8c8b28af081bb03747798c7681bb0da47a88f87130a037458b8b7b1ea225c45b58687024a06443ec8c9f11b2265c46483a506a20bb40fd8f7919ea11f45f68cf9084e39ec54f8d070efa1d1c5cd497196d602340c88ee311b20e940e08b2e81bb0da47a88f87130a0e5c58b85550b4e32f43438f511d1a3a3c5bd80dd1c8629b206ecbab16d61f6403e8147024a327c14188c906a207ec11480a5015605644ca80dd133a1f3c015901b0a6a065412b877d12e126161cb82b10dce3e94128824d048e3c047998f3f009a0ae444d906702fe061c130860b16162d7c73d8af086d3352c6cd836918ee3e1a1b4cfa10d823a2c1368d9b1f0e0da40468ee3130a26345e0c377161126368b28bc0930b0df48b2838318050da665e898518f22c2c1b4912f06ee31a24c2cd43131a11341be8d4d0b1a1f343f789971c3e26126a5cfc51c0231de6a58c769f8b366c7c38ef39de62c3c3488b1a9de7350c3488d4c98ef31dc1bb8c6e9a970df41c18d4a9c03366c7c34c7998e60ddc63c4d4d87060df46a64d9b872e08b411d823904660ac479f8fa51e023ccc977900a9b132e5c1e88b8a9a870df41c18d42880b3b8c79084051e65356e0a688fd9de61a1c47e8c9396d22ec458a8e01172515ee3608e8d1d1e02948308fc50bd216047cd86eb0dea3e942bd8f9491fb36246ad8c931b3616340c888fc9de73bcc7d0517b824a47f28bcc23716a945b6649869119093bce5d88b930d222eb2680cd011691351660d8bc9000a30a2680cd010d2233da26dc77f0f9a136a54ec7d923c6269c77949859a9635144c284af153938067008f178322265a41fc03b107d1e4e0d58f168dab1e4c36a43b7876e457e1d7915e876f3dc41db8f66a2d70e1485c5165964601b45b84985930a35128afc3bb1f0d45769a289a89f8f05f47e3449b8936094a8abc27d103a0efa8aac1a11e4107d60b6827b03e9452e3948b58a2871e0417987a48feb0a8c75943398fea4db4483407f82da09ec984809d02da0c2c03f82d7054d01fe0b6830b00fe0ce20f9c27b02da07ca03fc07f26c1124636684909bc30dec98a4bff8f0218a41308bfe988b098417e8de1188945066f087a0a263010c8e6512f8b1a4552717c38522c92e1630486d28aa700dc2a9457b8af62e1222dcdc108b536c64078db0994f17546534bef87322fba532c6e91c5d149e2938a649bf306cc6fc4cfb879633ea696c0311a5928de0198a36885f010c21750858a9645aa05ac0b7016925f62c8897c9f3302948424b9186463e62296c52d1721439e04990e6993f0e0c64f4bdd8bfe2f72891c2f305fe2ef2223c7cf088d446e1388e16a21f12145534e559caa394c3788f9aa2130a4c8e150fd811e3fae7f58ef292e302cc4b84cfb8b82173467d4f5b87960f347ad487b86ea21ea0c7c107031e0b9a5fec7cd17fa34da822c205208943ee3d38285049a4ad287cc3971b7e3e1a5ebc37b17ad245647189149987203c66150cf8f1e0c343e250b789ce44c48305099894201f231ec6910c7908362648ba08337083410585d100561e4c0cd5093848a3e0254dc55b153542361be915ea11705d4153507b896e44ba83ad0bb274d41ae06c878d0f161a8a67dc285079a33ec03e40758c6a4c8403a4d198fbe1e2c14a8d189e8b0bc47a24d478f1e351a37ed1d50df93ef61c98ffe81f3033407c46959f7a1a5236bc6d71fb141562f6865ca0a7216405c504da0aa265227dd18d09f541168a18e16a06b3e1c1cf8f708df70984596463d89761bea03bc7e700ee11f2148c0ed10c108260c482710612407c81a863d0c920a442e882091be522d642788b491fb265c6124845908a23f2814c74723a940860e2915c9e5308142c9813d04b2094c29085330db63ca403050078afe0d7a406c1250fb20e0c4064fdd8afe4b8a6ccc8191b3119ee1bb83650cf5347618c878f1a39)) (q (ReplayFast.packedGroup 6 0x3160628f511d1a3a3c0f990350196101c0f5832f040a40040e883151f41032e0628f5103e640d40a58e8d1d1e07ac259847f065e3a34747820520023ffc0e8835d0fc63e841668677062a38540658f9b0156021c72c41f3818a3d440cf832f1d1a3a3c0f98407197a3c3c79f822d0f2e195c7cd835724621b0411c8fa086af1e5c79f8f51033e0cbc11c8fa11eca0c560cf8e8d1d1e19dc8308f8d02de17c4189cf211f4e0f6c15bc4f51e1508e64ac86f1113620dc31a422d9d1e3a340f98cbd0aaa07ac0b680d9014a417c22e85810fbe0d5c85b874f055907ce0628e8d1d1e03e40f5d2310d8229b47d0418f848a091c7808fa50dce063a0e8cf3f0d0e2564114889b039607940f190671e663e6c2448ee2831f091c11f81039f4a3ccc3338aa681f3067c197820502da02ac1fb8f3f1e4203767c685e702ca00e443f87b720923c040ff82510cde3e92062c19f02960cbc06280f9096615549328e8f1d1a12cc7c3826d24621b047d080dd0cae3e6c0818fa52036185c91a41038dc60dec5ac40f9a4ca3a34747826d2462052c06e85571a4a03e40e881eb03ba07a47998f9b1e423b8c244888d110234b207cd1931f0e09b47468e8f24621b047d08a791ee203e47808499046a08f44be8f331f4a1f843f182b70c822d643718f9a81f3464c07c897d0fc21f8c32087c10f8e1e3485140f988fe464c0cf857f08b2125c80383611f4a08ac3338f33154e1b8c4618f9a81bb1b047d0819f15a23dc40e881eb03ba07a47998f9b1e423b8c244906924d5031611c823b046608b47808fa51e663cfc33787390126420205fc1df03c207ca004c07f001224145a14009817e002403f8e8d028203740628b3881bb0e4c7c38e8d01ba031613880c481bb0dec66f40c58726464c67d8fbd26321f8414980ab01823ca205fc00900fe02fc6c680dc817f01fc004818f01ba11fc095832f072603e40668205027a3c0479f810325ce024c055889b113e40dc42c80bf000201240268ee31e661acc0428f9b02da0ed4790400980fe031400442e38c1a014c0c141fb95963cca062ce8f0626053c58a80c5071e3e1c8c981fb063215748448acf2222191414d40c5962a0c4c0a780c507463e1c5cd8315065649b4171892321ea3e341db8d2f197634a21dbc32b0ca61e9c9369223132e0edc562906b19ed0ede195926d05c61e2c29785330ca61e9c2ae91471c7235e487d92710e5e1ca426a86871c3a25c456f802a862b0c4c58a8b5716f22cb407a878905de2182189c3891f0e2c54951838516ad07ee1be83b6818b09c45a1400980fe07ec7a880c5029e0c9c58a80091f0e0e8c6a38315206a0eda004cf51064e067c03f818f040a3cfc06e847f065e0024780825104963e94799866f199a182474e889b11ae419c5c291cf0dda0c4a004c10b01ba11fc03f832f01264b9c44d889f10c6216405d80010012038c7854327975a1bec5bc40c583f6063c10280dd08fe0cbc1c492e3077e0d743e582cd01662c540628879064e37dc3e440c5831e241406e832f031e11fc1028389077e0d7416680cb018a05247a880ab17d63b8c202824f1e6606ac59644059c2e0a4c71a42cd9e7e3c0412c825301264b9c166889b113e40dc42c840510822be40eb81cb1f363b8c6968f20880b011c05d41fb831e09bc0a781fb1f0e40042028235093a0e8c1be80fd076e0c646d7449d992e45b41128fa0880b063c0fd8fff0afe08147c3826f1e7e037423f832f1e023ad404992e7046e227c7998859009a02fc48283a386fa347a0fdc18f040a3cfc06e847f065e08e411d82331e023e9475a8f3301264b9c304866f0afe01340fd889b1a120d8c05f90670506061c4db82ed04422d52189cf951dc6020c26e418f9d1a3a3c918898480ff01fc0a1807f0282063c1ca8f8716f20ddc5b4418f80fe0c4c0c7814116f10c4e09f807e85cb00ec5f541fb8cde215481e820083e739647cd41af89722e4a0c7cafb16d21f6475b8b5681bb2eb426c8f951c4e2e4a03fc0dd05ca01fa0c4c2f11ce901fe03f814b21de0c4c1d184050312155c677878f011a3b8c0c781af16c201b459041af9086023c17682fb10ea1f0c5938cd90e8e1db454f8b32831f2bbc57481f32119062603f8313074610140a5837d152a30445b68a9901da0494421887b193e1f640a38e7b10fa0bb417d825f11920d44141877d135e2cc40fd818f035e20240c485210d8e169c12b84c92769109e07682ff231d1016877814b080a33bc2134405829630221d1d0ef02962c2c2028cef011a3b8c1d18ae6880b052c26b43a3961a01b45814313a1f233e463442d7865a3dc20f9c78f061a3dc448981c1035206d4202407f829e01fc2ae8b150746352484491711f0e19446cd8f51165a0c647b8878f03523ccc5a182d7093901fe5cd807e819f332c669407f8746053c63a8c9514b629646368377220e44347c389af05da0bf44718c3b02020c4c0c48969188e07cc7eb807f1c7a033a3e4cd2f000a34ea1dbcd6b000a35c21d1d0f919f231d2189c25f04ea0e8c17e8c3a85cb0374409831304ee05241728f51029a0e646fe83b722be1f240cf8653251e3e6c3a3898d18f235546888d51244624442c485011ab126363cb86e1080e39c431a47c98f92244c328877d1f36070c65a8e7b17b523f60dc8f208627053452d8a5918da) (q (ReplayFast.packedGroup 6 0x1b8423f8fa50cce03747998615039e0174710865f04960404084830d005640d453140dda39e38ec5c2407f9dc63e840048f210062178403f8f51036e49ac4438889109e24c413b8407155e3c041668f9b0de2368c55d80dc859b06dc9358881114a0b34189cf950de6099a166c031036e49ac443884f080e2abc780887f2092165474584a9085e3e342df83db0b0a11848e58933156e3e943739039059a3cfc62b8097250e2562166c031036e49ac443884f080e2abc780887f20da473c15bc2411e6509de771800900fe3c847a881b71f4249ac443846504ee3d440db926b110222940048595187a137213bcf511f423e5451b8f8d21b23e6c398886e80ff3e8479085e11dc6165413b8f95037649ac03f887f111210bc021894312623e6c7938f3f056e101c1438fa514d63c042948c76856f3e542ca84dd09aa1b84388847f1fce3e920ddcf211dc63a34747819f037e06940dd87231e663dc426c84dd0c2a10dc29383fb0a6a1ebc16a838b26bd0a1e3718d9e80ff3e347ca85951dc617840a8888912620a1c26e840700fe0afa143c6e10e461c447cd8fa50836367a13bcf211dc63a3474784a9050e3e340218277033e06fc0d281bb21b217b421984291e663dc471586150a4e20bc3d782d50cb6459c138835484ef1784771803124d6221c444884f12620adc2f68f9b083a1bbc6fc86311e6617fc13b42b79dc64914203807100ff0124025807e850f3c842f08ee3082a118c51b85bf08ca06944af8f330f2a09de11b8fa484eb17d41118da684731c0c98f4233867a3c02116ca6b046e3c0479981a70a5221fc0a84203838a20dc4268da300e22abc7d2804b174a3c020fec2491f4907ee62b8f3e83e7104c1ec41eb807a01549a881e70111063e0c784bb19f9076611e8f0083a309d4592418f972a12f45c040c59f2a3e843988463018903e62f992448197107420a8f9b018b43647c6407f9e0208d47994061880e07b40e984311f363ccc7ca86ef15750026004814b00fe031403090ef011a3b8c06580f91ea22c740db81c1038a3c847b88a8b1f3503e60a590ef011a3b8c12f827701f21c7438b921f1f2a34940a18f9b127a10747c6818f0d0606fa0c7cbd5198e30dc4d18cb881f3032c0a590ef011a3b8c1978fa1163a03e47998235046608dc1158f011f4a3cfc0498667040622844b0818f207620cc7c68ddf1f4e0adc78a418f8dc23c840df85e10e46436434c8f9508c63e3207cc1a503663c845188f9a8197052c877808d1dc60cbc13882051ea23cfc06580f9036e1a0c79040f98dc2415c836904925ce07f40ff8f01000e16bc337818301bb2e947d240cb9e7e3d440a590ef011a3b8c370832f1f4208a44ac81590e6a226c8248f8d207e228c51b8f95099201f413381ab038207147998f711f3618542f7829f20310186030814d05022eac7a840619d1a3a3c07c8f5100c2417c0658407197a063c70a906101ba3e6c2fa88fc831f417c3ef85811fa2117206ece8d1d1e19dc8308f8d0be217d418940cb80c23d440a5808d1dc6032c0db81ab038a3c847998f9b0bea435a065c4b300c23d441028f3f065e272c0c787df216a399c2ba873f0d063f8c06e85fd019621fa0c7c14b011a3a34747905f1c2a19dc8308f9b1f1a17c472c8fa71b720adc66040619ea2081479f814b065e3e8468d822912b202ac44d9067031e15542d38d9500c23b8c5f5808508763c0402c81fb1f35018610282291ea23a3474781ab038207147998f711f3618542f7865b0f5e2414030418f829602347718d95035607147998f9b0c2a431207cc205065e089479f8fa112b2226c81b82211e42255478540dd9e4205442fb8f8c81973a34747858108fe41244a192e71e02028424c8fa51f2a19bc37686d2818b002403f80c5029a032c59c807f0012031406582750286067c1978e8d1d1e03e482f80dd031e3cfc1b087df0d8619242f985f5147a3e3479092f910fe412497381fd1e020244944418f84ea3d440cf80dd206a3a34747905f031e17d40f286c3147a1f7c775418f833e03747c38f211d1a3a3c82f8275033e0cbc23e87e70d8619242f885f3147a3e9c7c680a302a2160443f835b20f23d8439b837b050d03767468e8f20be0cbc0c780dd0bea1b0c3fa90b481bb3cfc790847d0fce1b0c2f980dc831f09141238f0f09924b4207cc00900fe050c06280cb04ea3d4487786e1033e052c1978fa1031e03e481a81d11e421cd40f181cb03ca3e347718f331f36177c0258e591e722f942138c4283a30cbc0cf86e104ea063c7d08f511c3600b41659260831f3e847a88f3f189225620b7c09b1e0103e67468e8f1e1e11fc0c740cb84ea3d44370819f065e081479f80cb04ca229c4519037209225640fe81ff1f42000c2d582271f9a3c82065c20504ea3d440a1832f0196464c81a8fff03a21f847d086ad1be60a140c581d9200628f49da40cb84ea43bc07c40c5801201fc0a680c5033e052c1978e8d1d1e2ce4102826d1e7e3d44065900102de3e8411489592092228c13286e70de639547d28f95039e183c24d901a819708140a5832f01963e840b78e8d1d1e417c13687df0b02029422e8cbd01f105be7468e8f20be3cfc0cf83150cee418470a84071f1a05bc7cd8f211cb24be40559239010e016443f8f010a523cca065c26d1ea23cfc0cf889912b1) (ReplayFast.packedGroup 6 0x2abc9908da2806f3b8c39a84d51f1a396423f80330bb2080c4b38fe680473b8c7a88f21036e00c47468e8f006e3e540308f9b0dea10742ed8eb91e66056c03984430792010c1a285f30b2e0ff41fd905f0ba236ec36180a50f9e410439e802280e73e6c7718f95083a063c5c0872f095a1b745c140619ea23c8403084070bd23e540db807317b2190c0629255270a02ac0658f8d079241f46dd8fe313ea12ec50940cb9d1a3a3c2df82bf097601245098a171e0245cc05040c59f2a06dc0398bd90cae101c2f486231d1a3a3c7d28dc10dda284c1aa8b95168a2ecc93b8585043e15fc22c8f3f20c2193c9c787f91b76001c3a380e7057e1412039c407036e00c437086ff0caa3e9458e821f1e7e4e3c1338007274101867a88f951e42063c86c80cb0dfe3e347d285e7036e4e4c15f8b3b10fe001c10f904903f500de7718f511e4206dc0188595006e3e6c2ed8061080e3f342ed81b70062221c444884f12622abc6d18f0104723e92030cf210bb63b8c7a881b709ba1c0c7d280f91f1a39646d18b89129d00de7908f51085e3e342f385950e2a137420384a9036e00c4343939307b616fc43f88870b06472c8369049109e24d455789031e0211b411c84511f4a315c8e782b71e7d00460048011007601cc03081df0442449c058903b1f4e005476c8f8d080e042c78584f50bc600dc074406180763e847468e8f1e4201840cf80c51f3606f40d38f711e6604646f28059023a4292062c5951e4201fc7ca819f0bc240347c6803908c603142038b12818b40347c6846300763c9c79f866d031e38a4370870b1e021a647538fa480ff067c01d8e8d1d1e022c7cd81bd034e3dc479981191bca016408e808922ce10ac16a853480c33e842ca80c51f2a01fc0848061163a09c45ec4061818a3e5420381c71f1a1784030894f11020592084cf9b1f2a3e8401d8f271e7e19b488c818f04f61c9c714823702123c0203fc1ed201a2f647c686e1038e101c03f40c580763c9c79f85e10cda022c7cd80c5080e10c47c6822d02a23e944448931050d03160458f9b00763c9c79f84dd0e223e942ff80c51c52022478080591a123cca062c03b1e4e3cfc0e9827b1e6602c4684816e81171c8c88a407380223e8400485951ea201cc045819f018a3e540fe8f9b035a070c7998f7100b22afa0fec6f3201a1e6c7c6821b0bbe118c79f866d0d32255c4ad9049207e0ae47808e29080e07ae1ec80371e1503160cf803b1d1a3a3c4cd8f3f018a3e6c0d681c31e663dc402c810382320224215843921990316336843b01a6137426a8e2900b21b84384847f1e023ccc7d282b923ae2e12045cfa11ea216540458f950de600ec4cd8f3f0cda031420381031f361cc42ea82cd17b2073479941039f2a3e8480681e71f1a118c59340c58b2a022c7ca818f0e6203140f38b2681173d4401d8fa127223e342ef899b1e7e022c203843b062a3e6c78086f1057242cc44d90491e6620dc45180591b46099455f8fa5049a40d2045cfa109ba135423f81eb1e02359c37081e701a61c2402c810280e73d440088e8d1d1e3c84039819f036a06e40d08f711f363ccc02c86b31d5a0b4c73f803b0616022a069c03b04d101ce7d08f511e4200440048073080e034c7ca86f3038e3e348068731168a3e847908f5100e6101c7ca81c71f1a40343988f9b0de608a40fe8f011c120d5479982431ff507f67a88f95038e3e348068f9b0de62e5425681fd0bc2199c2ff84811b45071e23185be81a7101c2f08e8b095210c421d8f8d1f3600e40a883db0de222144448539239621944b08931126624dc3188635128e16bc30086030d2e246c38990e9021e034c07140739f423d4479080731f2a1bcc03f8731031d01fe2f08623201a3e340a88463111216fc41889610a82160c34e8b27031e194c26d8b9680e73e84790803b0b2a137426a847f1ace1b8480687091f1a3e940a8866710fe250c5c28f3300b225ea008cee300fe01cc1108a311f3609dc0cf81b3038e007c81d8f331ee23e9c7c6822b053e0f0c01982351e7e3d847858f0102aa024c06b91d10092004213bcfa114623e6c11080411e4e02c479f809b0cda3c0458e81c902133074799407380fe3b8c0048f5100e607140e08f9b1ee217bc1528d391e163e9c1f683311f1901ce7a88ee31f4216540398f9b0de209dc7ca87310212110c022854f19ce0d562658b9484ef3e847cd85d51ea21bc413b8407062a3c047048c8f1e663cfc1218fa51b46230413343159f423e6c2ea8f510de2010404d80b104363cfc33682cd1e66093c7d287291b4617fc26c894d08fe2142166c6050c6224c474e42779ea23e8418a935309b901ce7a880411dc63e840398f950de6042413b82cd1e0109de04d8f95008202c413b816d17b109de7ca872d0caa2c9c25686dd1651042639a80cb1f1a118c5c040739ea201047718595085e3e340198109080e01cc7808aaf1092412415c827680e716547718109080e10bc7c680330bbe0f0c020809b156e02c47d2821b0dce3cfc0398f33039e0d541e6807d1c4a299a039c1550cce1b9c02591cf0c122234449889520da252c4a4903d109e228c3c1869712b201cc132837714050d560ac805d1c420cf6080802a8213042418acf010082137437082cd991e09de4cd8f3e821317bc02081590136137426a8ab70162)))) (q (q (ReplayFast.packedGroup 6 0x3c041248f3f0cda1a644ab895b209240dc7e7800324c102f6379905d04ce328c9c440b1834217843ca895712b641b481b93b100024982054cfa11ea201cc7ca86f31e421784004845f0152093c1218f011e7e19b481882b881533e847a880731f2a1bcc3968097801202bc5a240739f423d4479085e10032002422f8e8b007611dc7c6803900e63e6c37881b924c216fc418887f110a2224203906d10ca25844988ca727121a7434c8fa50c5e162c33686690cd63cfc8df8249132e267c780892112322b2c6108f3301aa038c02c810b010d01ce79080391f423d442f08e8b0c46009479981a124c216fc418887f111214ec836904912c23b347d280971e7e08a458e8fcf05c607bc00380731ee1025e25480671d160924780804d18ba0b8c0bf860b084a23cc48d82c1048e3e1a012c05903b6034a00cc025012e006204fd0050dbd025e771807f1f2a002422f847b044e1a0c7c68415012e110c59d40978066067c0e78f33009601c4424884b20da23a41ec85a9030501fe23c8008804b3e847a880251f2a1bcc00a8b450e5a1cc400c8f51209e2a2c0cf808b00fe3cfc64782511e0100967d080191dc63d44004845f08ee3e342ef8015004a3e6c37881c51cb22af467f40259ea23e840128fa508ee3e34019904f1516067c0e78f711e66012c03f8f3f0cda022c1288f0105724e34294889b1092419c561408b9ea240d41df8b3880ff027433f8213048e1a9481a8b3880e719b42ef887f110e2224836904908ca25840bf8fcf12b20f7434d82bd0576025c04c858b0fa62492012c4771f1a00cc2ef804102b2117c766895712b641b4824903f239e0f6467f8f33080e3e6c30a81cf0bde413c32e80a90436130c79f807d05723c044ac805d1c42092c015828f06810066771800900323d4479081b70047117c23c847b1f2a3e3420a85be80333d447d08f211dc600c40db926111022294189800908be3d447d08f210bc23b8c01881b724c222244b08ecd1f4a2204452888708ca21fc429904920da3a2c25484771f1a0f6420c840b002a0064780804905723cfc1218f33048e31740bf82631f0e182c16083790a2e02e405e890d012a123200ccf211ea23b8c0db8b1d0062498443f904920da09241278f3f1e6607c4336804b063607fc0bf8b3904a22f7a00ac0af001100463f381e11a1e32cc81d84070f2e1db47c68fa70eba3c2a004c00900220064011801504ea3c8200ace8f1d1a008c1128019007602c40398f9b013e026c7938f3f004a3e5400a8705031e05a4903901a802b176c7ca8f011f4a1ba4242866f1fce259c41b8015033e06f476c811b1ee100562ff8aa70c623ccc20381d3002901ce38b85e91f3100960118225003200ec058809b1e02027c7938f3f0b2a3a34747871d011601fc06290c709b23e6c7628eb51f1a08dc01c8f330c0a2ac481640238032008c113879b1f361a0c0e68f3303c6067c2fa81591ea200ec2ca8e8d1d1e266c01280b11e7e026c7cc8f010dc22b2c44a906d11ae228c039872f0ce609ac3619035197e171487d40738f363e6c2fa939100e63e347d285d91fce42cc23f93ac81d33d447018f3e804700640118f95007603a4058809b013e446459e84ad09762cfc91e8b4481d300640118f951e423d4401d8595043e029479f80e91f361bd40dc85db02de19cc0dd840702123e341e483450be60744799815b0c36071c82085d10ec61aea0e8c1b9037d071e0ad80590c3600ac35190410e7e3c2c71b91c3006a053c1cc8db4837f176c3028abb129a253c8368881030600047e6410982123d420ddc1b90dea23b40848f8c82df3e6c2ed8f5103723e547d2872f031e101c6d1894d129e41244408c5700063f32074c21f1e7e00ec7468e8f201a3e340748fa50dfe063c216843d0376067c0da8de31ee21ebc0b741bb831e101c8068f8d0b7e12ec08440e980763a3474786ed01d210b421e8109033e06d40d08f711e663ab40b7c1190a69042616592f881d300ec065819f0342022402c8f3281974be443f906d209214c48058f331e02076c71440239e423d4401d86870b2a12a40118f9b037204244b180b11e7e02440658fa50e06495426e86c11d8a101c07441098b2a008c7cd81b909521a1c10f8f3f01963e94381931f09ba3c042038431012603a67c692f907b616fc43f85832396412449a8201120619c423640cb80463e6c2ed81b90196101c2188da31f1a253c44092f88197008c7cd86eb03721354476847f1f1a3f9c71f92f880471c5488a40199d1a3a3c0118225003201043418a310bea067c0e48f9b21c23e940628f950dd23e947998041133602c479f809b0cde443c78040c5844a1c747cc80b0806f01246b18070803300dc7cd81bf018a3e547718023044a3a3474780250032032c22180430be6165c91283fd0cea45cc36140cb883a07440c74037806e008a062cf210046165438e81bb1dc6431c01b8f9b018a17c47628fa71f1a3c2c2f2929123a103161128e8d1d1e417c35f4037844a3a34747905f0605008e2ca8037004501ce3819254806f1a0c0cf85f50082089c0ac8f511d1a3a3c4cd802501623cfc04d8f991e0200dc039872f0ce61b0c36d8cbe80e701044cd82270162026c34181cf1c6500de77186e10bea3a3474787030e2a3e947cd8037080e01847c68045240a423a030c0330bb2) (q (ReplayFast.packedGroup 6 0x8e13a8ee308be11ec51886831f1a3e6c0e481dd017e17640198cff1e663dc4473846511e2012c3028184803f005400080190e0a3a347478f21003e067c8bc80231dc608dc79981a71f3617a429187a91bc610f43d7853500a300ec08c40239e42069463b401f80320054000800900463b8c00f80971e7e08dc7998f2108ea08f478080511f3618140458dcd2059014633987050bd2183c29184a10dbd008e79080190046002200fc07f0033005400080091f4200647cd85d508be08c479f81550cda024479082210152067c00f903b1f4e3e341e182371e66181402840a981223c8422f80a91dc608dc79986050442077c81d8f8d224e3e9c11b8f3304623cfc3198f01205a223447480c481530244790822108be08dc79980cb1f2a37e4054894f1ee223a40ee8cff20763e32065c45f08ee29847c640a9809637e420e8953109e43547854091846e3ccc0d382371e6618141188f3f0cda34240ec4019802a000400c80911e65025e000823100290246307870b1f4228c479082311e7e19b4054819f034a3b8c11e8f0112de226c04b80911f19025e01c8096813f198404f40a994623c841188f3f0c1e1c2c11e8f010a5221fc93581511dc63e340f68091886a415200cc015046e000200ac00100123e9400c801504ea3b8c0488f9b01523ccc0d985ff1dc6117c23c847b1f2a3e3472c86e90bb2211c67f40a98002006400a81c90d0502460008a310029022e2ed845f08f211ec7ca8f8d007207ca00acf210032002400a8f9b01163ccc0d3845f08f211ec0548f94811700640488ee3011600040e98b1d037a3dc402c8ab88123002422f8d2d110e119467f847b1f190056790808b003200040048717002a3cfc048819f01963ccc5aa81a51dc60a0431983ad04b9032e00c85e900021c5c7d2800908be08d484a8f01080e402c44d903f08f63e3401c85e707b102467d28b1d03da07547718f3310e2223423d888102a23e3200ac00100321c5c0458015045607b458e809116a9025e81b8fb681230ee414040159e423b8c0008019045e3c04024800908f211ec00a8f951f1a3ccc20a8ca081170064112800080a306c47b8829f00a23c2a00ccfa51f42199c000800908be00647cd85ff0dc6329c4ab895b2092250c81f808b012e3b8c0ef803d01963cfc8058c570da63c04048847f1d55032e10a85f90bf63e9c7c680c5a10e3c2a04bc08b1f4a002422f8ca712b640fc4ab906d19fe3e3404b84891e65025e00081c9044240ea045cfa50012117c6538957209241b40008f2101163cfc8058f01046a3ccc0d385308117002422f8ca712b640dc79080151e66069c93080351e1500660008a31003101467b090870e6e33aa00ccfa11f4a000400480191dc607b479085e10cce117c7468e8f00a23cfc0458f330c12025c780900b1a1222845aa89610cc21e5434c8f950dc2027e21d80d31fde02343d78ba6812f178402a8e2901a6101c21a8f951f1a1e5401c88eb07b1022e11a80251e023e54805902f0f2901460f68f210bc2199c22f8217163a08bc1158f011e662d5430480511f2a1b943ca848510a2255a028c1ed0e4610ec7f790ad0652023200ccf210bc23e9400080511e7e006401885e1046a08ca028c5e1002a006679981a522510056115800180a23e5404b8f9b0116005400c80091ea21bd422f847b0d063e340cf81cd0bb2104c79986050c6225344a7906d11d2060c00083d8812f032c045cf211ea2022c7cd81b900a23e5400a800908be0312045cf210012006400a809701163cfc7a8809f1e66068422f847b1f1a05442df887f1102101c29488a50f523c040f78251206a098a04fc6ff0c1e19cc0ed87a9049e027a045c097002a006400486ff0c1e19cc7468e8f08ea29dc10f8a7504921b7c045900503de1ea204bc0511f2a3d447d286ed002a0064004809701963e6c06a8f3f0cde11ec3418f8d033e073420985d9059a3cca06ac0511f4a025c065872f002a17d400c803d02b23e547a886ed1b8200247468e8f043a28d40bd8b9103c6341c7b8808b16561fcc6eb847514e9032e00a8019044e1e6a04bc0511f2a00547a8800908be3c8404b8f9b0372031623d80a994e23e3204bcf2100a23e547a88fa50dda025c78080a907623cca054c0511f2a3d4479080971e0200542f48fa50dda006435980a901d209640da82cf1ee102a60288dc1002a119c53b40979ea23e9400a80190012117c04b8f33034211ec0548f8d1e7e16fc20380ca8153087c58e824503de022a04bc0511b82005400c80091d1a3a3c0ed86b30c2a056c2f4803b013638a44ca842d087a0b6c29a86a10f2218ea028c07f002b3e8402880150e623d447cd86f1012d01ce0d6826680a30054039801900123e847cd845f08ee02a402840bd8bf20a12054c5d51ea21bc422f80bd1e6606b430280a91e7e086c06281e31639031610d8247011502f601e8e8d1d1e01640e6861b0112133425f901a80a33e347d08f9b1ea23a2c7d280bd1e6606b40a985ff0cce0f0c2ea86f117ba329c20b840912ae256c4b0906d125620dc455886703061e143ea862f04ca0dec028927f241102f601e8fa100b2073404484070baa329c4ad903f03d502c602a8088802b006403980150f3502a633692cf1d3901ce7d08f5100e63e5437980091e42178422f80a91e6606840588fa5017a) (ReplayFast.packedGroup 6 0x1ca4254862300c20ca426a855f1b52184c25380eb01660ee46fe813510ee251c07c8baf1ba62d5a07cc0f918510ee607883b901ce0584566443d863e0c6c0a6843d015e0bb458a8b0316322c5c587877f26c910f60a680cf015e2f04183843d01e2101221ec6c516d910164588b9687a7267458a425382820c6c1e9825316650f4e12980cf06360c74183814d07a62ee46188c33187615146e5932a87a70f4c6548dd519690f4e2c392bf194a0f8c5e843bb98da2efc638843d18d5094e18f8252862303c45d8425384a62edc1298b1b04a61dfc0678b6f07061f640928807135a222c6ea8b5d062245fc5804253829a094c202814d02920eec07883d2880b2c646e48bae87770bb418383ba87a7260c57d43bb960e2b9c96e83810c4240cc3a3862d01ce42c42a78b0c84a70c1c18e80cf04a50b160788b0884a7094c16285451c8a24cc77a8b6d0efe2c240b08ea0858b30345df92e517e50ad60648b0e84a705345b440f98efe1e8a067c3c1019d03a607c80e91cba1e4a067c14d019d05ae29e875a81f303a476181a11d9503a67698e5d1e35033e0a08307063e0e24102835d01560eec0a480af050609bc0b5831b019e03e4150829f04a605f40748ebb07a60b243e440cf819e30ea0b5c141060e05aa129c20504a608a20b5c31f08c20e241028fff0fc20d7405280ab0776052418a826f1fba0ad418d80f9053e0a4c11482c502d6335c0788c3e82d71514129816b01d238d46fa805d004241143518de30dbe38c42508c910952472c49b8947080a03c45db42c587123ffc102835d015e02ac18d80f904de0a7c11492850d0e11842a283bb0f960cbc1cc8587058a391449a8cd90fd61fbc1b388d1206e40fc2798f031e4a13d48438cd11cd630e2162c26f040a0e241ae8fff02920c6c14f8229052611842a280a501560a0c3e582ed04a637d482286c71c8a24cc45b8ef5242e0b145ad4461871208141ae814905060bb42308bcd136e3002230c31f071208147ff835d014a02ac0a487cb04de0c6c07c829f052630b41148e4512663bd42308bb91d9e2f3a230c2531bea41143639307245d094e1028e1704a6378c5f58c3488bb4b9461744599e1a03c449b8f9318b1115689580e6888703c48748bc6858b03bc3c482c4887b1dfc2a287cd0b0e308c3a8843913a60d9c7028e230cce118c2ef92cf11a910e63bf87cd08710b161628fc7100910e63a88e4121d110de07a83852186434207cc26f01f110ce583800516a110a65fa8c2e883302bc60d40f9840a1d04150829f2162140c114854f01f1105e2ca8821082d0f7e31383df126d105e5df8c7118de31047a5889d0b6a30ca14ec59b12660a740c892231a290a766388e5f18bd00a6569876d19561e2c157878d227a0f741558fed053a1e6c0148dc4882b1d1c3f492970f89101664d8c61193a4a5461f43fd87123aba1fbc16d055e269411443ed807a0aba108c389063e414484d819704862fa412082111eb6428a1eac3d50ea617221f3c755241d0f760af815905510f6e3d5909087b31e348d543cb813224821dfc2ad11ea0aaa1dccb6f17c22db21dbc701115a0a120b8c171055d0eb68108dea8153101c05443a78e8e0aba1d1c4af234d0e2e3df8368802b075c00a41bf834e06fa1adc03f21390cc6292833083bf0be40ef41fd85f607f2008c1c500210d5e1388db686271dcc1894097839a025a028c1e900a103e623d80f886ab173c67d419b82ba066a1a8ca3b0c8d0d067ad8a2a867b0ddc34a41b383663ae2198c51924690ace1cd82b2865317ac3da40c1819a01f406043158fc64a7a040c55b01010c4e1f3850285830df416043039cee2dd215fc37d057d0b9e6ea8d3a85b712dc6c842cb932e338c4cf42c1874e0afe46c87b320563bd42b3856511710af60668ba285773f6407342b7860244e2143c3230ede273a134c58704d109de03684bd0c561152135c761245109a6500933484cb00bc4c0423989be162c48f4081861603f4040811e83c30784073422d85f601b411642338c461d1c255422d8a9221148c2422b952e355a112c7510b1643a44cc933483d736fc0f542238b16039a048ce2d091602420eac1d5185d087e404880b0f9a1f643c48d16843b1f641a8421581324e3a0f0c54d03c1084e17e86290df1080e0928bfd193d08060928a9c83fb042c4b582f51a4507ee5d48b7c83d726240f541f98a8e3e3a0f9cfeb248d07c626f851483d7231462841e1a68a237466741df8f0246620eece0f178d0766348897083ab307c0028bcc83a302cc45e41c98f1248dc6f341c7a15e34ca0ddc58b09f506c64b58bd2832b383c63541858b1646fa0c1cb8b00da2bfa0bdca9515cd05be25d8b7282d30d545d6415387960f3484c4109835206b47b5410388760232074c11b1895016e0e7843b007a3af202bc05700b5038e330811925fd035e3d787bd0232424403f40d581ae20d205ec1590179032e2c9904a818b03fc09e40bfa07e178a054c83f03f1025e01e93c081232654173408b96522bdc0368b8280ff0224046855d174d0186263807d0c75008e7448e7909ea37a200fd0490a6100660ca833c802b016401d81028023106c030400982ba405c34040018002005400c87050ce6007c13a82230bea3b8c35e80111f3600240d98c768013000400c801f00460022008c60f0021))) (q (ReplayFast.packedGroup 6 0x29404a801905d1026605584fe812b02ac925400d81b602a40278061175e282c507810f01da1f3404a8b69024a0e0c1c69157175a064492381f3224a265c43e8b9d0a1a26bc40486c7001a2e4c2c686910ae61fac22587471d6a408c080827e801b036c08780a9175e0184027838d22ae2eb404a8b6907061f34923887d135e20243648875119203b489287830f0e07cc0c88997024a283450482b108be1404073858b04720f9c2dc89451072114c006809905120d4a087c0db02922bea06dc0a901b62edc04a8b6f257e160c083c50101cd036e02780db0f1e161c03083990a02040407381071d7e24d449b893919b223dc85f896d11220254137838d0e9202bc3e692bf13c62dac5b18691060a12ec0ec87eb16ca0d9c3a388d3204622a413f83410d8e105431e855904c609dc5b04107821e013c09b8101070e225c66e909b137e041c0558978826f2fc44dd410f82924b3206dc5870152013c95f890516d902a60548bb1015205040788b1a8153050405783d3015e013c03083990a86161c0788e45126a24dc66c8947021e02a43e9813701b64ab444887470fd61a445398543009e0504210910504120c0458140db826e02a43e985431c8a24d407380db113904de05780f102822c3a054c10f029202bc07880950a86391449b8947126a33644998ef50b0e1e5c027814100c20e6463384170f9a1dfc90b86e104fa04dc95687470fda1fac882879d06ce1a4c18086230bfe2344619883702da02a431841378a8639144998ef5242e22743bf87cd149a292449b8947126a336431b90ab0b0e1e5c63583bb0ea20f546788c230fd61e7415983670d1617fc4a0927c821f052407880f982822b9a06dccd91d520cd40c24095815e013c0308c4e809f05340a0804f16ba013c5ab804f021e161c04a881d048637ec5834095812a2d642a28e45126a336448189370f9a161c1cc8b0713b227544ed89d7257e03b45a58389263203cc1418b5109761a440ec87eb0a020a4c055836701ce036c466409582922bb2027c14101f2013c3c48c97029230ac04a8e7b1abd025697187cb0129013e0a0816101f2043c027881d0486094a027c10f0a02058407c80af009d02561378198809f088c3e6878901de28245068b15175a2e4c07390d10d22137c29f89a7135626b49418cd912da222c1f981d907ce1fac3a6825b16d20494100813717c62e74059804f012a112c227880d1d6a02ec25486c710ae1bdc301894484b70e64197838926320d9c14188d1086e0b2483382f505c5094e3c48b151cf62da20ccc389040a4c641418f2a82c3050407c810f02c220740a48bc904863a620b0c0f9015e05840a48bc882c3043c07c85010446052460d8c2707de1a4486592230ade240423640f98282058407c8b1a82c303e408781410a0206642a281610a8a161c07384df04a6397c5844253962e27144e080ef0a8a1f343c480af161e0ad418283891fba4c644998b1105263bd448d80ab04fe0d320ccc14915cd058603091b922ad03e61f180f881b70294235846d00560f5c27a856f08a2011c06d882c81f306640b0812b029203e20b0c10f0a0206640b080e70a724caa0ccc10f01e6090c0a4881d07de066412d8c1e8333161c685418b874e1622087c1410316043c1298d3b192a066414ec2e71ab906666ce8061015e362c743858d0e8e1f3491189970331094e0a4818b021e0ee42c3825305ee151414e42f797963724606425380c202bc57f8e870a8a391449a8cd90e8e161c3e681998fd61a1c13787d08317050417b831b05ee01841fb83d914b2325c52d825306e21cec137824325c6081498c88210fc202ac14983b7014a00ac88d82590332062c89f425384a647721ecc2f717620fdc17b83d887ef0bdc0a48bc9000a106217bc2f701e22c1a17bc10f05ee03c458d806107ed0ebe1d78b0887ef161c0578e8706531d1c80842f7829203c4573410f821e2ebc0a0810f05ee0c6e62d8005015e34ba17bc10f0292018417b831b192e0e14194431b821e052417b82f906350f6617c806107b21cec19443d987124c64141843686372c541c2903301cd0bde0578d44821f0504087814916b60ee40738fd51631043e0a08149185a0e6417b80f107b2318462c8a4514821dfc87187cd0b0e391422c84df19e237bc3a88c23126624d4180810f05663bd448d8cd9063624bc90b87eb06ce181c2ef866724f90f6622a8b1a85ef052417b80f117790bde0a4877f185a01841ec85870b3624d449b8cd9128e03c422189730f9a0bdc1378bbf177208141fb43d988ba2f32173c2e719290ee62148c9c81931a4445780c881f303e460043078fb20c1a1d7c7d907020c1a194c9ff1e810c7e8bd8a9884130e34104431da67a1d14062431b8a8a39144998ef5242e1dfc49b8947126a336431b85870f9a137c61187510d1a37bc87483350fd61e740878ea911fe10245ee4307a412094e4ff89a8848701841fe4103851a426c828911d0482090c25240f9981e37545e640cf8ab20f62030c141063e0c6c18e843d029a033c1299059102e1ac43ff87db0fba09f48cb82a526120574142872d0e52018408183290c2a03a458140cf860e033a075c58301cd033e129843d20b2205c35887ff015e1d1c3ed87dd0afe15f46ee827d063a1f9c06782ed1b0e465c1528c2d075e4c240ae8dbd0e5a) (q (ReplayFast.packedGroup 6 0x1a443a88fc285ef09b400442f581d62892173c75114ad0b8607585830b0e2b6214dc061143d09de0758061099e2b8210ec07d02a7132414d40eb82a603ac1598ae300c208745558a8d0efe39ec0a58a2e843b2b8c4f1815301d6018450f909f135a222c0478a2682a70b844e240eb85662b8c170806101d6297c5288a57149e410c52d40eb843a0acc1708277015e0b84075815284ef018403e84a91b821b740a78009087e1ae4054421d85660b8403e80af02a608746d684a91b821b1c36e8aa914ba3b5456b421d815e0b840a9821d01d703ac1598ae3257e2a34548829d1daa24cc3638277026508761598ae305c22944527837705c2018452f8a57149e296c2c1821c85c32b8c0958061143e039c4f182e1220e26b48558fd91dcd0b861bb842113d5054e0308a3315b90186030815300fa4094507406182a6018415989eb05c20d544e242e392ba0022170c54506fa24b434289ad10121b1c6e08f5b095202cc544859e80c301844df427781663d6a0a9c061137e09dc0a182b313d609dc4e2815315c6278c6ea8ff313b5054e03e8277142e0df40768153098227e400485cb0b82289435d87cd0af6278c15f80d913b6272c1308bd682a7054c6e091ed01661b1c512813505931f3433c427784ee283c08382b313d63f64499902b05c2278c04789c523be0b22170c2b313d60afc164c24313b50afe482800884ef00241e485510ab2285c50780e713e626d425e893711ee42fc05789f91c9a11141e8874704ee3ed44e587bb1f750ade3e68bd6856b39dc0a742b3801a0022057c0af0011018609f806085570c943b682aa80c3052c03e8591079232dc5678060853b03ac2ce429b8dba3702140ce3924c5094e3b78fd3055d032612980c882070e3c84d40e9857e0df41d2400981d2039c0818501001203c45a34009960a002409f8aea801303a407381411672140408185450b2a2d1c17f8009166a0dec689932b1486166c2cf8b490ac211a49028b3716761034224421d8a8636aa101c38f0daa0a6a074c20301d204fc0818583160a03c495f8b4712762cda101c0e9027e040c29c858304062cd2074caeb01d2040c10e8b39166a090e29c85830b3624fc4718937217e24cc77a88b706f61e24121880a84df12dc8d4422385f614e42c1859b127e238c49988b706f603bc16383a903564692074c103043a16540a780e904462cdc08185390b06166c4998ef5043a2ce46ed8b46844703a418b821d020614e42c1859b127e238c59b8b1d061a04143c78e2d12663bd459c83951cee04f4174807d046a088c8a287f715d62d2417d90e50eb1088e03e83771e920ea41b282fb16922f9c5028fe517d903a60818595043a053c0818595072236348c9807d01d1087627783990aed032629c85830191085649b8947126a33644998ef521bd080e9a68b0482072d0c523821d168e085408184a904462d0c137847d0f9a0e641018b1d17560a0417d8bd71ca20c3459a42039686088c1378b4508fa1f340cf829d21ca080c9328bd716690a765a18223020612a40cf826f168a0df423e87cd1d6e39bc59a838f0406411c59b410384462d0c137847d07322d1408191451756080e4e889cd0a02039c2c580df166a499459b90e50405040e5a1822308fa1f348238bd7166e2cd49328b4308fa1f341118bd7166a411c59b826f168a0df458e82fb14f61b3459f838f061a040a144d005214202cc3638679117909be2ab814b10362a0c877826f22e22c740468aeb241609f617d830d1db909be5758b3501da11f43e682f11db610dc8b592230f1226b40ab856b10d23764073853f022e21748b783c501bd088e8ca8b42843b08545a1847d044634d48ca42159686052c57540df8f9a14fc26f82f11c5e072466a90cb1bee014c30680df01c2048c8cf8c5c82f31f341be858b09be049464f904706ca0c7c69b88c9042a0872074c28d02022ddc0b38105236a0e4441289b115b649941ae829b163a09041178179007603a2131c2fb0751096e3768d3684a71d1c3f486fc8487151499580ef05e23d1416391690752045c1b688cf239d002608080090e8e090a004c1010012090e28183b304730f240218d6880132ce43bb8779169200245a185871e1a24d466c9097166d002608291b507220a3484d809b06be26c473b807d0011088e0a180e7029605345828aeb1672082670687471fe108068ae8de683b30fd4258854101da123c9bd41af83363aca0ccc7cd116506162c387cd05961faa0b0c69124861622054c18f170e06bc5d64061941e276c4e2816101cd003600680a90eda371c0308227055d05860758d7281f32d5c7b18b1481b715f42bc92ff22e502a60068061015236640a080f9175e03e458c8061001a02a406d8d0516da2ecc95f8191080a160c49980e7136a28a207cc14901b605842a1814901e20184054838d04de003468280f9162e1dfc0578f11056a03ac49b8f4b128e2c0c1de8fba82c32bec5dd8b14815305040b080a9160d0586054816102822c620b0c16101b602a40308141075d05860a480f901530524054816101b605340958d11053a2a5c5fd41618152036c0a68f6281b70f0400640a981e22d6c0a480f107c62bfa027c54b056d00360a6804f01520034030838d08421e3c08740a98152050458c800d81b600345d841378cae407a087c2e10156) (ReplayFast.packedGroup 6 0x49945a641b183622fbc5e981fd1825126e081832c89330dec81944978076021a249c28d0659123e04d805d005511ce0258473239d122e28f885e84e71f7c13942a7851a0c2c153421d8f1e0872244c4970cf90cae195821c8903039c5b883d116e50b3e167825888fb1b747d5447b971e12c45c0447996f212ec5bd447596f212d45ba42cf859e095a235c80f22e1119e1ba908288cb1e2414841998a860662230c7df06c1115e1c9931685cf170c22b82e688bb091c062445992fe172218dc777015e460a170c2830835082e84d820b06350aae4d488bb078109de3b68ff480bf017c01541499b0e14044144029829200a4113c59507cd00a60148829044e057c1554227844e00a4414855d05561db41928009055e05dc22e82770f8a11643a18b4101b509de3c5878d05c209dc3fe445d8eda0c94157855d01fa433c06d84598d061ff2113c029105203ae192876d1fea089c1574029829600a45d680af08b2117485a846122922d641798543027e1d1c0759105190e263c2c291c888c3117409f8c991b0e45246cb8ced16b11176057845d1ac2363c2c292bf027e326222ec13f01e22c5a22ccd6d14e635d2014d14722c20c940144455861a436a1ddcd131fb100261dd8008812b02540044137826e002204cc0990011043e0878008835f06bc00443bf877e00221dbc3b700110ce619c800883eb07d40044453a3e20022228d08b001106760ce80088337066c00443af875e0022227cfbd0011110e7ba800886af0d5c004443f9f7600221a0c341001110f698c800881b303640044429a4560022210d01f0011106e73380088833408c0044417a002002213bc277001110563538008844f089c004417582ea002210dc21b001108861108008815702ac0044217842e0022103c20700110296052800882db05b4004427b84f60022138c2710011103635b800882ef05dc004420b84160022204d1bb00111016908800887fb01b477243f78ed638321f3c2b3175a0f341f343ef82be056419282a6879b052c1f7814316f6284450a8afd0a02039c7b28bb5162e037c1fb8b5881bf03b43e6853f05e2488c7178bd701be21a41e643f78aae1e3c146830d054e094c932890520e50fbe5b583ef02962bf21f7cb7b07de2ed428080e702f2050c58b417986ca210c17d817887df050c58b8dd51fe62d621f3c2b316f62ecc5d6814302962c5c57e91171fe22a5c597874716d605cc8908b5887b334d410480e687af3cb43b682e10ff10f360d5811687933b7c00443c186f64ca21decce100110eee3b68ce085530a3415442818c2a368200fd06d003d00360068280840700341014095801a025206dc00d01b5043e006810e835f00340d7427f801a09fa18ec00d0639030e00680c2812300340484019801a0062065c00d0195031600680c48773003483a4339801a0ce20cdc00d03350ebe006904c874f003431c438d801a32fa1c4c00d21750e1e0068d68818f0034063436d801a2b6a1b3c00d0d3d0d7e0068b9086ab003448340ff801a03fa1a9c00d0a590d360068a04868300342494335801a18ea18dc00d13290c3e006871a85eb003432042e7801a48ca170c00d22e50a76006913a8537003480c4277801a3f8a015c00d005509b68ee92df03bd08161028008845335dc5bc421d8aba1f120b4c1691c4e087425a8b92843b389c5c740cf801a033c44741538d620022075c54306fa144a066d309001101f60ae815f06e20d741be83770286292a030c2290011009e3ef857480433ffc004401b801a1ffc79685570c21003600d82b3001a01f46d987e5029e0334006807d056636cc3f2814f1b9e14842c8813d072613a200dc00d07921ddc281400d801a03ac0a98a24801b01f4136800d0296006c0108cbd010e17042e3802700c219642e680eb0ef60f247e48efb1f72106c4f9400d801a0e640758061004e208a0a9c061061e287a006c0eb001a0acc556400d8566003403088cb1555009e10e826c801b09b403e8153001a009c1598aa2804f09b407585cb0b821a3c516400d88be003401382b304ed009e2e080eb0b961aec136806100fa0f2400d83cd004e243c2628ff9147e370411e824922b6079c4bb427780c22aac5528aa111be2aa2006c26d00c201f42648dc10d8e09dc006881f15562a94550921711de29ba006c27700fa09b4264845f0b9a01842e080eb0ef60f242e58fb91f82118c7e586c3001a2a1213bc4d104db03ac030807d079a0acc50780af04da2ab45558aa515461d442228aa11c4a03ac159826d155a01845558aa50ea202bc55185cd0b821dec2e586bb105642f4554426d941e0bd4136835504ee0a6c35a82e684ef283c17a826d00fa1b746e084a9053a24d466c82e123ce09b41aa806101d60acc03e86dd079a38942e685c10ef6002413888250d0e01842e385c10e52053c670865e84db0bd40578a0f05c2018407582b30b9a17043bd83c90b961aec415826d15c22b5c13b8ac70a861ad47dc8fcb08c6166452e8937027e251c3b88a3884db018415980eb1056170405785cb0d760bd42e6877b04da3f2c34889f884db09b40048061056603ac41585c1015e172c35d82f5066a1a4418d433580c20c3c564431b9eb23e841308365139603644f1426d80120bd405785c101d6172c35d85cd00c21dec136915b1396287c4fc80e70c52))))) (q (q (q (ReplayFast.packedGroup 6 0x2f6459640658a3a1484032422b86f60ea446c88e11dea42ac9818eda8433203c0a987ff0ff61da43af87dd074e0d02106d0f708ad028e56080a308c1082617d910084031a44333869312ca1b4a0fac7891bc107c62c28a5482f327844e189d91b1a27f207ac0f502f1071e2a0907a832b16f41734149a44205220b8c2f108c9006e408801a82b7162c21c415780723eda071c15b091d037e190817081af1db440787ff1b620f741eb4099835a0b32045c1ef01c501de0f780d68033056c00c406d8a7e06541788437078a055c06f401d80da022c00e90ef028602bc2ca809900ee2e6458d8b8d000a03b42a48bb7204a33bc5d18b5d07ea05e60bc856b0ad245aa03bc01d00da43bc0a180af0b2a01dc5868b81000a330c5c54077803a01dc0c1cd8701cd01de0c1801d011601b404c90ef015e01dc0e383d11b123fc454b8747216a2d8a0e3c01d011601b404c818309be43bc05784ef218201dc0e381430b2a3e340f882ff08660c247bb41f196b60c247bb83a10a11071e0768549003a0bc47a08179128e42fc1fa8117081610442079143041a3ed203bc01d21de02bc27790c10306022c036809902860e642ca8b0f16320f4417f8f77061210cc1bd8fa900ee0e5a0c1ccc300d905e63c488ff1e8102668778143029602bc2ca8b0102f62bcc57390250aae11ac1fb8af715da039c1fa878901ea07c47a0406d8116050c0a580af0b2a01b4580817b1376071a036c01d011602640a590ef011a050c0578b1b161e2c34581806d232e361c1f48cdb01cd02660bc8099003a052c877808d011602bc2ca818316662c9c4e380051662071e2ab829c830703b41be808b003a43bc05782fb222e060c45e808f22fe159c2b78571038e0ea453d88db11ba121448190bf22022e345c08b61122e346a0e3c01d21de022c1be91170306023c45e82fb01da163c12f81c70a9201b48808dc31dba21a4436907f2446198c36384851df2454c2d08623035a1ca4765815304322d720e3cb8b171a1ec45b0418385f603b443b90bf22022e2c1718b8c82f300740a590ef011602bc2649025243e05e404680e7038e2cc45db8d892182060c77741c7a22e39ac5934179803a132490f814b21de02340458143015e2c6c5878b0d01ce2c0c86090ec8133050c04c8ba11622445c5944099803a022c0a1855701322e8c5888b530f6237545b24099a1522e8a045c179013200748778797093a155c81281430296022c5738b110a920fd40e381dd160d071e0e484df020d022e0bc8099003a43bc3cb849d0aae40940a5808b15ee0fd40ee8aed219615ac28092830a76039a045c179013200748778797093a155c812814b0b1e071c8b8808b03bb1e3c280830d01ce1f0c11987c681170234594808b04f9071e0e389fb13fa2d4c06f8106838f152407683f5032a275c28080e707a208b458f8653050e302c19183b906621d8482f834082f3026400e90ef0f2e12742ab90250286052c0578b0f15ea2e3c1be854907ea05e45a88195a19615ac0e4417995ea45c40468b2705f601b473a8ee9071e2d8a04cc01d013243bc0578dd88133071c3c481950132050c0a580af0dc216540bd80e716b605e40eac2bf16d9071e0ca837d003a43bc04c849d23b626b40a1814b015e16540bd888b06fa00742a480ed117a45fc059856b095621741fa8ba0832b01ec04cc01d21de050c0a580af0b2a1dfc0bd82ff07b22c3c5868e1100fb3764073401d80fa081400e407d829616541008195000a20540a18b1b0b2a206c0a180af02f607743e681950b2a08040028399103600740a1854b05fe01f48ee8eed1352188c85f8099045627fc1368deb093605f403381f48133065403e8e0f038d01f60ca81dd04021654002801d02860dc403e837b04560d843f0831506ba02bc2d285a30156029404c82090526075419a939d088d08ae0818c5883bb08042c681950efe1654002801d02861d442d281dd05fe36140e389d308720e74343846304e2394403082a51ead0776081912309322ef20cac14b003a040c40d88150286065405785951436287450c8bb702f62d6c3e6913501be0bc47178df704be039c0be80b30a9a46bc70682570ece0a120eac2791c4a09fc2bf84a6832b206c03dc143163100760a1814b0402205440d80af0f7e00745b6807b015e206c40a820102961efc00e8191132e06541b28a9f08ce051c3a382ed1d45065640a881b176d01ee057881b102a08040a587bf163200762ca80050efe00740ea8bbf0b1a0d9470981dd12a100762ca800505fe00748998b1a803b0bfc2ca800518e6071c81981948027004c00e84ff0f9e01ec1ff8909267508268c9843d040a09c414a83b704b1071e3bf81c723b908060a58143015e08040738815103608246448c8b178a0bfc819837b06de0afc62a4209815e080407388151036165410484af083e12cc11581d489670df469a8dff06ca301a257c37d095e34d481982f317f112be0ea91211a61107e1be828d173240cc1768409083d0826057881b172d080640d80af172e052c0a18815103602bc2ca8201191608240ea42018296050c2a680af095e2f1417f82012266315415f8c66895f052c0a1881b015e1654104817a8957132436e92d0894f0a4c1b1449d828602bc0a58b8b161a1b8457989ed13e2140407380df02f22d3c53f8b6083fb) (q (ReplayFast.packedGroup 6 0x4be0978eb1176d04be047887519b245dc5d9836b016f02bc5cb408181020acc5784081815e0204580800f15f6050c573837d02f6007457e8af50d2216343e680b711b2265c1b587eb15de1d1c53f8aed22a22ba4096c323087d02de0c8922315de29fc576408193760acc578812d15da45245778377025e02dc04091b11cee2bf40598af704322bfc77b85630b0a160c57981c915e904be159828b025a2bb457d812f1fe62bfa097c797015e05ea096c2b315e204b457f82f3025e02dc5738dd5136e0b84577412f825a2bfc1598af106f64b9457383c915de3bdc2c280af15e904b64dd821915fa04b457d812f15ce0f245779169135a42ac28082ba825f37549118aef126603cc0f88af4825b050c5738dd51eca2bba040c081016f050c57d40918292039a040c00f160239dc8d88af7016612d42b6849101ce24cc89b8d3f15fd004e02a802a801f003c09680810b0e024495f86b500262db40978b4a81232c1c1bd932b113a14e40838b18802702bc1cc837d0d6a0fc4090812300262d6c28080e71fb23b54499813316a22d6c28080e71fb224dc47b89350c6e14e487187870f0614443be83250aba0b2c2c38091016e2d3c2229029038d02de05986c713aa1f3400591b3225a1d1c5a987eb09ee1b3c05b869323e5004e35a80af1c720e6407285871faa4d3468580e70a6e12a428090f10ece286c0098141815609e2048c7e70b2a209c0488b59176604be7ea810681230b2c2c387cd0d2207c425d87eb1266342c3a38ef516b6476c1928fde8103050415f850101ce3f6449a8637063204bc1658091083202040ba87471d922d840c580c9815e2d8a048c141057e04bc28080e701fa3fb403383190f1e04045f88091050605cc05787cd1fb224cc77a88090d8e24e44b6893711ee231c29c90e30a2215740bc819d16122d8c0648257040e00ac439826f16c103265b187cd0b2a097c13882c116d608cc064419d86ca398c1a5825f214d05e648580b304fe04cc5888d65161d05ce02c8278812303f47f6810106321e3c0528090828304bc44e80fd0b0e2c6450d92bf06162db41538203220504be15f87be825b003c2ca8399029d003e007813f15da0dec995889d0a72041c57f400f801e04b409f8afe825b161c15f898b027e2bba007cb770f1e161c3e6800b027e2bbc4dc836506ee1d64280830d19e60b2c6be80e70e9a1d5409885391fb2438c49989370a221e1c77a88f71012199c3738927128a2bf44a7895b06a21e6457981c70d31002e0b9814100160f0c0078a1d0a02039c2c185391fb24d3495f893513b2278431b8fad2205003e0a080f102e5002e0b989bd033a27f409780b300163a7c4fb91e9200a28544da89f0801726f40ce800f001604bc05d885b11ae02cc0a0817307c627642ca85b70b660f0c27083c7126624d40c8890313c2452451185870f9a247c0968cc90d8e1b4c37080f313ee08cc4c9412f828205cc1f189d9136613841e2812f02f21dfc50e81d9126604cc0c889e9042227820ecc1730a8a3f6472280e7226e288a0bcc0ed0a8a217448d89ad126620142b28ebe825f050407681730a8a13841e2817912663afc7ec8e450ace039c511812f226e21dc1758a1c833b05040b9820d032227840ec80b307c6276414386c70d9a067450a420d82e61514499820d0b3e12c44f84287828205cc1f189d901da151427083c5078e242c83f891b091a27a43bf84b5143a4b2450a41d982e605042a284e1078a0f1c0ec89f1041a242c0bc8494841b05cc4998e9f1fb227dc0e4c61f01cd05e6076902b1236200c45e414182e613841e289c3028227f415989e9050e288c14a89e102f226f42a28775039224cc4ec890b236a02cc6b2820c852b0a540bc89bc852b0acc4f4828714460d941bb87cd02e6270c2a28f451f6641bc4ec8a1d05f60c5c4e44287856627a40a089fd02e626cc27083c502f226f42a28287143a0a544f083770fb211244ec82b9069a285215cc4b505710a561e489c2850f0acc4f4817302f226f44e1828713c20a540738fd91a26059c4ec4295850e11a44f04287856627a40b9898b0b0a083605789f682f304fc4e14141938605e40a089e882f311fc4e18287144605e4106813f137908360b9854509c20f1473b89d90f12112417880ef123a278445f820c82f30ddc1bd8178850f11fc4e1817309c20f1409f89bd0a8a0a1c0e4837702f10a1e0b9813f137a15149958e7713b105ce5068287141a05cc50e8557056627a44d983c302560b345118811226e052c4de829513fa32f49b189f121823fcc1af8f651b7e0e5c4e4808d07f90a5650682b313d2052c4de8295142a0b9c87e89e085cf28340b98a1d059a3d9451142cd941a0acc4f48173143a052c4de82e713c202bc28080e700da0b32173c2b3141a27a40a589bd06fa1f340b98a1d09c20f1c18f858b020d0b3653f89d885730f141e386cd21d6123214aca0d056600744f44173856627a414a89bd02e6288c50683d9050d0a560a58a0c82e7283414a82b313d205cc4ec878105e613841e280ef0a96112448e89e1117e0f04141912108ae270a0b9ca0d02e60a560a589bc82e7283415989e902e60a1e0a189c282e71dfc7f891170e8e39ec4e4817313c1080e2fc820284fb0ae40249053113d09e6052802a84db1ddc7914233895205a47fd80a8845b) (ReplayFast.packedGroup 6 0x75e0eb8f3083c31c7c7d041dd9e6248fc8e741c984823cc20ced15901cd062e02a849682f705ec593405781f6015c08f418396362dbc6ea8b5c82f3024c13e40138076026c0094175852600aa0b7cf4d1f2e1bac7ce41679fb22ec2094c6ef0dea3d32093c02f0365044e18c821c81eb092422e40cb8cae474a063c1cf0501030e39087b91c31017e8e180c500be032a060c0ff018d028e1308052812305640ae806080a70244073850116fa07240294091805a2de429c858301222d349a68b0b027e00b45bc85390b0602445a6934d1616397c5af87891fb224cc77a805303162dfc995922f06e21b1c05589e70146442406040a393ce0c740628b75041e030c1388258812300b40518091029d028e0168b790b060afc0ce8b5e805b028c016812716fd00b60518113204a2dec2ab802d169a050c07a402d8252039c0518113204a2dec0578b730d2216343e681431616052c01687470fd6265c0c88a7f16bd04a628080a282272dd40838557015e2dcc26f811316fe030c0a1881b02962c2c877808116e214fc1fa928303ba2d32089c14b031503d60a5808116161f3486583851bee15ac05980f5051240745b883f30a924a0a07acb0b219615bc2b39223132e2404434814b010203b43e68b730d221fac3a390b108de039c29f83cf09ea12043ab81128187030c5bd86cd08fe2dfc3e68b7908ea161c2ce851b24ba0c1449980b3090e2dcc4858ef50882364c5a6837101ea447c58540c396f6028c0618143029604a458540c38a02039c23f8143018504a604081f3057e2d7a07acb7f16f2161c95f80f316bd030e5a68b0b16fe432c2b7856b0ace1f346fb922316ea1b340a580810a7e4904241816f12021a4423640a38296014a048c9e700c704040558386805b018c5af802d16fe162c26f87cd00a60c3404089e716160da495f8b79015a206c0808b7b248e0c7c0f9887d08962dd44d7880908321b1c052827f1d2a00aa031c45500a500b6029802d020d014e02980f500a602440ba8b7916fa02bc5b980a30b0a2d34234897316bd014e0618b7f0f9a02045be877f1616014c0768b7b00c6208c2ca81fb1fee260c5b88b5f230e2c8c0fe82f9070a07e2061cb7f16fa02042a5814316f2030c412889d1c8a24cc49a89371dea33644a392170d8e05e40738167169a3f846f687470c463c8c094416781020dc45bc858713ce041408081670e8e140c02180c682cf1f342a5877f02cd05e65bf8b7d0a96391449b894712663bd490b86c7126a33642c387cd0efe1d440b3c7eb0f3a1a1c311812984e21ca2048cb7d039200b404840a396fa07245be805302ea0c0c5bc8b730b0a4d6c49a890312663bd4485802d01ce139c082859308fe04a41c880a282532de4256844d0b0a2d7c8838371027a02cc9c18b711b021cca093d137029603d601680e6815b155c86940638f2e030c414802d0305014e3cb8175029d00b60c58b7d0efe02040168b0b029e39ec0ba8b5f16f613e43bf8e7b0a7e0be466a89b71c5e488c07a80e100a6261c43492951fc2018c6f58071116a318a016c18b16fa020429f84df02862de42c18fd9126624dc4a390bf02f200b45a68e5f202237b48428deb16be1d1c3118b7100ce3fd44ba8ed0805b062c5be814316f23f6449a8637010214fc2c189331dea05e40568b7307aa242c3bf89e713ca002c082816702022d7c3ec9107100a0dc409e82b5070e02cc5ba802d1aca1b4436791e307f2049c094834323821d2c49740ad96f202044f381e1169a0404056838683c3397c808921d16bd05e6040818b16fa050c5bc858316f620a40bc8b5f02ce42d41948b4c83b32df40e4c13f02962c2c0788b78833b2de495f813f1615062e0c58b5f033a050c5858dd51fe62d320cec18b16be06745bd817996f2160c0a780810a7e397c5a68179236106765bc858303162d7c040853f13ce397c1a68b4c83173d943ef844f029d05e6059856d056a2dd2061cb7b018605e40b7c0af16e5030e5bc8b7f16f6030c07385870a8608547ec40c396f2030c09f80f11615030e0c5874716f62de45bf85870a86279c040819d169a281c0a78b710b3604148da861f07c224cc14c80b3018605bc92b8b74833b161c3c082f906fe388c5b8861f02dd062e0ce80e721e2062a0cecb7b16f22dfc2c38543042a16645bd8b79015e05ba0c5c18b0102152c5bd8b7f16f24104281822916e20f3c1ef934883171e5c4158b7f0ea2039c8208f23045233948a684dc8313019c214417996fe1634348845f0f2e2d7c3e986e102f2050c5bc8479105607c449a8cd90fd61d1c3a880e720823dfc26e8ce482f72c9425b8b2c810b4eec0424179961639ac5be40a784fe116a00cc0ad014e00620bac143015e165400e81fa82e7020417d82f1163d04ce04080ef01da2c1a097c12f02661e3c186810e82670204097814307320cbc6df813306ca05cc583801d024a42341e6825b1cdd05ce1b2839905e23d9c0c4801d079a0cf41918b0282672d746ea8b1a825f020409782f1026605cc4728bb682e702040978133011e21dc45d82f101de0dcc15883990f020b0c1418f7b0e8e0efa099c2f102862c6c58c83650f0208940f0412f810204bc5ae8b5b22ee050c583412f828604bc58d836507320ddc00e88231f0d04be040801d025e0d945db8bb51c9e0f9403384291d01))) (q (ReplayFast.packedGroup 6 0xaa001c02504423d3410d8f3b0cde00447c886ed008200c49c782670006001c45388a3109a412400f807103fe3cc420e824b01c63e5c199828f1c41004615980131dc200ec7a68031002a3db40088b23073e3e04784802f0222012c798824b1dfe01240378849047e41248058f3a80230acc029803b004a1b1c008803302dd004601280110067073c79880151eda004c770803b1e9a10bc7c48f0900660444025401180763d3400a8f6d073e3e040098ee1006200947cb81f704963bfc0088f8908ee27740fd401580263b8401d8f4d004a1b1c00a81e5039605bc79891cf20da228c03940158952394c01882b316460bb42548025165a005404085450b3e24d449f8cd911c60e941bb8b2110020a940988ff51665005601882b316460bb409f80e91605004e159802502da004c798804700aa00ec7a6803f1e7619bc012803d0d8e02c4069840708623e5c0b78f890bb20262009c02502b200ec01f80470026015401e8f4d00623a0c74281cd012e3af400a855b01ee10ac7b691670a6a092c16e8f8106ba0ccc1cf8cae808f00ec01f8f3b004a00f47a680311dfe024c9508f31039a3af402d840708623e5c7c485d91b463a4c4a6403f84360092018c03100770884012403180623bfc012803b1eda011c77080490016086c79d829f1e120554049900b1ebe00bc01f4047804a01040cf86c7008e086c0424047804a086c01d8f6d023a067c012804102323d3401886c71d063a1479d80471f2e06b47988059059e459a023c03b1eda3c2408e819f004a010408c82a51f3e00c477f8e831d0a17bc0458077201616c46d4889b1f12101c05f403b804a01047a68031033e1b1c7418e85038607040d48f971dc23cc410d80970d663af412c855b01fa10b416f853480630094018803b1dc100fe06a889a807700ec1108f4c807701040cf81c503563e5c798805d277a04040714031804a067c1108f4d00623e5c10d802a8063067c01e8beb038600e2015c025044200f45f58159002603dc02a80890ab63a0c742842d0a6a009436381011c6e3e8471082d904a9009678f8025006200ac01d8ee100aa067c7418e8501a63e5c0d381bd01863cc201dc1b7034a014201cc11b1ed900ae0128031007201840158ee100aa09147c0803b1e6218247a68f1f015e0d6c7c485e702a221fc444906d12620cfc7b6811b0316101c21d8da31f2d00ae01d802b1e6100ee012803904820182015c0391e9a00c478f802b239d00e678f80391dc200c401282351e6221c4015c02b111900e60128055006200e47cb81ed01a500e678f85db004a059443f8235045e3cc400f8f3a8063009478f86c71f2200c477080550072011c01d81e9010e3c247cb8b67006a176c2ff91c7111224c431884070826022401f8f88807700940188ee1007202740eb80251f2200c477080391e9a1bb404f8f1f1f2e00ec08d9239080e06fa04fc1ef013b046c17240479e3e011c7a6806103420722023c19f1e3e021c7cb81a7008d021e78f8f09006a3a0c74282031f12179c01d8e29011601dc2038fa10e420d1c7cf92930bc500e60128f1f1eda00e40da81a300a33d34023c2351e6100e67b68f1f1e1200d40238039004a09047988f1f10fe41b402840479e3e3c2401a804710fe00e2028c1812125011e824906d004a3cec03082350a623cc201cc1631e3d00c601c8f4d004a3c7c11a8f31006208bc79d4031834a00c400f887f02c500e612f80611e3e06dc7c886ed004a09040ee40259e3e3bfc0288f4d004a3b840db80391f2212143768267114e228c81b89431ba24e4a015c881005500e677f8051004a3b8478f84a91e9a06dc018802b110e220442788a5155e099c20386e11ca602bc26e402b9a5a05447cb842f1f1100960288f4d1e3e00e4012804700b23cc40d093b1111a22040a88f89085e37c47cb40258072009401d80511e9a3c7c0f08f97013e021c048803b1e9a3c7c0dc8061013a00ac068810b1e1200d48e3803509a5030e00a8f6c8073009402880611e9a024477f8f1f0d8e1cac05786e1013a403401c805907623cc201ccf890bce00e401d802b01a2030c0858e5b1e11030e01d80870caa4682012c03b00a23d3477f86c7004a3e4424286ed173e3fec25284a30152100c0a58086804b01447a68f1f095200940cf815703b601647cb85db015e0d6c7c48151111224c46d184070185055e012819f1dfe3c7c798804d2762223444084a902a23e2423b84310187394c26e402580a23d3477f8f1f004a3cc402681a12762223444081511f1210c4898808c804b00ec0288f4d1e3e009475e8f97013f101c21885db0372368c7c4894f007247da028ceff1e3e3a0c74282071dc200ec10b8f3b2016226c81b906700a23e440618157013e3cc40128ec1002a3e5c2188f6d0bb63e240de86a882af067c0e981fc813f3a0c74287390346069c7b6809f1f2d030e3928fa080a3081c77082171e763bfc80588a111ae29947cb889b20ce40dc01d8f1f1f420144760843502ad014677f86c71d063a14798825d0e72068c7b680510cc2030c168909082af055c7c442079dfe01247d08207042e02bc79d8ea508fe12147c8872509b1081e02482171e763a942428e52840710d40618fa083fb1ce479840c79eda1ee406341fb9c063cea0fcc47f0dbd01ce7a680731f2d012e0d5804b052d) (q (ReplayFast.packedGroup 6 0x11a021c04300a2052c57940518096011e0238b8a80872c340218b8b152e2d82021c045009a16545868b8b000a010a026c2b3009600bc0a7404b85662dc201ed24707060b22019c76d0646006a017cb87005e012c29c8fd9126640ac77a813f007a0afc629837d0065012e07380af124500be017804988d2039a017c027008e2e1c2c18539027e452402483250eda09dc68c82af082a1a0c2fa802e809332049a68d2a808f2e1c02380f11619011e023804516c1011e5c3898b0b0a010e0578b8080730afc5c38039008614040228b4f0f120dec02480472655012664183e31831011e5018539182901161c99193072610f414980ab014a0302021c13f0a02039c7ec893320563bd45a7803d9bce43cc641403980721ec45c5403980721e5c1e4803c807301145c680390f2e00f41c98271040a11f201ec2b317162e1c023814f007a320c229803d1906150c3a38043131e42ac7ec915918f5010e8f28042808f2e2c022c0f1170d010e8a48c52807f0c8c204403b9bce0bc407782aa807300e401d8c7d007b22741bb837b18ca0afc629403b856600e43cb87e7104a04fc01d803d06ee0dec6a882bf1a5100f660b82ff0a96477481989a9135e35fc4a388e3220a0e9489987470fd23c8c8048fae8077227409f803f00760dc41bb837b007a1d1c85885030a42010c09e809b008a34345478101018101168c9910906d900fe3a8889d007b150c2c381990736220a01dcc15156a2acc3bf87750cf6280c6898d4f06e2349c102909a807300e45c1803b05fe050c63d801d02d61b3463f4039807200ee0a58143178500e617f854b0a9a2e0c00e814318fe1b348cd8e04806f0bc41154033971a2e1c9958b4e805f0bd41c4832a805b057c156402985fa468a00fc2b3003d00968aa8f50800f06c416b4003800e00ac1cc801f0066000c7ce802f048e08ec0308f3b049a3cc41288eff06e200a400380251f4220640a5802d010200dc0b68b30806f0bfc2a5877f1de20a444d490e7128e18143d2403380523e84018c2b3104500be7c08029000e00bc7d088230286105c1c5402f829a001a014c029000e05340178f810716464c197802d0b2a0f9c01280031f3a081421e80211e761d0c7298031047a08dc77f8f3106f60cda018c0031f3a01840948f970bde0c3a017c029000e05342ab802500063e747418e85005e0e5c158878f04760944126824701223bfc7988f3b009a024c04a817f0a6a22344498619207a21644b780bb0cca07e2017c02500063e747418e85065e4054128824d048e3bfc7988f3b25ce0134049889b113e419c42c8c5d017617f40fc40298286001a012c0070b2a000c7ce82b3004a0f9c0518f4d04763e040148143071500a60018f9d000e1654012802907ce0acc0518f4d047a3bfc11b8f31009a08c479d809304763e040a5808100560bec7b6832f25ce226c44f8fa120ce21643dc80b91f2e0de430281868053001c159814b010200ac17d8f6d004a067c0018f9d00522ecc1308f4d047608c424d81431f022db41ba8b188053001c01580250b2a00a41f3402b8566014a014c2610006084a012c2b3000e007e00e802c800f0acc00340158102003c009c13f163500463e68c4c800f000c7ce80130256001c7a6823b047a08dc1188f811dfe3cc479d804d012602e442b885520ce40f44b792e70b5e0e040c34007802604fc003819f1f42004405780031f3a00547cb852b003e3b840d581b703823cc40638f1e803f3e7c046900d1f1213f407384f51e1100560dc81c5035a0052008c0031f3a1c3c3838f4d1f2e07140d681b9002200567708f31012e3c7a009c0071f42000c7ce814f00261c3c3838f4d00223e5a009c14f000e3e840018f9d00a6209c01482611e9a08ec1188f8108c20e2a003c0af1f42000c7ce800700263e44386801516462cb45818b27165e05140f8401580063e747d080131f221c34003814f104e00244144013800e053c0578fa10952004c054822d02d2032c5434013800e053c0578fa100063e743838f97002602ac1f58e3d1f12039c2408413161a3b545c3401380063e747d087071f2e1b840a7810b080e004c00a8b2d07a6020c03a8ee0802b101c085939901063b8403a80f1162212b45874013829e042c54d8053165a2c0c078800f1662203c5994007827e02bc7d080031f3a3a0c74280810156029478480071dfe004c7c8870d09ba12244138829080e160489b87f101ce3e7c07084f51f122b54022907d1dc23c7c2e9803680273bfc0018f9d1d063a1480a80a501563e8400980911e9a03fc06280150dc21c1c7cb8e09049a3cc200ac4a9104e20a40548169019e0fec92884a080271c3c17b822c800f000c7ce8007047a3d32003c0031f3a3e8405780151f223a0c029813b1f0204e41cf8f6d003e001c3838f96800f3a0c7d080af0272000c7ce8e85014200547c8813b1f02014c1cf8f6d003e3c2412f80071dc200bc04880a5015604a420e8013104a1eb43dd805f04921d0c1db401380063e743f88f9f0bae06cc009401f905202a40b487ad1d350056386931e800f0b940f180068027093c7984011838a070c01c8ee0800f0924030400380223e4401880250442086c7a68f3b0dda000c7018efe80070094110821b00223e4402080310d8e000c77080070e5605b45f580af029608b2003c02503ce) (ReplayFast.packedGroup 6 0xf9c13088f9009d000e1ca804b07ba024c0958f71009a016c1388f4302a6000c3fe87dd0fb60abc09d8efd002e3cbc11f80971e6e05e476b4017821206ac19a808d1dad00063cb8029002e052c0004017806a0094014802b00c200ac0128d210f2e012c0408017006a00a4622807d06f63d9a03ec39325ba2daa00bc035005600940148061188a2c5c00b83e680c331145ac4035804a00ac58f80351606005c0b88055165900d609f8025163e00ac1bd8d210f2e020402592dd1ece0e4c5904025805600940a58143010200d42138b02806b00ac0128595005231141f34001809a0002012c02900561e5c026803501020bfc2a58061004a097c3bf914080c300d4040854b00560bfc0148b2d165e01043bf9113071e41dc7409140806b00a43cb804d00560c2c09f80351ee2022c8a482fd00ea039a014c02b003e00a415f8061061604fc448803522b200e4073801b00ea0bf43168cad0f3e261c0578ef51bb62d8a03acb2d164232c458140358f2e00d403a406180520afc138801f00561e5c04082ff00c2016c020802580863dc47468f511f4e0a947908025037206dc7998f9b1dc60b4c16a81970bd6197c330909080c300a4138801f00fa018c03b404185fe4434590403585fa0bfc5998b2d01021ad409f8b02805300ac01a877f1a4200a410d80848053054c001827100fa1f9c3708061008205dc057802f20fa039c29e80290eca02f415182a50a7a137c3d08f051ed23d747b78f37130e13c42ef8fe912ae41246668fcf06760d241e5402980061f9c13886e10ffa3d3c79e8f8b0fb619b42ef82850d2e3e8c4ab8961209222ac66682670052376a042c0af0f2e09c401a807d0efe007c0158357010a02040258d331e22261c4c780e71dea42ac7ec8470810b054c00183570fce09c4370813f010a011c7838f1d1f0e3e142f089550672222436d896114d23e0a03ec15902ba033201ac01f0f2e00d402d8fa680f72c6c00b8bb0806b00ac6908271003e1e5c03d804b054a0a84085805b1ea23c847858f61006a3994432888502c60ed401281b71f363ccc3598ee280f7007c3cb807580b63dc2038c14301ce052c040801f00622c5c03882ff02b61a440578b0e8093012403a8143161101d60a5808100620bfc8994049829602041ec8031809201ec024814b0102007c113807506fa02745b6807d1742081404f8b5b05e244d40fa80311c5e097c4d6817d1116074412b4031813a2db403e8ba10092052c0408075003e089c102840111b20df42c782f122a226dc598828308360d8c5db80310afa01b480d80e70b760364763938480fb02745b680490296020403a801f013e2d6c17889b70506106c5db803100da32f4057807c813f075404ec07506fa01240a5808101da007c1138a1b011e375464f819103e621f45ad863719b221a45d089af0202369436380af172e0dac5db922101ce0274262801b0b1208243a3803d1661027605580a6809301245b680a10102027c58c8baf00ea003c658819d176d01260508081175e01d471c804901fa0c2c153828d08a205dc0078bb7202606ba024c09d0142027c58c8baf00ea2d6c007934d176e14e402440a1813e042c03b409f975e286c051854501422db404e8e5f013d028605083c9176d028603a80a106ca01145b640a18142028e09f808081432ebc50d80751e8a027e0318b5a813b2ebc2c280b6813712d4248893323b1001e159800681330acc0ec409585660e2a049c2b303610246159849281170acc0a4408785660efa042c2b303d5020e159832680ef0acc0a7407585662df2039c2b3169901c61598b0a80df0acc5bf405f85662c8a02dc2b31049014e1598826809b0acc414404b85660cb2023c2b3072d010e15980e4807b05b418482ae80730acc0808141029e0c2c439402fa40a1ddc9228502803b0984131401b805e012c00d801d170e151402180390a02042c4f78b6101ce0ddc2c18e5f169e0d345c6805320dd006e01e804b0086006c7b28b8d0a02017c01780e700da00645a7403d80360114026401b96c20acc025805b00be050c1bb802f00861e5c280803d171a3fcc00d88110eda110c1cb82ed2182049473d8fa91f62141c3c18553201d00f60218501005e012c047887519b2011c73a803d06ca0bb417d8147050601bc2048cc480df1b9c27680e680b70acc5c3802f0216053c057818f23b224cc77a916900b62d3a029c2fb00dd00be025805300e202040a5802f170e2d8452980af0151014e021804b003a2e1c280803900e2014c8c58c0480a701c4025801d008600e42808b870aba0fbc14e805280e3020409f8b0c80df0acc0a78b25062e2d3a02fc143161901560a58080808f010c02a8019008d017602e828d061a0d6413583af033501761058cdc80ab0acc023805500ba053c022804680bb017402580470086050c7b2805f19060adc629405f80ba012c89a8b4e80bb011c04080558096052c0174019861a392400c8a7e808f011c02a805b808601663c7830d00a101565b0804702862e1c09f804300aa2fdc280916922ea305202ac04b16c21f645eb8b4e80a30e5408740478086140402380511619014e0078d531962360a028c0e702962e1c6588b60808f2c345b0804b208e0df4021819111b20ea41768047170e2e3400dc76d07ba006a023c2b30515010e02580430286)))) (q (q (ReplayFast.packedGroup 6 0xdf4015401180560004009802300aa005400c832f0fa60d9404a8011011e210c092887505da2324751834e8023000400a8011007a2c0a008c01500220c34011801f044e000400c832f012a004c0158419015a1694080836513821f4c02a82fb04c229ec35786c7014e2c4200cc0110002007400c8b08803b0044000801d0032025200ec01100460154076801f044e00ac00a8557061a433c20c83dd015a169401b88d910d200a4020801b0cae18fc024801d16410126080828d00ba0a6a020c0110046005401580550412006401e8b2080530c340bb864d0c960aa40148b20806f0404815907f080222f436380b308b600645b240158022008c0008015012a015428080e70a7e004c2c587470056007c113804106ca425c7398037037625444cb899f134209842888ef511f6238c58185ad074a04dc37686eb0222109400d4041802a032400a800116120044011809500261f3428080e70b161d1c0158055003e089c34887eb132e267c81583a320fe246445e8b650d8e16240598ffd003500de831808e8047000403b810b0056004c007801300221404073800100ee24ec0158b1516d20d9401187471e2e3b22011c0fd1fda010c18c855d0f1e044c68e83ed26fa0ef401183db00fd005600c80118062000400880810296000c0188011005603c400a40118002042c03b82bf0056012400940018056028c00980010f9a379c01d8bd713520a0c4a38011006b039c012c10b0562140401891b7010d004617880ef06f6379c4d488bb058e05f485f825f0f12280c29f9033022e00c403381ab02862cb40b68fbe8003050c022800100e6004c5ab80110a02039c7ec893711ee24cc77a813f010214fc2c5879713aa002c5a58365191a09a42ee87470e9a00945ac8e0b043e1d6441e90e30cce0bb417d877d0a221e1c8d991f9128a006c4ad81c71d9900960398fd9126a33641b58017815e2d42008c001002e050c09f8081002600c45ab8f0d127e238c03982ff0756097c49b894712663bd42a1805b0efe004490b8e470d0e1bc436386232295005e000807300260d940228b4a8003004c09f8143010200ac02c803100b60bfc0008365057e277c031400180020c247b84013806a2d7401280310026005c037803701ce01045d8801f02862c6c89a832315c90106009803516ba01bc0128031002e088c1918b32806f00942808030806b0094018830d002d00a6104801a804b00945d88143163639ac0578b98804b004c2a58797002e0bb4037859500b600945ae837b006e290c289825f0776344c311874701ce476425486f51e461cc45da402580de004c7898b1b0f2e042c00b8309004a039c2c1898b16de02441c8843c804b005c1848b3300de004c7898b1b0a961e5c17680251486144c31687472082006a012c0130216040400b8309144201bc1b88377223e2dbc08183870122090424593368027005c03780810296004c018813f00f60c2c5ae40138102052c5d880170632004c5ae4017802e02040a58028802f009401a8bb5002e00c403782ff02862ec4020837b16ba46c4059809b0579010600b8025006a050c5d88bb5006201bc9068a4300820ea437a8d6f16dd00d600b8025006201bc00f827100b600a417f8f471ee20e747b9839507262d741838b6e80532ec400b812b002a01ba00bcb1b004a00c400b801f0621005e58d8025006201bc5da8e6d1666005c5b78029010244849328b5c805301bc0a5807b057e2d7200bc02500622a5c00b8080804b00940148b6f00962c6c0c88933009e020401a814b02ce039a027c06f16de2c6c0c888d910d223cc0c1837701da39ec28385110a02013c17d8b33085204dc21080670036188c21180af1ea9013e1d4811703122b92025c06f00522dbc1bb802500962d748b489ad215614040738fd902862ec2025c78f020a0c5c0a1839523620ba45728053046a3d4a014c02500522ccc025801916b9012e5da806f06f60bbc8a888d924462c6c020c3930286014c7b9402980322d7428080e700522ec42c18539269a011458d40298296020429f80292446050c58d402981de01bc178837b1442236443483a9022e097c033816d0156102405292b102e900960128b5d0f1e014400f8bb10a02039c0128b5d163632c400c8b6e804b007c5d8806f004a2ccc0098223020d004e04080350052039c29c934d002500960cf8024806b3f6c04040298ace15948b58012804b1e24037837b003e2ec4370850101ce137c2c185391fb24d344998937163622dc77a90bf027e3b6c40580810fae0bc407780371d22045c16388ff01c211cc1fa80dc802f052c09f8024800702bc1e940018002000c00b874700ee00a487880e70082440c7fa815300690106015809500ea0bf41d2907111b22c540c88b68806b14f43cb80770132348401a8bad165a2ffc5ab403581e234f45818261162d00a63a3807721e2039c3a8802586222c6a00bc14b0102007c2ca800300560f9c00b8b030efe013c48a8990802f00ac0a584270101001e5818f7d1611000e0a1802b027e020400b830100061e5c012804b000e3d9c02d83c91c15009600087470766018a00bc13f0102017c4e38143165a00043a380411e8a2c7c08280170a060a6411c4017a2921a22001c13f01020e4c0158041072a1dfc0158797027e024c1b8808100021d1c0018595003e) (q (ReplayFast.packedGroup 5 0x3c45b4400f812a002c0188005220e26b4855800f01ce3f64001400f800a01dc8ac800080170014005800f0a02039c0088013161233b45b440139baa1b5c58a4011800a2c1c5a58cb116ad003e000813f0102002c002802b001e2d5c5b487d917ae0b8c041400f801600ac000813f02e6020428080e71c163f6449f88e307520b8c1218b1f04c22d62005c00b0f1e0014015800100860c3406b83dd00b2003c07e855d0226094c06d8909055e02bc01c84190ffa022413a8028801f001403b400b8eda0002003c0010eee00f2002c0070b2a003c00580110062001406440119fe60002005c14b010203b400091630015003e0a58081000e03b40158595003e0f9c000800f006200446ea89d7006605cc58f82611cc100460158595003e0f9c0a58081000e003c01880011696277c89a826100662c82007c0ed22c644845a54007829602042ca801f07ce00ac0008143012a270458487d9000e2c1c09982f122d22f5c4d4825f04c2022c85f88bb1606039c163803302da14fc0be80311dda4bcc08b40078002001c005cff30061001e0a1814b0102165400f83e70056152c17f80951612001c3ec84051dd90006008802b0002004c0118b07001600c435a801c80170094008802313aa0004583800f021604cc01580130016005c5ab8775126624d48158637002a432409a8121140641fc3c387830a02006407387470d1a061422c80e101e6177c05a820116a1005600880230002005458340178022008c0008b07001e042c099802b0026165400f83e7002a1f34280801901ce1d1c2c58017205641fc20081350d8e2d4c0598ffd1d2e006c0b08b50802f004c2c580230022265c3f58691002d0096008800100462c1c007810b0056004c5a5808f205624cc3ba8b57008e04ba011c00f0056000400987cd06f6379c3c4803b17ae26a45018283128e008c58a801f004a0f9c0388261007e2c0a011c00f0056004c6f389a9128e00ec141806d00690066007810b000200647068076801f00ac009800f002202040a58b57002600ac6f389a70c6e008c0188a0b00022c5401b8e39015e2e4c0a0850101ce0c940a5927110e62cb400d82ef0b123c644db40378102052c008800101f200ac00780128053015c43984dd0152392c73e83a11cd1008e000814b0005006608580e7002200ac00a8019004600a4176843f02e500a601580131a6a00c400889d5001602bc5a88691005204b458f40298f9a14fc076858b04c2395c1d4910b20ca01a403588db0242048c36486cb1076336449487ea8047039c015806d00250066015801300da042c008800100310076057843280332d6400f8076802b) (ReplayFast.packedGroup 4 0xc419180010eda10fa002c00b005600040078543000a00440739205015e0c6c003801b16c61f2c5a5858505b50046002800f0056004c0408f131612277c1218010802704fc162400580560ddc88389ad2156003c0008fd9000a09b40734005801605b40158377220e26b4855800f000a00047ec8d6f1316039c254858522b2022c902914f0eee02bc017919100ee00b413d80cd0a3a11ec189857f014a03d424f400f8efe002c002802b00021f9c5b48377220e26a44a390bf001e020473d82ff1a66391c82d8b150bae188c00a801309be143c27184e5268e099430e401582da097c50587970002054c2068415009a0e34031818d0c4a2d5a009c00516d200ac1bb800f01021dfc73d8b15220e26a44a38e471a66175c3a3854b117642fc505879700021ffc02686e100c62d5c08a8deb03be11242088126801f001409f80028017003c00980e7027e02040058031000a00ac000801516d22c84902801b10d61614064401585fe152c00087d906ee441c77689a9002a35bc90280af00362a040bd401580022cb431692050035004e00580310a7a003c002802b027e02040098377220e416c4d489ad128e42fc8558fd914162cb41d6806316ad004e00580310056003c09f8081000a277c5b483bb0023018c5a5400f801600c4002800f1612))) (q (ReplayFast.packedGroup 3 0xe00180450009000e0018077000e03c42a187970132000400287df004e45640738fd9126e251c005810d12d20d4c583927501bd002e3cb8099000245640738fd9126e251c078854316060bf400587472209002e0788b03000245640738583000a009c85a8ff522061a0c1a28b07055e13ac703811b162e1c646bd8366800f03c43cb807701320014000801b22b2001c0738b031fb20bf43168937128e43743cf8a7d160d001e00080050fbe009c02191590642039c7ec8933126a242c4818007161e003407d80791e6a047c2c086ab04e606542258b1106aa4e0c0c980b300c9001e25b844507a2142a002c0050016) (q (ReplayFast.packedGroup 2 0x260018031000200147b28001000a0f2458a8077000600c400080052292106c5ab8283136e0bbc0048b2c800f0f2403b4003815e000c0a580810002001401582ff0a96165400f83e702861f7c3bf80070042452420d8371026610cc14182c3116e22ec4c389a92389001e00080050fbe268c67486d9160d) (ReplayFast.packedGroup 0 0x158001000a00242ca8007000600c400080eb0009)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38846 : (runProg 6 (evenMask 217) (s38846,get4 s38846 0) p38846).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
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
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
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
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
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
  have Z4013 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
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
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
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
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [40, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h63 h64 h70 h72 h78 h80 h87 h90 h94 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u77 := (R u80 (R u78 (R u70 Z699 70) 78) 80)
  have u74 := (R u80 (R u78 (R u70 Z708 70) 78) 80)
  have u110 := (R u80 (R u78 (R u70 Z712 70) 78) 80)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38846 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3226 63),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z4025 u8 8) u72 72),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u107 Z1827 107),Z5000,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2577 49),Z6320,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z182,Z3489,Z182,Z182⟩,⟨(R Z1253 u72 72),Z4476,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z1997,Z5282,Z1997,Z1997⟩,⟨(R u113 Z2725 113),(R Z6584 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3671,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1433,(R (R Z4749 u8 8) u72 72),Z1433,Z1433⟩,⟨(R (R Z2204 u74 74) u110 110),(R Z5499 u22 22),(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨Z2868,(R (R Z7144 u64 64) u94 94),Z2868,Z2868⟩⟩,⟨⟨(R Z958 u23 23),Z3848,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u63 Z1585 63),(R (R Z4868 u8 8) u72 72),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z5803,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨(R u43 Z3009 43),(R Z7772 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3311 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u70 Z1133 70),(R (R Z4042 u8 8) u72 72),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1859,Z5042,Z1859,Z1859⟩,⟨Z2626,Z6384,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z233 65),Z3525,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1337 90),Z4556,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2044,(R Z5323 u22 22),Z2044,Z2044⟩,⟨Z2763,Z6660,Z2763,Z2763⟩⟩,⟨⟨(R u45 Z631 45),Z3721,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u90 Z1453 90),(R (R Z4788 u8 8) u72 72),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u107 Z2230 107),Z5668,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2884,(R (R Z7460 u64 64) u94 94),Z2884,Z2884⟩⟩,⟨⟨Z990,Z3879,Z990,Z990⟩,⟨Z1636,(R (R Z4886 u8 8) u72 72),Z1636,Z1636⟩,⟨(R u80 Z2479 80),Z5960,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R Z3075 u64 64),(R (R Z7793 u64 64) u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3328,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u87 Z1186 87),Z4205,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1885,(R Z5211 u22 22),Z1885,Z1885⟩,⟨Z2663,Z6452,Z2663,Z2663⟩⟩,⟨⟨(R u87 Z340 87),Z3581,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1377,Z4624,Z1377,Z1377⟩,⟨Z2077,Z5384,Z2077,Z2077⟩,⟨Z2784,Z6788,Z2784,Z2784⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z3765,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1477,(R (R (R Z4807 u8 8) u22 22) u72 72),Z1477,Z1477⟩,⟨(R u43 Z2247 43),Z5708,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u113 Z2934 113),Z7608,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z1006,(R (R Z3982 u8 8) u72 72),Z1006,Z1006⟩,⟨Z1678,Z4927,Z1678,Z1678⟩,⟨(R u113 Z2509 113),Z6024,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3100,(R Z7842 u64 64),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3413,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1219,Z4248,Z1219,Z1219⟩,⟨Z1949,Z5256,Z1949,Z1949⟩,⟨Z2679,(R Z6536 u94 94),Z2679,Z2679⟩⟩,⟨⟨Z474,Z3618,Z474,Z474⟩,⟨Z1407,Z4712,Z1407,Z1407⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z5450 u22 22),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2840,(R Z6852 u94 94),Z2840,Z2840⟩⟩,⟨⟨Z883,Z3817,Z883,Z883⟩,⟨(R (R Z1516 u77 77) u94 94),(R (R Z4850 u8 8) u72 72),(R (R Z1516 u77 77) u94 94),(R (R Z1516 u77 77) u94 94)⟩,⟨(R u45 Z2298 45),Z5747,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u90 Z2976 90),(R (R Z7704 u64 64) u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z1028,(R (R Z4007 u8 8) u72 72),Z1028,Z1028⟩,⟨Z1772,(R Z4955 u22 22),Z1772,Z1772⟩,⟨(R u49 Z2529 49),(R Z6180 u74 74),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R u63 (R Z3235 u47 47) 63) u64 64),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 Z1072 87),(R (R Z4029 u8 8) u72 72),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1840,Z5007,Z1840,Z1840⟩,⟨(R u49 Z2588 49),Z6336,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3496,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1278 u26 26),Z4496,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2012,Z5289,Z2012,Z2012⟩,⟨Z2737,(R Z6594 u94 94),Z2737,Z2737⟩⟩,⟨⟨Z559,Z3677,Z559,Z559⟩,⟨(R u90 Z1441 90),(R (R Z4773 u8 8) u72 72),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u43 Z2214 43),(R Z5504 u22 22),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2872,(R (R Z7261 u74 74) u94 94),Z2872,Z2872⟩⟩,⟨⟨(R u87 Z967 87),Z3859,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u87 Z1600 87),(R (R Z4872 u8 8) u72 72),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2334 45),Z5828,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R Z7778 u94 94),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3315 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1143 u94 94),(R Z4062 u22 22),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1866,Z5048,Z1866,Z1866⟩,⟨Z2646,(R Z6400 u64 64),Z2646,Z2646⟩⟩,⟨⟨(R u70 Z283 70),Z3548,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨(R (R u90 Z1355 90) u94 94),Z4576,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2049,Z5358,Z2049,Z2049⟩,⟨Z2771,Z6680,Z2771,Z2771⟩⟩,⟨⟨(R u45 Z638 45),Z3735,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1458,(R (R Z4792 u8 8) u72 72),Z1458,Z1458⟩,⟨(R u107 Z2235 107),Z5675,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2888,(R Z7488 u64 64),Z2888,Z2888⟩⟩,⟨⟨Z994,Z3883,Z994,Z994⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z4891 u8 8) u72 72),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2490 49),Z5980,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3080,(R Z7802 u64 64),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3351,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1190 87),Z4209,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1889,(R Z5218 u22 22),Z1889,Z1889⟩,⟨Z2667,Z6468,Z2667,Z2667⟩⟩,⟨⟨Z344,Z3591,Z344,Z344⟩,⟨Z1386,Z4640,Z1386,Z1386⟩,⟨Z2083,Z5388,Z2083,Z2083⟩,⟨(R u63 Z2789 63),Z6801,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z3773,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1484,(R (R (R Z4811 u8 8) u22 22) u72 72),Z1484,Z1484⟩,⟨(R u43 Z2251 43),Z5712,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2947,(R Z7652 u94 94),Z2947,Z2947⟩⟩,⟨⟨Z1016,(R (R Z3987 u8 8) u72 72),Z1016,Z1016⟩,⟨(R u113 (R u65 Z1714 65) 113),Z4932,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2515 113),Z6116,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3104,(R Z7848 u64 64),Z3104,Z3104⟩⟩⟩,⟨⟨⟨Z149,Z3432,Z149,Z149⟩,⟨(R (R (R Z1225 u8 8) u22 22) u23 23),(R Z4324 u22 22),(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R (R Z1225 u8 8) u22 22) u23 23)⟩,⟨(R Z1965 u6 6),Z5261,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u49 Z2686 49),Z6546,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3633,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1411,(R (R Z4735 u8 8) u72 72),Z1411,Z1411⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5456 u22 22),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2846,(R Z6862 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R Z907 u26 26),Z3823,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R (R Z1541 u22 22) u26 26),(R (R Z4854 u8 8) u72 72),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u45 Z2307 45),Z5762,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2983,(R Z7734 u94 94),Z2983,Z2983⟩⟩,⟨⟨Z1032,(R (R Z4011 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1778,(R Z4960 u22 22),Z1778,Z1778⟩,⟨(R u113 Z2549 113),(R (R Z6198 u74 74) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3176⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3302,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1083 87),(R (R Z4033 u8 8) u72 72),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1847,Z5013,Z1847,Z1847⟩,⟨(R u113 Z2603 113),Z6352,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z194,Z3503,Z194,Z194⟩,⟨(R u90 Z1284 90),Z4532,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R Z2020 u47 47),Z5301,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2748,Z6604,Z2748,Z2748⟩⟩,⟨⟨Z579,Z3707,Z579,Z579⟩,⟨Z1445,(R (R Z4777 u8 8) u72 72),Z1445,Z1445⟩,⟨(R u43 Z2222 43),Z5658,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2876,(R (R Z7292 u64 64) u74 74),Z2876,Z2876⟩⟩,⟨⟨Z971,Z3864,Z971,Z971⟩,⟨Z1610,(R (R Z4877 u8 8) u72 72),Z1610,Z1610⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5839,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u107 Z3041 107),(R Z7783 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3319,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1178 87),Z4088,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1876,Z5196,Z1876,Z1876⟩,⟨Z2651,Z6420,Z2651,Z2651⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3557,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1360,Z4596,Z1360,Z1360⟩,⟨Z2054,Z5366,Z2054,Z2054⟩,⟨Z2775,(R Z6700 u64 64),Z2775,Z2775⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z3756,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1467,(R (R Z4796 u8 8) u72 72),Z1467,Z1467⟩,⟨(R u107 Z2239 107),Z5685,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2892,(R Z7535 u94 94),Z2892,Z2892⟩⟩,⟨⟨Z998,(R (R Z3894 u8 8) u72 72),Z998,Z998⟩,⟨Z1658,(R (R Z4896 u8 8) u72 72),Z1658,Z1658⟩,⟨(R u49 Z2496 49),(R Z5996 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3089,(R Z7817 u64 64),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3359,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u87 Z1194 87),Z4216,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u45 Z1899 45),Z5248,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2671,Z6480,Z2671,Z2671⟩⟩,⟨⟨Z406,Z3601,Z406,Z406⟩,⟨Z1393,Z4664,Z1393,Z1393⟩,⟨Z2092,Z5405,Z2092,Z2092⟩,⟨(R u63 Z2804 63),Z6824,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3795,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1490,(R (R Z4841 u8 8) u72 72),Z1490,Z1490⟩,⟨(R u107 Z2271 107),Z5720,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2958,(R (R Z7659 u64 64) u94 94),Z2958,Z2958⟩⟩,⟨⟨Z1020,(R (R (R Z3991 u8 8) u22 22) u72 72),Z1020,Z1020⟩,⟨Z1742,Z4941,Z1742,Z1742⟩,⟨(R u113 Z2521 113),(R Z6136 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R u45 Z3113 45)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3439,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u87 Z1231 87),(R Z4348 u22 22),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R Z1969 u6 6),Z5265,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u49 Z2700 49),Z6560,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u43 Z525 43),Z3641,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1419,(R (R Z4741 u8 8) u72 72),Z1419,Z1419⟩,⟨Z2173,(R Z5469 u22 22),Z2173,Z2173⟩,⟨Z2853,Z6869,Z2853,Z2853⟩⟩,⟨⟨(R u90 Z923 90),Z3833,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1572,(R (R Z4859 u8 8) u72 72),Z1572,Z1572⟩,⟨(R u45 Z2311 45),Z5780,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u90 Z2988 90),(R (R Z7740 u64 64) u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z1036,(R (R Z4015 u8 8) u72 72),Z1036,Z1036⟩,⟨Z1782,(R Z4964 u22 22),Z1782,Z1782⟩,⟨(R u113 Z2553 113),(R Z6220 u74 74),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3185⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3306,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1125,(R (R Z4037 u8 8) u72 72),Z1125,Z1125⟩,⟨Z1852,Z5027,Z1852,Z1852⟩,⟨(R u113 Z2613 113),(R Z6368 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3519,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1292,Z4548,Z1292,Z1292⟩,⟨Z2026,Z5307,Z2026,Z2026⟩,⟨(R Z2757 u22 22),Z6620,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z599,Z3713,Z599,Z599⟩,⟨Z1449,(R (R Z4781 u8 8) u72 72),Z1449,Z1449⟩,⟨(R u107 Z2226 107),Z5663,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2880,Z7429,Z2880,Z2880⟩⟩,⟨⟨(R u87 Z981 87),Z3874,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1625,(R (R Z4881 u8 8) u72 72),Z1625,Z1625⟩,⟨(R (R Z2457 u16 16) u47 47),Z5860,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3067,(R Z7788 u94 94),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3324,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1182 87),Z4108,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1881,Z5202,Z1881,Z1881⟩,⟨Z2659,Z6436,Z2659,Z2659⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3574,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1366,Z4604,Z1366,Z1366⟩,⟨Z2061,Z5373,Z2061,Z2061⟩,⟨Z2780,(R Z6758 u74 74),Z2780,Z2780⟩⟩,⟨⟨(R u80 Z755 80),Z3761,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1471,(R (R (R Z4803 u8 8) u22 22) u72 72),Z1471,Z1471⟩,⟨(R u43 Z2243 43),Z5698,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2916,Z7592,Z2916,Z2916⟩⟩,⟨⟨Z1002,(R (R Z3973 u8 8) u72 72),Z1002,Z1002⟩,⟨(R u80 Z1668 80),Z4921,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u49 Z2505 49),Z6008,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3096,(R Z7832 u64 64),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3388,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1198 87),Z4234,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u109 Z1930 109),Z5252,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2675,Z6496,Z2675,Z2675⟩⟩,⟨⟨(R u1 Z423 1),Z3614,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1399,Z4688,Z1399,Z1399⟩,⟨(R Z2099 u72 72),(R Z5444 u22 22),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2819,Z6841,Z2819,Z2819⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3811,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1507,(R (R Z4845 u8 8) u72 72),Z1507,Z1507⟩,⟨(R u107 Z2276 107),Z5738,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z2970 u26 26),(R Z7684 u64 64),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z1024,(R (R Z4003 u8 8) u72 72),Z1024,Z1024⟩,⟨Z1754,Z4946,Z1754,Z1754⟩,⟨(R u49 Z2525 49),Z6152,(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨⟨Z175,Z3464,Z175,Z175⟩,⟨Z1238,(R Z4356 u22 22),Z1238,Z1238⟩,⟨(R u70 Z1985 70),Z5275,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u113 Z2714 113),(R Z6574 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3656,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1423,(R (R Z4745 u8 8) u72 72),Z1423,Z1423⟩,⟨Z2177,(R Z5484 u22 22),Z2177,Z2177⟩,⟨(R Z2862 u64 64),(R Z6873 u64 64),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u90 Z929 90),Z3842,(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1578,(R (R Z4863 u8 8) u72 72),Z1578,Z1578⟩,⟨(R u109 Z2320 109),Z5786,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u90 Z2992 90),(R Z7762 u64 64),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z1041,(R (R Z4020 u8 8) u72 72),Z1041,Z1041⟩,⟨(R u43 Z1802 43),Z4994,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2557 113),Z6304,(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R (R Z3207 u94 94) u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3229 63),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1068 u23 23),(R (R Z4026 u8 8) u72 72),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u107 Z1828 107),Z5002,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2578 49),Z6324,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z187,Z3491,Z187,Z187⟩,⟨Z1254,Z4480,Z1254,Z1254⟩,⟨Z2003,Z5283,Z2003,Z2003⟩,⟨(R u113 Z2726 113),(R Z6586 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3672,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1434 u26 26),(R (R Z4768 u8 8) u72 72),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R (R Z2206 u74 74) u110 110),(R Z5500 u22 22),(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,⟨Z2869,(R (R Z7201 u64 64) u74 74),Z2869,Z2869⟩⟩,⟨⟨(R Z959 u23 23),Z3849,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u63 Z1588 63),(R (R Z4869 u8 8) u72 72),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u45 Z2330 45),Z5805,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u63 (R u43 Z3011 43) 63),(R Z7773 u94 94),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3312 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1134,(R (R Z4043 u8 8) u72 72),Z1134,Z1134⟩,⟨Z1861,Z5043,Z1861,Z1861⟩,⟨Z2628,Z6388,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z239 65),Z3545,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1342 90),Z4560,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2046,(R Z5325 u22 22),Z2046,Z2046⟩,⟨Z2764,Z6664,Z2764,Z2764⟩⟩,⟨⟨(R u45 Z633 45),Z3722,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u90 Z1454 90),(R (R Z4789 u8 8) u72 72),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u107 Z2232 107),Z5669,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2885,(R Z7467 u64 64),Z2885,Z2885⟩⟩,⟨⟨Z991,Z3880,Z991,Z991⟩,⟨(R Z1647 u64 64),(R (R Z4887 u8 8) u72 72),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u80 Z2480 80),(R Z5964 u74 74),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3076,(R Z7794 u94 94),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3333,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u87 Z1187 87),Z4206,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1886,(R Z5213 u22 22),Z1886,Z1886⟩,⟨Z2664,Z6456,Z2664,Z2664⟩⟩,⟨⟨Z341,Z3582,Z341,Z341⟩,⟨Z1383,Z4628,Z1383,Z1383⟩,⟨Z2078,Z5385,Z2078,Z2078⟩,⟨Z2785,(R Z6792 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z3767,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1478,(R (R (R Z4808 u8 8) u22 22) u72 72),Z1478,Z1478⟩,⟨(R u43 Z2248 43),Z5709,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u113 Z2937 113),(R Z7643 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z1007,(R (R Z3983 u8 8) u72 72),Z1007,Z1007⟩,⟨(R u49 (R u1 Z1688 1) 49),Z4928,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2511 113),(R Z6026 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3101,Z7844,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3415,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1222 u8 8) u22 22) u23 23),Z4276,(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z1222 u8 8) u22 22) u23 23)⟩,⟨Z1955,Z5258,Z1955,Z1955⟩,⟨Z2680,Z6540,Z2680,Z2680⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3619,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1408,Z4716,Z1408,Z1408⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5451 u22 22),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2841,(R (R Z6855 u64 64) u94 94),Z2841,Z2841⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z3818,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R (R Z1517 u77 77) u94 94),(R (R Z4851 u8 8) u72 72),(R (R Z1517 u77 77) u94 94),(R (R Z1517 u77 77) u94 94)⟩,⟨(R u45 Z2299 45),Z5750,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2978,Z7708,Z2978,Z2978⟩⟩,⟨⟨Z1029,(R (R Z4008 u8 8) u72 72),Z1029,Z1029⟩,⟨Z1774,(R Z4956 u22 22),Z1774,Z1774⟩,⟨(R u49 Z2530 49),(R Z6184 u74 74),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1076,(R (R Z4030 u8 8) u72 72),Z1076,Z1076⟩,⟨Z1841,Z5008,Z1841,Z1841⟩,⟨(R u49 Z2590 49),Z6340,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z191,Z3498,Z191,Z191⟩,⟨(R Z1279 u26 26),Z4514,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2015,Z5290,Z2015,Z2015⟩,⟨Z2742,(R (R Z6597 u64 64) u94 94),Z2742,Z2742⟩⟩,⟨⟨Z565,Z3680,Z565,Z565⟩,⟨(R u90 Z1442 90),(R (R Z4774 u8 8) u72 72),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2216 43),Z5653,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2873,(R (R (R Z7264 u64 64) u74 74) u94 94),Z2873,Z2873⟩⟩,⟨⟨(R u87 Z968 87),Z3860,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1601,(R (R Z4873 u8 8) u72 72),Z1601,Z1601⟩,⟨(R u45 Z2335 45),Z5829,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u107 Z3028 107),(R Z7780 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3316,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1175 87),(R Z4064 u22 22),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1870,Z5049,Z1870,Z1870⟩,⟨Z2647,Z6404,Z2647,Z2647⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3551,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R (R u90 (R Z1356 u74 74) 90) u94 94),Z4580,(R (R u90 (R Z1356 u74 74) 90) u94 94),(R (R u90 (R Z1356 u74 74) 90) u94 94)⟩,⟨Z2050,Z5360,Z2050,Z2050⟩,⟨Z2772,Z6684,Z2772,Z2772⟩⟩,⟨⟨Z724,Z3737,Z724,Z724⟩,⟨Z1459,(R (R Z4793 u8 8) u72 72),Z1459,Z1459⟩,⟨(R u107 Z2236 107),Z5677,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2889,Z7507,Z2889,Z2889⟩⟩,⟨⟨Z995,Z3884,Z995,Z995⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z4892 u8 8) u72 72),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2491 49),Z5984,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3083,(R Z7807 u64 64),Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3352,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1191 87),Z4210,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1890,(R Z5219 u22 22),Z1890,Z1890⟩,⟨Z2668,Z6470,Z2668,Z2668⟩⟩,⟨⟨(R u87 Z345 87),Z3595,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1387,Z4644,Z1387,Z1387⟩,⟨Z2086,Z5392,Z2086,Z2086⟩,⟨(R u63 Z2792 63),(R Z6805 u64 64),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z3774,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1487,(R (R Z4838 u8 8) u72 72),Z1487,Z1487⟩,⟨(R u43 Z2252 43),Z5713,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2949,(R Z7654 u94 94),Z2949,Z2949⟩⟩,⟨⟨Z1017,(R (R Z3988 u8 8) u72 72),Z1017,Z1017⟩,⟨(R u113 (R u65 Z1720 65) 113),Z4934,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2516 113),Z6120,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3105,(R Z7851 u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z155,Z3434,Z155,Z155⟩,⟨(R (R Z1226 u8 8) u23 23),(R Z4332 u22 22),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨(R Z1966 u6 6),Z5262,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u49 Z2687 49),Z6548,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z512,Z3635,Z512,Z512⟩,⟨Z1412,(R (R (R Z4736 u8 8) u22 22) u72 72),Z1412,Z1412⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5458 u22 22),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2847,Z6863,Z2847,Z2847⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z3825,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R (R Z1542 u14 14) u26 26),(R (R Z4855 u8 8) u72 72),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u45 Z2308 45),Z5763,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2984,(R Z7736 u94 94),Z2984,Z2984⟩⟩,⟨⟨Z1033,(R (R Z4012 u8 8) u72 72),Z1033,Z1033⟩,⟨Z1779,(R Z4961 u22 22),Z1779,Z1779⟩,⟨(R u113 Z2550 113),(R Z6204 u74 74),(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3303,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1093,(R (R Z4034 u8 8) u72 72),Z1093,Z1093⟩,⟨Z1849,Z5018,Z1849,Z1849⟩,⟨(R u113 Z2604 113),Z6356,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3505,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1286 90),Z4534,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R Z2021 u47 47),Z5303,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2751,Z6608,Z2751,Z2751⟩⟩,⟨⟨(R Z587 u16 16),Z3708,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1446,(R (R Z4778 u8 8) u72 72),Z1446,Z1446⟩,⟨(R u43 Z2223 43),Z5659,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2877,Z7399,Z2877,Z2877⟩⟩,⟨⟨Z972,Z3866,Z972,Z972⟩,⟨(R u87 Z1612 87),(R (R Z4878 u8 8) u72 72),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5850,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u107 Z3045 107),(R Z7784 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3320,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1179 87),Z4092,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1877,Z5197,Z1877,Z1877⟩,⟨Z2652,Z6424,Z2652,Z2652⟩⟩,⟨⟨Z300,Z3559,Z300,Z300⟩,⟨Z1361,Z4597,Z1361,Z1361⟩,⟨Z2055,Z5367,Z2055,Z2055⟩,⟨Z2776,(R Z6708 u64 64),Z2776,Z2776⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z3758,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1468,(R (R Z4797 u8 8) u72 72),Z1468,Z1468⟩,⟨(R u107 Z2240 107),Z5693,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2893,(R (R Z7538 u64 64) u94 94),Z2893,Z2893⟩⟩,⟨⟨Z999,(R (R Z3895 u8 8) u72 72),Z999,Z999⟩,⟨(R u80 Z1659 80),(R (R Z4898 u8 8) u72 72),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u49 Z2497 49),Z6000,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3091,Z7818,Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3382,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u87 Z1195 87),Z4220,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1913,Z5249,Z1913,Z1913⟩,⟨Z2672,Z6484,Z2672,Z2672⟩⟩,⟨⟨(R u1 Z408 1),Z3602,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1394,Z4668,Z1394,Z1394⟩,⟨Z2096,Z5409,Z2096,Z2096⟩,⟨(R Z2810 u23 23),(R Z6828 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3799,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1492,(R (R Z4842 u8 8) u72 72),Z1492,Z1492⟩,⟨(R u107 Z2272 107),Z5723,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2960,(R Z7666 u64 64),Z2960,Z2960⟩⟩,⟨⟨Z1021,(R (R (R Z3992 u8 8) u22 22) u72 72),Z1021,Z1021⟩,⟨Z1745,Z4942,Z1745,Z1745⟩,⟨Z2522,Z6140,Z2522,Z2522⟩,(R u45 Z3115 45)⟩⟩,⟨⟨⟨Z165,Z3460,Z165,Z165⟩,⟨(R u87 Z1232 87),(R Z4350 u22 22),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u70 Z1976 70),Z5266,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u113 Z2708 113),Z6564,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u43 Z530 43),Z3652,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1420,(R (R Z4742 u8 8) u72 72),Z1420,Z1420⟩,⟨Z2174,(R Z5470 u22 22),Z2174,Z2174⟩,⟨Z2856,Z6870,Z2856,Z2856⟩⟩,⟨⟨(R u90 Z924 90),Z3835,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1573,(R (R Z4860 u8 8) u72 72),Z1573,Z1573⟩,⟨(R (R u45 Z2312 45) u47 47),Z5781,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z2989,(R Z7747 u64 64),Z2989,Z2989⟩⟩,⟨⟨Z1037,(R (R Z4016 u8 8) u72 72),Z1037,Z1037⟩,⟨Z1784,Z4991,Z1784,Z1784⟩,⟨(R u113 Z2554 113),(R (R Z6232 u64 64) u74 74),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3189⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3307,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u70 Z1127 70),(R (R Z4038 u8 8) u72 72),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1853,Z5031,Z1853,Z1853⟩,⟨(R u113 Z2614 113),Z6372,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3521,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1293,Z4553,Z1293,Z1293⟩,⟨Z2032,Z5308,Z2032,Z2032⟩,⟨(R Z2759 u22 22),Z6624,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u80 Z608 80),Z3716,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u90 Z1450 90),(R (R Z4782 u8 8) u72 72),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u107 Z2227 107),Z5664,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2881,(R Z7433 u64 64),Z2881,Z2881⟩⟩,⟨⟨Z982,Z3875,Z982,Z982⟩,⟨Z1626,(R (R Z4883 u8 8) u72 72),Z1626,Z1626⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z5864,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3072,(R (R Z7790 u64 64) u94 94),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3325,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u87 Z1183 87),Z4192,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1882,Z5203,Z1882,Z1882⟩,⟨Z2660,Z6440,Z2660,Z2660⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3575,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1368,Z4608,Z1368,Z1368⟩,⟨Z2063,Z5376,Z2063,Z2063⟩,⟨Z2781,Z6779,Z2781,Z2781⟩⟩,⟨⟨(R u80 Z758 80),Z3762,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1472,(R (R (R Z4804 u8 8) u22 22) u72 72),Z1472,Z1472⟩,⟨(R u43 Z2244 43),Z5699,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u113 Z2921 113),(R Z7601 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z1003,(R (R Z3974 u8 8) u72 72),Z1003,Z1003⟩,⟨(R u80 Z1670 80),(R Z4922 u22 22),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u113 Z2506 113),Z6012,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3097,(R Z7836 u64 64),Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3390,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1199 87),Z4236,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u109 Z1931 109),Z5253,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2676,Z6504,Z2676,Z2676⟩⟩,⟨⟨Z429,Z3615,Z429,Z429⟩,⟨Z1400,Z4696,Z1400,Z1400⟩,⟨(R Z2100 u72 72),(R Z5447 u22 22),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u87 Z2820 87),Z6842,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3813,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1510,(R (R Z4846 u8 8) u72 72),Z1510,Z1510⟩,⟨(R u107 Z2277 107),Z5743,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z2971 u26 26),(R Z7687 u64 64),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z1025,(R (R Z4004 u8 8) u72 72),Z1025,Z1025⟩,⟨Z1755,Z4947,Z1755,Z1755⟩,⟨(R u49 Z2526 49),Z6156,(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨Z176,Z3465,Z176,Z176⟩,⟨Z1240,(R Z4364 u22 22),Z1240,Z1240⟩,⟨(R u70 Z1988 70),Z5279,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u113 Z2718 113),(R Z6576 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3658,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1430,(R (R Z4746 u8 8) u72 72),Z1430,Z1430⟩,⟨Z2178,(R Z5494 u22 22),Z2178,Z2178⟩,⟨(R Z2864 u64 64),(R Z6883 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z932,Z3843,Z932,Z932⟩,⟨(R u63 Z1579 63),(R (R Z4864 u8 8) u72 72),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u109 Z2322 109),Z5794,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2993,(R Z7765 u64 64),Z2993,Z2993⟩⟩,⟨⟨Z1042,(R (R Z4021 u8 8) u72 72),Z1042,Z1042⟩,⟨(R u107 Z1815 107),Z4997,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2558 113),Z6308,(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R (R Z3208 u94 94) u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R u63 (R Z3232 u47 47) 63) u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 Z1070 87),(R (R Z4027 u8 8) u72 72),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1833,Z5003,Z1833,Z1833⟩,⟨(R u49 Z2579 49),Z6328,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z188 u72 72),Z3493,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1275 u26 26),Z4488,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2006,Z5287,Z2006,Z2006⟩,⟨Z2731,(R Z6588 u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u107 Z557 107),Z3674,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1435 u26 26),(R (R (R Z4769 u8 8) u22 22) u72 72),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2212 43),(R Z5501 u22 22),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2870,(R (R Z7248 u74 74) u94 94),Z2870,Z2870⟩⟩,⟨⟨Z960,Z3854,Z960,Z960⟩,⟨(R u63 Z1591 63),(R (R Z4870 u8 8) u72 72),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u45 Z2331 45),Z5809,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u43 Z3015 43),(R Z7774 u94 94),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3313 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u70 Z1137 70),(R (R Z4044 u8 8) u72 72),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1862,Z5044,Z1862,Z1862⟩,⟨Z2642,Z6392,Z2642,Z2642⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3546,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u90 Z1348 90),Z4568,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2047,Z5352,Z2047,Z2047⟩,⟨Z2768,(R Z6670 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R u45 Z634 45),Z3724,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u90 Z1455 90),(R (R Z4790 u8 8) u72 72),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2233 107),Z5670,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2886,(R Z7473 u64 64),Z2886,Z2886⟩⟩,⟨⟨Z992,Z3881,Z992,Z992⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z4889 u8 8) u72 72),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u80 Z2481 80),Z5972,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R Z3077 u64 64),(R (R Z7795 u64 64) u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3339,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1188 87),Z4207,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1887,(R Z5216 u22 22),Z1887,Z1887⟩,⟨Z2665,(R Z6460 u94 94),Z2665,Z2665⟩⟩,⟨⟨(R u87 Z342 87),Z3585,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1384,Z4632,Z1384,Z1384⟩,⟨Z2080,Z5386,Z2080,Z2080⟩,⟨Z2786,Z6794,Z2786,Z2786⟩⟩,⟨⟨(R u80 Z809 80),Z3769,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1481,(R (R (R Z4809 u8 8) u22 22) u72 72),Z1481,Z1481⟩,⟨(R u43 Z2249 43),Z5710,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2942,Z7646,Z2942,Z2942⟩⟩,⟨⟨Z1008,(R (R Z3984 u8 8) u72 72),Z1008,Z1008⟩,⟨(R u49 (R u1 Z1694 1) 49),Z4929,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2512 113),(R Z6028 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3102,(R Z7845 u64 64),Z3102,Z3102⟩⟩⟩,⟨⟨⟨Z139,Z3417,Z139,Z139⟩,⟨(R (R Z1223 u22 22) u23 23),Z4296,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z1960,Z5259,Z1960,Z1960⟩,⟨Z2681,Z6542,Z2681,Z2681⟩⟩,⟨⟨(R Z483 u26 26),Z3620,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1409,Z4724,Z1409,Z1409⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5452 u22 22),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2843,Z6856,Z2843,Z2843⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z3820,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1523,(R (R Z4852 u8 8) u72 72),Z1523,Z1523⟩,⟨(R u45 Z2300 45),Z5757,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u90 Z2979 90),(R Z7729 u64 64),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z1030,(R (R Z4009 u8 8) u72 72),Z1030,Z1030⟩,⟨Z1775,(R Z4957 u22 22),Z1775,Z1775⟩,⟨(R u49 Z2531 49),(R Z6188 u74 74),(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R Z3153 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 (R Z3237 u47 47) 63),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1077,(R (R Z4031 u8 8) u72 72),Z1077,Z1077⟩,⟨Z1843,Z5009,Z1843,Z1843⟩,⟨(R u49 Z2591 49),Z6344,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z192 u72 72),Z3500,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u90 Z1281 90),Z4516,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R Z2017 u47 47),Z5292,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2745,(R (R Z6598 u64 64) u94 94),Z2745,Z2745⟩⟩,⟨⟨Z567,Z3684,Z567,Z567⟩,⟨(R u90 Z1443 90),(R (R Z4775 u8 8) u72 72),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2217 43),Z5654,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2874,(R (R Z7277 u64 64) u74 74),Z2874,Z2874⟩⟩,⟨⟨(R u87 Z969 87),Z3861,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u87 Z1603 87),(R (R Z4874 u8 8) u72 72),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2337 45),Z5830,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u107 Z3033 107),(R (R Z7781 u64 64) u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨Z35,Z3317,Z35,Z35⟩,⟨(R u87 Z1176 87),Z4076,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1873,Z5052,Z1873,Z1873⟩,⟨Z2648,Z6412,Z2648,Z2648⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3553,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R (R u90 (R Z1358 u74 74) 90) u94 94),Z4584,(R (R u90 (R Z1358 u74 74) 90) u94 94),(R (R u90 (R Z1358 u74 74) 90) u94 94)⟩,⟨Z2051,Z5361,Z2051,Z2051⟩,⟨Z2773,(R Z6688 u64 64),Z2773,Z2773⟩⟩,⟨⟨Z738,Z3739,Z738,Z738⟩,⟨Z1464,(R (R Z4794 u8 8) u72 72),Z1464,Z1464⟩,⟨(R u107 Z2237 107),Z5678,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2890,(R Z7511 u64 64),Z2890,Z2890⟩⟩,⟨⟨Z996,Z3885,Z996,Z996⟩,⟨Z1656,(R (R Z4894 u8 8) u72 72),Z1656,Z1656⟩,⟨(R u49 Z2492 49),Z5988,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3085,(R Z7811 u64 64),Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3353,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1192 87),Z4211,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u45 Z1892 45),(R Z5220 u22 22),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2669,Z6472,Z2669,Z2669⟩⟩,⟨⟨(R u87 Z346 87),Z3598,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1388,Z4652,Z1388,Z1388⟩,⟨Z2087,Z5401,Z2087,Z2087⟩,⟨(R u63 Z2795 63),Z6812,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z3793,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1488,(R (R Z4839 u8 8) u72 72),Z1488,Z1488⟩,⟨(R u107 Z2269 107),Z5715,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2952,(R Z7656 u94 94),Z2952,Z2952⟩⟩,⟨⟨Z1018,(R (R (R Z3989 u8 8) u22 22) u72 72),Z1018,Z1018⟩,⟨(R u113 (R u65 Z1723 65) 113),Z4935,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2518 113),Z6124,(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R u63 (R u45 Z3108 45) 63)⟩⟩,⟨⟨⟨Z161,Z3436,Z161,Z161⟩,⟨(R u87 Z1228 87),(R Z4336 u22 22),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R Z1967 u6 6),Z5263,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u49 Z2688 49),Z6552,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u43 Z519 43),Z3637,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1413,(R (R Z4739 u8 8) u72 72),Z1413,Z1413⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5459 u22 22),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2850,Z6867,Z2850,Z2850⟩⟩,⟨⟨(R u90 Z920 90),Z3829,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R Z4856 u8 8) u72 72),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2309 45),Z5764,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u90 Z2985 90),(R Z7737 u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨Z1034,(R (R Z4013 u8 8) u72 72),Z1034,Z1034⟩,⟨Z1780,(R Z4962 u22 22),Z1780,Z1780⟩,⟨(R u113 Z2551 113),(R Z6208 u74 74),(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3304,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1122,(R (R Z4035 u8 8) u72 72),Z1122,Z1122⟩,⟨Z1850,Z5023,Z1850,Z1850⟩,⟨(R u113 Z2605 113),Z6360,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3506,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u90 Z1287 90),Z4536,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R Z2022 u47 47),Z5304,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2755,Z6612,Z2755,Z2755⟩⟩,⟨⟨(R Z588 u16 16),Z3710,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1447,(R (R Z4779 u8 8) u72 72),Z1447,Z1447⟩,⟨(R u43 Z2224 43),Z5660,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2878,Z7406,Z2878,Z2878⟩⟩,⟨⟨(R u87 Z979 87),Z3868,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u87 Z1615 87),(R (R Z4879 u8 8) u72 72),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2435,Z5854,Z2435,Z2435⟩,⟨(R Z3047 u127 127),(R (R Z7786 u64 64) u94 94),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3321,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1180 87),Z4100,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1879,Z5198,Z1879,Z1879⟩,⟨Z2653,Z6428,Z2653,Z2653⟩⟩,⟨⟨Z315,Z3560,Z315,Z315⟩,⟨Z1362,Z4599,Z1362,Z1362⟩,⟨Z2057,Z5368,Z2057,Z2057⟩,⟨Z2777,(R Z6712 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z3759,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1469,(R (R (R Z4801 u8 8) u22 22) u72 72),Z1469,Z1469⟩,⟨(R u107 Z2241 107),Z5695,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u49 Z2898 49),Z7584,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z1000,Z3898,Z1000,Z1000⟩,⟨Z1660,(R (R Z4899 u8 8) u72 72),Z1660,Z1660⟩,⟨(R u49 Z2499 49),Z6005,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3093,(R Z7822 u64 64),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3384,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1196 87),Z4228,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u109 Z1918 109),Z5250,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2673,Z6488,Z2673,Z2673⟩⟩,⟨⟨(R u1 Z411 1),Z3604,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1395,Z4676,Z1395,Z1395⟩,⟨(R Z2097 u72 72),Z5410,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2816,Z6833,Z2816,Z2816⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3800,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1503,(R (R Z4843 u8 8) u72 72),Z1503,Z1503⟩,⟨(R u107 Z2273 107),Z5727,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2963,(R Z7672 u64 64),Z2963,Z2963⟩⟩,⟨⟨Z1022,(R (R Z4001 u8 8) u72 72),Z1022,Z1022⟩,⟨Z1748,Z4943,Z1748,Z1748⟩,⟨(R u49 Z2523 49),Z6144,(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3462,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u87 Z1234 87),(R Z4352 u22 22),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u70 Z1979 70),Z5272,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u113 Z2712 113),(R Z6568 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3653,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1421,(R (R Z4743 u8 8) u72 72),Z1421,Z1421⟩,⟨Z2175,(R Z5477 u22 22),Z2175,Z2175⟩,⟨Z2859,Z6871,Z2859,Z2859⟩⟩,⟨⟨(R u90 Z926 90),Z3837,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1575,(R (R Z4861 u8 8) u72 72),Z1575,Z1575⟩,⟨(R u109 Z2318 109),Z5783,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u90 Z2990 90),Z7748,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z1038,(R (R Z4018 u8 8) u72 72),Z1038,Z1038⟩,⟨(R u43 Z1789 43),Z4992,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2555 113),Z6296,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3308,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1128,(R (R Z4039 u8 8) u72 72),Z1128,Z1128⟩,⟨Z1856,Z5032,Z1856,Z1856⟩,⟨(R u113 Z2616 113),Z6376,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3522,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1306,Z4554,Z1306,Z1306⟩,⟨Z2038,Z5310,Z2038,Z2038⟩,⟨(R Z2760 u22 22),(R Z6626 u64 64),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨Z611,Z3718,Z611,Z611⟩,⟨(R u90 Z1451 90),(R (R (R Z4784 u8 8) u22 22) u72 72),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2228 107),Z5666,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2882,(R Z7453 u94 94),Z2882,Z2882⟩⟩,⟨⟨Z986,Z3876,Z986,Z986⟩,⟨Z1627,(R (R Z4884 u8 8) u72 72),Z1627,Z1627⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z5866,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨(R Z3073 u64 64),(R Z7791 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3326,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1184 87),(R Z4193 u22 22),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1883,Z5204,Z1883,Z1883⟩,⟨Z2661,Z6444,Z2661,Z2661⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z3578,(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨Z1369,Z4612,Z1369,Z1369⟩,⟨Z2066,Z5378,Z2066,Z2066⟩,⟨Z2782,Z6781,Z2782,Z2782⟩⟩,⟨⟨(R Z776 u77 77),Z3763,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1474,(R (R (R Z4805 u8 8) u22 22) u72 72),Z1474,Z1474⟩,⟨(R u43 Z2245 43),Z5700,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u113 Z2924 113),(R Z7603 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z1004,(R (R Z3975 u8 8) u72 72),Z1004,Z1004⟩,⟨(R u80 Z1671 80),Z4925,(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u113 Z2507 113),Z6016,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3098,(R Z7839 u64 64),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3405,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1200 87),Z4240,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1939,Z5254,Z1939,Z1939⟩,⟨Z2677,Z6516,Z2677,Z2677⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z3616,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨Z1401,Z4700,Z1401,Z1401⟩,⟨(R Z2101 u72 72),(R Z5448 u22 22),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u87 Z2823 87),(R Z6847 u64 64),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3814,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1513 u77 77) u94 94),(R (R Z4847 u8 8) u72 72),(R (R Z1513 u77 77) u94 94),(R (R Z1513 u77 77) u94 94)⟩,⟨(R u107 Z2278 107),Z5744,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z2972 u26 26),(R Z7688 u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z1026,(R (R Z4005 u8 8) u72 72),Z1026,Z1026⟩,⟨Z1756,Z4949,Z1756,Z1756⟩,⟨(R u49 Z2527 49),Z6160,(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨Z177,Z3467,Z177,Z177⟩,⟨Z1242,Z4473,Z1242,Z1242⟩,⟨(R Z1990 u110 110),Z5280,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u113 Z2719 113),(R Z6578 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3660,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1431,(R (R Z4747 u8 8) u72 72),Z1431,Z1431⟩,⟨(R Z2202 u110 110),(R Z5496 u22 22),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R Z2866 u64 64),(R Z7128 u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z936,Z3845,Z936,Z936⟩,⟨(R u63 Z1582 63),(R (R Z4865 u8 8) u72 72),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u109 Z2323 109),Z5796,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2999,(R Z7767 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R (R Z1063 u22 22) u23 23),(R (R Z4023 u8 8) u72 72),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R u107 Z1818 107),Z4998,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2575,Z6312,Z2575,Z2575⟩,(R (R Z3209 u94 94) u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R u63 (R Z3234 u47 47) 63) u64 64),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z1071 87),(R (R Z4028 u8 8) u72 72),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1837,Z5004,Z1837,Z1837⟩,⟨(R u49 Z2587 49),Z6332,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3495,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1276 u26 26),Z4492,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2009,Z5288,Z2009,Z2009⟩,⟨Z2734,(R Z6592 u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u107 Z558 107),Z3675,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u90 Z1440 90),(R (R Z4772 u8 8) u72 72),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2213 43),(R Z5503 u22 22),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2871,(R (R Z7257 u74 74) u94 94),Z2871,Z2871⟩⟩,⟨⟨(R Z962 u23 23),Z3858,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1599,(R (R Z4871 u8 8) u72 72),Z1599,Z1599⟩,⟨(R u45 Z2332 45),Z5812,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u63 (R u43 Z3016 43) 63),(R (R Z7775 u64 64) u94 94),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3314 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u70 Z1140 70),Z4056,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1863,Z5047,Z1863,Z1863⟩,⟨Z2645,Z6396,Z2645,Z2645⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3547,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R (R u90 (R Z1354 u74 74) 90) u94 94),Z4572,(R (R u90 (R Z1354 u74 74) 90) u94 94),(R (R u90 (R Z1354 u74 74) 90) u94 94)⟩,⟨Z2048,Z5353,Z2048,Z2048⟩,⟨Z2769,Z6676,Z2769,Z2769⟩⟩,⟨⟨(R u45 Z637 45),Z3733,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1457,(R (R Z4791 u8 8) u72 72),Z1457,Z1457⟩,⟨(R u107 Z2234 107),Z5674,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2887,(R Z7485 u64 64),Z2887,Z2887⟩⟩,⟨⟨Z993,Z3882,Z993,Z993⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z4890 u8 8) u72 72),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R Z2482 u110 110),Z5976,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨(R Z3078 u64 64),(R (R Z7796 u64 64) u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3341,Z88,Z88⟩,⟨(R u87 Z1189 87),Z4208,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1888,(R Z5217 u22 22),Z1888,Z1888⟩,⟨Z2666,Z6464,Z2666,Z2666⟩⟩,⟨⟨(R u87 Z343 87),Z3589,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1385,Z4636,Z1385,Z1385⟩,⟨Z2081,Z5387,Z2081,Z2081⟩,⟨Z2787,Z6800,Z2787,Z2787⟩⟩,⟨⟨(R u80 Z810 80),Z3771,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1483,(R (R (R Z4810 u8 8) u22 22) u72 72),Z1483,Z1483⟩,⟨(R u43 Z2250 43),Z5711,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2946,(R Z7651 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z1009,(R (R Z3986 u8 8) u72 72),Z1009,Z1009⟩,⟨(R u49 (R u1 Z1697 1) 49),Z4931,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2513 113),Z6112,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3103,(R Z7847 u64 64),Z3103,Z3103⟩⟩⟩,⟨⟨⟨Z141,Z3418,Z141,Z141⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),Z4300,(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,⟨Z1964,Z5260,Z1964,Z1964⟩,⟨(R u49 Z2682 49),Z6544,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3632,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1410,(R (R Z4734 u8 8) u72 72),Z1410,Z1410⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5454 u22 22),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2844,Z6857,Z2844,Z2844⟩⟩,⟨⟨(R Z906 u22 22),Z3821,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R Z4853 u8 8) u72 72),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2301 45),Z5759,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u90 Z2982 90),(R Z7733 u94 94),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z1031,(R (R Z4010 u8 8) u72 72),Z1031,Z1031⟩,⟨Z1777,(R Z4959 u22 22),Z1777,Z1777⟩,⟨(R u49 Z2532 49),(R Z6196 u74 74),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3301,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u87 Z1082 87),(R (R Z4032 u8 8) u72 72),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1844,Z5010,Z1844,Z1844⟩,⟨(R u113 Z2602 113),(R Z6348 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3501,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u90 Z1283 90),Z4518,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R Z2018 u47 47),Z5298,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2746,(R (R Z6600 u64 64) u94 94),Z2746,Z2746⟩⟩,⟨⟨Z568,Z3688,Z568,Z568⟩,⟨Z1444,(R (R Z4776 u8 8) u72 72),Z1444,Z1444⟩,⟨(R u43 Z2218 43),Z5656,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2875,(R (R Z7289 u64 64) u74 74),Z2875,Z2875⟩⟩,⟨⟨Z970,Z3863,Z970,Z970⟩,⟨(R u87 Z1609 87),(R (R Z4876 u8 8) u72 72),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5832,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u107 Z3035 107),(R Z7782 u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3318,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1177 87),Z4084,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1875,Z5054,Z1875,Z1875⟩,⟨Z2650,(R Z6416 u94 94),Z2650,Z2650⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3555,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R (R u90 (R Z1359 u74 74) 90) u94 94),Z4592,(R (R u90 (R Z1359 u74 74) 90) u94 94),(R (R u90 (R Z1359 u74 74) 90) u94 94)⟩,⟨Z2052,Z5363,Z2052,Z2052⟩,⟨Z2774,Z6692,Z2774,Z2774⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z3741,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1466,(R (R Z4795 u8 8) u72 72),Z1466,Z1466⟩,⟨(R u107 Z2238 107),Z5682,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2891,(R Z7522 u94 94),Z2891,Z2891⟩⟩,⟨⟨Z997,Z3886,Z997,Z997⟩,⟨(R u80 Z1657 80),(R (R Z4895 u8 8) u72 72),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u49 Z2495 49),Z5992,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3087,(R Z7814 u64 64),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3357,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u87 Z1193 87),Z4212,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u45 Z1898 45),Z5247,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2670,Z6476,Z2670,Z2670⟩⟩,⟨⟨(R Z348 u72 72),Z3599,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1391,Z4656,Z1391,Z1391⟩,⟨Z2089,Z5403,Z2089,Z2089⟩,⟨(R u63 Z2801 63),Z6823,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z3794,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨Z1489,(R (R Z4840 u8 8) u72 72),Z1489,Z1489⟩,⟨(R u107 Z2270 107),Z5719,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2957,(R Z7658 u94 94),Z2957,Z2957⟩⟩,⟨⟨Z1019,(R (R (R Z3990 u8 8) u22 22) u72 72),Z1019,Z1019⟩,⟨Z1731,Z4940,Z1731,Z1731⟩,⟨(R u113 Z2520 113),Z6132,(R u113 Z2520 113),(R u113 Z2520 113)⟩,(R u45 Z3111 45)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3437,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u87 Z1229 87),(R Z4340 u22 22),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R Z1968 u6 6),Z5264,(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨(R u49 Z2694 49),Z6556,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u43 Z522 43),Z3639,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1418,(R (R Z4740 u8 8) u72 72),Z1418,Z1418⟩,⟨Z2155,(R Z5460 u22 22),Z2155,Z2155⟩,⟨Z2852,(R Z6868 u64 64),Z2852,Z2852⟩⟩,⟨⟨Z922,Z3830,Z922,Z922⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R Z4857 u8 8) u72 72),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2310 45),Z5766,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u90 Z2987 90),(R Z7738 u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z1035,(R (R Z4014 u8 8) u72 72),Z1035,Z1035⟩,⟨Z1781,(R Z4963 u22 22),Z1781,Z1781⟩,⟨(R u113 Z2552 113),(R Z6216 u74 74),(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3305,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u70 Z1124 70),(R (R Z4036 u8 8) u72 72),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1851,Z5024,Z1851,Z1851⟩,⟨(R u113 Z2612 113),Z6364,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3517,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u90 Z1290 90),Z4544,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2025,Z5305,Z2025,Z2025⟩,⟨(R Z2756 u22 22),Z6616,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R Z590 u16 16),Z3712,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1448,(R (R Z4780 u8 8) u72 72),Z1448,Z1448⟩,⟨(R (R u43 Z2225 43) u47 47),Z5661,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z2879,(R Z7410 u64 64),Z2879,Z2879⟩⟩,⟨⟨(R u87 Z980 87),Z3873,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R Z1621 u127 127),(R (R Z4880 u8 8) u72 72),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R (R Z2456 u47 47) u64 64),Z5857,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3052,(R Z7787 u94 94),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3322,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1181 87),Z4104,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1880,Z5199,Z1880,Z1880⟩,⟨Z2654,Z6432,Z2654,Z2654⟩⟩,⟨⟨Z318,Z3572,Z318,Z318⟩,⟨Z1365,Z4600,Z1365,Z1365⟩,⟨Z2060,Z5369,Z2060,Z2060⟩,⟨Z2778,Z6742,Z2778,Z2778⟩⟩,⟨⟨(R Z750 u47 47),Z3760,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1470,(R (R (R Z4802 u8 8) u22 22) u72 72),Z1470,Z1470⟩,⟨Z2242,Z5696,Z2242,Z2242⟩,⟨(R u49 Z2902 49),(R Z7588 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z1001,Z3906,Z1001,Z1001⟩,⟨(R u80 Z1661 80),(R (R Z4901 u8 8) u72 72),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u49 Z2500 49),Z6006,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3095,(R Z7826 u64 64),Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3385,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1197 87),Z4232,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u109 Z1924 109),Z5251,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2674,(R Z6492 u64 64),Z2674,Z2674⟩⟩,⟨⟨(R u1 Z414 1),Z3613,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1397,Z4680,Z1397,Z1397⟩,⟨(R Z2098 u72 72),Z5415,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u87 Z2817 87),(R Z6839 u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3810,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1505,(R (R Z4844 u8 8) u72 72),Z1505,Z1505⟩,⟨(R u107 Z2274 107),Z5730,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z2968 u26 26),Z7676,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z1023,(R (R Z4002 u8 8) u72 72),Z1023,Z1023⟩,⟨Z1749,Z4944,Z1749,Z1749⟩,⟨(R u49 Z2524 49),Z6148,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3463,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u87 Z1236 87),(R Z4355 u22 22),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u70 Z1982 70),Z5273,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u113 Z2713 113),(R Z6572 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3654,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1422,(R (R Z4744 u8 8) u72 72),Z1422,Z1422⟩,⟨Z2176,(R Z5483 u22 22),Z2176,Z2176⟩,⟨(R Z2861 u64 64),Z6872,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u90 Z927 90),Z3840,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u63 Z1576 63),(R (R Z4862 u8 8) u72 72),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u109 Z2319 109),Z5784,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u90 Z2991 90),(R Z7753 u64 64),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z1040,(R (R Z4019 u8 8) u72 72),Z1040,Z1040⟩,⟨(R u43 Z1793 43),Z4993,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2556 113),Z6300,(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3310,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u70 Z1131 70),(R (R Z4040 u8 8) u72 72),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1858,Z5034,Z1858,Z1858⟩,⟨(R u113 Z2617 113),Z6380,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3524,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u90 Z1335 90),Z4555,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2043,(R Z5317 u22 22),Z2043,Z2043⟩,⟨Z2762,(R Z6628 u64 64),Z2762,Z2762⟩⟩,⟨⟨(R Z615 u74 74),Z3719,(R Z615 u74 74),(R Z615 u74 74)⟩,⟨(R u90 Z1452 90),(R (R Z4787 u8 8) u72 72),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2229 107),Z5667,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2883,(R Z7457 u94 94),Z2883,Z2883⟩⟩,⟨⟨Z989,Z3878,Z989,Z989⟩,⟨Z1630,(R (R Z4885 u8 8) u72 72),Z1630,Z1630⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z5906,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨(R Z3074 u64 64),(R Z7792 u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3327,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1185 87),(R Z4195 u22 22),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1884,Z5206,Z1884,Z1884⟩,⟨Z2662,(R Z6448 u64 64),Z2662,Z2662⟩⟩,⟨⟨(R Z326 u23 23),Z3579,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1371,Z4616,Z1371,Z1371⟩,⟨Z2076,Z5379,Z2076,Z2076⟩,⟨Z2783,Z6787,Z2783,Z2783⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z3764,(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1475,(R (R (R Z4806 u8 8) u22 22) u72 72),Z1475,Z1475⟩,⟨(R u43 Z2246 43),Z5705,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u113 Z2928 113),(R (R Z7604 u64 64) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z1005,(R (R Z3976 u8 8) u72 72),Z1005,Z1005⟩,⟨(R Z1673 u94 94),Z4926,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2508 113),Z6020,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3099,(R Z7841 u64 64),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3412,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1201,Z4244,Z1201,Z1201⟩,⟨Z1943,Z5255,Z1943,Z1943⟩,⟨Z2678,Z6524,Z2678,Z2678⟩⟩,⟨⟨Z463,Z3617,Z463,Z463⟩,⟨Z1404,Z4704,Z1404,Z1404⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5449 u22 22),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2834 u127 127),(R Z6850 u94 94),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3816,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1515 u77 77) u94 94),(R (R Z4849 u8 8) u72 72),(R (R Z1515 u77 77) u94 94),(R (R Z1515 u77 77) u94 94)⟩,⟨Z2294,Z5745,Z2294,Z2294⟩,⟨Z2973,(R Z7701 u94 94),Z2973,Z2973⟩⟩,⟨⟨Z1027,(R (R Z4006 u8 8) u72 72),Z1027,Z1027⟩,⟨Z1768,(R Z4954 u22 22),Z1768,Z1768⟩,⟨(R u49 Z2528 49),(R Z6168 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R u109 Z3141 109)⟩⟩,⟨⟨⟨Z181,Z3488,Z181,Z181⟩,⟨Z1245,Z4474,Z1245,Z1245⟩,⟨Z1996,Z5281,Z1996,Z1996⟩,⟨(R u113 Z2720 113),(R Z6580 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3665,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1432,(R (R Z4748 u8 8) u72 72),Z1432,Z1432⟩,⟨(R (R Z2203 u74 74) u110 110),(R Z5497 u22 22),(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨Z2867,(R Z7141 u94 94),Z2867,Z2867⟩⟩,⟨⟨(R Z957 u23 23),Z3847,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1584,(R (R Z4866 u8 8) u72 72),Z1584,Z1584⟩,⟨(R u109 Z2325 109),Z5802,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u63 (R u43 Z3005 43) 63),(R Z7770 u94 94),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R (R Z1064 u22 22) u23 23),(R (R Z4024 u8 8) u72 72),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R u107 Z1819 107),Z4999,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2576 49),(R Z6316 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R (R Z3210 u94 94) u110 110)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38846 ok38846)
