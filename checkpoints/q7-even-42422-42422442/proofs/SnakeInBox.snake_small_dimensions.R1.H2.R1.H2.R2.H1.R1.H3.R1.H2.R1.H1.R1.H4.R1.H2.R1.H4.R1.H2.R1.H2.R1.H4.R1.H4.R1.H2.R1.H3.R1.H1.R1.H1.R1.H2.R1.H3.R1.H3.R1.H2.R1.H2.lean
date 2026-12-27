import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s34870 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195139) (lf 7010402333927667777544) (lf 57349)) (node (lf 10671579275) (lf 12885426211) (lf 10671579275) (lf 10671579275)) (node (lf 4362543153) (lf 1008905279020367900) (lf 4362543153) (lf 4362543153)) (node (lf 2056403) (lf 9298113876334496874550) (lf 2056403) (lf 2056403))) (node (node (lf 79791760533807327459983364) (lf 3178813) (lf 792721504877281294) (lf 79791760533807327459983364)) (node (lf 7046750245) (lf 1080971125838446656) (lf 7046750245) (lf 7046750245)) (node (lf 128107132035269) (lf 9297969747952281223198) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852597349) (lf 1008919574685155406) (lf 7852597349) (lf 7852597349))) (node (node (lf 113810124955787) (lf 3375473) (lf 1098982773421408318) (lf 113810124955787)) (node (lf 102816485367955) (lf 9297978747454954586128) (lf 102816485367955) (lf 102816485367955)) (node (lf 8781650092016033906830) (lf 109962706534472) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135039063198040268) (lf 122605076414478) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 83417800140907063963435012) (lf 548892) (lf 8781695121958818873412) (lf 83417800140907063963435012)) (node (lf 3825639449) (lf 8855247886883911794712) (lf 3825639449) (lf 3825639449)) (node (lf 9002984002601856041108) (lf 138552693194836) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443662517) (lf 1071979318001647654) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1204363) (lf 3162383) (lf 7674584199774221926408) (lf 1204363)) (node (lf 88521357582479) (lf 16107044899) (lf 88521357582479) (lf 88521357582479)) (node (lf 46734143692805) (lf 1135009369000722460) (lf 46734143692805) (lf 46734143692805)) (node (lf 8389369885) (lf 8855355991966666555450) (lf 8389369885) (lf 8389369885))) (node (node (lf 2885787659) (lf 3227973) (lf 1071944682177413140) (lf 2885787659)) (node (lf 7046897673) (lf 112163273293900) (lf 7046897673) (lf 7046897673)) (node (lf 7181295691) (lf 7600923336363444011038) (lf 7181295691) (lf 7181295691)) (node (lf 1892455) (lf 950349690455752712) (lf 1892455) (lf 1892455))) (node (node (lf 44531361882121) (lf 3375485) (lf 936838887815708708) (lf 44531361882121)) (node (lf 7852171315) (lf 900803493189877784) (lf 7852171315) (lf 7852171315)) (node (lf 53331750395921) (lf 138550545711156) (lf 53331750395921) (lf 53331750395921)) (node (lf 1080995317913796814) (lf 1044957719029415956) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1237015) (lf 131954482479132) (lf 1237015) (lf 1237015)) (node (lf 138001528610987) (lf 7527136356769936703512) (lf 138001528610987) (lf 138001528610987)) (node (lf 1777815) (lf 7527109350565335220276) (lf 1777815) (lf 1777815)) (node (lf 2023667) (lf 950367285326413872) (lf 2023667) (lf 2023667)))) (node (node (node (lf 9463472261) (lf 3424537) (lf 801715504221143048) (lf 9463472261)) (node (lf 864779649745617040) (lf 1080962877555081268) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 8412670170696942895236) (lf 1135020364117164060) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1843297) (lf 7600959383852160712768) (lf 1843297) (lf 1843297))) (node (node (lf 42333143932939) (lf 3408207) (lf 936838893184614436) (lf 42333143932939)) (node (lf 11879686315) (lf 5829855753602429288464) (lf 11879686315) (lf 11879686315)) (node (lf 12248998395249496195084) (lf 1134993975972691998) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16175145191) (lf 936823495659749384) (lf 16175145191) (lf 16175145191))) (node (node (lf 88520417976457) (lf 9663963152) (lf 8560226090190170095654) (lf 88520417976457)) (node (lf 1098977826827436180) (lf 8264852997332330070040) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 132505178579145) (lf 116560715481146) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194321) (lf 127558315409512) (lf 16175194321) (lf 16175194321))) (node (node (lf 10671546503) (lf 1008913529518686238) (lf 10671546503) (lf 10671546503)) (node (lf 8389140509) (lf 1080947481909264408) (lf 8389140509) (lf 8389140509)) (node (lf 6510288921) (lf 8265060178308352278580) (lf 6510288921) (lf 6510288921)) (node (lf 8523833451) (lf 122608297689144) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 10134560903) (lf 3326245) (lf 6493893502061884063756) (lf 10134560903)) (node (lf 125906229502117) (lf 1080966172667043898) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874309) (lf 102265185058846) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925349) (lf 8265060189303468556360) (lf 1925349) (lf 1925349))) (node (node (lf 918828891447050372) (lf 3440987) (lf 855780696961564720) (lf 918828891447050372)) (node (lf 132504104607917) (lf 100065222246416) (lf 132504104607917) (lf 132504104607917)) (node (lf 61028331806735) (lf 918833291573428276) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943819) (lf 950363984375562252) (lf 16040943819) (lf 16040943819))) (node (node (lf 3422724115) (lf 13087473688) (lf 8781532981377116962864) (lf 3422724115)) (node (lf 105015642841255) (lf 102264782405656) (lf 105015642841255) (lf 105015642841255)) (node (lf 1745107) (lf 123158724870216) (lf 1745107) (lf 1745107)) (node (lf 8255348851) (lf 1004417077119418404) (lf 8255348851) (lf 8255348851))) (node (node (lf 119307817394325) (lf 131952939393136) (lf 119307817394325) (lf 119307817394325)) (node (lf 69823216705567) (lf 131952938975260) (lf 69823216705567) (lf 69823216705567)) (node (lf 680011) (lf 7379535399074901999670) (lf 680011) (lf 680011)) (node (lf 14093884496544902529118) (lf 1098994320306765886) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 155659) (lf 3293443) (lf 666607515399782408) (lf 155659)) (node (lf 837756402512576650) (lf 13423108168) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953575585) (lf 900819985864507420) (lf 12953575585) (lf 12953575585)) (node (lf 2056347) (lf 1135007170112225334) (lf 2056347) (lf 2056347))) (node (node (lf 84122371432581) (lf 3326269) (lf 8781442890692871716878) (lf 84122371432581)) (node (lf 3825524745) (lf 918844288233209928) (lf 3825524745) (lf 3825524745)) (node (lf 128107668971721) (lf 8264961087021922041886) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852564517) (lf 9298240000213807661152) (lf 7852564517) (lf 7852564517))) (node (node (lf 927820697673220230) (lf 3482023) (lf 1098992669026058320) (lf 927820697673220230)) (node (lf 133603213631667) (lf 7379562399781945344016) (lf 133603213631667) (lf 133603213631667)) (node (lf 62127843434573) (lf 123156846067808) (lf 62127843434573) (lf 62127843434573)) (node (lf 1135039062795190444) (lf 116009215361044) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 117108257235091) (lf 107214597963804) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228341811) (lf 8264961083723387158552) (lf 4228341811) (lf 4228341811)) (node (lf 729111) (lf 15033417824) (lf 729111) (lf 729111)) (node (lf 16980549845) (lf 116009885696042) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1597587) (lf 3326223) (lf 747672308692598792) (lf 1597587)) (node (lf 8191210140627843104910) (lf 16912449571) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 97926681115941660810297348) (lf 1008911876090232860) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14832804045) (lf 9298086856935755857978) (lf 14832804045) (lf 14832804045))) (node (node (lf 9597722763) (lf 3293511) (lf 9002749779680795328532) (lf 9597722763)) (node (lf 1342130965958639626) (lf 116561319805012) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 15772262603) (lf 8265042151815214858270) (lf 15772262603) (lf 15772262603)) (node (lf 7449927719) (lf 950352988990685192) (lf 7449927719) (lf 7449927719))) (node (node (lf 10035389090457605750796) (lf 3359103) (lf 8781505953182282924068) (lf 10035389090457605750796)) (node (lf 7852204085) (lf 1008889885857382424) (lf 7852204085) (lf 7852204085)) (node (lf 62127843385361) (lf 109963377180726) (lf 62127843385361) (lf 62127843385361)) (node (lf 1974385) (lf 116009618112550) (lf 1974385) (lf 1974385))) (node (node (lf 3691192343) (lf 107213927727134) (lf 3691192343) (lf 3691192343)) (node (lf 1126004372998078634) (lf 8265042148516679974936) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1827015) (lf 837768495193604148) (lf 1827015) (lf 1827015)) (node (lf 16577781943) (lf 1071972721602969648) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10000375941) (lf 3391773) (lf 882780298319167496) (lf 10000375941)) (node (lf 1008911880453030032) (lf 900819991971561526) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 4899528711) (lf 116556688949276) (lf 4899528711) (lf 4899528711)) (node (lf 1585320401457348688) (lf 8265060184905422045248) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9887580933094851559428) (lf 3375445) (lf 792724804620124198) (lf 9887580933094851559428)) (node (lf 97318390243469) (lf 94567663894544) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980293) (lf 12886310976) (lf 13758980293) (lf 13758980293)) (node (lf 16175145161) (lf 1071972718918615048) (lf 16175145161) (lf 16175145161))) (node (node (lf 114910844559501) (lf 878307490117713936) (lf 801737494453698608) (lf 114910844559501)) (node (lf 31339772796967) (lf 11543969816) (lf 31339772796967) (lf 31339772796967)) (node (lf 132506252353737) (lf 12483280954) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192074417) (lf 134154579869812) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1253401) (lf 1134993975838007326) (lf 1253401) (lf 1253401)) (node (lf 11658900736126495391772) (lf 864777994168942620) (lf 11658900736126495391772) (lf 11658900736126495391772)) (node (lf 1777877) (lf 8855364995867386429492) (lf 1777877) (lf 1777877)) (node (lf 16980599027) (lf 127558314950712) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 11208351879) (lf 3260715) (lf 792721504743063564) (lf 11208351879)) (node (lf 1026919682161262724) (lf 1135014320964337722) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99135754527527676485877828) (lf 113260301500446) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925351) (lf 8855446071655795523656) (lf 1925351) (lf 1925351))) (node (node (lf 43432789811215) (lf 3408225) (lf 1071953479075741744) (lf 43432789811215)) (node (lf 131954281685164) (lf 116557896908816) (lf 131954281685164) (lf 131954281685164)) (node (lf 100949364644900102929465414) (lf 98967590256692) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980467917) (lf 1044951121422778380) (lf 16980467917) (lf 16980467917))) (node (node (lf 10134659219) (lf 837759151089598488) (lf 8781695110963702595632) (lf 10134659219)) (node (lf 855784546461073558) (lf 113259898847256) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1744981) (lf 113263388508236) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 950352991003951142) (lf 16577880243) (lf 16577880243))) (node (node (lf 7969714099905612644488) (lf 12080021539) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106115691405495) (lf 12885426204) (lf 106115691405495) (lf 106115691405495)) (node (lf 614427) (lf 837769594705231926) (lf 614427) (lf 614427)) (node (lf 115457101795695841518534718) (lf 1071972723750453328) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 747685508200841224) (lf 1138821)) (node (lf 1302559) (lf 13691805772) (lf 1302559) (lf 1302559)) (node (lf 565315) (lf 1008906378532012060) (lf 565315) (lf 565315)) (node (lf 6510321741) (lf 9298023806540972556346) (lf 6510321741) (lf 6510321741))) (node (node (lf 684626317392527492) (lf 3375425) (lf 738678309751390228) (lf 684626317392527492)) (node (lf 3288637449) (lf 1135017068199903304) (lf 3288637449) (lf 3288637449)) (node (lf 7969930299079227113608) (lf 7527109338470707314718) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241477) (lf 116007604314120) (lf 15638241477) (lf 15638241477))) (node (node (lf 1187857) (lf 3228021) (lf 8560036937906308562980) (lf 1187857)) (node (lf 8929043885775664726162) (lf 864770301748576272) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535523123217) (lf 102266661453876) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856897103) (lf 1004399483859370004) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 117110136316053) (lf 107215269134364) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959775259) (lf 7379535382582227583000) (lf 3959775259) (lf 3959775259)) (node (lf 974919) (lf 6863008549512073887796) (lf 974919) (lf 974919)) (node (lf 16443416757) (lf 1044957720505810986) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1409359877) (lf 3490065) (lf 765686707202113544) (lf 1409359877)) (node (lf 106113677910169) (lf 1597566) (lf 106113677910169) (lf 106113677910169)) (node (lf 112713432342661) (lf 1135017065582231580) (lf 112713432342661) (lf 112713432342661)) (node (lf 1826911) (lf 954865384040333370) (lf 1826911) (lf 1826911))) (node (node (lf 10403045515) (lf 3539273) (lf 1098959680723943444) (lf 10403045515)) (node (lf 129205167022219) (lf 1135039055815114787) (lf 129205167022219) (lf 129205167022219)) (node (lf 15772246155) (lf 9298086841542593069086) (lf 15772246155) (lf 15772246155)) (node (lf 15638257863) (lf 950357387037261832) (lf 15638257863) (lf 15638257863))) (node (node (lf 88520417992845) (lf 3473791) (lf 7674638259462424887334) (lf 88520417992845)) (node (lf 7852171285) (lf 774706007527112728) (lf 7852171285) (lf 7852171285)) (node (lf 132505178595533) (lf 123157516910646) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129454063665) (lf 116010423418930) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3691241495) (lf 819744752982736926) (lf 3691241495) (lf 3691241495)) (node (lf 4362559541) (lf 9298077831044803428376) (lf 4362559541) (lf 4362559541)) (node (lf 1630359) (lf 7822284277342989189172) (lf 1630359) (lf 1630359)) (node (lf 2007273) (lf 122607492333618) (lf 2007273) (lf 2007273)))) (node (node (node (lf 13221666949) (lf 3440927) (lf 1098953083654176776) (lf 13221666949)) (node (lf 417827) (lf 954870335600754742) (lf 417827) (lf 417827)) (node (lf 13490512007) (lf 131949851967516) (lf 13490512007) (lf 13490512007)) (node (lf 8302034753247350751392) (lf 927847084810944576) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 9887797112474236461060) (lf 3490133) (lf 1071947981517602854) (lf 9887797112474236461060)) (node (lf 792728653582860428) (lf 1134986279256293392) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724033677) (lf 15033794656) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449960523) (lf 116009215295500) (lf 7449960523) (lf 7449960523))) (node (node (lf 114910844690577) (lf 1134986279256612880) (lf 855780690384846896) (lf 114910844690577)) (node (lf 65425170178103) (lf 900814493675225112) (lf 65425170178103) (lf 65425170178103)) (node (lf 8855446076609906966728) (lf 116561118134336) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16175145169) (lf 1004396186398179364) (lf 16175145169) (lf 16175145169))) (node (node (lf 10330573028832560988180) (lf 1409187) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35738356244535) (lf 1008893184392282140) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101272217) (lf 954862085505450036) (lf 15101272217) (lf 15101272217)) (node (lf 16846250171) (lf 134155384815672) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 7305658333200028598407) (lf 3162419) (lf 1098966279404814348) (lf 7305658333200028598407)) (node (lf 100066766635142) (lf 900827140743299136) (lf 100066766635142) (lf 100066766635142)) (node (lf 99135754527527676485877768) (lf 138549069316126) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990891) (lf 8265069198701746569292) (lf 1990891) (lf 1990891))) (node (node (lf 81605370651179753903570950) (lf 3514795) (lf 1098976176351641650) (lf 81605370651179753903570950)) (node (lf 32439284441139) (lf 9664708624) (lf 32439284441139) (lf 32439284441139)) (node (lf 100949364644899552838074382) (lf 954863188104085558) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175112365) (lf 950340894765252622) (lf 16175112365) (lf 16175112365))) (node (node (lf 7748434236364146507923) (lf 918841536568459288) (lf 1098976173398360114) (lf 7748434236364146507923)) (node (lf 1107989974220062870) (lf 138548666662936) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 102762974726248130400632900) (lf 13691240524) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727329415253) (lf 116009617260582) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 972865490711117960) (lf 12214255651) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 864796144299327646) (lf 14227767324) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1810643) (lf 9298023804341949300790) (lf 1810643) (lf 1810643)) (node (lf 16980517089) (lf 720652915320127496) (lf 16980517089) (lf 16980517089))))) (node (node (node (node (lf 1138823) (lf 3244301) (lf 1044923083607834632) (lf 1138823)) (node (lf 10551960982613777399822) (lf 15033172003) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1663171) (lf 900822184887795740) (lf 1663171) (lf 1663171)) (node (lf 8389369941) (lf 9298059835337991585850) (lf 8389369941) (lf 8389369941))) (node (node (lf 900803498022609030) (lf 3506497) (lf 87970862792724) (lf 900803498022609030)) (node (lf 7046733833) (lf 927853686511222860) (lf 7046733833) (lf 7046733833)) (node (lf 8560262142083443753096) (lf 8855274911780210950174) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1876133) (lf 1004380791356112904) (lf 1876133) (lf 1876133))) (node (node (lf 26939175854089) (lf 3449251) (lf 8560081973902582349860) (lf 26939175854089)) (node (lf 3825639475) (lf 10200776728) (lf 3825639475) (lf 3825639475)) (node (lf 53331750395977) (lf 113261777895476) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503521126143666995278) (lf 950363984912433172) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 954862087250813074) (lf 116559171977244) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105015911276715) (lf 8264979098121896673304) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777875) (lf 7822239241346715402292) (lf 1777875) (lf 1777875)) (node (lf 2023543) (lf 116010288349232) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630618117) (lf 3178773) (lf 7231916385199915925512) (lf 4630618117)) (node (lf 106113677861009) (lf 878307492533633076) (lf 106113677861009) (lf 106113677861009)) (node (lf 125908377182341) (lf 1008918473160097820) (lf 125908377182341) (lf 125908377182341)) (node (lf 778271) (lf 9298239979323086733370) (lf 778271) (lf 778271))) (node (node (lf 13624500363) (lf 3391821) (lf 747687708834709540) (lf 13624500363)) (node (lf 8633913990596238000266) (lf 131954482593904) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535388872717) (lf 8855446048566051340318) (lf 44535388872717) (lf 44535388872717)) (node (lf 15503777959) (lf 950363984107126792) (lf 15503777959) (lf 15503777959))) (node (node (lf 114908697059465) (lf 107215269134371) (lf 936839987327336486) (lf 114908697059465)) (node (lf 134702322458773) (lf 6862900447727854010392) (lf 134702322458773) (lf 134702322458773)) (node (lf 114912858284177) (lf 105565599039546) (lf 114912858284177) (lf 114912858284177)) (node (lf 13577312605488242360368) (lf 122608298491966) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10268893319) (lf 878307491057238046) (lf 10268893319) (lf 10268893319)) (node (lf 8389091381) (lf 8855446045267516456984) (lf 8389091381) (lf 8389091381)) (node (lf 6510288981) (lf 864790092957876276) (lf 6510288981) (lf 6510288981)) (node (lf 2056315) (lf 1044951123972915250) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1006706695) (lf 3178789) (lf 8781587002582412951560) (lf 1006706695)) (node (lf 1466531) (lf 864793393975787578) (lf 1466531) (lf 1466531)) (node (lf 8486430125394151096454) (lf 837764099294576670) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 942187) (lf 8855446067257749012544) (lf 942187) (lf 942187))) (node (node (lf 95117487743109) (lf 3424599) (lf 855777398426681386) (lf 95117487743109)) (node (lf 7583703057) (lf 9297870661063897497616) (lf 7583703057) (lf 7583703057)) (node (lf 13758931085) (lf 819754099771097140) (lf 13758931085) (lf 13758931085)) (node (lf 2056427) (lf 1004399483322499084) (lf 2056427) (lf 2056427))) (node (node (lf 7674638256168252850316) (lf 878288798956634136) (lf 8560145030894435418160) (lf 7674638256168252850316)) (node (lf 65425170161703) (lf 1080958478770372632) (lf 65425170161703) (lf 65425170161703)) (node (lf 1728595) (lf 12885934144) (lf 1728595) (lf 1728595)) (node (lf 16175145169) (lf 122606552809508) (lf 16175145169) (lf 16175145169))) (node (node (lf 88520954929301) (lf 109962706837576) (lf 88520954929301) (lf 88520954929301)) (node (lf 69823350956087) (lf 1409052) (lf 69823350956087) (lf 69823350956087)) (node (lf 761931) (lf 9298239976024551850036) (lf 761931) (lf 761931)) (node (lf 8389566557) (lf 1044951124778221630) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 1677860873) (lf 3424567) (lf 7674728317161321299980) (lf 1677860873)) (node (lf 1035927981061849222) (lf 954870336271843392) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107132035271) (lf 7527082316872943042590) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990819) (lf 1008918475173527628) (lf 1990819) (lf 1990819))) (node (node (lf 113809185431691) (lf 3309923) (lf 130852622024760) (lf 113809185431691)) (node (lf 92487031319405306755432466) (lf 8855247882485865283600) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8781650092566125297862) (lf 1008908582655885370) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980418765) (lf 1004393985898496014) (lf 16980418765) (lf 16980418765))) (node (node (lf 46731190542357) (lf 107212987154460) (lf 1071971067906097208) (lf 46731190542357)) (node (lf 35737953558553) (lf 7084360455804573614104) (lf 35737953558553) (lf 35737953558553)) (node (lf 134704470204565) (lf 138552290541646) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724904574675183108148) (lf 950373881725190182) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1946378251) (lf 12482723875) (lf 1946378251) (lf 1946378251)) (node (lf 105015844192414) (lf 1032220) (lf 105015844192414) (lf 105015844192414)) (node (lf 1827019) (lf 9298077847537477845046) (lf 1827019) (lf 1827019)) (node (lf 1843393) (lf 7674476113383164837896) (lf 1843393) (lf 1843393)))))) (node (node (node (node (node (lf 90117) (lf 3227907) (lf 7674485120582419595272) (lf 90117)) (node (lf 12550660251) (lf 12886237248) (lf 12550660251) (lf 12550660251)) (node (lf 1441187619047669808) (lf 1135006070465789980) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1728667) (lf 954863185017077814) (lf 1728667) (lf 1728667))) (node (node (lf 84122371432583) (lf 3244349) (lf 87970460139534) (lf 84122371432583)) (node (lf 3825606695) (lf 1135012670153392192) (lf 3825606695) (lf 3825606695)) (node (lf 114912455598217) (lf 810734802801426462) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047258181) (lf 1135020364251758670) (lf 7047258181) (lf 7047258181))) (node (node (lf 113810124955783) (lf 3408241) (lf 936856485370658884) (lf 113810124955783)) (node (lf 133603213615283) (lf 8264979093723850162192) (lf 133603213615283) (lf 133603213615283)) (node (lf 1712209) (lf 1080980470345105492) (lf 1712209) (lf 1712209)) (node (lf 1135039063198040236) (lf 1004407180038225934) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 83418980840616371454885892) (lf 1597468) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362543129) (lf 810731504266543128) (lf 4362543129) (lf 4362543129)) (node (lf 9003002017000365523092) (lf 14228111444) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576213) (lf 1098994318696153126) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1335435) (lf 3211535) (lf 8560027915313891016712) (lf 1335435)) (node (lf 105014166282383) (lf 16107462768) (lf 105014166282383) (lf 105014166282383)) (node (lf 55531042086981) (lf 102263037575196) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101305045) (lf 9298077849736501100602) (lf 15101305045) (lf 15101305045))) (node (node (lf 5033271307) (lf 3260741) (lf 1098966279941685268) (lf 5033271307)) (node (lf 1400875) (lf 1008922877850550356) (lf 1400875) (lf 1400875)) (node (lf 5302214667) (lf 7822284265248361283614) (lf 5302214667) (lf 5302214667)) (node (lf 7449944167) (lf 1004392885984198664) (lf 7449944167) (lf 7449944167))) (node (node (lf 44533509398541) (lf 3391869) (lf 1044925280483213348) (lf 44533509398541)) (node (lf 64324987412501) (lf 918817891967795224) (lf 64324987412501) (lf 64324987412501)) (node (lf 62127843418129) (lf 12080627764) (lf 62127843418129) (lf 62127843418129)) (node (lf 131957436268750) (lf 1071972719723921428) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 1677910035) (lf 138549404860444) (lf 1677910035) (lf 1677910035)) (node (lf 102816351084699) (lf 7600923333064909127704) (lf 102816351084699) (lf 102816351084699)) (node (lf 1728711) (lf 8264979113515059462196) (lf 1728711) (lf 1728711)) (node (lf 2023655) (lf 950373882396278832) (lf 2023655) (lf 2023655)))) (node (node (node (lf 10000343173) (lf 3490073) (lf 7674647250169005228040) (lf 10000343173)) (node (lf 1008894837821472912) (lf 98966986276916) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8412670172895966150788) (lf 113258154016796) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 12986944728738600517712) (lf 7822320312737077985344) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 15944059559941) (lf 3440975) (lf 1044925284241702948) (lf 15944059559941)) (node (lf 95119232770189) (lf 83572547584016) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249052440094493458444) (lf 12081004596) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 15638257865) (lf 1004417075240370184) (lf 15638257865) (lf 15638257865))) (node (node (lf 114908697043081) (lf 13087408144) (lf 8781695105466144456742) (lf 114908697043081)) (node (lf 134152566636692) (lf 8855148807692109463576) (lf 134152566636692) (lf 134152566636692)) (node (lf 114912724066449) (lf 123157785346106) (lf 114912724066449) (lf 114912724066449)) (node (lf 16175194289) (lf 130852622024787) (lf 16175194289) (lf 16175194289))) (node (node (lf 12282224791) (lf 1080971123556745246) (lf 12282224791) (lf 12282224791)) (node (lf 8389042205) (lf 1134990677437808664) (lf 8389042205) (lf 8389042205)) (node (lf 5973286937) (lf 8855355988668131672116) (lf 5973286937) (lf 5973286937)) (node (lf 8523833403) (lf 116011630624824) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 11208302727) (lf 3227943) (lf 7010402336126691033100) (lf 11208302727)) (node (lf 810742502000967812) (lf 1135009369000722467) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120437257) (lf 105563719991326) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990885) (lf 8855355999663247949896) (lf 1990885) (lf 1990885))) (node (node (lf 1171471) (lf 3490139) (lf 882802294725836848) (lf 1171471)) (node (lf 132503030833297) (lf 102264245534736) (lf 132503030833297) (lf 132503030833297)) (node (lf 61028197556295) (lf 954862088592457780) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943787) (lf 1004407179904008204) (lf 16040943787) (lf 16040943787))) (node (node (lf 3422740499) (lf 819744752580083736) (lf 8560226095687728234544) (lf 3422740499)) (node (lf 105015642841239) (lf 105563317338136) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728707) (lf 131954818023496) (lf 1728707) (lf 1728707)) (node (lf 7852679219) (lf 1044951123033391140) (lf 7852679219) (lf 7852679219))) (node (node (lf 119307280490633) (lf 131954482970736) (lf 119307280490633) (lf 119307280490633)) (node (lf 69823216672799) (lf 12080021532) (lf 69823216672799) (lf 69823216672799)) (node (lf 1007699) (lf 7527109351664846848054) (lf 1007699) (lf 1007699)) (node (lf 14093884496544902398014) (lf 1099000917376532542) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 548883) (lf 3326211) (lf 7674512142180183867400) (lf 548883)) (node (lf 1946378253) (lf 13423370312) (lf 1946378253) (lf 1946378253)) (node (lf 12953460897) (lf 918834384642424860) (lf 12953460897) (lf 12953460897)) (node (lf 9224371956932425629850) (lf 7527136375461634375738) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 110510650499205) (lf 3162431) (lf 7674701296663068655630) (lf 110510650499205)) (node (lf 7046897703) (lf 927851487487967304) (lf 7046897703) (lf 7046897703)) (node (lf 128107132035209) (lf 9297978755151535980574) (lf 128107132035209) (lf 128107132035209)) (node (lf 6778560549) (lf 1080987064327864416) (lf 6778560549) (lf 6778560549))) (node (node (lf 927828394321764490) (lf 3506545) (lf 6494001601647080685604) (lf 927828394321764490)) (node (lf 133602945163411) (lf 7600923328666862616592) (lf 133602945163411) (lf 133602945163411)) (node (lf 44535523155985) (lf 131952939090032) (lf 44535523155985) (lf 44535523155985)) (node (lf 1957999) (lf 950349691261059092) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283283) (lf 102265520603164) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228341803) (lf 9297978751853001097240) (lf 4228341803) (lf 4228341803)) (node (lf 680007) (lf 138554572243056) (lf 680007) (lf 680007)) (node (lf 16980549813) (lf 122606955462698) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 7158066364012550996100) (lf 3375377) (lf 7674593206973476683784) (lf 7158066364012550996100)) (node (lf 8191210140627843072142) (lf 16912769148) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 97926681115943859833552900) (lf 1080969471201902620) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16980353237) (lf 927843786276061242) (lf 16980353237) (lf 16980353237))) (node (node (lf 10403029131) (lf 3408201) (lf 7674638249566820237332) (lf 10403029131)) (node (lf 10994736881380117200906) (lf 1080987068958376032) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 13758980235) (lf 9298059819944828796958) (lf 13758980235) (lf 13758980235)) (node (lf 6912794663) (lf 1004396184519131144) (lf 6912794663) (lf 6912794663))) (node (node (lf 10035389090457605750792) (lf 3383707) (lf 8560226089090658467876) (lf 10035389090457605750792)) (node (lf 64325255864357) (lf 1080947480969052184) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192721) (lf 112162400469046) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856913489) (lf 122606687879206) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2080563219) (lf 10940039198) (lf 2080563219) (lf 2080563219)) (node (lf 1126004372998078618) (lf 9298059816646293913624) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2023647) (lf 7379562419573154644020) (lf 2023647) (lf 2023647)) (node (lf 2023669) (lf 1071979318672736304) (lf 2023669) (lf 2023669)))) (node (node (node (lf 11074117765) (lf 3440925) (lf 936823494652919816) (lf 11074117765)) (node (lf 303139) (lf 900827140072210486) (lf 303139) (lf 303139)) (node (lf 98531217785703672605851654) (lf 1135030259721961500) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1585320401457315920) (lf 918839885556187200) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 9887797105876965343236) (lf 3391829) (lf 91270202982438) (lf 9887797105876965343236)) (node (lf 11879686309) (lf 9663905808) (lf 11879686309) (lf 11879686309)) (node (lf 112713566560397) (lf 13423181896) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080992019110461640) (lf 1071979315988381704) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 97317584773257) (lf 1008913528579162128) (lf 7674647272159237783600) (lf 97317584773257)) (node (lf 65424767508531) (lf 810742501127651352) (lf 65424767508531) (lf 65424767508531)) (node (lf 123709085524113) (lf 109964048269376) (lf 123709085524113) (lf 123709085524113)) (node (lf 16175194321) (lf 950350791846445092) (lf 16175194321) (lf 16175194321))) (node (node (lf 31337759285257) (lf 1135014319085289502) (lf 31337759285257) (lf 31337759285257)) (node (lf 1423205655862738972) (lf 900806791724777500) (lf 1423205655862738972) (lf 1423205655862738972)) (node (lf 14564368537) (lf 8265096207105371308084) (lf 14564368537) (lf 14564368537)) (node (lf 16980599019) (lf 130856044576824) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13355835527) (lf 3309867) (lf 87970325921804) (lf 13355835527)) (node (lf 1368103) (lf 102263037575203) (lf 1368103) (lf 1368103)) (node (lf 99135164195684672269221896) (lf 116558836432926) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990887) (lf 9298167929425630068808) (lf 1990887) (lf 1990887))) (node (node (lf 43432789794827) (lf 3440993) (lf 1098975076840013872) (lf 43432789794827)) (node (lf 131953275011216) (lf 123154966773776) (lf 131953275011216) (lf 131953275011216)) (node (lf 100948774286038799349235726) (lf 900819992575541302) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16980467885) (lf 1044957718492545036) (lf 16980467885) (lf 16980467885))) (node (node (lf 10403094675) (lf 878304192119652376) (lf 9003056039848619868208) (lf 10403094675)) (node (lf 1107989974220161190) (lf 116558433779736) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 64327403610181) (lf 116561923440716) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846315699) (lf 950356289538883622) (lf 16846315699) (lf 16846315699))) (node (node (lf 972865490711134356) (lf 12080930868) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 106115691405471) (lf 13422362652) (lf 106115691405471) (lf 106115691405471)) (node (lf 1007643) (lf 7527136373262611120182) (lf 1007643) (lf 1007643)) (node (lf 2072817) (lf 1098994321514725456) (lf 2072817) (lf 2072817))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 792721504474628104) (lf 1204357)) (node (lf 34636696838159) (lf 13825761358) (lf 34636696838159) (lf 34636696838159)) (node (lf 614467) (lf 1135007169977434140) (lf 614467) (lf 614467)) (node (lf 8389402717) (lf 7600959380553625829434) (lf 8389402717) (lf 8389402717))) (node (node (lf 7379382255801213173892) (lf 3408193) (lf 747685509006147604) (lf 7379382255801213173892)) (node (lf 7046832165) (lf 1135017070347386952) (lf 7046832165) (lf 7046832165)) (node (lf 8560226109437932765320) (lf 7600896314765679738910) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241445) (lf 116010422886450) (lf 15638241445) (lf 15638241445))) (node (node (lf 9346855575561) (lf 3277173) (lf 8781397866791225835556) (lf 9346855575561)) (node (lf 8929061900174174208146) (lf 8855446040869469945872) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 62128917192783) (lf 105565196386356) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826572574799) (lf 950357387842568212) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117110136283269) (lf 109964249595932) (lf 117110136283269) (lf 117110136283269)) (node (lf 8254873643) (lf 7527109335172172431384) (lf 8254873643) (lf 8254873643)) (node (lf 581655) (lf 7084369478396991160372) (lf 581655) (lf 581655)) (node (lf 139104664330421) (lf 1071979318270083114) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 4630585349) (lf 3522833) (lf 7674611221371986198536) (lf 4630585349)) (node (lf 123705863954585) (lf 819754099167117364) (lf 123705863954585) (lf 123705863954585)) (node (lf 117111478853765) (lf 109959619084316) (lf 117111478853765) (lf 117111478853765)) (node (lf 794719) (lf 8855446063959214129210) (lf 794719) (lf 794719))) (node (node (lf 11476787339) (lf 3162443) (lf 7674728321559367811092) (lf 11476787339)) (node (lf 837764100167843978) (lf 1135039058432458864) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8634004080183119200394) (lf 8265096195010743402526) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638257831) (lf 1004400582565707784) (lf 15638257831) (lf 15638257831))) (node (node (lf 97316511015053) (lf 3506559) (lf 8560081975002093977638) (lf 97316511015053)) (node (lf 99517816152213) (lf 86871619387416) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912858316945) (lf 131953610063926) (lf 114912858316945) (lf 114912858316945)) (node (lf 1657386792662138960) (lf 14161281080) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 3691175943) (lf 878301993499017246) (lf 3691175943) (lf 3691175943)) (node (lf 4362559517) (lf 8855364980474223640600) (lf 4362559517) (lf 4362559517)) (node (lf 2023575) (lf 8265006135112823734324) (lf 2023575) (lf 2023575)) (node (lf 16443580633) (lf 950363986925699122) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 13221798021) (lf 3473695) (lf 7674701293364533772296) (lf 13221798021)) (node (lf 1351843) (lf 1008913531129298998) (lf 1351843) (lf 1351843)) (node (lf 15503843527) (lf 138546921832476) (lf 15503843527) (lf 15503843527)) (node (lf 876645) (lf 8265096213702441074752) (lf 876645) (lf 876645))) (node (node (lf 95117487743115) (lf 3539285) (lf 792727003643379754) (lf 95117487743115)) (node (lf 1450033) (lf 86871082516496) (lf 1450033) (lf 1450033)) (node (lf 14832771277) (lf 16107536496) (lf 14832771277) (lf 14832771277)) (node (lf 7449960491) (lf 950350790235832332) (lf 7449960491) (lf 7449960491))) (node (node (lf 6493974569610265067656) (lf 107212048416784) (lf 936845484885475376) (lf 6493974569610265067656)) (node (lf 34638307680295) (lf 918828892184739864) (lf 34638307680295) (lf 34638307680295)) (node (lf 8855446076609906966672) (lf 123158187999296) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175145137) (lf 1004399484933111844) (lf 16175145137) (lf 16175145137))) (node (node (lf 84628054252196339615170568) (lf 1409091) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35738356244511) (lf 1080950779503951900) (lf 35738356244511) (lf 35738356244511)) (node (lf 1777865) (lf 8855446060660679245876) (lf 1777865) (lf 1777865)) (node (lf 1135045111048913082) (lf 950367286265937982) (lf 1135045111048913082) (lf 1135045111048913082)))) (node (node (node (lf 1122313) (lf 3227955) (lf 792710503989641228) (lf 1122313)) (node (lf 126456052375714) (lf 918841539252813888) (lf 126456052375714) (lf 126456052375714)) (node (lf 99135754527527676485861384) (lf 10604232734) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925315) (lf 8855365009061525962828) (lf 1925315) (lf 1925315))) (node (node (lf 9961593089371192508422) (lf 3539297) (lf 104464342564920) (lf 9961593089371192508422)) (node (lf 92484965266054652776169490) (lf 6715425569931664982032) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 131405666967695) (lf 1008906383632629814) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980517069) (lf 116009215311886) (lf 16980517069) (lf 16980517069))) (node (node (lf 1220629) (lf 1080971123154092056) (lf 8781505960878864318514) (lf 1220629)) (node (lf 3825655861) (lf 10201579544) (lf 3825655861) (lf 3825655861)) (node (lf 102762089264516544363790356) (lf 116562057658446) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329300565) (lf 122606687027238) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1269787) (lf 12215148598) (lf 1269787) (lf 1269787)) (node (lf 105565935583414) (lf 15033171996) (lf 105565935583414) (lf 105565935583414)) (node (lf 1810635) (lf 864791192469504054) (lf 1810635) (lf 1810635)) (node (lf 16980385985) (lf 6493884492663606050824) (lf 16980385985) (lf 16980385985))))) (node (node (node (node (lf 1204359) (lf 3260685) (lf 6125057697579801018376) (lf 1204359)) (node (lf 10551960982613777367054) (lf 15033720928) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1613893) (lf 954865381221548060) (lf 1613893) (lf 1613893)) (node (lf 6241820701) (lf 900822188511789114) (lf 6241820701) (lf 6241820701))) (node (node (lf 900803498022609028) (lf 3522881) (lf 855771900063236116) (lf 900803498022609028)) (node (lf 3825606665) (lf 1080976073842098252) (lf 3825606665) (lf 3825606665)) (node (lf 1663051) (lf 9297996769550045495326) (lf 1663051) (lf 1663051)) (node (lf 16443547845) (lf 950340894362599432) (lf 16443547845) (lf 16443547845))) (node (node (lf 44531361898505) (lf 3187075) (lf 801730897383931940) (lf 44531361898505)) (node (lf 31339638579221) (lf 819738698689249304) (lf 31339638579221) (lf 31339638579221)) (node (lf 62127843418185) (lf 116560312827956) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192058063) (lf 950367283447365652) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7822230218758660702340) (lf 116561319460892) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015911276699) (lf 8855274908481676066840) (lf 105015911276699) (lf 105015911276699)) (node (lf 1827033) (lf 8264961099116549947444) (lf 1827033) (lf 1827033)) (node (lf 8523800691) (lf 122607358115888) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 2483200005) (lf 3277077) (lf 7674638242969750470664) (lf 2483200005)) (node (lf 123705863905425) (lf 900818892459933748) (lf 123705863905425) (lf 123705863905425)) (node (lf 8412670172896167502018) (lf 1135019264605519900) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1843423) (lf 1080966173606936634) (lf 1843423) (lf 1843423))) (node (node (lf 7453250302387237781643) (lf 3440973) (lf 792723705108496420) (lf 7453250302387237781643)) (node (lf 1053944578863022218) (lf 138546921832483) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132458639373) (lf 9298167906335885885470) (lf 51132458639373) (lf 51132458639373)) (node (lf 9076870068535266164902) (lf 1004407179635572744) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 97317584773263) (lf 89619861569552) (lf 1044926379994841126) (lf 97317584773263)) (node (lf 99517749035156) (lf 7379409281792660979736) (lf 99517749035156) (lf 99517749035156)) (node (lf 123709085573265) (lf 109963645616186) (lf 123709085573265) (lf 123709085573265)) (node (lf 1657386792259289136) (lf 116011631378500) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 12282175639) (lf 900827138461597726) (lf 12282175639) (lf 12282175639)) (node (lf 8389091357) (lf 9298167903037351002136) (lf 8389091357) (lf 8389091357)) (node (lf 5973385289) (lf 8855337974269622157364) (lf 5973385289) (lf 5973385289)) (node (lf 8523849851) (lf 1044957721042681906) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 4764803079) (lf 3227941) (lf 9002947931467330224136) (lf 4764803079)) (node (lf 1351717) (lf 878307492936286266) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1008900885134966814) (lf 1646665) (lf 1646665)) (node (lf 942115) (lf 9298167925027583557696) (lf 942115) (lf 942115))) (node (node (lf 112711552868493) (lf 3490135) (lf 936842191719497770) (lf 112711552868493)) (node (lf 62126769446929) (lf 11543904272) (lf 62126769446929) (lf 62126769446929)) (node (lf 14832738445) (lf 837768498280611892) (lf 14832738445) (lf 14832738445)) (node (lf 1925323) (lf 950357387305697292) (lf 1925323) (lf 1925323))) (node (node (lf 7674638256168252850312) (lf 94568939978776) (lf 8781505959779352690736) (lf 7674638256168252850312)) (node (lf 93696104730989123407855638) (lf 94568201568280) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 696403) (lf 112163608428616) (lf 696403) (lf 696403)) (node (lf 16175145137) (lf 950363985986175012) (lf 16175145137) (lf 16175145137))) (node (node (lf 84122774184073) (lf 109964250415176) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823350956063) (lf 98967589650460) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007709) (lf 1080962875072053300) (lf 1007709) (lf 1007709)) (node (lf 1711436586065756252) (lf 1044957721847988286) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 40133852274697) (lf 3506487) (lf 8560226075896518934540) (lf 40133852274697)) (node (lf 3288653861) (lf 1008911880586788928) (lf 3288653861) (lf 3288653861)) (node (lf 114912455614601) (lf 7822230222052832739358) (lf 114912455614601) (lf 114912455614601)) (node (lf 1597603) (lf 1135019264740130892) (lf 1597603) (lf 1597603))) (node (node (lf 87420906365063) (lf 3342691) (lf 134151156957240) (lf 87420906365063)) (node (lf 102816619602099) (lf 810727106220032016) (lf 102816619602099) (lf 102816619602099)) (node (lf 8191291231262545068174) (lf 1080966176693944378) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980418733) (lf 1004396184921784334) (lf 16980418733) (lf 16980418733))) (node (node (lf 46732801155093) (lf 11544059932) (lf 8560226103384309628990) (lf 46732801155093)) (node (lf 3825655833) (lf 7527082313574408159256) (lf 3825655833) (lf 3825655833)) (node (lf 9003002018649834406084) (lf 13825458254) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 112434676543674628493180980) (lf 1044951123167608870) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3959660571) (lf 12483584058) (lf 3959660571) (lf 3959660571)) (node (lf 1581121) (lf 837768490630152220) (lf 1581121) (lf 1581121)) (node (lf 2056415) (lf 9298086854736732602422) (lf 2056415) (lf 2056415)) (node (lf 138554573062336) (lf 720654014831771656) (lf 138554573062336) (lf 138554573062336)))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 720657313366704136) (lf 155653)) (node (lf 12550627475) (lf 12885450816) (lf 12550627475) (lf 12550627475)) (node (lf 106115691323553) (lf 98964502642716) (lf 106115691323553) (lf 106115691323553)) (node (lf 2056395) (lf 9298167919530025418806) (lf 2056395) (lf 2056395))) (node (node (lf 110510650499207) (lf 3277117) (lf 936836692953399310) (lf 110510650499207)) (node (lf 3288653833) (lf 1135014321366990912) (lf 3288653833) (lf 3288653833)) (node (lf 128107668906181) (lf 6863008537417445982238) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047258149) (lf 9298167936022699835476) (lf 7047258149) (lf 7047258149))) (node (node (lf 711647915559436422) (lf 3441009) (lf 1044949473497514064) (lf 711647915559436422)) (node (lf 133602810945683) (lf 9297996761853464100880) (lf 133602810945683) (lf 133602810945683)) (node (lf 44535523156041) (lf 116559776301140) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080992568731861164) (lf 950373880114577422) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 83418980840616371656237060) (lf 107214463729692) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11511056563710617616408) (lf 6863008534118911098904) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 729159) (lf 131956428636256) (lf 729159) (lf 729159)) (node (lf 139104664576181) (lf 950356289807319082) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1597579) (lf 3244303) (lf 8781388844198808289288) (lf 1597579)) (node (lf 8191075032088930599054) (lf 16107044931) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 46734412128261) (lf 927847081589604380) (lf 46734412128261) (lf 46734412128261)) (node (lf 15101305037) (lf 918836587021303866) (lf 15101305037) (lf 15101305037))) (node (node (lf 2885804043) (lf 3293509) (lf 6567779561946705330196) (lf 2885804043)) (node (lf 1342104577679573002) (lf 1080980471888609364) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 99740291179273090748661770) (lf 8265006123018195828766) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986864231) (lf 950350789967396872) (lf 7986864231) (lf 7986864231))) (node (node (lf 44533509398537) (lf 3416479) (lf 1071946878650089508) (lf 44533509398537)) (node (lf 3825639461) (lf 927825091356753944) (lf 3825639461) (lf 3825639461)) (node (lf 62128917192777) (lf 102266795671606) (lf 62128917192777) (lf 62128917192777)) (node (lf 131957436235982) (lf 1071979316793688084) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 2080579607) (lf 138551552344092) (lf 2080579607) (lf 2080579607)) (node (lf 138001260109995) (lf 7822284261949826400280) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023635) (lf 8855274923874838855732) (lf 2023635) (lf 2023635)) (node (lf 2023607) (lf 1044951123838697520) (lf 2023607) (lf 2023607)))) (node (node (node (lf 11074084997) (lf 3522841) (lf 8560090965708674318344) (lf 11074084997)) (node (lf 1008911880453079192) (lf 107214464335924) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1630279) (lf 1080980466318344220) (lf 1630279) (lf 1630279)) (node (lf 12986944728738600517712) (lf 8855337980866691924032) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42333143965709) (lf 3457359) (lf 1071946882005975076) (lf 42333143965709)) (node (lf 11611234469) (lf 6862873421732043227152) (lf 11611234469) (lf 11611234469)) (node (lf 12249052440094493409292) (lf 12215222326) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16175145189) (lf 1044951121154342920) (lf 16175145189) (lf 16175145189))) (node (node (lf 97317584773261) (lf 878301992559493136) (lf 7674638261661448142890) (lf 97317584773261)) (node (lf 1499191) (lf 9297870665461944008728) (lf 1499191) (lf 1499191)) (node (lf 123709085556881) (lf 131953878499386) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194345) (lf 130856044986478) (lf 16175194345) (lf 16175194345))) (node (node (lf 12282159239) (lf 1134993975837745182) (lf 12282159239) (lf 12282159239)) (node (lf 1423172670513905692) (lf 10603446300) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 15101272277) (lf 9298077846437966217268) (lf 15101272277) (lf 15101272277)) (node (lf 8255266875) (lf 122609505796152) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 13355786375) (lf 3162411) (lf 7674485122781442850828) (lf 13355786375)) (node (lf 1026919682631049378) (lf 1135009371618508858) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729259970569) (lf 109961766567966) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876163) (lf 8265069196502723313736) (lf 1876163) (lf 1876163))) (node (node (lf 43431850270731) (lf 3318163) (lf 936845490254381104) (lf 43431850270731)) (node (lf 132504104607889) (lf 105562780467216) (lf 132504104607889) (lf 132504104607889)) (node (lf 43435743043599) (lf 1008905284121002036) (lf 43435743043599) (lf 43435743043599)) (node (lf 15772246187) (lf 950367282910494732) (lf 15772246187) (lf 15772246187))) (node (node (lf 3422773267) (lf 878301993096364056) (lf 8781587024572645507120) (lf 3422773267)) (node (lf 135802505322675) (lf 109961363914776) (lf 135802505322675) (lf 135802505322675)) (node (lf 1990867) (lf 138551887888456) (lf 1990867) (lf 1990867)) (node (lf 111830139851395719213236274) (lf 1044957720103157796) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 119307817394313) (lf 11544060030) (lf 119307817394313) (lf 119307817394313)) (node (lf 11732417495893935570974) (lf 12214255644) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 679963) (lf 8264979114614571089974) (lf 679963) (lf 679963)) (node (lf 14093884496544365527102) (lf 950373883738456132) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 8781316786604770230280) (lf 77978150488493595035746308)) (node (lf 1946329101) (lf 13690830883) (lf 1946329101) (lf 1946329101)) (node (lf 106115624206496) (lf 927841584031383580) (lf 106115624206496) (lf 106115624206496)) (node (lf 1810525) (lf 7822284280641524072506) (lf 1810525) (lf 1810525))) (node (node (lf 110511187370117) (lf 3244351) (lf 8560226076996030562318) (lf 110511187370117)) (node (lf 7046750217) (lf 954873085252239432) (lf 7046750217) (lf 7046750217)) (node (lf 128107668906121) (lf 819742002056183838) (lf 128107668906121) (lf 128107668906121)) (node (lf 1908965) (lf 1135030259856408672) (lf 1908965) (lf 1908965))) (node (node (lf 927828394321764486) (lf 3424627) (lf 747687701855387684) (lf 927828394321764486)) (node (lf 133603213598867) (lf 8265006115321614434320) (lf 133603213598867) (lf 133603213598867)) (node (lf 53331750412361) (lf 138550008856700) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826572574827) (lf 950350790772703252) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 99516071190661) (lf 107214866432028) (lf 99516071190661) (lf 99516071190661)) (node (lf 8254906427) (lf 819738703521300504) (lf 8254906427) (lf 8254906427)) (node (lf 974931) (lf 16107159664) (lf 974931) (lf 974931)) (node (lf 16443547861) (lf 1004407181917274154) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1089541) (lf 3440913) (lf 8560036922513145774088) (lf 1089541)) (node (lf 8191210140077751713934) (lf 16913031292) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111747322053) (lf 1135012667535654940) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353229) (lf 8265096210403906191418) (lf 16980353229) (lf 16980353229))) (node (node (lf 11476770955) (lf 3424585) (lf 8781442893991406600212) (lf 11476770955)) (node (lf 102815948431499) (lf 1135030264486920288) (lf 102815948431499) (lf 102815948431499)) (node (lf 15772278987) (lf 8265060166213724373022) (lf 15772278987) (lf 15772278987)) (node (lf 16040927463) (lf 950356287525617672) (lf 16040927463) (lf 16040927463))) (node (node (lf 10035389090457605734408) (lf 3408255) (lf 8781695104366632828964) (lf 10035389090457605734408)) (node (lf 3557072917) (lf 1134990677302804504) (lf 3557072917) (lf 3557072917)) (node (lf 114912858317001) (lf 113261912113206) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856913457) (lf 116010289201200) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3691175955) (lf 13087522846) (lf 3691175955) (lf 3691175955)) (node (lf 1126004372998013082) (lf 7600977376260437671960) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1826967) (lf 7527136372163099492404) (lf 1826967) (lf 1826967)) (node (lf 16577896681) (lf 1098994319367241776) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 13221601413) (lf 3359007) (lf 1044909887320424456) (lf 13221601413)) (node (lf 319523) (lf 918834390481076278) (lf 319523) (lf 319523)) (node (lf 13893181639) (lf 123153758814236) (lf 13893181639) (lf 13893181639)) (node (lf 15101272225) (lf 8265069192104676802624) (lf 15101272225) (lf 15101272225))) (node (node (lf 9887797112474236461066) (lf 3424597) (lf 936839992696242214) (lf 9887797112474236461066)) (node (lf 11879686285) (lf 927820693310242832) (lf 11879686285) (lf 11879686285)) (node (lf 13758980237) (lf 13825835086) (lf 13758980237) (lf 13758980237)) (node (lf 1925227) (lf 1004380791624548364) (lf 1925227) (lf 1925227))) (node (node (lf 114909770817673) (lf 1080971122617221136) (lf 8560090987698906873904) (lf 114909770817673)) (node (lf 34638441930791) (lf 819749700382408728) (lf 34638441930791) (lf 34638441930791)) (node (lf 132505178546321) (lf 112163071557696) (lf 132505178546321) (lf 132505178546321)) (node (lf 16175194289) (lf 1004393987374891044) (lf 16175194289) (lf 16175194289))) (node (node (lf 10330428896601853558792) (lf 107212987940894) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1423205656265392156) (lf 918821190502694940) (lf 1423205656265392156) (lf 1423205656265392156)) (node (lf 15101272265) (lf 8855392017465150701620) (lf 15101272265) (lf 15101272265)) (node (lf 16980598971) (lf 130856849883192) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 11208417415) (lf 3326251) (lf 936836692819181580) (lf 11208417415)) (node (lf 10847144912192639614982) (lf 102263037648954) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99135754491495030974873608) (lf 123155906297886) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1892547) (lf 1008916276150272072) (lf 1892547) (lf 1892547))) (node (node (lf 43432789794823) (lf 3473761) (lf 97867272749106) (lf 43432789794823)) (node (lf 131954281685136) (lf 131951059927056) (lf 131954281685136) (lf 131954281685136)) (node (lf 100949364644900102929465358) (lf 918834391085056054) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15772262573) (lf 1071972719187050508) (lf 15772262573) (lf 15772262573))) (node (node (lf 12013707411) (lf 878307490654584856) (lf 936846584397103154) (lf 12013707411)) (node (lf 1107989974220161174) (lf 123155503644696) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 64327403610133) (lf 123158993305676) (lf 64327403610133) (lf 64327403610133)) (node (lf 9224480056519836713138) (lf 1004399485067329574) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 972861642219094152) (lf 12080144436) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115691372703) (lf 13690830876) (lf 106115691372703) (lf 106115691372703)) (node (lf 104576584825608356753915930) (lf 7600923349557583544374) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2072801) (lf 1071984269629177960) (lf 2072801) (lf 2072801))))) (node (node (node (node (lf 1335429) (lf 3227913) (lf 87970057486344) (lf 1335429)) (node (lf 10551960965571011592206) (lf 13826023502) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1614019) (lf 100064014286876) (lf 1614019) (lf 1614019)) (node (lf 6510321693) (lf 8265042167208377647162) (lf 6510321693) (lf 6510321693))) (node (node (lf 900799099506311300) (lf 3440961) (lf 792721505279934484) (lf 900799099506311300)) (node (lf 3825508361) (lf 109962102554696) (lf 3825508361) (lf 3825508361)) (node (lf 8560262138234951729288) (lf 7822257243650597011486) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 2007269) (lf 950336496316022792) (lf 2007269) (lf 2007269))) (node (node (lf 26939175854093) (lf 3342709) (lf 792723698129174564) (lf 26939175854093)) (node (lf 8929061901273685835922) (lf 9298167898639304491024) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750412305) (lf 109963242962996) (lf 53331750412305) (lf 53331750412305)) (node (lf 69826438324303) (lf 116008409301012) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 810731505810817156) (lf 112163272884252) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638576115755) (lf 7600896311467144855576) (lf 34638576115755) (lf 34638576115755)) (node (lf 974871) (lf 7527091336166825705524) (lf 974871) (lf 974871)) (node (lf 134705544077493) (lf 950357389721616432) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1409392645) (lf 3358995) (lf 8560054936911655288840) (lf 1409392645)) (node (lf 106113677910161) (lf 837768497676632116) (lf 106113677910161) (lf 106113677910161)) (node (lf 125908377247941) (lf 927853678659469340) (lf 125908377247941) (lf 125908377247941)) (node (lf 778319) (lf 9298167921729048674362) (lf 778319) (lf 778319))) (node (node (lf 13624270987) (lf 3342667) (lf 8781532965983954173972) (lf 13624270987)) (node (lf 1053944578930204834) (lf 1135039055815114819) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1679437) (lf 8855392005370522796062) (lf 1679437) (lf 1679437)) (node (lf 16040911015) (lf 116007603994632) (lf 16040911015) (lf 16040911015))) (node (node (lf 88520417992841) (lf 3539327) (lf 8781442903887011250214) (lf 88520417992841)) (node (lf 134702322573477) (lf 6641539518842936737816) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085573321) (lf 138550679928886) (lf 123709085573321) (lf 123709085573321)) (node (lf 1657386792662138928) (lf 14966587448) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10268893331) (lf 837759151492251678) (lf 10268893331) (lf 10268893331)) (node (lf 8389140539) (lf 9298113859841822457880) (lf 8389140539) (lf 8389140539)) (node (lf 9076798002143725928598) (lf 8855301945472603127860) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1908953) (lf 950367285460631602) (lf 1908953) (lf 1908953)))) (node (node (node (lf 7231862348606289805445) (lf 3490079) (lf 7674728314962298044424) (lf 7231862348606289805445)) (node (lf 1368227) (lf 1135014320695902262) (lf 1368227) (lf 1368227)) (node (lf 13893165191) (lf 11544018974) (lf 13893165191) (lf 13893165191)) (node (lf 942181) (lf 9298113881832055013440) (lf 942181) (lf 942181))) (node (node (lf 112709673787531) (lf 3359063) (lf 801734202898137130) (lf 112709673787531)) (node (lf 4362477585) (lf 6862900443329807499280) (lf 4362477585) (lf 4362477585)) (node (lf 14832738501) (lf 16912842876) (lf 14832738501) (lf 14832738501)) (node (lf 7181262891) (lf 1004396184787566604) (lf 7181262891) (lf 7181262891))) (node (node (lf 7674566190327676371080) (lf 89620398440472) (lf 1044931877552980016) (lf 7674566190327676371080)) (node (lf 34638307680279) (lf 954857689203769368) (lf 34638307680279) (lf 34638307680279)) (node (lf 8855446076609906933904) (lf 131954281152576) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1974481) (lf 950357388916310052) (lf 1974481) (lf 1974481))) (node (node (lf 10330573028832560988168) (lf 1597612) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 69823350956091) (lf 1134993975837704220) (lf 69823350956091) (lf 69823350956091)) (node (lf 14564270233) (lf 9298167918430513791028) (lf 14564270233) (lf 14564270233)) (node (lf 2072701) (lf 950373883335802942) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13745036271623) (lf 3277107) (lf 7674638245168773726220) (lf 13745036271623)) (node (lf 126455045701766) (lf 927847087293972544) (lf 126455045701766) (lf 126455045701766)) (node (lf 128106595147973) (lf 6715425577628246376478) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925283) (lf 8855446073854818779212) (lf 1925283) (lf 1925283))) (node (node (lf 9961593097067773902854) (lf 3162467) (lf 114359947362360) (lf 9961593097067773902854)) (node (lf 92487031319406406334308386) (lf 6862999522521609830416) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 113813078204559) (lf 1080963977670688822) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980517037) (lf 122606285078542) (lf 16980517037) (lf 16980517037))) (node (node (lf 46731190509587) (lf 1135014318682636312) (lf 936853181466918968) (lf 46731190509587)) (node (lf 31339772813337) (lf 6715425574329711493144) (lf 31339772813337) (lf 31339772813337)) (node (lf 102762974726248130400632852) (lf 123159127523406) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329169461) (lf 1004407181648838694) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 2080612379) (lf 12214362166) (lf 2080612379) (lf 2080612379)) (node (lf 105565935583390) (lf 16107044892) (lf 105565935583390) (lf 105565935583390)) (node (lf 2056413) (lf 9298059833138968330294) (lf 2056413) (lf 2056413)) (node (lf 1974497) (lf 630578718380752904) (lf 1974497) (lf 1974497))))) (node (node (node (node (lf 1335431) (lf 3293453) (lf 6493992579054663139336) (lf 1335431)) (node (lf 86441664369572064459407374) (lf 15033172035) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 46734412161093) (lf 1008908577555300380) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369933) (lf 7600977394952135344186) (lf 8389369933) (lf 8389369933))) (node (node (lf 1138699) (lf 3547567) (lf 936836693356052500) (lf 1138699)) (node (lf 7046897713) (lf 1135019267223158860) (lf 7046897713) (lf 7046897713)) (node (lf 5302231115) (lf 837756400565698590) (lf 5302231115) (lf 5302231115)) (node (lf 16443547813) (lf 116009215262728) (lf 16443547813) (lf 16443547813))) (node (node (lf 44533509398543) (lf 3219847) (lf 8781451909986754379812) (lf 44533509398543)) (node (lf 3557187621) (lf 837753097467166744) (lf 3557187621) (lf 3557187621)) (node (lf 44535388905489) (lf 123157382692916) (lf 44535388905489) (lf 44535388905489)) (node (lf 1080995317913796814) (lf 950373880517230612) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 954862087049461892) (lf 123156241842204) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 138001528610995) (lf 9297996766251510611992) (lf 138001528610995) (lf 138001528610995)) (node (lf 1777863) (lf 819754096684089396) (lf 1777863) (lf 1777863)) (node (lf 8523800679) (lf 950363986791481392) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 4630683653) (lf 3375385) (lf 8560081958509419560968) (lf 4630683653)) (node (lf 123708011454617) (lf 1008905283517022260) (lf 123708011454617) (lf 123708011454617)) (node (lf 7822338331541218279556) (lf 112158642372636) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1827023) (lf 1135009369135480890) (lf 1827023) (lf 1827023))) (node (node (lf 1155085) (lf 3457357) (lf 801730904363253796) (lf 1155085)) (node (lf 97318390292645) (lf 138546921832515) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249052440094493458500) (lf 1008893186406088734) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1908841) (lf 936823494854443016) (lf 1908841) (lf 1908841))) (node (node (lf 114909770817679) (lf 107212047613968) (lf 1071947978161717286) (lf 114909770817679)) (node (lf 134152566751396) (lf 7526983234382605828120) (lf 134152566751396) (lf 134152566751396)) (node (lf 132505178595473) (lf 112162668904506) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194345) (lf 116012436684880) (lf 16175194345) (lf 16175194345))) (node (node (lf 10671546515) (lf 918841536971112478) (lf 10671546515) (lf 10671546515)) (node (lf 4362510365) (lf 1008889887871205400) (lf 4362510365) (lf 4362510365)) (node (lf 5973385241) (lf 9298059832039456702516) (lf 5973385241) (lf 5973385241)) (node (lf 8389615675) (lf 1071972721737187378) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2617368583) (lf 3260709) (lf 8781695088973470040072) (lf 2617368583)) (node (lf 10773348927598900822020) (lf 918836583665713187) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535120453701) (lf 98966650126366) (lf 44535120453701) (lf 44535120453701)) (node (lf 106994141370981130044981282) (lf 1080969472141819968) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112711552835717) (lf 3359067) (lf 801737501433020464) (lf 112711552835717)) (node (lf 1369155863667154960) (lf 819749699845537808) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 8117504253868195217548) (lf 864790096044884020) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1925291) (lf 116007872430092) (lf 1925291) (lf 1925291))) (node (node (lf 7674638256168252833928) (lf 10200834072) (lf 7674728336952530599984) (lf 7674638256168252833928)) (node (lf 93696104703966975552176150) (lf 98966247473176) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 942163) (lf 113263120072776) (lf 942163) (lf 942163)) (node (lf 16174948529) (lf 1004407181514620964) (lf 16174948529) (lf 16174948529))) (node (node (lf 88520954929289) (lf 123156846370912) (lf 88520954929289) (lf 88520954929289)) (node (lf 34638576148511) (lf 116559775957020) (lf 34638576148511) (lf 34638576148511)) (node (lf 761883) (lf 1135006070600597556) (lf 761883) (lf 761883)) (node (lf 2072821) (lf 1071972722542493758) (lf 2072821) (lf 2072821)))) (node (node (node (lf 4899086345) (lf 3178809) (lf 8781587004781436207116) (lf 4899086345)) (node (lf 3825524773) (lf 1008913531800387648) (lf 3825524773) (lf 3825524773)) (node (lf 128106595147913) (lf 8264952079822667284510) (lf 128106595147913) (lf 128106595147913)) (node (lf 8929278100447367282850) (lf 8855446074954330406990) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 113809185431687) (lf 3285391) (lf 882809991307231294) (lf 113809185431687)) (node (lf 100617462112403) (lf 6863008529720864587792) (lf 100617462112403) (lf 100617462112403)) (node (lf 8781650092566125297806) (lf 102266125140026) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15369609389) (lf 1004399483456716814) (lf 15369609389) (lf 15369609389))) (node (node (lf 46731190509573) (lf 13087637532) (lf 8781587032269226901566) (lf 46731190509573)) (node (lf 4362543157) (lf 7600869289869380583448) (lf 4362543157) (lf 4362543157)) (node (lf 8117540287063797563540) (lf 123159530176596) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13724936101521842143284) (lf 1044957720237375526) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 3959676955) (lf 12482797626) (lf 3959676955) (lf 3959676955)) (node (lf 4362592313) (lf 864790088797028380) (lf 4362592313) (lf 4362592313)) (node (lf 1826971) (lf 927841587252805686) (lf 1826971) (lf 1826971)) (node (lf 3162371) (lf 6493893499862860808200) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 155655) (lf 3285391) (lf 6493920521460625080328) (lf 155655)) (node (lf 12550627467) (lf 13087801408) (lf 12550627467) (lf 12550627467)) (node (lf 12953575601) (lf 837769590141796380) (lf 12953575601) (lf 12953575601)) (node (lf 1663131) (lf 1008906380545622070) (lf 1663131) (lf 1663131))) (node (node (lf 110511187370119) (lf 3309885) (lf 7674638246268285353998) (lf 110511187370119)) (node (lf 7046832167) (lf 107215269642304) (lf 7046832167) (lf 7046832167)) (node (lf 128106595131529) (lf 7822239229252087496734) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852564549) (lf 1008922873220038740) (lf 7852564549) (lf 7852564549))) (node (node (lf 7600770206283894702214) (lf 3457393) (lf 1071971071261786192) (lf 7600770206283894702214)) (node (lf 102816619585683) (lf 837748703984304144) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750412365) (lf 1080987067414872160) (lf 53331750412365) (lf 53331750412365)) (node (lf 1135039063197843628) (lf 1044957718626762766) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 99516071190675) (lf 100066497314844) (lf 99516071190675) (lf 99516071190675)) (node (lf 1531963) (lf 7084369463003828371480) (lf 1531963) (lf 1531963)) (node (lf 974937) (lf 138553498501216) (lf 974937) (lf 974937)) (node (lf 134706483601589) (lf 1004399485335765034) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 1335443) (lf 3293455) (lf 6494001586253917896712) (lf 1335443)) (node (lf 8191210140627843104918) (lf 16107724912) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926681079912863791333380) (lf 954868679756480540) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16980386013) (lf 8855364999165921312826) (lf 16980386013) (lf 16980386013))) (node (node (lf 5033287691) (lf 3342661) (lf 738671706507608084) (lf 5033287691)) (node (lf 1342130966965346338) (lf 1135023667417153620) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 13893214411) (lf 864777998329970718) (lf 13893214411) (lf 13893214411)) (node (lf 7449927751) (lf 1004393985495842824) (lf 7449927751) (lf 7449927751))) (node (node (lf 10035389073414974177288) (lf 3506557) (lf 1098968476816965668) (lf 10035389073414974177288)) (node (lf 3825639445) (lf 954846689523630104) (lf 3825639445) (lf 3825639445)) (node (lf 53331750363153) (lf 105565330604086) (lf 53331750363153) (lf 53331750363153)) (node (lf 131407344877774) (lf 1098994317488193556) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1677910023) (lf 13087260700) (lf 1677910023) (lf 1677910023)) (node (lf 855786745484361882) (lf 864774699795087384) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1728663) (lf 9297996781644673400884) (lf 1728663) (lf 1728663)) (node (lf 16577880247) (lf 1044957720908464176) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13221568645) (lf 3375389) (lf 855758700152291336) (lf 13221568645)) (node (lf 1008911880453079184) (lf 878307492667850806) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5302198343) (lf 1135023662652096540) (lf 5302198343) (lf 5302198343)) (node (lf 1585320401457348696) (lf 7600977398250670227520) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 42333143932933) (lf 3539279) (lf 1098968479770247204) (lf 42333143932933)) (node (lf 11611234445) (lf 9297843639466133225488) (lf 11611234445) (lf 11611234445)) (node (lf 114912724082885) (lf 12483657786) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638241481) (lf 1044957718224109576) (lf 15638241481) (lf 15638241481))) (node (node (lf 114909770817677) (lf 864780748316999696) (lf 8560226092389193351210) (lf 114909770817677)) (node (lf 34638441930803) (lf 711652312464211992) (lf 34638441930803) (lf 34638441930803)) (node (lf 132505178579089) (lf 138550948364346) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192074449) (lf 130856850292846) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 6715326495144419672198) (lf 1134996726899245086) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1423205656265441332) (lf 819741997224149020) (lf 1423205656265441332) (lf 1423205656265441332)) (node (lf 14564368585) (lf 918833288486420532) (lf 14564368585) (lf 14564368585)) (node (lf 114248139091603013227069498) (lf 127557509644344) (lf 114248139091603013227069498) (lf 114248139091603013227069498)))) (node (node (node (lf 10134610055) (lf 3244331) (lf 8781289767206029213708) (lf 10134610055)) (node (lf 1026915284114751620) (lf 1135009369000796218) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874249) (lf 112160789856286) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876131) (lf 8855365006862502707272) (lf 1876131) (lf 1876131))) (node (node (lf 43431850270727) (lf 3375457) (lf 1044931881311469616) (lf 43431850270727)) (node (lf 105564995944592) (lf 112159850332176) (lf 105564995944592) (lf 105564995944592)) (node (lf 61028197556239) (lf 1080962878159061044) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175161517) (lf 950373879980359692) (lf 16175161517) (lf 16175161517))) (node (node (lf 82814444134824463330082835) (lf 837753097467224088) (lf 9002947953457562779696) (lf 82814444134824463330082835)) (node (lf 100617327796375) (lf 112160387203096) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728659) (lf 13422805064) (lf 1728659) (lf 1728659)) (node (lf 16443662515) (lf 1071979317867429924) (lf 16443662515) (lf 16443662515))) (node (node (lf 720660063086346376) (lf 13087637630) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11732696719620923932726) (lf 12482723868) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1007691) (lf 9297996782744185028662) (lf 1007691) (lf 1007691)) (node (lf 14093884494345342271550) (lf 1044951125986181200) (lf 14093884494345342271550) (lf 14093884494345342271550))))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 738678308946083848) (lf 1106053)) (node (lf 10478164980977407000588) (lf 13691543628) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1597507) (lf 954863182198259740) (lf 1597507) (lf 1597507)) (node (lf 6510321749) (lf 8265006138411358617658) (lf 6510321749) (lf 6510321749))) (node (node (lf 110511187435657) (lf 3350935) (lf 8781587005880947834894) (lf 110511187435657)) (node (lf 3825606693) (lf 1080973874818842696) (lf 3825606693) (lf 3825606693)) (node (lf 8560262142083443769540) (lf 7379535385880762466334) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443580645) (lf 1135039055949430896) (lf 16443580645) (lf 16443580645))) (node (node (lf 927828394254614662) (lf 3178869) (lf 7674593222366639472676) (lf 927828394254614662)) (node (lf 6863008549520194945170) (lf 8855301925681393827856) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62127843434569) (lf 100067638165556) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826572574823) (lf 950356288330924052) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117108257235077) (lf 105564055535644) (lf 117108257235077) (lf 117108257235077)) (node (lf 3959840811) (lf 7084387477402337886232) (lf 3959840811) (lf 3959840811)) (node (lf 778263) (lf 16912466044) (lf 778263) (lf 778263)) (node (lf 16443547829) (lf 1044951123436044330) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 872488965) (lf 3457297) (lf 8781397851398063046664) (lf 872488965)) (node (lf 88521357598865) (lf 1335422) (lf 88521357598865) (lf 88521357598865)) (node (lf 125907840344261) (lf 105561572507676) (lf 125907840344261) (lf 125907840344261)) (node (lf 1135030266232471756) (lf 9298113878533520130106) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 13624254603) (lf 3490121) (lf 801722101290909716) (lf 13624254603)) (node (lf 129205167038635) (lf 123158389571680) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893197963) (lf 9298077834343338311710) (lf 13893197963) (lf 13893197963)) (node (lf 16577798375) (lf 1004399483054063624) (lf 16577798375) (lf 16577798375))) (node (node (lf 79724190736521) (lf 3441023) (lf 792724797640802342) (lf 79724190736521)) (node (lf 7852171301) (lf 83571339657240) (lf 7852171301) (lf 7852171301)) (node (lf 123709085573325) (lf 116560447045686) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856716849) (lf 122607358967856) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2080563207) (lf 878300893987373086) (lf 2080563207) (lf 2080563207)) (node (lf 1126002723126591642) (lf 8855355973274968883224) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2023623) (lf 7600923348458071916596) (lf 2023623) (lf 2023623)) (node (lf 2023657) (lf 116010422566962) (lf 2023657) (lf 2023657)))) (node (node (node (lf 11074183301) (lf 3408159) (lf 1071931485487300616) (lf 11074183301)) (node (lf 352291) (lf 918841538581725238) (lf 352291) (lf 352291)) (node (lf 15503794375) (lf 1135039055815114780) (lf 15503794375) (lf 15503794375)) (node (lf 15101206689) (lf 8855365002464456196160) (lf 15101206689) (lf 15101206689))) (node (node (lf 9887797112474035109892) (lf 3473749) (lf 1044926383753330726) (lf 9887797112474035109892)) (node (lf 11611185293) (lf 1008885487810871312) (lf 11611185293) (lf 11611185293)) (node (lf 14027432133) (lf 14228488276) (lf 14027432133) (lf 14027432133)) (node (lf 8255299691) (lf 950340894631034892) (lf 8255299691) (lf 8255299691))) (node (node (lf 114910844559497) (lf 1134986279256350736) (lf 8781451916583824146480) (lf 114910844559497)) (node (lf 34638441930775) (lf 837764098891923480) (lf 34638441930775) (lf 34638441930775)) (node (lf 132506252353681) (lf 113262583201856) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974505) (lf 950352990869733412) (lf 1974505) (lf 1974505))) (node (node (lf 10330573011789929414664) (lf 1409059) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1564735) (lf 927828389891653660) (lf 1564735) (lf 1564735)) (node (lf 1843417) (lf 9298113875234985246772) (lf 1843417) (lf 1843417)) (node (lf 16846315707) (lf 134154579509304) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13356032135) (lf 3178801) (lf 1044923083876270092) (lf 13356032135)) (node (lf 127005875298439) (lf 900825489529700416) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135754527523827993837576) (lf 131951999451166) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1892515) (lf 1135017065716875336) (lf 1892515) (lf 1892515))) (node (node (lf 9961376916589078724614) (lf 3490145) (lf 855781796473192498) (lf 9961376916589078724614)) (node (lf 1466419) (lf 138548129792016) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929432590) (lf 927841590339813430) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175112397) (lf 1098994316951322636) (lf 16175112397) (lf 16175112397))) (node (node (lf 12013723795) (lf 900827138058944536) (lf 1071954575231483954) (lf 12013723795)) (node (lf 1107986125593821334) (lf 131951596797976) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 64327135043605) (lf 138552156323916) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 950357389050527782) (lf 2007157) (lf 2007157))) (node (node (lf 972865490711134344) (lf 13087703092) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 105015911309471) (lf 13825064988) (lf 105015911309471) (lf 105015911309471)) (node (lf 1827037) (lf 7822284278442500816950) (lf 1827037) (lf 1827037)) (node (lf 2072769) (lf 5239505895649074839560) (lf 2072769) (lf 2072769))))) (node (node (node (node (lf 1597573) (lf 3178765) (lf 936836692550746120) (lf 1597573)) (node (lf 10551960982613777399830) (lf 14228676692) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630403) (lf 864793387331960860) (lf 1630403) (lf 1630403)) (node (lf 6241820749) (lf 8855337977568157040698) (lf 6241820749) (lf 6241820749))) (node (node (lf 900803497552822404) (lf 3473729) (lf 801728704534691860) (lf 900803497552822404)) (node (lf 7046897701) (lf 109964250038344) (lf 7046897701) (lf 7046897701)) (node (lf 8560262142083443769480) (lf 8264979101420431556638) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1876165) (lf 1004379691844468744) (lf 1876165) (lf 1876165))) (node (node (lf 44531361898509) (lf 3252619) (lf 7674638258362913259556) (lf 44531361898509)) (node (lf 1482805) (lf 1134986279391297552) (lf 1482805) (lf 1482805)) (node (lf 62127843434513) (lf 112162266251316) (lf 62127843434513) (lf 62127843434513)) (node (lf 69826438291535) (lf 122605479067668) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 954846693886673028) (lf 113260637044764) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 94905178124557991190806554) (lf 7822257240352062128152) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 103367511432038938879508502) (lf 7600878312461798129716) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9298262528114529304756) (lf 1004400585250062384) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 2483134469) (lf 3391763) (lf 792708304966385672) (lf 2483134469)) (node (lf 123705863954577) (lf 864790095440904244) (lf 123705863954577) (lf 123705863954577)) (node (lf 117111747289221) (lf 954875276826345500) (lf 117111747289221) (lf 117111747289221)) (node (lf 1040479) (lf 1008908579568877626) (lf 1040479) (lf 1040479))) (node (node (lf 11476885643) (lf 3375437) (lf 8781587009179482718228) (lf 11476885643)) (node (lf 1053936882281627786) (lf 1135039060579942512) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 42336231399437) (lf 954849990877544478) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781927) (lf 122604673761288) (lf 16577781927) (lf 16577781927))) (node (node (lf 97316511015049) (lf 107214597963811) (lf 801731996895559718) (lf 97316511015049)) (node (lf 134702322573461) (lf 6715326495137909162008) (lf 134702322573461) (lf 134702322573461)) (node (lf 132505178595529) (lf 12214845494) (lf 132505178595529) (lf 132505178595529)) (node (lf 1657386792661942320) (lf 104464342736958) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10671562903) (lf 878304192522305566) (lf 10671562903) (lf 10671562903)) (node (lf 3959857181) (lf 954846692342661144) (lf 3959857181) (lf 3959857181)) (node (lf 1777753) (lf 9298023803242437673012) (lf 1777753) (lf 1777753)) (node (lf 135256306680024) (lf 950373882530496562) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 1105927) (lf 3522847) (lf 8560226073697495678984) (lf 1105927)) (node (lf 1400995) (lf 107214598553654) (lf 1400995) (lf 1400995)) (node (lf 15503777927) (lf 810742501530304542) (lf 15503777927) (lf 15503777927)) (node (lf 827427) (lf 954868682575216704) (lf 827427) (lf 827427))) (node (node (lf 112711552835723) (lf 3408215) (lf 93469226237994) (lf 112711552835723)) (node (lf 7583834161) (lf 7379409277394614468624) (lf 7583834161) (lf 7583834161)) (node (lf 121509793800333) (lf 1409150) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958123) (lf 950356287794053132) (lf 1958123) (lf 1958123))) (node (node (lf 7674638247921714299016) (lf 107212584484888) (lf 7674701315354766327856) (lf 7674638247921714299016)) (node (lf 34638307581975) (lf 1008900884732313624) (lf 34638307581975) (lf 34638307581975)) (node (lf 8855446076609772716176) (lf 138551351017536) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1974449) (lf 116009483042852) (lf 1974449) (lf 1974449))) (node (node (lf 10330573028832560971784) (lf 98967590559796) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35738356211743) (lf 86869874556956) (lf 35738356211743) (lf 35738356211743)) (node (lf 1777817) (lf 1008905281033994292) (lf 1777817) (lf 1777817)) (node (lf 8389615733) (lf 1004417078864248894) (lf 8389615733) (lf 8389615733)))) (node (node (node (lf 13745036271621) (lf 3359031) (lf 7674701295563557027852) (lf 13745036271621)) (node (lf 1035927981061849222) (lf 954868685058244672) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 110514274869385) (lf 6862999530218191224862) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990851) (lf 9298167931624653324364) (lf 1990851) (lf 1990851))) (node (node (lf 87420906365067) (lf 3228003) (lf 127554087092280) (lf 87420906365067)) (node (lf 92487031301390908245950482) (lf 8264952072126085890064) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131405532684431) (lf 100067101884470) (lf 131405532684431) (lf 131405532684431)) (node (lf 16174915757) (lf 1004392886386851854) (lf 16174915757) (lf 16174915757))) (node (node (lf 29139004497941) (lf 107212585287704) (lf 1044949469739221048) (lf 29139004497941)) (node (lf 4362543159) (lf 6862999526919656341528) (lf 4362543159) (lf 4362543159)) (node (lf 121510330671253) (lf 131955220676686) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724936101522781798452) (lf 950367284655325222) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1946378259) (lf 13087719478) (lf 1946378259) (lf 1946378259)) (node (lf 105565935550622) (lf 16912449564) (lf 105565935550622) (lf 105565935550622)) (node (lf 1810587) (lf 900819989488533558) (lf 1810587) (lf 1810587)) (node (lf 1974465) (lf 7010393326728413020168) (lf 1974465) (lf 1974465))))) (node (node (node (node (lf 1597575) (lf 3326221) (lf 738665109437841416) (lf 1597575)) (node (lf 105014166282395) (lf 15033983072) (lf 105014166282395) (lf 105014166282395)) (node (lf 55531042054213) (lf 1080966172666970140) (lf 55531042054213) (lf 55531042054213)) (node (lf 6241755165) (lf 8265060181606887161914) (lf 6241755165) (lf 6241755165))) (node (node (lf 1006739467) (lf 3178821) (lf 1044923084413141012) (lf 1006739467)) (node (lf 7046832137) (lf 112161125810252) (lf 7046832137) (lf 7046832137)) (node (lf 7181279307) (lf 7527136360068471586846) (lf 7181279307) (lf 7181279307)) (node (lf 15369543845) (lf 122606285029384) (lf 15369543845) (lf 15369543845))) (node (node (lf 26939175837705) (lf 3244411) (lf 9002812838871671652388) (lf 26939175837705)) (node (lf 3557187605) (lf 864774695634042904) (lf 3557187605) (lf 3557187605)) (node (lf 62128917192781) (lf 131953475846196) (lf 62128917192781) (lf 62128917192781)) (node (lf 131957436268774) (lf 1044951121959649300) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 954862087250813060) (lf 123158389325852) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105015911211163) (lf 837753102030815256) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023641) (lf 7084387492795500675124) (lf 2023641) (lf 2023641)) (node (lf 8523800631) (lf 1004407182319927344) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 4630814725) (lf 3408153) (lf 8781442887394336833544) (lf 4630814725)) (node (lf 123708011454609) (lf 1008913530995081268) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412634141899923931268) (lf 1008919572671741980) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1826975) (lf 7527172407557188288576) (lf 1826975) (lf 1826975))) (node (node (lf 15944059559947) (lf 3359055) (lf 90170691354660) (lf 15944059559947)) (node (lf 97318390292621) (lf 138551552360572) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344237589254090412032012) (lf 9298239963929923944478) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584161865) (lf 950373879711924232) (lf 7584161865) (lf 7584161865))) (node (node (lf 114910844559503) (lf 878288798419763216) (lf 1098969576328593446) (lf 114910844559503)) (node (lf 134152566751380) (lf 7822131139562495524888) (lf 134152566751380) (lf 134152566751380)) (node (lf 123709085556937) (lf 113262180548666) (lf 123709085556937) (lf 123709085556937)) (node (lf 1974511) (lf 127557510103144) (lf 1974511) (lf 1974511))) (node (node (lf 12282159251) (lf 954870333990141982) (lf 12282159251) (lf 12282159251)) (node (lf 8389140533) (lf 9298239960631389061144) (lf 8389140533) (lf 8389140533)) (node (lf 6510288969) (lf 900818889976905780) (lf 6510288969) (lf 6510288969)) (node (lf 8523833459) (lf 116011227922488) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 9597689991) (lf 3309861) (lf 720654015100207116) (lf 9597689991)) (node (lf 99517413499013) (lf 1080966172666970147) (lf 99517413499013) (lf 99517413499013)) (node (lf 40136939708425) (lf 100066161770526) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892581) (lf 7600977402648716738632) (lf 1892581) (lf 1892581))) (node (node (lf 918813498284261508) (lf 3391835) (lf 96767761121328) (lf 918813498284261508)) (node (lf 106114751766673) (lf 98965710602256) (lf 106114751766673) (lf 106114751766673)) (node (lf 1695823) (lf 900818893063913524) (lf 1695823) (lf 1695823)) (node (lf 16846282987) (lf 122604942196748) (lf 16846282987) (lf 16846282987))) (node (node (lf 1204243) (lf 10201096216) (lf 8560172052492199690288) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 100065759117336) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 679955) (lf 116561655005256) (lf 679955) (lf 679955)) (node (lf 1990771) (lf 950373881590972452) (lf 1990771) (lf 1990771))) (node (node (lf 88520954912905) (lf 123158389948512) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823216705591) (lf 123156845821980) (lf 69823216705591) (lf 69823216705591)) (node (lf 778315) (lf 7084387493895012302902) (lf 778315) (lf 778315)) (node (lf 2072797) (lf 1071979319612260414) (lf 2072797) (lf 2072797)))) (node (node (node (lf 4899151881) (lf 3359035) (lf 747685508603494414) (lf 4899151881)) (node (lf 2617548809) (lf 1080969474624847936) (lf 2617548809) (lf 2617548809)) (node (lf 119311039013061) (lf 8855247890182446678046) (lf 119311039013061) (lf 119311039013061)) (node (lf 1876069) (lf 9298167932724164952142) (lf 1876069) (lf 1876069))) (node (node (lf 113810124972175) (lf 3342703) (lf 1071961175657136190) (lf 113810124972175)) (node (lf 133602945179827) (lf 7084369458605781860368) (lf 133602945179827) (lf 133602945179827)) (node (lf 8781650092566125265038) (lf 927851485944463432) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980222125) (lf 950357387439915022) (lf 16980222125) (lf 16980222125))) (node (node (lf 46732801187861) (lf 1335324) (lf 8781587035567761784900) (lf 46732801187861)) (node (lf 35737953542169) (lf 8264952076524132401176) (lf 35737953542169) (lf 35737953542169)) (node (lf 9003002018649834406036) (lf 131955623329876) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16980549875) (lf 1071972720931880998) (lf 16980549875) (lf 16980549875))) (node (node (lf 10671579283) (lf 13087752250) (lf 10671579283) (lf 10671579283)) (node (lf 4362592305) (lf 900818886352863260) (lf 4362592305) (lf 4362592305)) (node (lf 1728715) (lf 8265096208204882935862) (lf 1728715) (lf 1728715)) (node (lf 3187075) (lf 639585917635510280) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p34870 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fe474542658d3248547fc805720761004159905b2416094c13291f723ce09a416283332066402c12780a1041a00d41e68881110622143ff8805100e2194488881b0552033c32c84b50ef615a42b79055240b105422151f7a42a3fe402b903b08020acc82d920b00a6013c82a900b041a15bc90242658d320acc129904323ee479c132804f067d47de12880572076100490582c523ee40ca90ec06f0b69481690283cca4371ab436552199146485e47e8912a42b012c16791e6a3ef0e3c15c91f7078d479e12991e6a4271d8c908c8a3100e244c3bc42b3a4220b14159520980d209d2159d2110d3a482c02b903b04a609941338339066a0044025900b2096410c7fc820d0802094415983c511021ffc904887120560d248ff42b384a60e1c15952118d3a482c02b903b04a640cc127921104ca099c19c83350096402c82590431ff210041c791f8a42340cc34e825324220e1c1c79043066a47640098268a4230b3c7fc9033049e482c02b903b24220ce4805904b080247e2908d0330d3a094c13482cf1ff2013c805820d005a0284127920b00ae40ec15c91f910ca0b543ff88170191483e27b85b4a41b094c029869f04d1482e905905b0652412a905c31704a61a74134804f20160c9c8254863900a218a903c86d11f7197440688faa4071ca438f51fb8e0247ae36c86db0c15477e36b871e879319f4015826f0cfa00ac3d481c506e10ba601082ad06250ae615c82cf1ff10ae605082a480af412c8f5900b064e0b2c12982e923c640cc15c905300ae099c007827106c2410c1c782cb05d2478c81982b920a6094c02b8267001e09d435a90590da609c41b0904300963fe40508345241647ac80591ff10e6201443382aa85730ba4905920723f60ae202bd1eb20161a7482d82cb05d2475c349849323be19fc32f91e32066482c82a803d0822094c139827500ae01a480180a524060e2c8298361208605843b1800d0ef20f243fe5203868a47ac805869d20b60b2c17491d70d26124c8ef867f2416481c15c905306c2480a8f1c2532412099c32f866123c5482e90382cb04a6093c128903320864824133865f0cc209cc17d82b4a413003c00882750cd20ada8fdc2cb04a60e1c1c59033056a0acc33091faa40f0b2c129869904c90ae616582e904a60ae4008801904ce197c13a42b98596094c15c804b23cd480e821876323fe1de443883c99236243a15cc2cb05d2094c15c83450d32099c007827085733fe48f5900b0596475c82a920320b615bc343904b067e0ff410682b907924816441880512221df2901d1eb20160b2c82582530d3a099c132804b066a3fe4821820d02c20e241a383fd05e6480643887ff11020f128ffc16105e50ba616591eb20160ba47fc91fd841a2f628fdc01104cd21d6403887485d30b2c174905b0d3a0bde12982f6a3f3083405083c5054a47de8f68880a3e7094c13342f78096099a174d02b0596412c17b834d20a647cc82b8753080e0ba28fad1ed102d47ce145904aa3e31054029869f087d47be2e4857ea3bf15a42b790550e131054029869f08810bde815904b05ee0a2c82b42b9a3d6402c7fc820d0d3241542b786870ede0b2c1298ebf0faa1d5c15c8709206612d405091de85ef47ac80582cb23ae41542b7868705ee410c3b782531d7e1a4c13382650022012c7fc820d0ea60ae48f790330faa028438484b523bd47be16591d720aa47ac805856f0d260bdc821825304ca099c0258ff9041a1d4c00886870ede093475f82b9206602848ef84b50e0a1b343be82a9121e47b648d886485731b7438182b90fbe0bec2c18c0e85ef09348f5900b0596412c0b0876306920bdc43887ff121e475c82a86870ade1de28f5c2cb04a647a602791e78d32099a8f2c25304c5478e13a8019056d2076472881ca3c300d410684150142093c1c78161055621943ff88171072033c0c184b50ad2110a8efc03908220ccc19a900b20b608342b780cf0856477640c91db922e22828ecc7670625475e12980530d3e099a42dc91710b523de40288f70cb9475631185c50ca11c1e38386610e11474e495884c821b165c428891911b1042e085801902194746196900aa39f02c48e6c0b50c15472e05986dd0575472635a87278dae1c9a8e3c63b0ac217142da51c5850e09ec81151c38c7614bc25384faa34318f48d04485890a11d42da51c18dc61c82770cee11dc616d28dfc3af237b1f443e7867ca337466c1168499840200aa249c4990b3a124a8ddc4150af21a6c22151b98dc21b7c30551b78baa07b28dac5d503dd46ce47491b1924a232a8d7c201017546b630d8573041e2334425c919109546ae30a820f0c8a46a6424892511d1469e24e84be979308f45e4458f8b2a163c3f151a58c7a1134253852d09f5468e31d85352343113427f519f889a18ec29a84fa8e4b409c81b828b20791c8e39286690e454676426892b10791c662eb81ee87531f8c0f8c85511e224ca0f3c1f10b42079a1d3c3a90c120e9a351c6a30da61c628cdc1bd03fe08b2374c6e90df219f28ccc2db0a46031409451978c7207d48c751958dd61bec33e51938406089a8c8c4110a4a147c213518f87ae462a8c6c6330b72183c323518b8362085a8c4c6330a56170432551878c2218cc29080af8b82190a055c0ab015e182a8c2c24f07160a9a8c1c16d0621) (ReplayFast.packedGroup 6 0x20c0154877925621da94ac44711ab24ac46a8596a47748ec20152938bd648b22bfc5cb0afd4a4618e90be9137227444d528f9262231648488c4a51b0314261528b80f60752944c17903a1498631c83e324c14a1e3f192390c8d4a160c8857ea5070bec19f46438b7e1494321528185f60dba93fc5650c1549f635986caa4f702ac01552798f7648b293bc593039d49d603d81cea32718fc8c952618f7649848c552738b7e149c322519387d6464a8c2c561230949c6315857e92471854491524d9122226449588f1109a23bc9268216a4df1a4c0c6826692271584489526d92460694479821710af227442b526b8c4a15143284879923221e2934c6150b82248c0e8926791d6499648c8840a4c71e8c3d0867ca4c307c4916525f9122226449588f1109a23bc10b85dd0c8d479e8f389289223245c4885243a486213292ec0ff09f5496e2b086290afd49662b0857ea4af10b42bd5255a1e6100487052538ac215ea928c8f111dd0c3e0b6830ea33b46740e8524f8382026e22885b481330264007809aa49b1624323524b8f021e3c33e524985f60e9a923c2fb075549162eb81eaa44718dc91152439256239a920c63f07da070c11352238c8e239c495884d1252488a91fc5d7241548f610080f70449489e2de855b244d48ee47788f1113148e64739237925624a291ac7a5038648ce17d836ca46318dc3cf83d90fc548be473918ca45b18dc3cf83e30fc548ae36186baa4530fbc0e191929247170432348cb924a248a455c4731196249445552138bae484a466c919119946ce2ad85b90aea46cc8c652278aea0744912c8cb124a20fa911c2170b2a1f8a910c84d1256239c323521f919624944275213846206dc0f5520b837607aa42ac8f110a921264928848a3ef14ac039812aa3df21348f3c92b11214756426892b108d47460db9192896312c430551bb8c7647528c2c62b23dd416e1008226a0ab18a4216857ca0671b8c38f487184aa1ae443848138f46204a815c6750cd2018c13a500380920382421c8f1108509de8258057204209dc147903a9d7b1ad438f40b7816e182a13bc2772096015c810827d052e40ac48a905684ef3af413b4ff98ba616d266eccdd06ee336213bd05304ee412c1fe8cc89d7f1b7415a4ebd8816405a48ac25906c21acc139427784ee0b04819436784b23afa13bc3672096015c810825904960a5c82b86b310ca24548019053014a09da72ec6d31cb92196359920884ef0e2c1528865123609dc75e4ec180ce16d2442c8fd11093afe0b6833723b13af61668ff89cbb0294154491584b20d8413949138c4615fa452c0b3056d228647288a4899b133426d860a91030a04815480588a200aa3d9c0a1019d10a6208856f08511d4e36991848cab027c08a80c8872b1ca438042778142015c8109053049609dc1c582a484ef219c402887304ee0d9e8158057204209f4825432b8b8e16d213bc89f10b2015c810803720a6095444090570d660e548218277062e19541b3832b20aa015c81087670f661d4c81d828f20951ece34684110d961ecc22d84910852105c2b491950f2d1eb624286ca86cf1acc12a805720420d9c195d05b0656412a1b3c691082a0c5c02b90210ece0d9a32ac31700ae408433f86890d16416c82a8767082a0d9e8ca87970af2474213bc6b304aa015c810824b1d7e3b0c12e867f0d121a2c82d90550ece105433e86e70d961eb4242836700da09da1cac85900ae408401b824b072a228412e865505ea0d1c82548a180ae0c74810488180ae408414b904a90e301bc13b48138d7216d2408c051237520364068914901f081c102802a900f093c1c583ff23f12006338871e8ffb1ff400647ff840a0eaa3a2c6ad0e8a1c7a3bdc24d06920bd236ac80100191a0634c87028887105426c84428caf1044343856f085515b626a84c90c150ae648d887085670754132c8111089015e82582b320b6482c02b903b04a63afc7618401242a3fe413286530caa195c340868720ae415402991d7241a0b1481980a10552219443387ff100a205c41c888110e60ae4805833320860e3c17a8345069215b481542b99ff2028434c905b2416015c81d8173041a00d48fc83cd0192033c1c587d50222045425a9053202e400c36a874f0e01099602b903b053a415c3a78ebf00ae40ec90582b320b60994027900b00a641542b7829d20ae48547fc820d082200b400b86990802094c7618283205615b435986cb08b610a445088a32426201440390431106244c1b083c50ef2414c3af838b0cfa1b7481942658566416c34c80572076482c1298ebf1d86479c13482c52066093c132833320861d8c1c782b910ce201443982f5068a0d24815877b0adb1acc13b806d00de1ed43d785b484cb48547fc91e7058a40cc050824f0d320acc82d82650faa015c81d84012416402c106803523f20e2c1c890530ada0aa443287ff102e20e406780c9096a044408a901720061b54380874f0ef70a7482b46d59ff2402c01a820d241619cc36a85690ade110c82a46d5844610240c281c9048115b690a8ff9201600d410680a10566416c13287d90fae1f5434c8057207610049058ec11d7a196436686d30daa41642f6873f11ba237c3808813101e12d44738901125a033c3f28819100a24443bc805720763b042b686430ef60a74399477b9cba)) (q (ReplayFast.packedGroup 6 0x112e454844a82cf20d40b3480b906e059a006c80b0019200e401800c90971f0c0fe884a8c8718cc32152c18362085e31c8216a5571704322c6330c89495e2e3862924ad4a960db82268fcf18dc3f3526b8c7649aa82dc63f20b50c3e12c830ea3a318fc8e84657807a195a72ec24f1cb9229612b88a4a413095490451cb84ae472a8ecc25923b1470635a91c084d3094c134443b882a10ea220c41508811db62b2876c82e3159c0b8427984aa09e2328c63b0ca109d612a827484e70954139427184aa09c22c1c5610b0515f62b0857c8b0315842c044b3883212ca21ec415087910fe20a843e89f718f427d4459882e116215dc25705750ad612b82b4856f095c15b44fd8c7a13f227cc63d09f113fe31e84fe8a0318f4280502180ae4082821c27720850c4e12c8312862b096418a431184b20c428c1c25923054a6e0dd8718845718fc11542258c7e0892113c63f044d08a631f82289a0f1734683528587de4aaa432c25510c9478e15e91e2a4e3174c36487b6845b18fc116526f889e16d292ec2150bd213aa91ec1a9015f170431981d524ce02ba159c2b311e5489e8c2802aa447010404851ef8c7a11342da51e98ede1eda8c7c1eb03de062494b51858c7e48f2839c47d0b693d861f781c306d93b0e2b78fac9a0f18ec312853f0ca1340e319837b24e122b60fa926085cf1ce417388ac91a323444934cf78d261b2a67ac1bb03d9248e319892299e703dc07d802a8c8f18cc3234cf185f60cea677c63b04664742676c639034a085a671c50d109933868f384028f971f2c3e4867c99bf24644564cdda4ce073244ec5c303a92116422846b113a22c2131c26319922d6e1d98cc6925324ac31b89290fc521ce48b887296af1f0c31b83df0f3e1f8a5a9c6150f8607ec1f08b51a44616242c383a8969b18fc226853924b9275e20e847292b7172c96645738ab615ca131c7ed04c524160bc922691df18e494d482d915a2464416484d888e11c22dbc0c520e50dae30f92a485cf2464482426385ce3324131836b16ae0e0c0d285b7109a24ac44887eb1a12341c1ed8cf48b6f07d431c821707b634222bdc5c923090dae13182e7199218e430a83bd0af616dc2c485870b7217042df8cef16aa2d44315925716a61fac5ad8b5907b60dac28f892b11ce19222bdc2e71992098c1de86390af623bc6748b5b0f160bec1c181a5067e05cc93448ef877a0f6c967895b16961e2c17d833d23d20cfa2bdc2e71992098c2bd8b5b19ee0f5c967457b8c2a07d431c83db0c8e4b3c4738b4d125621348c7426385ce33240fa863904c627741de8ce524de1fac6798d0706ee463c1eb82d723dd098e2eb8cc911de16e42df83bd19de337467687a50376275c6718cdf0f6e1584315918524ae063c2bd87eb19c2098c2408487090a339c28f8f611d860a547e24cdd91de16e41738cc9077a33bc30a85d703ea33c43f58cdd250a341266ec63919b20f5c9268cdc99e323bc2dc82e719920ef467786150bae07d431c83db249a1fac66e928519e2340c910c37719e9337666e8ce719eb0b5c2014cef8f161e2467148ef85ce332447783bd0fba330c676c2fb24de2b76129833c91df18540fa8639244207d430a85d7077a4b4c67b86150c721fac67a864711de23c448588e9124a22e4473892b1252213416b81f507b6488c10b82190bce165407187e70e161c4c677863d25824b5c2d784ff0a02129c67684c30e762b7435f853919d54b5e3f58cf525ab1edc35e873aa583140c29292c0a5a718e43c58cd9244348848c752d1809e065a133c33d04ce0cfa404c00d11ca2022967c61503ea49b631c926ca59b1e4c94252cb834a0742964c27b21bd15fe2b0862b0afd4b1e10384ab0c154b168cb8cc495bb2b740628ceca5870bec19e518b8c720f8c8c552bd8ab605cc2ba4267809e099a173c7ed05cd234647888d09067227441952bba0ba4094140902e917f24ac45f41d78f9a491a0e6c1d70b12073295bd265112946162b09184a4af158492b50558ac24152483c909120d49c60d4926885cf335c66482e718a949be2eb87a505f61e2c19f833d24de1eda8c2c78924e10b9e95d82e70f9a080c95b83aa85cf4aec66892bd230a18fc8e8822f05ce33141ec8adb05aa454295dd2bb19a14afe4488402a51316f494452bb87de080c95d92bd86ee3312942c5610c564a1295cc1b70c7e08bc11281ef03d603dc95c52bba57646166628637169206a41de9269198605cc0bc878b230a333a95dc615079e4aec95f822325794b068d08ceaa57b18dc6628adb0f3e0b54201889111324af449588f1199a24a447787e70c9249cc38585032342332a95fc2e715b60b5486f52bb836e18fc117822501fe33143cf8ccd257a100c16b92baa57b18dc448892b12521f9c38992bb8fd6334a392d13305421c9295cc187252d4ade17d83bd19854ad629b91a0a56706a41ae828d03a94ac62b0928490970f841d4c63707512106420884b041d4abe0b981cea55b064c0c5802aa55718fc0e1820304594aa62d885af06d94a9e0b9833ea54b031410752a3894e182a943c6330c261eec943436b909a24a410b85eb0fc50bae175840c86d30da42d9836aa543069491343a98752085a94fc5cb03d54a762fa85f7075548a631f9228a537085c8f7d1ef080513ce279810aa533023c8da52978112) (q (ReplayFast.packedGroup 6 0x36fe6df85251bb54fbe3078574a7db146c4554ba98b7216f42dd8ba8a7d722d426153e98c1e16e49f153e78c1e14ac9f053e58a0613e29f1c79f27c34f1c32253df81fe08929eec63f07f107460d481d0a7b710742b953d987c634ba9ebc76723054f5600882b6a7a7029415253d1855e19f29e7d05f1ff6047c84053cd8a5619229e5c17712194eee0bb93baa7930f8c66253c79252239a0cfc079039906660cf801303314f1629080c511e14f0e0bc890ca5f7174c364848ea43f16ec97d40bf842e487c2ba400d818a02fc21388a700194d6620892370c36156c0fd87c3041e223c3f08039014612dc9ac53c1816600aa9acc7130e1a4d629dfc5251a0101d647d807500191a0636e86809a1b34341dd8cfca77b4cb427753bb86ea07429dcc0ad056d4ede98e88e6a76b14c427e53b38832182a9d8d25123194ebe03e812aa75b06841b653ab883613729d4c8f3106604aa9d3c60f0c894e96921918ca74707c43f353a18d7a1ce29cfc6ad0d1e19f29cec6e501720ada949c5a10b3e0fa4919487b90f621e442a892f2525075e10181d6a5a30bec0eb833f067a05ac968539b83fa0f843e18b50a7331a549cbc6d70cf94e5646c88a1084d4d26074934909d94e4e2f484c2a72303a4093538f81d2085299dc1fd26754e368f9800f04e94e2e03c91ac90c3092c4538860a7131a5c21f538784020404112518b83ea462a9a3c7130f7648dc9a387e501c60f3c115538583ea085a22cc4590b694b960d892e4a707017c0845381836249e43cf8597125d4d469a88214a35346a4323537fa4a2191a9bec0e921094dee0dd81eea6f3113427c5377a68223a29bac5e709854cc699884bca6e7140409e84f8a6e34944324536f893a223a9b6c7a10ed94dae2d981eaa6d303a410c5367888e49a29b2c60f0b72146420e92f8a6c703f401552fda5fa15d29b0c69708814d7e184876ca6bb16742d881eca6b71e7c9795359906a00329abc69f24094d5646288eca6a706dc0f753518b2613aa9a7c50724d14d361ee81fd25814d2e38984ef09da164c9a4c5e904294d1e91b88bf0f761c4c3f0859109dd4d16424820ea687499c92f5341818a4c9a99fc8c512621f9a455c41d0c2e22ac2b9533d8e161f8299dc3e119d94ce6026843e91a323443ed48a98c6e06a43cf88a912661f8299bc4e9251e1f8299ac1a501d2073c93288c2a59b4b342ba533399be11aa93bc47308e215bc93b53318bce1f6a997c61902f61dd42ba52e583fa4b92996c8c510a5026e033809aa57b1dbc95e532b8f761f82994c7b70d7a11c2993c61f109222d410785e9097d4c963d382ff0ed94c8e2f387e0a64317ac3f1531f8866124298ed1d3246e4a4e949918aa6370e943055319840608b298bc02103294bae0df92ea918721444618918a60f0f8c983922ca62b17242bd878902e6494c0e7841b2627164c2355311889a13ea987c4ab09b94c3622384eaa6171a5438153098952182a495c1c512554c1e499885504354c160d281f504294c0e30a864703ea4c0647391d3042947568ea8214a5ff48e432352fda36223a432352fb883a15cc25e88b9119d4be62b991b111d2191297bc16b04494bd60de802aa5e71eec3f152f1844a080c1f952efa49e1252976c7990d7a1eda975c2fd02e142ce20e90b2a5d31c2c973c4a709f14b963e183dd07514b8e24e84eaa5c317a427552df837a05c296ed1b90e414b6e8f88342a5b3202446c52d784ee015c19e52d38d2210fa966d225039d4ace0ea926511d610aa939d1d311ce10aa934c49d09d1497e30a92aaa4bb0bec1b4524f8b5e1eda926d25324b2064c21f44698f6e106c35e8468a47b014421f51e1a3c2032a8ffc4a709f547e638984e8a3c3200c40c51c58f4a1eda8d9c44d091d46b61bd923ca357025c02180470b01466e02180470af9463e0e28ebf80ca16d221ac43524a52f260b98580925706fc01549258b921ec42439252923f12f427488bf116d24761bd92b292370c7c8f049198c6a497248bc5cb231d24363199268921318cc92f48ff8c66493247ec24f23f123e631f919a91eb156c8d648f18c6646aa472c60f2365238e319927291c318fc92748df84ae3afa46ec28523890ba601182e891af09448ff464b84662f2210cc639043110ae319864a85eb094417a42f984a20be2179c25105e509b6126826c8553093c15442a5849e0a92155c24f05550a9e12782a6884f1044213425d882210aa125c24b04b913ae31a84ea8aeb156c2ba45718ab615c2324c6330c911f8e31b87e2843b18e410e42158c72085210dc63904351f9631b87e48fc318dc3f047e98c6e1fa2278c63509e113be31a84ee89d318d427444ed8c6a13b245ec8f111ad22a647888a8906323c441848af91e222ba401c9171005205648b88148dab247436a48b9921222f2417c909105d1d9648c87648b2f24642cb48b3924a22ca405c925101522d649288b8911f24ac45a41679256059a43fc92b10fd20d6447883491b7223c47f48a7911e229a225c8e50895209e4728826907723f441d465d92361972252c91b09491ff648d87fc9117246c4454821923620823e3c91f0f8d1d9648687648cbb23d432e48d991f219722f6c8e10bd9235e47185ec916b23742f648b391be17b22cbc8d90b2d22a646d8596906f235c2cb44a59166129241ac8b50949) (ReplayFast.packedGroup 6 0x2f12273c6130c7a18c431f83bb297a34fc6308d41047207d42ad918d16c2239c0bc888f09ce3c92a99cd492a630eec5fc552f853a0a7c75b552d9f3e3f04141829b053a54aea868f74aa532f145fc9527a7362f9aa8fcbf32a370eec6a152478bfa17ec9235513aa26530c31f83f5055e0fdc17d951b2a3e549c19d833f057a3cbc3d8829d1e81549e31f83f707ea0bec2d685ab06de530c15794e92a4b0b04a885523aa460a8414a8f64aa473b1c14b8ea2aa43010c04a551f8b5a16ac1b787d50c76547ca7894e92a325442a74c2570bf616ac2cd826106724c94a74551f858a0ceaa8dd5132986546c79a54e7806a0834a73551ba9e2546ca8ec2c52a21546e3ea863b2a330b8c3fd5513aa26102479a5513aa260a7414d828308123a7c795551786c25432a8ac6b329d53a7e74f95071e81544e20394c8aa23528ca8a95131f3609f414a9510aa2b528c7a98f5905060a6c7a695071d45544e13d828f05223dcca838eb6aa23528c7b695071d5d543e0318274aa1b09cc13886b300c63b1aa85c06304e154261d783f8aa0f018ca82c6b304e93df6a8295071e9a0a4c7be5507850e09ec7b255059ea63e9c1408f6ca5cb1e7c97255038bde166c199833524b154062d585ad06da0bf417f83c8a9ff044412154fd88b61542a7dcf9f08023f02a7cc3ff07fa3e6aa7bc63f07320fd2a7ac3fd1e69390e2df8e42a7fb4ff406454f38c761f743fd54f18c7618fc12354ef9e5e100479a54ed8bfa17ec2d585ad0c7e0eac1b783f6a9d353a4a75c275003e19f2a74c6b30f6d539e40e80c8a9cb1eec5a854e384de0dbaa70c63f29bf34e463183e11ab1537603194db8d6a09d2a6cc63f07e9535e088810aa9ab18f48e454d38c7a18fc02f810ea9a318f439154cf8da60aa2a66c11101bd530e31f94c307ed532e031802a80170be400588faa993102479754c787ba3522a62c63d0e7a1c8aa61d4b107e9530631e863f18e635ec0748af0a97f18fc9fc54bd8c7a18fc6308d3f01d22b8aa5dc729292552e6376867ca96f07d430a820ea96b07b412254b391ce4e9aa58c5fd0bf652c2a3cc79128f14e9e2dc93a6a9630bec1d753c78f764f1c32454af8f3e16e49434ed9866a0db276aced91f0e0b2476a4ed9857a0b0c76c54ad8c7a1cfc39154ab8c7a52a63948722a94f1ad490454a58c7a18fc0598069021d528ea518fc91f360a4c7ac54a3a9463e9c14b8f52a9470a3c14e8f64a9430a4c14c9036a93f174c2eb8096a7f7076c9fd4579867a15e419d549d80de01a427d50afa93a42bc196911aa93b0c7c18e90a6a93705dc1c0890ca933174411d926aa92f111c28684eaa92b174411e81eaa8871d9c1884e73808204bca214e63a92a398c2868e729cbf147c72f4e618a12143c7304e5f8a26149472f54958a0e146473354938dae1c02a33c06103b6519aa48c5c90c561e24929471b8e36114c27c548f820246baa46c4450e161402a45c4870d22011c22054798bae064492d94790b014bbe2e992eea723142c9c854898b7e143432240b182d602c401554398b7e50e2a43c5bf085552162c285930c8a490c10b548383860fb411a822aa903144c389947f0fc2161c2c8864526aa13a2a3fc9311266231492884e90b0a191299fc71323f21e7c99f547d8b9602240c781e8a8f716fc29293e08ef71d8c3bd54798f4a06eca3bc7b703da51d60238691090e10faa39c6dd0d320b1438240e18586012c07054718282053426e546f85760b42a36d46d224644441449022a8db51b413e8295205951b6826827f227551ae48388eca8ab18ac3169204a04f409c1498287053e406a813d45505320a048135455a8aa4072a34d019219e09fc86154678086025aa32c34302da0c52a31c0110042065aa30c00f0036065aa2fc1df0121517641988f2a8b708c41135459818a04b2a2bc6e305695156146910aa8a700840ce5451a4a60672024c0490339513e028802aa89b13b4a25c5d90c8951263088644a88f184428f8644a88b040c080802aa88702a406f5441809e014c2be543f8cda19cc390543da76e191aa1dd3eb11d150e63098644a68b4d144275437909e031430f9344a86b179c2745433926223148fc542fa4a650bc92c5431a4b2494c0b6942f80a20652a16c5f50bee0eb29d1c3e32746462aa15c81304f150a62d881c109f6509e257802aa0ab171c82a5425809201342be4cf3a82e33cc24cd417045608a40e08498a68702a4084449f8a46130a225d3432511016e2f0849d093e235446c805b08952ffe2e0864688bb11745ff54238a264f82a10c7c327c1507e86e838f21a550761018228a74b16842d88494a5834e94960541b834a4f0aa0cc79f250d505e0ff81bd044d50563ba88e4a5fb183c97e541386420d6a96fc1ff25bd50460d2890c801b030c006540f83524f2aa06c1a91219502e02080dea813141ca03c49d09d950163b58310a5eb070497a51f98a36127422391f8a33b05e42de81f52339500e1e18d80a52b18d494a49058c3606a4482540183ea33b29ffc07309214ef69de821ca5431864950519d836246749605335888e4cd29fec85b1031472e8e582d0a7f705a40e353f9a7f2317c1f08d24a7f30f7c1f18c60a7ef06948ce8ceca7eb0144902533580f64cd29f9c5db0c8d12263f392390c8911e624484790b694fc635886af0b69)))) (q (q (ReplayFast.packedGroup 6 0x7b403182750cda1acc015809d059e220c14e8eeb1e4204541068aca91073c5c76f8035041a045477c415f922a0984129805d0bfa16b431f859b1d9a057c44188db08020fd4a6194f71e6a0ab415782c329e23b7c77d8f1702e207b41068983252d3bee12985fb0672077c99295151db1220e02e815f0c7618fc20082451e69057e7668345122a098412f825300ba138418b863f11b60fd4a6194f7070e0ab415783c7110621cc0af826f29d653a43c28d5682bf09d433686b30056057c1798fb1053a3eea46dc5ab0b5a491c1b688db05fe3f0414e829b1fb63aec81595149d9b16ac2d6837106de3a9ea7b94c2922b0174169951090c70a7c751405d80ba218ca6182c500ba218ca9294c290c7218c02e85ab0b5a491c48a837111b63f047ae8297052a3f6ca838eba90c701742fe85fb0c7e0fdc43189151d4e236c16083ac9d4f3f047ae827d052e0a54a9549158596218e02e9511058a3d1a273c7131af109b635a827280bb3a9c1fd84e1062e01741368efd2a223e6c2738fab1d9a3e9c1508eaf00c609c448a88629dab0ccc204836c9d9b09b42738fab2a223a9c77e805d07f6138418b85ab0b5a1acc139827500c63abc48a8ed5013e00bc0898ef9041a3c441998ecd06d93be61e680c9103a221a766c26d2991245672e8869110a0f1c1c5838f1f3e0d847cb44e784da3e6c02e86b504ea018c75782a1298a3e9a136c05d1d4e18f4170872309ce09b41658f6684db3a9c02e84e7062e138416082e105be0fec13682c9122a3bec76686d32391245627082df05c23e1a136c63d0c7618fc7a88f0704d9139e18b84e1058218f4170872305be0fec12d826d1df224547928297052a3e44a8694b109ce52f47ed838f2a2e3eea792c63d0c7618fc7c58f079cba53047ef88690e2622146348d75079a2d4c1e3491585be1acc13982752962018c78382951f16139ca5e8fc1071e24547d84f0785be3aac27394bd1d760e3c48a8eb29df33f3414b82951fda3b2ea838eca84db3c0477b8297052a3c1ca838e9880bb3a9c270863d00ba0b7c17087231f020af41368f871e023c9477c4f81862e18f4170872305be13847c08f871e023bec36991c91df209f476682c91ded47261fd80a1055221a444283c707163bd42028f029f0f18f4a608fdf0e261fbc6bc4f81859609b2792c27d1ded09b67c08fcd04fa3d9a02ecf9b1eda0a2c7d3805d298a3eaa02ecea71dfa3db402e8f9b2a220fec27083170d5209b472e8863858a3e1a136c86710d2218c442826d078e0d141a6838727ba3e7a753c63d0c7e038c08582df2391138631e863f09c23c947538efd021647267c98f6d1f360a24a634f7d8e262fba753cf7d09c23c947538f931e57102479582831e693df62708f251f2653848e48f7ca9c35354a9651c989c23c947c994d50bfa17ec35183ad0166534c16291c8a9ab16ac2d683709d4f3a9c3ea863b0ff552b603482709d4f3c942708f9329aa3a9c7becef905063c02753d4d509c23c947538f930e9e3b647be826104a618fc31e810b0bfa17ec2d485ab0b5a534c09a802501661b9c20694ad0d7619f4a7094e98bf616ac31f93250eda0c0c1fc54e1866a0dbca8454d589c23c947c9874f1eda3e9c1458f9a9f2718f431f8f931dfa042c90486b31f4e3e6c15094c79d5e04d47974f939e823e4c78386b304ea018c780829b1d313e4e14e8f009e8318f431f810b24121acc76c81351e823dd614e8f349db35354a978ec69d4f17f42fd8f93297e3a9c1d694c71e4a3b647ba82870e9e236c7ed4ed98b5616b42cd8069241209c435994a31db21edaa6ac29f05363f227bac5fd0bf60eb446d8f749d4f531c7c994a50166534ca6a8ea705363dcaa6ac283050a3adaa63cf93297e3c947a394a501663db4a698eaf05123e6a7a3cf9f0bfa17ec1d688db91b63d1aa5fc5ab0b5a18fc1fb94c329ee52941b751c9a39209ec1428ea2a3933a9c1488f4c9f273c94270863f1dfa3e4c1fb83f5298653dc1578f012a2253b4a74829d067e1ec47834f939dfa3c0c1ff8f478c7e3564a7092471f253c962708f250c7e18f4171810b05c253c477a4f2589c21f5431d87fb0c7a18fc16f810b08163bd2270d51309c23c947a3840b1e713f7e31e863f15da31bc0748d769e8f544c27087d50bfa17ec31d82c1075a546431e863f297a0ed46318d4f01d22b92792c4e12a2618fc7a392471e4a3e4c6398d3707ae35627c9cf8d18c60f6462f4f8d87b60f8c6934f258c7a0b7ca608f2507c634b40748ae09e4b18f4170872305be530431f8f249e8f18f431f88db29c20b7c17094bd29821c8c1f08f2598d231bc389840b1e8d236e31f88db1a920f6c63048db8c7e0f4c1ea8c7289cf18f431f82df05c252f4a60872307c231a4637871307163e4a270d513062e17f42fd85ab0b5a54741d684e11f3e3e1c351838b014a52f4152951106da53e443483332a06538479788851e22350411c83c502f22d82270d5132a3a17f42fd83ad0b5616b427086a32a220db41b894f90666540ca70863d2392139a351c63f297e31cca638d3689c3544c2708f7505063f02270d5132a3a3e342fe85fb075a1f542d5863b0b5a53547ef8e5d10da236c27087fb2a2254b41b683332a06139a270c7290e9e1d547ed8fd709c21a8a273d5330f7618eca8f86130c7e10342738631aa4e) (ReplayFast.packedGroup 6 0x454aa5ec4170ac616d2a5ac0d301b200aaa58c301294b06d40b854a38b32169c0f5536b8b3e4daaa50c25904aa0dbaa47c4970922517e3489204a8b7156c30b88b2a86b26644cd802a930f26244c3802a93670d0c19d8767062926c64d889b30055271e4e389cb0055509e29c9310a7fb14ec328859d0b4213ec3038224a7b7185c9ed53fb84aa53aa9f6c2552a294f7630a943ca77706a49dd53c98b764fb2983c1b1260d22ae2dd88aa9cc7397c7314e618a263982405c04328bd1d9614b94a08abf157c40541678abe059a2aec55d0ec9129620984a4906b104c41a53bd8f7648c29c6c1b728b54da603093faa65f12bca4740e1815a03820ebc3ef03ad4bee2de932ea5f316e430792f8a2df06dc8b74f478b8a3d1a975c713286a1f9295dc7bb07b62d4292ac4ff09fa1154a1351c98c86149447689070e7545be11891928657158419551438a1a111c274491f893a247a896c521098a3e049d3511d840618fc3e6862d0c1541761018224a04f08bc0db81ef230a4a5a7f6c49d292d3f8e3e1948087a3281c1e889f687ff49541fe83ff21bd3f7e3cf947a9fb7171431192529fa3106433984170cda14ec7dd4f939f264aec146829922253f3638983e327793f262a18f749f8b45dc8b1828322813f060ed85b494d31f0c3dd8a689f771c7c27c4fb18e3e14027d5c0e300e6054a7d3ca271f2f1c4c5184f93a0ba450c13f912c9ee715347ba48dda04e3dcc46e9111052240b27c8d3a523693e2e1f087e31f0f165410b40af80f202ba54cc39f0c1502fe30d80be95170f849b44a898a063db43798a890a0e14645454a89953214345444f81917223b27bac415082e023c2ea84909ee7409c81e911904fe44ca7b6c415082e4bea7b3c5c90af93d962eb8563082e1e940dd85b4817f05fc0fa80be9ebb3d7418c831d22493d7688e832522dd3d66539841d14f13d4e07c8f51895e13ea468c61911a215d27a6c5230e6d3d1e311857c8dbf1ab436f867c9e83248c91c8b569e7307d45a84f358c2a07d4a724f2b8c92490c10c4f258bb617ac9364f2190ae24d43f24f179d8e5442431cef910c5110e026869708853c46039812c9e0f0cd43db4f03801e00440874efd945628b433e4ed58d661a4c9c64ec79d9a102c7638ed51e713bee77d82b69dab017431f8c5519ae4f241f09247198d3b3602e84e119913b1e270805d080e3322270cec707f653c402e84e102823bf47518ecd1da93c0612c8257075d3bf627081451df9220e031809090c7218c4414efd87f653c276ad4a3009647cc34e8ed49df719848f94ef78b7250f2771d24b0f6d3b3634982f69d330504123491587b62ef22fcc48b012d13862708efb0bf23bd479c83fb297d17e677d84e107f63a6477189150bf253ec2fe85fb0c7e3bdc19994d9075e529476683f69def24547514ee39e02100477e4e9987f653c477d84e10276052c7818f011d323b8c14a8ef69df713841fd94f529f253c409d83fd1e013be635982729dd71d8c17c4e9f806e3a7a771c5fd0bf653c40a585f9066653641d791e329d93a9e0fe8cec8b371a4c76544e19d8e0fec02e84e104a61a642cd874f1d9653cc2fc833304cd166e34c805d1d9616ac2cd85f906721eda2fcc63b0b5a18fc2cd94b489c33b1c2fc8ea707f61384a51863f0e9e53cc19e836107ed3b562d5859b0f6d3b2e02291f29d4f17e41fd85fd0bf63b2c75394d91daa0eba76cc2fb07ed3b2e1fd863b0ff63b2c3ad83fb29e2052c76c8edfaa463bac7ac45f98bf23b8c1fe8ede8bf317e4a7c94fb0bf30fec2fc94f09dd73adc14c8fc88bf305440a585f904b63bac77c95231f813be62d4859b092e01741fe8fc51d6e3f242338cca9dd7027c1fd863b0eb61fec3d8803702220fec02e83171dd61a24125885f103a098c0644eeb9fc60ff47e845f982a2052c1fd805d0bf216a42d585ef0b361d5ca7987b70d1a3bac8eb849109ba1b2c33487049dd73d741fe8f589db318ec2d6863f0b360ce4a5a4ec7a9de0fec31f8f351d8e0ff479c94c329ee0fd476ad4ed23c61f7419e4ecb8b5618ec2cd87fb0eb61eda763c63b0eae1fea5eec20d0ade2f72431c8631d8e0a447b248638526218a757c49d0f765202751cecb1d463d4c14a8eae9d470a6c1478ea29d973e6c7ac82911d6d3aee24580949d6721cc17a4eab806e027c74fd3fd0495245609a94f091b70dec8ce48839ea63abc14c8fa68d4703a477a44e189c23e6c7a9827d1ed913862708f4d051e3dca270c28304f63d620afc6b3013b018c13c405d813a138431f83f700ba057c79544e180ba245404e82d30bfa17eca9686a3058a0eb20afc27304e21acc0318ed8813b2454162805d02be236c270809d1d3e3b2c44182d31f263d041fd891504c2097c18b8eb31d560a6c7c586d3014a0aa44348885078e0e2c1c78fc106c23ec2759c2530bfa17e4031902b04ea0244336814101761024a804eab9d561b4c05282a910d222141e3838b071e3aec1b08eb29d971ad413a8063298a3b62441cfcd11060a6c7654e9f80ba236c79a829d05363a7a46dc05d02be3caca6a409d82be24542d585ad0b360274a6a836f066610240f5409d80ba16b42cd809d03de01cc7ba8e9e91073fb414e8fcc813b057c48a85ab0b5a3b540af823900ba0b4c7c983fb122a097c12984e1062e17f42d6859b25d6)) (q (ReplayFast.packedGroup 6 0x4d66264950ca62b16ec9ed46e58dca54522efc63726b1016e2ef805aa4ef18ac98a4fcd8b8649da128c1b11f99002e128800aa577184c95d5381837a50a2966c6372701399e2de92cc951714ac2938e66815f0e0405744eb87c207f4074851515165214275562f8f12495ab16c3350ece1e5ab15c2d90d7e04ac23880e3267b11142c8933d0a0158a630985c111d6499447488cb0fb6582419892caac4f08540748d7a9f1707f491b91d30f863e2ab12c3db0e26585aafec6b5206553e60d895fca65b03a428a961f085617742ec858504324cb4a7c48c78b12231ab11c5dd0c91231e07488c709d9584698e9610ac43522c02384410d361eda2c7c219043617ac2c7561f8a2a192497088e6ac3b1d3c3db561b8d86113c24749198a2a03a42df88e3088e239c27588bf123158662898648925324a44485617a3a648dc3f287e70bd63e1ab0ac3db11222264484923724a24fcc2c751c98d7e4722b09d50905a158464738648ac1f490c3245267a4ce073ab06c6950f2d582e183836cac130ca43ed560788a64b9a832d065023e421ab02c3770805197632e8776ac071f9c2c892eaab97114c27d54e1907a0752727c4a729c13916ae58e4f1c89572e29295caabeb01e4afa56018a564e2aaffc5c1034a0f8c3cf943d1e4a17741d455fd8f3e0ea2afdc5c924b553162e094c4a4f3184c93c852b2bf34dc449955f780fe46b2afac37b03a957ce3b8877311b14b8645f91d301d2086c10c859325c157c60d2821aabdf1704aac55ed9f021302af5c1a103d9532629c94c8abd312ac05d55e785b635129d9c56327653906295842a96132c2428a8e40961f2c3c584852b1c895796293850d16152c3e2938525161d578e18394a4a98f0964a6355e1810e46daaefc4a709f9577641d88a2abb7183c2b855d98ace159418a53b59e2207b238dc07303d91bbe25393b48a63158431e84a70a621c6c37752a38c7a4a8a9a8c8bf23a617ac2f39350abaf10dc2be55d588a61aea959c52700f64aca9a5c0e9269501c62d78070a69303a49a4859309dd574e47b888caa93129c2969378a89701ec09544eb90a6474c46288e7289613aa377c6ef2a9149fe33e91bd24fd574624e80e926a1573e10a93490bba22fc47392aaa89b214c8e988c511ce5132999c50d26665222727c5251c9d573682b912b04fe45028d4c615235252daae5c5131c8149ee2d381b924f5572668995c7876e34e2ae2c6bd0e65570e3898c248aeb05e42ba55c1802a009c0ca55bf841a1302adec4b728b556ee92c85830b8e47c2727c50d1c9d56e634b9204ab6f05b4adac04f0339374e1de8dd2a90f1494a4355b38a4a10aaad8c59d09f5521e4739486ab5f0ef469155ad876635229bfd37f113156ae1de8d1e8dd34c9437455a985ae55eaa58c1872961569e1de8d0eab4b17540c78054ab470ef46d1546ba8d61ce2ad0c7931225567e5f9959d877a3472acdc17d25b1566639790f48f071e0c9af559784be0b425c0c3bd1701565692b8b92ab27096412b83a6aad3150cab4559187763832ac7c6970d2a494aac6c3c31a2536ce1e18db2918f231c42b8214ab17143c4265589895a13e28ffc53323fd561e1dd8d389c2f19a43814e139c2614942868e269c27384c2898e16ab0b06c410e4ec180d63b02ac1c787264949b6309926cab030b7c20654c58c265312abfc05f00554cc630e9330aafb06940d88b8a91eb031420e88f49877311c618841d1875551670c95451c4552c610294b0a6c34d8426e5543aa862bbaabdc3d7036223ba32ec65d121d3bee02580ad05863beaabcc5331ea555de6bc80e915dd55d604194b502b155ce332802aaae30fdc94e556f87762d82342c6850495311616b8c44aa7f0ab41d754418d16092aa12d42501bd466e25e953f0fb50156219919b284a510402a53678a0a4d9aab6c42d092555ae38892d8aad3036c0ae55678a5e1942ab2c54b2375558e2e88650a6674ccc47555598c26191a6d3d5591b4d55861e083b517f5557e1de83bf07623082aadc3c12ab5557616d8ae0aab734841de8bf6aab30ecc6015557877a3482aaac17916b9554e1ed8d22a5c7141c97155518f5249baaa7c2db1b09523e2268539291d55361ed8b72aa971b942595549a37a182a489c5c51225201620b8804aa8f20ac0955545883a38baaa1c2db1b15550644a8402aa7f106c3b78fdaaa7b0f6c1eb8e06aa770b5c6c24ed9875e3b641d651a18a724682a9cc32d224d54de2ff8500aa6b09e422986b50a0153ee32f94fa9f6319b420b867308323ec2a97c0a900be0412a96c37106d21e9c189535780a64d5aa95c5970bd9549e0278268aa4b21ec1f1835aa8cb519419e551d82da0c4a382c6670cea1c12a8cc27104e601b4409551784ea01b41b6551581720aeaa89c45106551316129825705a1130626085d909890e5e0fe87bd072d4b4e24092d2aa1b1a5c36d8700aa131a6413455018dba1c02a7dc6690e01167e2cf85a106d953e607484eaa9ef017c04854f5859e1c1a17bc69d05920bdaa79c04d240953c60d2938ea9df198c3388700a9db51fc3f3536381f24d8aa75c2ad075953a634e8268a9c3115428054d98c7a113419554d59bc201ec57e46e78dce19f2a64c44d1ea5531e129833aa98b4b2ca61d26717fd52fea5f90dea98307f41e988eea6eb176c9ba54bf8c9e) (q (ReplayFast.packedGroup 6 0x44c2b79d037205209ec80f56f187be331ab77d0152a16432a948d29121d9513e33587a906260db29dfd3bf1a1542c60479299236a079c0da944e806700cc85856ed803e00a40e394bcadd744ec149912eadd3085447385890c8945b6178837322d9227603f889caa2f07d42de9516adcf17049dd56e58b8257d60d495f48a6318a429848ab80fe05e445556e38a424e2ab70c4d125a502060e48080adbf172c9294429807a10a2aeec657007a15bcaee416182c23baab02c04727111e5e3388796abbb57740c253cb85aa58121bfc37f27955b7611b9228adb70644489485387b6585a277c857126a214c46280e90e2613bab6cd0c9217609fc809407580ee01d29b3d36726295b5e1248247036e4c628cec3d706f2467290bd2f50b691ff63e187e48cb710443438427113e228c90b87770cb61d8c2af87fcacdb59b49d354218f3e50827b5cf991f2a0d247b547c98f924c92991d32322855b560bc8572ada70f6c96741a780b2069c0e75367919222fc9b355d185be08d4206531b87464c6a2bac61b0ae94e4606295d110564e4202ac19300a95b463c895faad9f186c0bc820ead9b144498656cba55a4962b64c62b0c154aee0fa92ba844f080c0db822f044d20962eb81ec9007200c41280f2ad8f06dc117905cad8b175c95c56c38f22449ab60d3f10d9504a60948648ad7f57444235541a4ca5502b5ec83111315aee0fe926cad73174c24b56438d3a590c1d3942d066a1d9c906963cad6f1a74b2156b58b6a11f40f756b384b209541b450b18d0642c212dc25b221e0a34ae6425b84b60a64ae656b18d1a1c02b57c1b5030e4912b56c2d11991337666e8646ad570bec1f4925d074e0cf4b54d1e308195a9e8eb9252ad4b044c0e7557b83ea55eab51c1bb06e207bc0f580632a415a8605a8108ad3f41a40899012a3bb4774067569d83723afa70bc65f1c2d49ee0da927a99a33344aedc7f919921fb4aed523587de48d2b4dc6af27e212142e484409ff31b2c3d28ff8817f16f40d281f502fe4fdc19480bead3303fca4141d386f601e40e952f7836e07bc813813725ed54e6100822490c300fc4308426a14f429c1989538ad2f0cbc88d56958642447ab49c16d23060fa41895691810e0234a75c02b101e53aab47c67d237a1e04181936cad1b06dc119905cad171c4c28b87bb1e9a2404b44c8bf246e49a4b43c5910fc15a163d2836cad071704943568183760db2ab3c6252acd59fe28f8648acfb48fc94d8043033959ee32f86b30f2e1edab3cc7a1230559deb27822aaceb4c2433e56738a5e577a919c7a5246559c60378274acdf1c4c289966dac7e239ab0ac8912c2a23fc91b93218b0e4c82a24c5bf0a4a1cec48592512b6546d60dc808723694cce2df844726654dbe283944926de239a9cac411272948661d98cc8a147486484c832921454866193833121f51df6343856f085248643be52118ade484421454f38d2253ca86cc389071e4362b35c6b310e209e403685b4acd300640088094accf045c834517d8032004404850ffa2fa193c87f41d186f20742945c5c3251559962ea88050056021c248566391924c529a1c05f268559860db81ef204e04e48fcc1ff04491ade17d925d06da1adc904458d893a188438987bb0c6e111c8fc93371182163445a88b30416130aae8c8bf23a607d4ae845e58a761792b2fc1b9045e03ec11240d5811e1754314842d20aa150cad284910312201406a930eaa4b1e7ca92418182c20602b2ec44f09290cde19b9182acb712b428042098022596a0b5c16b041130de30786110c2a30da980c1f526021922b2dc0b32c2547568d4858923a9596630f86211ced47560fa91d5296d595e63e83c31975595630a94b7109223a4324486390c65462b29c3c31a393cae0fa8f2aaca308e404781e6a8771274283943b0c9158d6a258129a8ba04a2b19d6332c69593e2eb964d83de07ac02f8043016155ce129957304d1592e02296498d2609a2b23c5670ac20672b22c1b7230a08940ad81ff252d590e19c9526a563472c0279508a2e316242c98470a24f172c95840558b8e01520c1c20d0305447e893911f064a45c2893c319063a449a545c515151544de1788373226d59062ca8928ac7f22fc91b84eeac7b3d9c3cb563b806a08340645639813e032ab1bd11522460a1c8865635a17642fc14e90c2ac6758cc149828f21ed58ce873829721bd58c64098458ac471e7c1af55e3836e08c48da51b38a5a46caa25c6110a4219229b7c6350c224dba9fec16b03294bc611981b725e2578a947c5272895138e2c584e3116513be27784ed0b224c8a2f2c0ff27fa08dc2f985f709f616c4112410d821a1f8c49789330b2e21542f2821c821b17ac2f1810d0439176628a934911ce588c2ec44f1843608642c985950bd217ac278928f0fd14fae24e850b01d2187c06281f5042a4fac42755e3836e08cc11550b188ca109a853d0b1065e429aaedccd507822f6295cd2b903fe409aa8bc17927ed54561a1950da3ae1602a26c3690cd61e9ca8b458f87b6163a9d7c1bb0f4a52822c7d23723a6163a9a4c8bf23a64d22996c2d5275d231e429944d118a161427745d98c9210ac2ec88c6a5c3184c3245273a5c2239c99644358f1a172421a4ea7a4e63a9a9fec23727f94fbe2dc93eea8530814af153db8b72576a9afc7a726bd) (ReplayFast.packedGroup 6 0x4f9e9cd8a86a78f0eec4c8526b846e49aa9dfce13263f1fe450352f787762ab294fc6151e8d25bea44864912de140c2898f6d12e5479630a860f1e8d2a2650a850d0a062a247b68a92956f10545529491156d45b62a68f6ca2731f0c38987e4a26f10545549491157d2a8e20a8aa2a2371c4c8504aa3955a52445514f47882a005c0148025003e50d4a4889a49c270ecc4c14d77882a005c0148f471fb635a63c881949ab71f346ad4d638b921e94a5e4d618b921e442c04d5d8f2234226adc63f04064eca684c5cb2dfd33fe336801f04e933e63d2863f038652f2671c1f5286e4e12665c6010bf616d2534c5ef0be24fc2413c5bf19c51b9e315925281df1bc43734001903a209c065800101dd274634e962c85e30af476542e5881227443fc83eb2a3e27443fb82e507d60fb41e78cf92a620f3c1f683eb05ca1fdc4e88cf914d227441e783ed07d60b943fb8cf905e20eec56542f193a20f3c1f683eb05ca1fdc67c87bd0c2614ac1dd8be519961e7c5ab968327c224bc58c858910f206dc922819117c60bc41b9835a99f3184c5718d251a923514295879f278d27464e887f905ca0fac1f68cf90fde351c6c38d8f15de34d45ab893324a246245b881b7248a06445fb8cfd876e348267cc7f719f127463fb89d119f31fbc6c549d193a233363f78d8e93a30b941f583ed079e27443f78d4715de34d46c087c30f3e16e49f34ccb97e24fa45f24bdf8fda362a534c3bb17e9284e08a8ff0917322e425f4a0f80f201f45b24a098776363a4f9c191253d27961dd8d8693bb1dd49f742e585ca0fac3fc8d4313ba0eec5f949e3877635124efc3bb1a91277617289d18ff21fbc6c348fb9a920edc691430f86ea05dc84c42e58fde0c3c17283eb11f62dc46a38d8f1e822fda47dc2e507d623ec5b083bb163123ee1f595330b820c3c1e7941884cf2b74133430f87da0c3c354c7ef1a690c3e1f683eb1a4a0eec5f242e585ca06dc11a929911f60fac1f683cf061e28bc4f989fb141225fc3cf87c30b76186c9f0830f0ff2286a187c235036e49140b9830f05ca4a6447d83eb07da0f3cb6289f713fe28c450589830f3e1f0c2dd861b27c2287c2f294990fe61aa450a430f91f615a40db823507d60fb41e789d10bae491417281ef061e02244ee89df2cc21fe44f18be5076e343a4f1d16d17c63474691861b0b7250824efc029033927760db81ef2a16022469289ff1a22598497b8373221e454c89c9649050e3f124e8c027002a23ec2b481b7046a067492248fb91f608d40db918507d60fb41e782e513a216fc4ee8d2f1b0635043cf87c327c218545f849dd85ca08d40db918507d60fb431f856128fa172c0f581ef2a3206440c4830f010655cc4ee891713e627ec4f5916d226e0bc41b9814f223527764ff8983076e27ba4e8d2991412282c48b8d5e91f708d40db91850ff2286c50f89171af91aa630d855b0c6a27fc5188a1114d207ecb31424d849a1aa447d42e593be27440db82352532277417289e11aba144c6b149e18a4a14346bb49dd846a06dc94c89d113b2278428183eb2c8a278c4ee8ccb0a1a34fc5f783b72d8a34624f1c12f0e312786504850d1425274628181b7046a4a642f280ff044a181c0ff84fb09fa167420b8453204e19d45048a1b0e3e14641728a0f02b2036c4e849df8a0608d44ef85e501fe286c50f84072c89277e0db823525321fe46b08d750a1e1fdc6c249dd8a0606dc11a929905be056407f89dd13c213144ef8a1f141652642828a1093bf175c11a850305be05641f581b713be07aa4f0c2df01fe06dc1f58a13142a35d42e8949513bf4ae495849dda53227746ae85250a3235dc37b8d6893bb4a64283850d0a26356c37b8d6293b3282c2868a1493ab27644ea83eb2e2127564e889d9046a27546798b4906f606a44ee8cd70f3e5bc48c9941d2e1e16842d880ff0f7633345ec8cd10b82248c9e188e711d6333c91b92650fc20754389807300fe334c665854d263d27766688b4919ae17043cf92872e1d27663fb89d893b74fc43db49d9836e0d1411a85d703de542c044971513b647944ec49db8bae27444ea92b893b306dc11a9299248a175c8b78345061e1fe44ec8d0913ca279c67e93bf19d259848b649d9836e4a643cf96f10f7627644ef89e32e2e276a4ecc1b725321e7c4ec966125ee5c4c88780ff13c2384c4ee83b919cd278667c8bde93bb1eec309947b19fd27663dd89dd13c22764b8bc61328f55c563f78cd499ff144c67f5713acc24bdcb22570f99aa1fbcb87571199ae2f646688cc716ae24cc9288923169133e667c83b719c95c3e5ec826319a95c363899688ae17144c389966ca7634ec44994b4d844a181c5a6570983525c2295bc403256e4a2ab84c07b0b860de4b83d54103a94afe16d83d92c064afab82c0e323311f2613e91548f0b1e143e457038aea5b5432ec6870cb95c06b5a87b6adff06442c056fdacfa0c1cb42522f90a648bab7dc1912da121ee0d8887b2c455be63c88912ac0748dc45f87130a2e580a9c8c50b2721130e45b84c289e31c4c27780e909e15bde0d293eaacc712744479662ad7f07d4b5f836aa4eb170c93a5631a43a58c2482c3791209446e88d827b22915bd63d285b4866f1d9c19b5121a19e0a5c85c510fa21e454c89c827b2241443eb7a91170506443ab7ac27d051e))))) (q (q (q (ReplayFast.packedGroup 6 0x26c64e68a150ce619b438e911b138526be20a84191f923d9494d89bb0bde01cc2df850d29121374475854719be270c4d4c6bf109925be4be80db1351252e4be895712de25f44bc8957002e00a44a5823912b235a42e089bf032e0f0c0bc92fd135e1dbc941496f92f219044dc82451eca13841de89ae92af190450a80170052009400f8995136225bc33d89a7130e0f8c3cf8a550f764f842df895694ab19044ca8ef71e8d25be4d88641132a28547098abf12de29543798f36957f07d452b8abf226e4b041eb87ef150d3cde3208995082a25bc6998a551e6e1c4ca488a47245e29424b7c1f507c64f7498e95ff258216fc473896f1f92508279bc7ef14a9384e4d881f5146249844fb49b18c8226544be8a15002e00a4012801f12f227344d8879f1c2626e44a58f370fee270a79bc713265624cc92889230c8625647e489ba9c271e7c320899507b2384c7e489bb088e16fc2869489250e239c4e588bf246e1bcc97589c29c2725e44ac8d6903520de49e189be9ad3105400b80290b9218a49298d691ac1358e1fe93c29ac318a47b34ab7a32e144cb07497d942a25f491489f70832158c88e8ab7130619cc33b866d0cca358c6b08efc9ac72a1c8b78977127a340a6b0c79f0f76281c8b789611246239c91b87e11f2e271a55bcab71305255e4c985c11f92255a55bc4190ac644741e08952955f05e40e8497d92fa08d432084190ac644743fd497d8dee08d466486f70832158c88e897d15570f0466a4a45924625ba4b2c97512de25944bb88e7246e4ef249ec177127a29121aec2ef06b9231e0d280e90a2a231cae74a898c2a07d428a80e9118e4d24b744a7d804a007c4f3c1092509266e32790b692a719cc33b866d0cca3bf24a6c17302f2415455343dd8c56105400b802907ba15f24a4c50b26f913c67cb8ab889c708bc0db929887bb0f74929442b8a264e9c47488b50c1e127420e84bc87bb1e4c0ca41fd9292138c1ee81fd0fde25d20feca15277e0f740fe84f1133614542e0842b11ce48dc5ab8f8b1292138c4a587ef128b044400b801f14aa33e41f681c30ba65a14049894504ee1fdc2aa494b8fde272a4a4c3bb130513ae0bc8a1689c728540fe899b0a2a384c9df83dd09e225b42758a850c264e6c35184e3137113ae4cd83dd1c2625b42e081fd142a14549df84f1082a524453c860f274e13ac47389b9246e2d5c271ca4719f2174c53884e3132125164ba807b152524fe86c90ee89e325dc5578515134e07ec92f83b711d22914424893d06d60eec5508abf0dfe279a0fec1fd27ce13c249ec41502e605e46b08aa88cf71434289899322da2682278c1fd1c262a1a271c4150a1a13c4a4883bb150907f61ee93bf1c26285420a87c309c629f44b689490b8207f44dc867b148e1e7c1ef8991132a508ca0c8a81150a2a248b6949109e229c233dc63f14fa070c67c8d630ba629c4286899109e329e40bc92f91eb20eec54286ff243107f61ee8e1309c625b49df81fd14f9138e271899b0cf613c41ee93bf142a005c33980290cda1fdc38e894b128a24fc49e894d038633e431f85130e26358c2e98ae9032e15540bc90b6929726b44fb863f0386520c5138d6301c6144c389966d142d138e33d84f11336250c4c193bf142a1f0c2e0879f07be2654a11894b035218d40fd941915124aac47388e9246e1fa427188d50ab6267c11a82e51e6d252e7a089a08cf713c49df8a1f03fb0f840fe85c124da33b48e9885711ce24d450a9139231a10ac5448ab689e325841eec67b23ca0f741728aaa87bb4efc4ca84f10cf6285494f84f107ba4efc33d8995142a4bdc4a5893d16a6254a97bd34d10ae24d45ab961f155d4a7e4e0893f139a1454351511fa23e5a5c194911e87bb0f741ef89cca3cb384c50a93bf09e219ec4a48a8714fa14544ca86a3abf22d5a278c67b0bae4efc7098a15004a007c2788949148e3d9467c89b9020e091c35144f18fee13c2555c025003e08c40db8109045513c633d85d7277e28548f28aab1296294c28b8cf9253e2abc4e083cf09e1479633d85d7070e285400b8029004a007c8f2929f1a66251428b82d925ee26c411881b726a608ac52b807301c61c4cb1f9546a5ef49cc1f08a56a53f19cc33b866d0cca06ec3d293fb06e1479620483cf142a005c0148025003e479469989450a2e49cc17289b0a3cb19dc014866d003e06ec7b287a5247e09d41b7831306663c5a33dc67b142a384c9df93c7138f1fdc513499f882a005c0148025003e26fca4889c693374efc50f4995a3ca267c310861b154519ee50a93e911ce19ec289899b274e265233dc67b277e2aba4cdd3e911ce586450a467ba7d2239c9df8a151c264f1c11c85d725ee144c9d389950c863f8c33d849d133606ec67c929913762d4c4c9499b94963f2452749958c264a7a33dcb570a264e9c389867b0c8651fc24e94371336265406a8992a86f2d4c1dd9421011e3f24af187ef195d508620a8a8d29222a4a97bc99f0fde4bda9f4ca1528424fa28f2c61323c9508691b85d716ae44e41f089f719f226b29f4d3bf142a384c9e393e78fde2afc1dd89a6a78f105453e93c7150a524453c860f27ce29c47e48f7314e62a0424e8fe3150d4f9e53e8415278e2a14a488a790c1e4fa491b942127ce26e2a10c5d719f2291c5ab8a86a7d329f428694b314f1) (ReplayFast.packedGroup 6 0xd321aac29d052e40721a6ca070fd6084e51683c1130507f603b8a15128607f41098a310a2a26b493983db0fee281a093c8f31066049a109ca15128614543208415082e154c109834d0faa0d5407489bd138626e44cf82db08564e9c4e689bb11da1c4c2e9848f120e4e821aac2130c82154c00f8025020e28544a185150ce619b4207871d211e1c4c4e683551541103e32089c315360d561238948869b19cc3328700869719043fd42138c82154c00f8025020e28544a186730cda1fbc38e821301d226f44e189cd01ce272a109c5151f4e423a0fec07703fa084c3f789528427281c03b850d142a250c28a8641082a005c33980250cda0d2ca488c3701be084c1a685530e3a0d5432488e7081e2a6c52783d92c05103e28a8983018a3e9c83e4355802e009406f851515422ae44d380c51f2e41f21a6c7eb069701dc4a981fd8a1a1f540fe864106961fec012801f12ad0d2e1a5864103fa154c3098a151286145400b8673004a19b41a6871d01be0d5454d897115424aac38988e72c7e41f4205811522c90d56513861301ce50ec06289a6869b0d340fe8a1514e62a040738a86869b0d2c32083fb04910d2e3ea81fd0c8245bc3fd41fd8fee281c3ea8a1503fa250c3fb834b0c26145432488e714fa48dc1aa834d12ca103cb718a56883f174c24a440f8a2a184c32488e7246e4ef44fb434d840618fc2eb81b7297a1e641a6435595424ef4527434d836e009400f8109045a0f3c9798a308697296c1e0898c842718fc9148f650491039e3088eae80ef084c03b894281cb25e48b7899080ef2854109864100ee0394073834b048e0d344d38a890fee13c21a6c21301ce1904072834b048e1fdc50a88c70bb10d2e07289ac83a31e7c33d40e7942a0394073801f04260094083866d1dea3d9413c907f135a27dc28a9083069a49ca073c0e9135903962868213142a009400f81b701ca042482e40e58832158c88e8a2d146245bc28a8641132a192447392370c7e175c0db94bd0f3233e420a87bb0fc61f841e787132dae25b4071893d01ca039c918899114f235840c883c31471039e00b8029004a007c07340e58a2a005c0148025003e0394073c9870782291a072c5b90ab61eec32089950c92239c91b87e10e2e1c543f188bf11d6175c31a840f246224e45388447292e23542518355035a06cc07292f9266605cc38d40e5883e108440492d92be6157203bc96100ee084c00f850d0de600944f385c1142a145432089950c8a23ac93288e7002e00a46b481970426007c04984190ac61434379911d0c6a0394394855501ce06a450b855b03a2264c223807b251623541a5904283a306a4475926511d246c4473923702f215d493a8a930fae252c54b40e7802e00a4012801f1496261c528807b02f2402a072c0170052065c00f80930c8200940728d331496261c528807b02f240143fb824881cb170428a8641132a1914475926511ce18d400b8029004a007c0d480e5286a264c2ad844711aa1e7c4d340e5835217040728179151a2a9494583790fee29e2072c1a924ea074454787f714e101de37985c1142a145432085d3127a33e44ca864511d6499403b95f51a6501de2e08a150a2a190428686f3127a174c67c8919132a1914475926511d246c447392370ce619b410982490e3a0fac1fd8017005235a40cb845b0832158c88e8211096a07f420a89732c061c4cb1f80e301ce039498c81a1126e26944a68aa7128a42d40e785752dce252c03b85eb0cb524de38985c1081e005c0148025003e1eec995894b29021e743cd8987126e29441f284a10aea1dccae949739552269c52b896f82f2340a4b6cd33157248c4540495787d60424a0e49198de6174c67c893d0b82285428a8641002e00a4012801f132a35a4322819711d6499448c89572dca261a4abc1792dca294248cca15287e3e9c85048c78e26289a379c2130c82285400b8029132a35a412181970de624f44638979137e05e44d848c78b82145432089950c8a239c8e988c7034a4e3c0fa89a10e26269a379c5c10a2a191447391d3002e00a40cb86410486007c04986f3034a4e3c48c81f513251bce4dd8979137e01ec379494b8e261e7c3f0493d8a823db2379c179200919ee38993228427084c286c1fd13fd13ae1e793848427260c4ab82130a1a06ec2eb87a50cda13ac1f4823926f6543c1b8450d9eca17bc0dd85d7082a106491f947103d913ae4ab850d04263d942f78fc9082a10640b984eb09ba02f44ec965489d7190420a80170052151c766819d29221fea109ca150c8225f44ca850d1306291447491b111ce13ac1228017005235a40cb89571462084c28989d9089745b4513421384261c4c4e34213ac2e58fc1098a1712c216e42ba844b0ede0ca494189ee89d7005c0148d69032e2854339866d0cf6151c38e89831462289c38990a109d6258233dc017005235a40cb86410a1a265450a86730cda1bcc38e867b148a23a4475884924ca252c289909d220e1c4c49e8976929725cc4a58aa48cf719ec4d389a10e26441a379cd690c8226543798983148a23a4475884924ca25b44a58a1692db25dc4ba92bb0fee25b24a5c5b903ea0694b6781792606073c05e80e300e60552286c64112fa26544ab8a15002e00a44bc894b12de26bc4ac8d69137e065c0bc89b122da151c4dd850d2139)) (q (ReplayFast.packedGroup 6 0x1a8490382aa8ef71dec51683331e2a3c7424589f70d660a0c7864a2d93b20284a8394cf10ce21b4369824f145a1d8c7d782831edd28b647b824d0d423de4513c48b13ed1dee12989ef13b2180c30085a50b4e3c8c7e58fe906661004245875113ee0ebc7de86b329f60e3c1b78f7f0fde0d246ef42a984a627bc2cd82cb008a1a1c01c841b13b2028405e83170bfe17c41548333144e137424589f70d6628b440c881710e647b4a678fcb1f7a3dfc1c7877a945b032c0888099012a077c02f8f2d022a3bca154c03901423c8c78786d30552219c43591db103a109c065845b0222045404a805f1de1289e12989ef0b360b2c343803913b2028434986030c020ccc1d78a27071e3ef436982a910ce21ac8ed881d084e032c22d81110132077c7984a278d0e00e405085ff0b461d3c7108a2708b6122c21384f9113e229c70e91ed103e0aac06586d30a2e3fa2513c5a50b4e388436586b329f60dbc3f78de31c160b5c7b54a1f8e5253d250bc4b526ad235e1a383892402235a50ac1791739276650a89d91f0a3e2450b82832a0e3da250bc9d91f0a3e2414e8f8e942b27647c28f8905363aa2508c5610ace56d24ecc9d91e9e0b2c5088ea913b23d3c7c4828905423da476a8f8e942327647a782cb13b23d3c2d285991d96166c505c69d0f6d281e3aa870093ff011cadc49f78d1a1d4436549ef8d5a27ba4ecc9d91f1127be2b285630d1a4e5a4f3c6d70e41276613e8f69052e3e3c359950f052a3aa24e6c5a50b321eda4e5c5ff0ac217c49b0843c815301042b18567015255fa4e3cf1903963ae24e1cf0f03963ab24dfc3bd1bb926f61e08d80880b101409d8223048e1fd417649bb8cbe198438f44f58c7a168c27a860a937317fc27c49b18806479c3f249afad2a447a4d6d0a7064e0c9419490a89307194c155496188b64e224a1c7a507ed19961d08a98869b05b40cb4213aa9e2baa00fc34d002f005c03b84190ce6105c33686650e3e13e429787ed0e01005e5138077083219cc20b866d143e005c00f8a070e3e25d451884f901c603fc29c89ad1416163ca43401f802e287c03b8419003e26b41098539284e3dd407189610b82069498189828427007c4d680170cda19cc50f80770832105c50585bf0e3e25d451884f9027e04f42998a110c2250f49cd89f713fe04a61f4840c803f005c03b80ff12e9005e03b84190ce6105c3368129002e155c7dd4017842614b43368673144e04a44ba80e30e3e28c450f89431416254c4798833130623ac9328cdf11d246c447392370a56005c014801f135e26c44b080931ad201ec50b819702f215d4806872d1f9926c603b863d1eca45bc4fb8b5713fd26be095928f00e6178c4b0452d804a007c08289748253289c4a182d9143e250c513852b00ee105420b85d31362038c4c18995135e04a447980c510662844095852d27fd26c650f8943144e01dc8d28a11289623b448380770832105c28091a50e163d345084213943e281c51380770c7a084c50b918d11e6226c4d88f6513ee48841ec8a30936326841098a171306005c0148961032e09240bc82ed2129084e50384152922084a4d7c649143d26865038a2705b6250a4c9c3db2c291df601e877c830700d40c14209815208224c8c615260126362e192b28abb16e42ae45118b8614424bec6112dc51a062de96d486470b143404161864605824bcc12f2a5d15d62de857488531a1c21449778c2a59623c1c7cf0f0525d67d8807692e73f4403b40b98172552a21ac6290869016e209805a92e3170c93b43c9ad660f22006c411001925b628b934a92cb184489649578362549230bc617243d254e2df95b2929b170496547838f4e1e0a4a4c5212c6925160db947d19e524f65c18179180924e63e7935e926f0fcc17283f89233448c146910c90435b6448c88212171246614282832de5231e31495d690430a3c86547c98d0e4842392c7c910421c9414e829b205920863e49029225e0a7c89d47c98f9220841428287209920863e49037051a45523e4c28305160a2481e47c78f621e5e3e387972c6e0a0c14591188f8f1f1cb75828f052e44ca3e3d10d22160a74888479784f60a043e4471d8cc21e5a2fcc1590bf2054a38dc821102d1bce0e1952c8cf71b4c1c782a68cef1854795465b87d603fca0e4645813e03b48f045e38bae08c49a940c38c36030c0be820e8a23144499a45d991ee1f1a2c1c333066a160a2aec17925f914363158d5a89df5b5ca0e444b83ea0862207c51709dd07f6327900a80ef01dc0fe931f143d07f60fe87ed042507f603b8a1e832b173c93540779462143403b81fd081e284450a85070c2212742ae81950f3e53b43cf855d0a0e184431a87130bb217040d4864527c2239c2f188d5088e112a2ecc5d90b7e141c308864511ce22fc7f680e32d8e25822ecc961144e3dcc50541958a0e06544fb455d8a0e06541e785d913ee0f642ae45d98a0e1844a0e91d112c2038c2e0864511ce22fcb1f8fed0e26112e2258a0a8abb08d450341958c7e105400b8029245233e491a92851eca04f42e485d313de06544b08983142e282c0bb90b289e3141c30885870b2219149aa92688857038cb63442181c658fa207c07714220d345138a15135a103c28386110c92239c50396251461103e51886770cca19cc3368a1501ce1fbc77e434d8fee) (q (ReplayFast.packedGroup 6 0x513c9044a45847202240f34a3983725782518c3030ed9285e31485c924a50a46148829505364462148d1550522448a4fbc5cf0ca1208e11881b72cee4a9236ad1b10ae903d60fc81f701ea1b5441149c78a3e1cca4bdc3d927c524ee1e08d4692230ef46884127824e4e9a47ec56f0fb522f60b995ea903758c41b7434d83320d3419e42b5856e4e7415a82070c1502ae0559002902b08cc0db9244900f0cd4a7447d9816604223bfc77f023a04947fd477fa026046c840411fa1ca405c08f906c8ef70b2c8eb47799652147c595474b8efe1db23a0c5c90b691c162e9849087275adc1c946e382fe05dc5d246a580224c5a350d65f244d1a76b4d86ca8b3705ec613456b8d221a3c9294563876e38422acc3b71a8d13ce06d930a897708e40dd9298879b2b7c16d8d1e8727483434e963c8723013cb244323ac620dc213dcf8725e5093e194832711c9020634a834280170f646c640078016001c4ec85a30b4a02041918283050a09ec12782c50d76166c75a427b864609ec1418f5686470e440408f0d0016001c4ec85610b461694162824f23ae1aec7bb874f06461f745ee8f82872302047a5828f1ee1020604083910d660e4c7b1829d1ead0e4e14782931f8d0e46040950f07223a8414d8f5687230a3c1488eb48103001c4ec8081049f095c2b285630dba1a6433e40818d66020414d829f1f8d020635980811d8a0a7475a40818cbe001c4ec8045058a47ca005c0810016001c4ec825713de0d0c12786b51e960a4c7bd40818016001c4ec825704f627bc040400b800e276412b86e30722002c7e38f150aca158c1068bd904c219f435a82871ee10e462b285630d5a1a4c33e400b8016001c4ec86e304ae15942b183910d6a19f4130869d04da4a0ca2b43918016001c4ec86e304ae15942b183930cfa1a4c1c843938d5a0e46141829d1ef5002e00389d90dc6095c16983430016093c0b1c6b50f2d002e2b28563273d001e00381630e96002c12c80070b4a16641c8833513de1eda1c8c00705460b4c05e834305a21b5c34a87dd0e05058e005800702c609644f786a4854b166478341638016096400380a105460c5c2d2859913de058c7f388071faa3c1c106803505a602f41688f5f0d0a217c39f881d17c258ec16d8f3d08125ab20b1c00b000e083405080350246032440d8885017a058c15287310e7e2f82152c25913de1b5c39f82a51ec60a3c13d856b1ef50a9618b86990e063f1c3ea84010799058e12c89ef0dae0a8c16985650ac60b44130867d0d6a058c7e382831ef5058e143829d1ee1002e00386a105460b4c05e85650ac63c4c106800b1f6e1b5c0b182d104c2094c152416392f627bc39f8fb90e622f82005c6a1062e3c4c00388071f66083401a80a1017a002cb1d881923b60a8c3a0839102c6150c25a84cf1f6a0e4c7dc80331d62053479843938d5a27da0b1c2a305a6058c7dc89ef04a60b44382416390b60c5c0b186851ea9058e36b85650ac6094c34c81630cf90e4636b82d30aca158c564893b05a20984152c9ef0cfa3ee40b1c6b5050e3dba005c111022a3bfc798822309e5001e3bc86a101420c5c2ac8561000e3a4c7de8f13299e00d410682a510d621a41c88393103a221406784b526ae3ed47d7833f096e12ec200876f117a0f3449387da800f1de40508561066a001c78a8fcb1f9e00d410694cf10d6207406784b50ef64d5c7e140078016001c1418f7e800f002c3bc833501420a8c2b094cf10d6207414e82831e1a3e0c7bd8035041a001c0b180ce8ef30a8c16980bd05a21de48fe8f0a8ef3002c147827b1ee1002e350800b08023c547d784011f96083401a840101420a8c16980bd0ac2533c435881d019e12d43bc833526ae3f3c3bd8fc28ef30b445ec42a98d12092a005c6a100161acc15486a59e3e0a7478a42a98d4a0e1c1548fb9053a3eba352c31711f9002e350831700161a941c388fc8d4b02841548fbd299e21ac40e963b023e543c75842a9841a0c5c403803501420a8c2b285610ace0c541b08fbf1fba533c435881d051e58ec067829d1eb6047c25a8fd9066a3ae49ab8fe105523f4a005c6a10aca159c78986a5062a002c1b0838b1e311a963508f1305f609ca005c6a11e260a8c18b85611e2a0a3c14e8f0b1e3e0cd4793800b000e522c78d46a185de0e3c1528f15067e0a743d88f1e854b0c5c05082a511fa21ac16a94e68ad71ad4148950f1d69093e2b285632731058e50b8f7681030a1c7b1400b88020a6c47e8e9a800f094c4f789d905521a1c01c841101420c5c349824f0aca158c2b08567138e002c75a8f151f96047c02783330da6533c8f98faf10ce0e3c3b18873102a23dc17c86a1000e03bc365845b0102065a005c2a913b2094c4f789c704a627bc343803901420c5c34985650ac6156414d82831d223b2474d8ea50da6533c02783330d661004433886d10d247cc75880ef10e6476c4888885071e1d8c3658777078a0be4005877908b61f643eb820b02c61a9c352856b084e12dca9549c78ede15bc2cc85a702e607b405083170ac20cfc1068807164e271c75a8fcb023e28b6a6791f52c75271e2b0829b138e0a0c1bd8ea506c2303a154c2a90ef715bc2b0820d17e10aa612989ef0b360b2c343841113b2028412782a9096a12e43bd8fa91e1e3e8c369833309163e544fb838f0ec6) (ReplayFast.packedGroup 6 0x540138253032e0d02807c5bd1681403623c9630a0170f046c54ffb878234d2788c173041a3c444124fed82e620927f0c81324113f7603988249fb30ecc1e08e349fab0fec1de8da69fa708bc2eb92b926a6199c337825504a63cf454d4fd1a58a31527e4c60304493f1e2fb82249f83286c95c4fbf82fe50527dec3b317313eee1e08c8a9f7338a470c93671c453ede1d98b609f6b0f046c34fb381fe47fa4d1c50f13453ec61d983c11c713e9e1d98d429f2f0ecc1e08b9c9f1f0ef41e08c809f130ef41e08dd49ac706946b192ce9f0f2d7c9608b6c9f0b0ecc630493b876624ea7c1c3c118e13dfe1e08b709ef74e1c081802a9ee73bf4942970515d13cde31386509e570ecc1e08e2e9c5b0ecc7164ef38766350276ac4f50b6937fe6a8823d847a2fc2425c7a706d908f63f7823c8fe71754047948e847b3b5479b884b22de31ac6ff87f3047937fe79b884b1ba306ec1f492328fe737446c1423d8fe6360479b884b047a1fe48b78dff196508f64258f3703760fa49198f2b047a3bca7b4c93324a2512a78cc18d1489208e7b288228fe71fcc6be4dcfa7260daa6b9c2af27d9212e3fc884a9abf360c6af8d728b1b14242c64d5f8e2635fa667c04505a1212e4258bf0833f0e040cf4949818a25224bed2652be9212e3f78b6b1ed2212c6b58d7d1b9e357c1f58ccf2ba22ba44be8d2e80b71a9c02d4dcf96d6212c7b48d5f0d6e35ac914823515d2031430f8f730a42512c2e088e9116a3c646e781771eeb4e4c9e24f739ed2357c35b8ef39d0a0f0c6e546b783864a141f586b69abf2dac6af8d7d1de6360a7b6c6050c0e0eaa6afced51afa357c7b4cbf11e6f3cdc6a04e41846a0b7c7204dff9bfe22b47434e4187da1032425c7f9096a35f45aa8bf08b133e2c4738e410b12161c4254f67811e55a27b1c0ff00ed3d7e31f93af1eca5b127adc5d70f6e07b4a8383709eb318549e64f578bea181426e4f4f877633527a6c18d04be0d0a7a5c67500553cf604786ca9e63097c4954b5596aa3cc45aa8f378fde0eec6c04f31876635425aacb5517e13cae0dd96fc9dfb08bc9144b559a8235ac5aa8efc9e470ef46cc4efd9dfa1bfc6674e03a6e22262505c6931415209e03988269c03380c95d8e009e1b0ef46e64ec99d923b347b24eff877a0f046e74b5596aa3c340dd83e924663bfa413c6bf104d3c367868d829e3f0374acb4f0da2de31ac3f78dd18c2a07d49ec8b510f7636025aacbf116aa350263dc3bd18f52d565aa8b6b1e1a374477e4d1b877a346a6e8cd6b1ba2075c68d83bd1aa137466e886f985f61e2c37f86f904cd374678f8e57077a374278fcd512da631aa78dc5132c7d3c367868d409e330f0c68d4f0d96aa2dac77f8d5f87d25acc17d8369074e4a4c91981a105f6248c47592650b82007c66782af055a24ac12f833d0676492c0b9805100861acc0e7965d00fe357a77fc7ef1dab500c68d4b559ad62d5476a8bf11dfb36041e08d509dab34bc76a8bf09def140477ac5b126313b565b58d831246239c91b86150f3e36043dd87e10e161fdc6bf894b1ae655246af85252bed196e11a865a96ab35ac3f78b5517e134161ec83790b823b525aacb551a5e3bd437f8d049deb06a449188f3113623ac93288e710ee17046a8837907b20754b11828508052d5637f8b549de73bd47798c869deb57fc6354ef3a7b24b3a778d2652dcd3b5667084030bb64dfa764c7a50bae06ec17d878b06de0cfc19e87b70d660634349968f0dd647ca762d60b2cf93386918837919c10a06140902894cb0b44ac79500817302e433246f3a4521bca454c7bb0f3e06c41f1922d125a24bc46588790fb65824a0945e1a66e17844544a598e261eec30e849d2d1222dc490919a93530f8489c49a38b8601fc4d444e789ce363a0f4c5d1046606dc0f4498f8c4a4a8a27ac06b0b46182c27a96a09317263c4c58a65078229624c7c98f13460ecc541498f876a0eec4c74da78dc63b1258fc04b2c911b8eab08da68b371b8c2cd8b1e9d8b367c6db83bb17f93ae6172822a9d5f01dc31e93b29d5317dc1d749d593aa3312750d4ad2a16054a74dc7cd075d384e20c8e129d27105c20c84f900ed3a4618087fe9c434f548f94e13882e384c03b4e1d802a009c0cb94c699d31584b644bdb99ca33a45ed8cdb16a6315a709c53d09f5384600a80270339078e0f196471f81358600d800f033933e6b59969900ee33ca260c51b083a13025f0c2e510452f7636b8744974b02c43054ac98f4a0dc255fc81327e21e5a55cc1a529352aa60089452954f169c2d2836c8c2f127430b4aa585a6049408c906495431acca87929a95372a6c89090ca95372a6c87b827d21852a6e140828b217d2a6680782812021275e35f89d6952f14ac9d4918895274cf42384a8f803e208a546c6252ac52a26295873a94e7204ca87433794fa0cdc53990a30026510a19bca7d2d260cdc331952714a9294653e8a5114aa0d9c52b4a5194a229f6544831914fa0c9419490bd2d6e43c2544d0ed25220c7c19090992d6e43ea53ed0ed064e425a539d0a329d2295a400c66b1001296e1d394050759295e52b90bf065a426252bc325064e424252aca55065e0ca485f4a55a1f60c948634a51949e428c8ec8013100d293e027951d1497198c134493f927e43641c590d48de7505c0e1822b0de6)))) (q (q (ReplayFast.packedGroup 6 0x17ac9e28a0c928316e48c688e9236215cc20888e7246e2b844a08ae70f3e48c428f84890f821efc387865c95b70fec1e783d909de2b84b828d2a939f06dc56d8cc5139e20ba764c1d7231a23cc419889b07f634dc5788cd70dfe35c48cc80e309de0f3c9e54dd98f4a5a024bdcf632d89084e0858341042625ec7d34d798f4a06ec7ad4a1da75e3b2250dc79f274525ee6c483fb143631b476483db1a624c744afc8912441084e1a0810b1b123e9c50d80172d8a2bac10981b703ae34c41ec8cd10dfe35b4062852312f605cc4af8893279525ee4128073025a5af49e5495f909203141ec861b041e17ac91889350df3226c9e543418df233bc37c83412b3a358c4aec3bd18b91be64bd810b06821be45b98fb70f160c5c3ea861b166625744af81f52a9a2d449178f870f821efc38782fb254e19724bdcb6d0df30d0437c897b1ac63e124bdcfa70df3042c1a087d5143a25ec3c584e10c3615a46bc918d1ac623a462f91b10f4a1be417d868118ce0cfc19e841d009e31940cb85d30ace06fc6dec2f906dd35e68618c6c943b36246b18c7286830d0450e89118766244250ec341143a33be1de8b5c943b0d04ad785690332042c3ea817912f628741fd95a7250a48a4071824901fe0ef4b858d18943b0fec69892852452092407f813b0e4635d4389953b21590d0650e83411f6d241617683fe8683042c50e89051f4e0ecc69281c30ad21e2c1a087850f4a186c8c688e923621a0420d83b311e6226c2de8179002e331c37f8d3d05ae0e0c9b2840319ba34ec1e7807306e24bbc657c6b323292976aa89194920b225c08587d512f60ecc4828b98943b042c0eb8a1d14ba2d7caae810b1a622b84662918d0a561bfc4798d2b106632b603c945894bb042c0eb8a1d16be042c50e817903ae34c4662918d0dfe239c4798d2b117e226c16b8383121a100c0d08593079e4c6407180ff25c634b250ec10b0faa225c4bd83d916da28668c688f3113648824bdc17906f206a44868a1d1432254244bcb7302f20de40d4890d1b1120be1de918d11e620cc29585b905b6186c3cf83d912f612243e087bf0e1e19740b9820d27691a8e18b82db0faa186c3cf83d9105e16e48c6852b12f61a8c24488f30bd61f043df870f10661bfc78885b90c364be49e2841114ba1972417c3d905b6186c1d986ff1c3e031429193cb1122224c44b9237109220bc91894590bd601cc7f6820e96030ecc1de8da8956b0ecc5cf4ab18766568a557c1b9010607ba25fc41d097d28ae10684be92e732b498a8ca8929f0ef463e474b8f9a1e84181874a921f323c20e8c90920b4634479889b1bb120ae3c592d08217042c49d47e78a523f32273cfc92d390596a9c802a82170f046c583c12aae25cc85981650782363c57782db0b9e18ec1fd882b05da1f9c6388d350f4a06ec17d836f05f2168c2ff8f2d0c9e042c48284f88217139c0854905a94e13ea416c5230b7601f435f841d28b220b423947e785b61f9c1bb957a8fcf1e7c1ec834505b636f491092bf1122225c6589237105e1f9c3858905195e148c8cc945901c601f48d18caa920b59ccaa480e3213a32aa415d4b105b6173c1fd923519de5a340db8233102a0f3c9a9818d00e620ac6838e7305da41a486f80c506ee37e2415c2db01c6005c5158d651ef614a46bc812b2c0620aa41ec52f094e527413a84530d6a4b9a085d5770e46042c84447e9a57a0cea355c52f25cd0be62da88132ce105961e08b710782555c0b283c11b1e48d48618c7082cb0e1c2ad83c1129e3a3c5df8ab5156234cc31b85bd07b21e7c55781a906f2241441e883f24ca40b443b923711aa46c4343835b2c461aac1de87630b7a18dc30d855b2e061ddc3e0890f0fd20ae436882f902ca17b24a8c6370ab606a42de879f155e20f446a83d906f221dcb1186ab120a0d6c3b1883f236248dc30d83bd214e48c24a7c3c116e225cc1e08d8f129e0b6c69a83d9155e0de4aa0494f8c6e186c2ad8ac712a2253c58085bd155e06a41bc890507b21e7c85a465da31a23a48d885b911ca19742b9509797863a346b18cc0927b05fc49e4ec587b242dc0fa919d25822eea6dec3771915206e0db85d70f4a3d7c91f967d09c6159c0b6881a99970f04665497392e624ea665c3b31c792ace365879692e742cc2e7897315661e941e08ec503764ebca4c823b03de48fc94c8089010605cc6c58073077a576c35c8dbd212e371235cc80f03760beca58836f0056543c15686b919960eba762c3c11b1e3b148618b70a18f0714495880f2a7d430e1ed90bd83ea05e42de838327ed3b168598ab32dba3e0a5efc1bb0f4a48cc7624ab3878234d485990bd0782363c1de8ab3263a22445ef8dd987b24882559c97321862acc65f96c51bb1430e638823b0b9e0fec2f292f10e46139c16b90e9026e4d4a85ec3c11b1e34d46c590b3217a42dc8ce8b70a17b1e7c1ec85e509ce1f9c497926516e22abe2de8aaea16f1e7c1ec86370c36156c4e289c9168a16f40d48905155e0de485ac83d107e0ef443b923711aa46c4b11835b0fc61f9c35587630d9e5c0a859c3fb0ff542a61c18b44a14f1f04b8150a1a5762e2a84ec5292659425e35f93c8a123038c22550838d7e11ca47ac5bb11e941fe37e94b8a05b186c94492250d01116600d81b508b13e5e3f58f96a0530ddc5c4434184b2) (q (ReplayFast.packedGroup 6 0x283614281d4897f12fc3f6834093fb1584ac791fa897f12fc00583410faa44dc6c48d830ac218ac2bd949100a228340db822f0312461451189fd275e245a511c1b7045e461431f82030f9a005cb2f860b1e9612ca506d5ad0af605cc3c4862b0b922934a188a63141a288c5c64a4d8f9a080c7808a4c94c71e947b04a4d8c7e18ac10185610af6524402887890b921d2c9c491eb2b1e498c33e8a498d861eda517c5192bed28ae9d78f65122d14c62988ab4944b4d543244a239246170447592651a464eec69b4a21836e08bc4f949ed89f601da3f4c41b17911f0600589bc897f065400589ed0fd612d43e084bf199514c650c83b31bd112fe1018531036e08bc00b965f28fa461403b84bf004e245a298c5c90ac2151c31f853114421e940e1922907de4a143f4813506461b24ab64a219b1228845b981771a4528865068d3694330de4a0645319ad2080c91a96d10f2205cc50b92570836362430a8a2f0a6228345c68df71bfa01fc9994a0d86ee50345b949fd87f60fcc5178cf293db002c85995ad096a18fc10187cd0f8215844abc56d2921225e376946e9027150cb0d40f781b603dc25582ad235d1fa607f8ef51f651f065aa8e868f7f1684112459f9f8e1942137c2ef12ad084e3f4833c82fb0bec92483690b3e2a9c157881327f503ae15782ad0cfa00ac3d494e28017002c3fa89ed0016084c07587eb02fa089e7c483bd257634820d7c08f0a9a5ae20bec3c10fd60ef464040eb80161fd40be831713da002c30d87eb044e07d41ed83c104de4e6c917918d16a2239c2f387c10f7e474c2c79385035e06ac55586f701c6463447488b50e16299c531861b0ad2388c0758e29256a3864aa293650a3228aa137c7eb1fb1089e1098f8502fb002c3fa800b112e1faca5884e10bae084c1fd817d0f4a4ebc0dd82fb1eca0dbc17c86010c06089c5558ed9055e0ab4925826f005619760c6825f067505f64f6800b042627f43f583c102fa16e49ee8d3482fb1fac7da40eba31a23a445a861b0a0e1c5c075865d02fa083496c8423234d27f61e087eb18e127b600587eb068126fe1e089be92a31e8c3d080ee91370be41b8489780161fac0058213112e27b444d895116661e948c688eb24ca05e42ae876f24e20f048548cab00fe07324f6c00b0426225c3fa890507b642f45b649d380fe40524e7c8ad16bd254695d96d316e1225e4a888969137190444d89cf21422cda4e7d6d31f75254632083c1212d24465dd83c316fd24161e08cba91370f0476248978fea0f04746421380161fac109481b86ee0df46cd421380161fd4109893a89cf06dc31f93871ef6139c01542278f4a175cb0e4213842606dc2eb8569044e1e9491a83ef250a3d841b883092cf64822113c22706823ed48c688f311360f045778d3507b24f2a25fca2f084b007c01542278426109400b8227079e206caad8077045e06dc2eb92b9248a12fc27181730b724d9454a8a4928322a4240dc81b112e0ef46e08d95295e371244bce791cf63efc6e3481b80ee175c95c84bf153a2a7ca578a4c897f01dc2eb8fc0884b002c37b8aaa8427002c3fa800b0fd624ec109955a86830f046c74213842648d47fd4213912e084c5b893bd126649448c68b6c842706a41e083792786361a085d1e90ab9002e08587ed001503d676a9284802f03fcb63400b81ea3614ad58d8d231a23cc44d85b90216186c1fd800b18de358c5a9943d16de351450e8d328017042c00b8a2306822dbcb62821315da002c9e54341944228946c687d512a2084e1d98d3303ae351207ac0f512220d0407a82132b5e042cacf8425275e005c2eb87d5077a56bc21281bb231a239c30d83fb13da27a462e81f52aa62d44917858f2c4a1f043df870b0e1e038c68c865d02e650a40f581ed048e02240a69254884b16e430d83bd18ba50f4687421381ea084c48843cd836e18fc2eb822f204e206c0ff93de84270d040db80f50bae56748c688f31066084c9428efd01c610943b788e502e605fc0f68adf079a47da212c7a5250a06dc1f783710bae21943db421382160d0407a95af2b3a175c1098a192b4d084e8c688f310661f541e78227084a1bfc56d40f58682042c10980f5097e0fec1fa918d11d246c442488e723a616e43c5861b2b5a24143d281bb1eb60ecc0b98c6113f227f44728573296e07d41ed8b51245e163c9c286870072027c3e087bf0e1e06bc0d592d8920b0ecc63086a3a87a349225fc3fb01ea042c1a08a1d07ee084c8c688e723a61a8c25f8247120912fe4bd918d11e6226c47488b511ce474c18b87d50c363f4437f89cf18be27d44f88d2b03ea2d44917858f2c4a147c2f387c10f7e1c2c38780e31a5a19748d0820d097e34a24e7d22112f70fec1ec8f8d18bd1a8e63991971a6d03d607a8341036e084c8c688ed120e042c3c585d7002e3f4cad68b5b07662b8c16d852b0d4634943d292d4905f25ecb6340f582161f341018f0103ae0d040db8213231a23cc419889b0bae1f5400b96c51d9203d40b9882500e6109437f8adb105e0b6c2958941841a04b2417d22115c110964e989ce81eb075c0db8211231a23cc41988e92362212447385b9062e1f5430d85730822273c37f8adb12820b6c2959603105e27c4695919906d61094a2c805901e920be2dc861b231a23a48d885730822239c91b9231105e) (ReplayFast.packedGroup 6 0xf04abe81f507b6085c428887924ca0fec7ec8a9d177638141bc879f25160d6c73582ef24ae39dc67181732ae249621a0c945149a0d022f5c5eb12091ba61e08cc117861ba47464a21a4ae2ec24dfc5d70f220644b7d8d5d03ce4dac51e422781ea3e0a0d7ca21035e089c0d789be944306bc07a8f8e93a714149864915877a2e0a362cdd707863a3210cc3c3144106be07a87c1216617241fd84e10f2206bc3d29479238a49c4122875b0d8a1d6454a815b02ba038c05e8ac502e6274c8ea81f50432213c424820f1556036c4bb421983ea4c1448a821893a70fec12287a524e20f045a290a913a632aa562c7910b925b4499c8580956f2d046548ab580fe0e0c80a4a958ac2463c8d541af8f821e448598a9503225bec6ae92db011e1b249ae81ae953f38149728e34952b03d47da85eb07821ba45b845eb878217aa548c3832051298e0c788c69443366c4568dd692e318545be8ab716e9224e1e18c5c902b16fc59d46e9ada64b3c1eb8e088bd72d1464586e9198114c632489530a3e56545c8437f834a0dfa259c3bd1b950d067008c8681eb03d43f6834086bf0f64670434180160d7c07a893b137a0d04aad819110290d064de83410782555c3fa923516e2550c3c88fdb122605cc57784b31a6a0f641bc8ce1080617ac449884906d635ba259c42d1a6a0f64b848d6481eb0d7c005853101ea2a4451084b31de60ecc571895b0af605cc1d99491083618541de87eb19b6369429593cd11d24d0437f8da08967288431f83fb04922a542b085c90c561e242bd949107ba0144259942f0d4a57049fe801b02d208944b887a50b6a042427a84532b1e1f2a4b8c57b02e625c41d98a6292e30ecc1de8a1916ed12ce2bd81730766524420d85c907ba12cc54f8ab5170a248c47488eb19be49943f58d330a564d046f1962f1bc253544b84ab58766185450c8f97169e2e6c29593cd11d24d0437f8b92953f2bf450c8ac4952b28845748b5528960ecc5cb88f3106614843f595e71959288655887d5154628846be84b307663792510ca951c5a0ecc51081a906f215ec0b983d9153e0b6c95b8ce1080638542f588932c5e21241b58e1e953f1fac7194a9587662c0a548c0f512751be62e487912d9503d6298835f0c7e002c1018a910f9a1be42eb81b7153e2a542b0862b0af652444ab8173083603d469886150fd634cc1de8af30ada14ac9e693771b2903d6101863f01e92a5654f86f915d235f45aa944b11e620cc3f583bd152a36647b98dcc953f1be40db85d70f9a080c31f8a9f0ac2143431587890af652440c78f012b1e15b48f5938924c612143db4a9f8df206dc5748d7d16aa512c47388e911e648dc4248833246217ac1b58b550a420b5478846f98f9a080c31f83fb04922a7c37c83fb049248a469746f987f609243e682030c7e1be454fc5610b92143431587890af652444ab860b2b821a94028942f25ea006c82e810909ea12b42da958f24c51be61ec8ae91afa2d54a2586f911e52a46298835f00162a4454f81b70782555c1fd81911aba289420a87fb1556531c4a84a9f86be0fec12492291ff614c47da83c10dd22dc254ec3c116292a4677f8ae91afa2a4454ad2351a5d2a465aa944b11ce48dc9de8d80949b4ef43748bb4928b0f047424531801625145268a670a62256c58045319b12524420a853109662c02298c57b02e614c2533c3b31c6129364a2893a944b17243c88191144a357251ed4750f6d2896b7d9476928b0d7c31f800b0406360c2b083410f9a18ac2bd949112ae182c0b9841b077a375c57d87eb099218546ed8dc70a564ddc9e640f58f4a03d2417c561086a18a42f2d1bd2ce912fe3d19263237a4c22219c507144a50221d5c4330b010d7e00584bf06be0eac0ca82370bca1fb43fa85cf1e565594311882f128a3f54506c791249a15ac8e249459a660f046f38dfb1bf237d41ea9433227120be1e083b31f6238a47118e1907b24cfa1d5c7ed137a18fc3fa85cf0fda188c101819513f90d7e25f863f00160d7c1d5882f141a28f44a283b3149a06dc11791851456298e1de8d90949b0ecc4178b60928b28f4a488415105e0fec1a283b3077a2ddc51a822f07e6251251ec82f0766256c5b04a2192b63ef2506c35f105e3f541af882f144255bc5b8482f905e28342bd949100a2080c3e6850d036e08bcb2f8189230a3c040154a0d905e255c677482f877a0f047bf8a211a410eae00584bf06be0eac1d983bd12763e9c3748d11039217241ee84b31a491ba649188eb24ca239c43b85c107b20de40d48d05141a588a259d4910f1218ac2e485610c7e1e940e191c527e2528434884850f961ba492643ab8392002c25f835f0b92158431f8203096628f43e6850d0c561e242bd9491105e3c04a17943100a205a41d58e9b2b1e15b48f593890172498ca6c4a3d87820ef46909235147a06a469a4a3d870634d449188eb24ca17040ea88e710ee0f6468282852c45255e286882e8967080c0e4800b097e0d7c2e485610c7e255c1de8f89147a28fc67287cd0c561e242bd94910dfe182ca1786a500a21bec37581692712498ca6c84b292af002c25f835f07822a8c7da882f8406158431f87cd12ae29321afcef31a3626f41af81d71a5d0d7e4de87cd04063c044178b6b03520de41ec879f1afa34142e0892311ce23ac43b926506be))) (q (ReplayFast.packedGroup 6 0x111c2f0494f8a5e4ba24a2c83f24e924ee08c8470922b002c6aa482387da5acc31f8822921b002c6894905801635620e6c00b16c5015617d878500aa171c0e648ff92565362477c07701fe384c4ba42fd830e0bf496f482b802220aa463d25b23e121ee3898f1a90f3186c30f8d6a90a755d40ad482b89564d8240dd3d107591f2628596be8f8300f43e446e3aabe1b8a3a5c333149d1ba63e78a308d03186c34046a5847a309a2f5c5cb14c5179e02696e08b1f564cb4845798baa5ad2298c66b2cf513ae32f969a821b18dc08644e1882a42c2258c5ad24f5096e039825a87834f3cb4f811914250ef6402849687671f3cac1437f840e12ac93f436d8666244a1a0c193118d07c60f889a884cf0a841484227831250a20e6c7cd218e29720d7c49d13a503d607f91a08017002c3fa81af039a03d411383c10f1251e4aab4227839a1e940d7800b01ea06ec8e386230ac2173c31d8fdb0f6e15ac23a96c081eb002c07a87ed201503d60d783c101ea1e443c4955681eb0f040d7800b01ea073411387ed2aad089e11387ed1b1e24ec1ed87ed12263f6c0288d770c46173c31d82fb05ae15e4129826723a62244201838316e1099e49c87a50ac247142b583410d9646f433e8485038a099c4954341a7e21acc0d084eb24b9099e40784b084c706840e741cd801606bc0e683c10fda188cb619556844f0f043f68c70839b002c0e687ed2ab5073611381af00161e4448987ed02e6098c69983d7232e0f044288bbf1d1e49941bc957b10f60a140e642638016089c3f681f504c60f04abe8e0917160f6c43c426387ae465c8e9895e844f002c3f68226835f002c3f687c0801706bc3f581af01ea002c131826706820dfc1b6895d076613841de8da507ba339a270c3bd0af61e241d985c90f4a1edc0dd949100a215841fd84e11b520f6c5ed86ff1b424e24969851f090a0fd47eb44e187ba330a259c4850d390db64ae83bd0f4a15ec3c4862b0b9250c4ae09491082a0144352892b06da0ecc5bb878316961bfc9c48a4923290db696783cf06d90dfe1a0826306fe0ef46728ab107bb172431587890f4a1edc2b593af292210542bd87830dfe48f4361919486ff15ecae09491082a0144352892b27fa1e2431585c928620fec12283dd156215eca4880510b9215843c1837e87bb0ef4672437f882a1bfc74d9389232a0b04aa8953b1e5d0d061318d1a84cf03d40d7800b04c6099c1a0857b292201441bf83dd03ea1854a48841b09660f6c5a885e709c234cc1de8cd90dfe365428f86491f0212f2270c3db0af6062430a949100a210540b981b1077a4f7450d96110b7e1c2c2708a4119ce36ec37f8dc319c6141c57c8dc926c64682270c6152c220ef428f8cc30dfe345a259c4b3077a3672259c1f50c2a0f5c1de88ff2442376a1eecc7307ba0ef463f43dd98be18541ec83bd18ae1bfc63c851f11dd0dfe30a81730c5615849fe83dd03ea0ecc1bf83db2da62d445c087b909662e143e696d309660ef45ba44b3ada618541de961112e2147c9518b7a86ff24541bf8a191b390f761ee83bd18e90f761de8a1916690d064a78dd303ea206c1de95a91b35099e13184b30c2a2d5463d8f0d0a3e192447391d3232e3c8a131c3fb09c21e2c1a086150bd61e943a585610b9218ac2bd949128f247141ee856b02e6064c0c582670dd20ecc41596d3173625a429888e704c6163c42996250dfe038c3858b9525a64952415c945173d1ba630a83b316720e0c2e08cdd121a01fc0d08485191d099e3c582fb0dd2099a3a5c3410bd618541fd874b18d62874533939b1a811d2e1a085eb0e9620acb698b6a90572edc96783cf07a620ac718474b996a32dc59f89bd079e0f544158c948bd70d042f589050af605cc4ad898d2da62dbc30a96d3273615ec0c9895b0b920f74a48862b0f160fec13186ff2712563c3758993170a258c3a591951443498c524499393260f6c910498d83ea18544c683d7143223fc9108bc0931b2e344a2c383282124162bd817312b624144a2898d166e26f649182d7070648ea4c6c61507f62864910826311321bfc928967f167924164ad857b02e625ec48249459a6628645a14905991a28645a345eb868218545aa89050bd635fa482cc87196a32dc28f83d911df380c91045eb8c2a2d5428f864911ce474c8cb8d2e86831e2c3ea83fb15460d046be85c90c5615eca489479238a15ac0c985eb03ea0ecc1318d8907b61ba47198b99034a21e616b838311dd1ba63c582fb0dfe0cf4375938904a61b0cb4745eb87f6091465c8b4107060b5c86f83b3192e316c17d82cb06790d066be8c6d2a7a07d44ad8a9106822a445c495a917710d060fa81a52a7623ba0d7c0f5001606bc1a090b32ab61e941fd82470bd61ba44de85c90f2226fc8e292710eb602641e08879120a2eac16a807d20252416b6981a51cde0e0c4c64879962e5b4c56346e98f4a0fec1238c6b0f2226fc93880990dd20f045a290a900f24052374c09915822ad456b45eb87f6091c2f587a507823a1458a8e8d0f2226fc1ed9271177639ac0d2838305aa4ada2f5c7a519661e444df927101322ada1a0d55b01ea0fec0d7824700160d044df89bc86b73da49de434187821ba42f581f507b655f410b91d310ae239c49a83410b921e441ad86152da6191c3248ac70b7e14845108baa86b7) (q (ReplayFast.packedGroup 6 0x172450644f58b5213d21aec31714a1098e41a882883834c6477b81c10be612bc37c41a38a0e2eca006c7ef001a362c00681a3124623ac93285c105ca334cae8826283472dbc006c1a319aa00344b482d915dd068e006891d03460b6457841a3923a068c00689d505b2248c473923719662b843cf932b0e5e06a449188e710ee18541bd8d03235a05cc142835d067d275691a83bb05b22b8a48ec00d05a608d465a41a3801a32e416c8ac2801b00340d18d8a8bbf05cc0bc83430f2208f20d1c00d03462dbc49188eb24ca1704131c2631a6657d45764263a46a278a0d1c00d0346248c473923704c6342cae883eb077638ea131c2631a664d6c1e795d119a5098e11a8e4124520eec67d41a396b257441f583bb173500360068cd50346098c5b88615195a34d2131c96919a9068e31f83ed038648d47208b710f4a0dc46a38d8f15de28a449188eb24ca23a48d8884911ce17046138079047a2a5c3408179039e069c2ca81a30bbd00364ea8a0f001a277c30a82631a6e580457842639966247413186152c012b9e0628dce84c701e429583eb124623cc41988eb24ca170454b945901c634ac98c897104c52476570879f124623b448388eb24ca239c43b85c11a0605cc4b8833f15ce0bbc28f891d0e75277e65289df0b821854b008b68994b0eec6924b6995c632945704a0f93aa0034ab783eb0c2a2b0c5af8b730a563d643cf87bb11ce23a44799237116a20cc4a587e116d21c2c65b8ef701c6283a65bc49b094e4a345b34a0f929204ac5b39549141d27e6a56827103824c62006c63f07da070c91a8cb707761e941b88ae30a5627e449188f3106623ac9328cdf11d246c42e08c27047a01e434081790aba2a5c0968687039e30bc0d381a3001932de91a956e93ab32dc17295d113a932e617295d1169132de11a83ed19f2070c72087a5001e0dc470b8274996b0b942064cb38ede1e442ae823c995b58045774b278b721704593445f8ab605e434088d508be073a654c7c319512a065408a7f2d8932a6292864328f623ac3cc859119be4ca2653c9151ab23544b858d4e98f72d4c63d4ca5a5fe2d5a50aca15184105960db96af02c9274e0db89d3254932564568de499132f5c0058ca6990f06ec9194c7f994a002c5e84b89991250045c4495f92be2fda63dd3dd1bcd31e65a98c7098d74614477929698b7170458c47798ef22c8a62bc5b91c8530be03f85250d7e3f32613c5610b920be25f6c7910b9247125edc781264911a62e48469142d1fa623987e9039d2f262ad861911652f0629385211c7d2efe14e8283219d2ee60c983ab8b8e0eaa467c00b1a4d22e646785e91171130606284c083973a540038eac806300c40e54bb78f761f0c6104bb5801635325d8c7a503760dba5d5c00b15c917863dd85e0972f340467588ad19a9296652c8c2a972701948e14b919c962d5c6f54b8da942532c0684b819c5238bc3898fb896ff018403291c696fb1af48e24b7b8b7a05e40e74b7780162f9a5b5c00b17c5112e31196c2842b07d42258215079e4eb24d1d3ab0d010b9e35f82e713452d6e4c98d5896a3019c0e34b4f81c64c1a47fd4c911fd07c60f8933a96971c4c5924b438cd219ac3e943d580160f525a0c00b17d92cfe0058bf4967b04740918fee967704848304b3787b62f1259ac00b17d52c4e58990670242423a589c11b022641f2162c2c523ad2c0e0d285c1260528be3088a2e96031b5c75e4a7b838e0caa4cec6dd058a1a64710441988322672097c12f268528767318e691cea141473e476d8f961db48ca49ed9cbe287220cc00b14f506f60de91f8882f105c20c89ec95f7002c7264af98ba61daa4e5c487008e1b2c4e5946709d52b063498ef90d6654140378ac08067476c01940718b6601c2579c45b0aad2ba6572800b1595245648a8bf495b7018475f4a91808a53a23a3c0450e8e122c2aa80951522393a56bd20d0f264d5a562cd5300162fca560c06d1ff12ade2aa8e4f0aad2ad62e980988dc31ab4391871f13761b84988921a9563129ca4e4a4d81422a723a0c5610e8107960f281dd0b69237e5268bf49107006400880968ed718fc90b43a5874a1dac18a46e5808a220a068c92b06dd03363728bc48007033400180d08e87025404c85d72d391c0e22d843e820b044408241cb8396060215ac6d70e860b0446f82b50f9a26ec38147b3806e1eca15fc2bf27712a4602f8a908e8f122c3a3404180c60102555c48123e11d1e3a38a66808301040a18eba95471a641658eca953b00e48ee8426952304e404a4a678d5a33da531c09f0226032252eca5d2a9e0b6472c4a5d96260b5c5864a59ab8630ba527cbe907ab2f9c1ea8bf8949b2fa416d8aca947b3df45fc4a1d9cc2399428d8e7081e31c6c078490f943a3622372cacb01d22fba15dc90f192902de36e86e5016e0aea518d1f5299d13a624e84e892c7127438984e98a1213a2460c07b0b86337c932896289d318dc45988c1125a5a1c2744a1d8e2635d250cd51105f1284e11a922893a7593411549bda86250bc0df9684935308e416f812892630f8ca7c48c58016353a207c40f0e264e3c4b68595118a24c499549939aaa1c4c6a7498d801634e240dd1bd103525c60b981792bf608f24b4c2e52ba1258e98992748bc3143c2e1879f0bc1257e0058d5692bb142452c45e18e26) (ReplayFast.packedGroup 6 0x3f22138c177069507fe32185250d7e51aa0cfc19f070e05dc006800b03fe094c33c93af076e28dc3c5946483ff067c00681b7045e05dc30a800b03fe09c41db8d931b6a36e45ab879f07be1f0c499947b24a236ac1728daf01fe2d32172cfe30a2612749d38dad2c5e36c2138c1b7045e461431f88d71eca0f320ffc5d7045e26fc7af878b15025b1453c84e326a6291c5438a710b7201cc1ef8ca8833f00340bb83870016262c1dd83b70bae36dc54292b882ef1fdc0bb419d9bce0f0c6c8417785ca00342f192130086175c0cf811102ee08c40db863f271a505c11585f70c06017ca15809503fe06740ea8925153507fe0068231036e178c909804302e604440bb916f0c7e27cc0e6840d047a23943b78aa328c90756b5b920d009e51420cfc7ef033e00348b78a2315dd07362b287a103aa1d0a0cfc00d02ee08c40db8615033e07fc4f981cd0479067e0068317046206dc75c863f001a175c0bb8231036e117c55788ef230a484c2f1804304e2062448b95730cce19bc0cf41ff8bc645bc11881b709c60eac1158225079e07fc6358a43146a28ec5198a410f863f7a1d5c63f036e175c1188aaf2426178c0219647285623bc8c2827113d6245a138c5e301fe23bc0db823109c6484c02185d70c7e38440ce964f08b20eac2eb960d2a1209c43d18a690f6d09c61388661033f3cf40cf44598bae19ac3d084588757384402196472c1a54248f582710f46276a138c67d0d1a067a114c7a324dd07562eb87810f425c020e6c5b9046206dc4f996af2426178c02185d722de19042718c6b0fde2abc13882590cce19bc12986750cf2110479e821328ca1c7c8d888e9274e140c0cf82250bee181c27e89e309e613720cfc1370f2d05de411800d801600340bb819f124607342e08228839b19040ea800d049248a40bb800b2b8d067e00681cc82ef12cc006c7ef001900ce03c82d9152d003637980330756248c4759265001a05dc0cf400d801a3482379c03303aa2bba019c3c30066003469143e5855a296a019c6f3118a0f0c3fb80330756003430a8d1f0a560f941f5863f0e1f070c276c7a509d900ce1d5800d047a185468f852b00660f969c58d0e806714ac4f589e9003e248c47491b10d0215740bc83eb070e23b448388eb24ca337c45a884911ce48dc108861500160d140e192852d0a1e94071830706e221ec0348d19020200ac0168ae70a561dc43b985c100661c3c386939500f61afc3f340338f764cac3f287330b2a0f940e78033111923161e181d5001a2b7a379c6f3076e351c1e186f3801a348400683bb1a21196e1e18b0487571fbc1d544ed984e0dc20d1c4ed0a3e068a276cbaf0a262eb2114c8eb24ca13b20eac22903aa003448687eb00160f0c6ab44b3801a2432114c7f703ab12cc114892311d649942e081d5001a002c68984eda776349a259c1d5122a0754114834b1246239c45f800b09664a1491480e3027a03fc3918a0f118a144ca03887b09da3fa4725849b223912ce00681d5046b002cae4422980162d8c0eac7ef046a00341d585c11246239c475926503aa080c1f58a130cb6464c11481a101c612cc9dd8d1f01c6348c43d8d188967248c4738d332936367443d8d9683ab0eac00681d5001a12cc49188eb24ca17049dd8d111e8217961dd8ddc8967003468783b71a490eae00683aa88bf546413985610a610ef65e183c317050eae5ae83c316e1075611a83ed0de5070600595911ca903d60058b691bbd003625980f515da00340eb800b12ae070446740f78b02106cadf40f58966190400680f504922bb407b892311d64994b728ae881ef48a446740f5958603d4259923515da003422f800b124623ac93285e503521e442e488ef0b82280c6ac8d5701ee5064681837b1a9a0f3c0b981d5145e49640398d4b253a50b42a686c907560c0415683bc8bcb48d4693445f919e002c0e0c96f1aa103d62598aed001a002c07a8a03246a248c47392370b82002c69388ef1ab2355c6aa94190f3e1eec4a583cf2656353c38580ff038103d6259923515da248c475926511d246c447385c1001a18cc46781a9246e002c6ac8d571aaa35443dd879f1296117c9958d4f1a961c2c07a40f78b921e442b082030c7e03dcafd84350c520d042f292ad097e115c3b54b69877637c24c6c135049112ce561800d16d212cc576898d00162ecc2bd8173194a340c6f94ca580163d046934bb3994a002c5d9896f1be512ce5b487eb001a18fc00581c3096632b469c44b38f4a15842bd949117da064c34884b2995b2b0c576800d00163564652c00b1aa21f0c49188e9236221240fd86150c66002c2ad96cf0d0222cc25b86ff1a992ece0058def1e82395a5bec3bb1aad2da6006800b1aae0034005958696b7174c5be45e58f2215843148435097e1ba42f24aed801a0732561c00d1543002c6644a63803e4ab2425c2ff1095294693296e49457461ca2e8a298a425162511c3bb15c500363fb800c943b1424b864a0f8e522d6a41ac31b1069283620b938093c727b450e49df805e298a409c5d310252756a818f1681d7095c075491d9ab6288a25fc5a5097d1916074864486ff008c1bf4337862e0cda416c2d91059235e0dd8a2a879b4ebc1e644598ace11620f1c04303c521de5508ef8906b0ff446b4001813e0002298c7a30a6110ce30884329053)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12842ca879d0f36040409381792786073c1508732824f00344b38b3901da236440e8175296e4be401c80ca82031dcc3ed4001801a07ec8c688e711d2474c42491b1077600046608bc315762af49679305034a05e434096cf071200e40b386448003463447491b11092239c91b81fb001a18545a987c3168a32fc4e289c92902157434096cf0e265c2c25086870fc200043ce879b11b1030e2dc800d231a239c47488eb23a646c49328017172a324c0bc8681260a46a404f81a70072006e065871b01e5005e8c688e7001a0eec6588f8b1d0500360808127003606b400b800d2896148406282e511d1005e00b8127035a05dc005962f1a99006e093800d002e006c0bb800b1406030c31595a50a1a05940c4857a82cb280c10181b2824f05dc0058d5102ee002c0b28201018a14848c688e9116a16e430a81271a2605fc7ba41278036003409381770016007c0b28201018a14848c688e9116a239c91b819f036e075c693879f04e24c641e793750fc509c6006817706d62a82100c20102ee2ed2093c177001635440cf87eb04020594088801b02ee18540058d4f1a9a264c6aa84f1024d067e0bb800b018629dc8c688e92362067a100c4b516aa463447491b10646067e2dc81770c2a002c0618a8304b2094c1e18213146d05960bb800b1406080200bc01b002e067c1388165001605dc5e086150c9223a400681770016280c6a680c3018a0b963c482e482cb15840bb800b094e44740b2427184e20d3c00b81770016352c0bb800b1aa235544168d4c86d7080c3e68f010f1652c47a6944486af19b4339871f1d250d3e0d6832382ee1bfc550419f833e09c63f581ac833f006c00b81770222002c0cf81ad0f9a185432488e7117e080c31f86410aaa09c4674849b064629d45378a7f141e450a191c01b040606b43e6863f19d218ac30a864911d201dc00681b702ee002c3918993220e52442bd841b02e601440c481df268241646a684ab086a132c01584bf162601ac3a042718c82005c088855502ee002c0cf801b001a06dc31f872313263fa42eb82710f4a0fbc191427182ee002c62b801b001a06dc30a834f01c6349c98c879f079e09c21a7c00b194d005e0d687eb002d06b60bb800b02cb280c0614017803605dc006800b002e006c00681770c2a002c722816514ea29bc4a38a7f29125b1c507842111cd05961a783570c56006c0068561292215ec0d68051031224740b241ad869e00342f5835700ee006c101857b031206b40b2435782ee002c722800d036e18540618a7514de251c53f8a83291208bc9a388e6869f006c0bb800d0016080453a8a77128e29fc215970a85cb172c2bf86e702e6106c993420182ee0034005801b002e05dc0058ae50186006c00681772d8e038c10042719c8a264c244420180161fac65341b395ca06b60db822f0d41049e2dc86412e161c4c28980e309120f3c2774017802e2b92061c0c302ee002c6ab817700165632061c36b001a0b9413880c3020305dc48240c3801a175c0db863f018615840c88a250f22357410082290f420d0c20a80ef23ad030e00d81770016355c3dd923504060034a588177036e1904005801f1aa2349c2dc93b10f3e50643f083cf0e1613bc07180c31a9e040c080802b031a20944fc804506760d0c66483030f1e206c3d186c12ba9030e0bb800b1aa2463447491b1001a06dc28a87170e2a049c0bb800b1aa24634474884911ce16e491a8d2728321e7c5028a010186002c6a59271003e254466440c3917e0f3c2ad9235252a5b340d981ad069e0d5c2f484a301862024af989f9227d049e3b793ef041a05cc7ee81268037002c0bb801b1a710dae006817715d20b962eb88ef257105d60ba959a840306443c88d5d2df64b6a00dc01b02ee002c3f58b7c839b416c9c1822a833f579458440d58a3e144c53a80d51c8d05960bb8baa8037006c0058177076e344a00dc19f04e20034172801b02ca0e1c0bb83f3039a06340c381df24321e2c1a5895b0bae18fc17682010f6e1694a8c87248403175c36386c30f5e08021a5c25915b908060db863f297a1f2c37f9205040215948ca4201836e18fca5e847911c216d4b3288f904021f7c27a41cd8f1600342eb8387036e18fc412833f2bb20bf431f800d036e175c1c3878b067e576411494c702ee1edc3d083150052073217ec7af20e50b9600d800d0bae05dc31f8f65275e09c43c58785238a1b0c0e6d1952431006e006838702ee06dc31f861500162c3c32488e711d248dc42481cd04e21e2c17282fd02e6006a17ec1fb001648641b586ff17210b965888b5715fd006e2eb882506860cfc022809500360c542b287a12d390736320817702ca1fec00685d70f1647143c293af0f4a18fc7b2800b02ee2c3c0db8641039a486437f8557195e0bb41b78333221d07362eb91c505fa51e49d787a50c7e3d9467a83431af25884b34804514ce088c0158743156e01942ff8f1d1fd23f9427d8feb0ade357a0b2c00d0bae0e1c0bb81b70c7e002c92281ef008609c43c582e5236a07340b2946504a60e1c0bb800d07e60bb44e989a107a243820b2c5d7036e07bc92280432d5e18fc7b287a5275e471427382ed02ca541409787d906de0cccb5642e5870e0b941f985d7036e07bc922822b00be5482172c5d7036e07bc92287a5008618fca90874300be) (ReplayFast.packedGroup 6 0x90c8c688e92362030c1388b73287a2d7a172c23d0b72000410a918d04e22dc411e85b900024634138956e85771654981427191d64994474884911ce474c0fa8179034a4c14b5296ce842b042c0068c5d0c2a08f42dc8641001a000408882430c8e23a48d880c3064505d69ad8c5e824f340c62f410b801a05d463040018fde000408583c315dd042e00080a715bd00063fb810b014e08f42dc800102fe3efc472824f065e0c84a0d812704e21fbc10a4271847243b485f95b7213108565e193dd1715049e3f7823d02160004127941b1f7e029c0148b708003000411e810b014e16e4051cd2327ba343a000c7ef068a000411e810b231a23a48d888e723a607d405383870b72156c30a8633001600a4051893d170637748d488e50ae64b3c98287d7007222cc25b9639024e205a051d18d11d6499466f88e90b7255548d488e51a4218548d885b90ae600e434381f50ab618cc3dd88b3096e028c065881923b6109c68f8c2f16b9069e65f86431955042e3f7823d014e067c0068fbf18b9030e17d83e924ba4924b548212814f1fdc11e800101862bc405386150b72463410a93dd15c10406476890711ce48dc99592ed138d030e0858001047a030c66686150b72463410a93dd0d51030e0858001018608e430a823d0b72463410a88e703ea04040d382df081a0f3c9608d36834f08f42dc918d11ce08e430a821519ae040691b91d303ea4f7413d83cf2b023312061c23d0216463400085b90c2a08540618d33287a3632061c23d018634dc4b78b728187463447488cb2362212447391d303ea16e42ad86150c664f743dd89f513e22d7c080888f034a157498296cf0d021dc401c84b7018658e427284a11032069c46a421591d246c41a788e723a60bec1f4929324ba1e941d38215042648cc0718a0b038a25d413a866904e23882085c001047a003408582e505761fbc63842bb8472175cb57800d057631cc0068c6f04722abc78c85b9068d0d3e12c825304250d1e3cf87bb001a18544d5801f00560d3c1e793e128f6144c1a38c64869f003420682df18a90d1ea648c68864708f40068b3312de317a172c23d001a2ccc0bc8d030002042c15dc00d18bd042e11e85b9001a185417d83e92d660e9c9198c870c8e23a48d8821305760fa417d8aa7248e1e9492e92931582042a15dc959166209c61568f3084030f3c9678b6083f70edc2f241d7ad6e2a440f340018fee00020d9c3c31a2106b60068c5c833f0034638419d801a05d61dd8c70814f003456940018002029c0cf8175033a36a41e187ef1c79067611e85b927ba1fbc0ce80290cb62bd20bac0a70002003463b83c302e9067e0538001047a067c8c688eb24ca2d840bc894d049e34420d3c79d11ed067e006918d11d246c459c8c7725f605d63f78c9a8053175c11c8aaf275e59f43d2923f0042004c014816d01a214c413a40a78002029c5a988fa814f00341db8c5c800308f400080a715c61fbc11c96af1e3235242dc8167231a4f7447388eb19be351491b82391a4a4ebc25d929b02ea34ec6a3801f00e64a5c9b184af0a4a1afc3dd8a9282eb08e425d929b1a76209c69f4167801a3182053c7ef002f005c504401b8776330200bc00d077631e2000c7ef047a000400b8d47047a00340008017231a23ac93288e92362212447391d3014e16e42ad86150c66331c16f801b193a2e7c0fa81a5260a05e42ae86812d9e073c07187d7017a01cc4478157096e14cc712401b847a029c0008017198e4634475926511d246c447391d309be16e42ad86150c661eec5b081790d02059c0fa93052352223c0d3809f007212dc00d4167801a463447491b11c3a2d84340841b02f223ac932863d0b7226dc0b384b50576174c22694c90a721c14045848f00e6021401586c30d8e340c0e78567190a06847fc4167801a32648c688e923622d84340841b0aba23ac9328cdf19221bb40b28c2f191d0596aa488130e3d030e2ae8773231a23a48d8868102f21eec476890711d6499442488e7246e16e42ad86150c66223cb6780390146032c40c881723b612948c884270e1a4cac399859508ca073a00bc4df0b7200340fd83bb231a239c47488eb23a621248d89265002e33045e18abb157a4b3c0d281790d025b3c98283890072069c04f81671005005e0068c78800308f42dc800d002e463447689070186000425a850702ca326c5ce8e39142a38f463d8cb30e262e045ad873282cb00342dc855b02ca32745cf81f50aba1f5c9b741658b72156c00680e70f7632640fa936e818700348c688e9236216e431980c3172a38ac6498e291c4e05e434081f50f76147c47884b71791005e11e85b90ab600340fd8017000246349b788e70f861ef48e98cc117860e3467640a795c600341dd8ac715b22c5c1f092ce80030c5c11e800d001600048c688e711d2474c42491b102ca029c64d8b9d142a4c1434094b7078e00e4443881d2c710596006918d11d246c442488e723a6002c64e8b9f14d629b40fa92cf260a06940bc86812d9e4f0c01c86452c72157c40b8347024f222c1f340a7801a463447491b11092239c8e98317014e2e6c5308a5f193205e42ae868103ea462c98281a5296e1dc401c86452c72157c7598818814f1eec8c688ed120e23ac93288e91196212447392370b72185438985132e16520499580a70826)) (q (ReplayFast.packedGroup 6 0xabc1d183030f220d2c2e4833304be0984afd858127121054510881a81e71e442e48561285a0e9c9299259060227540b983332a3204c407986910f2d03ce2e485612a3250b492c817324a60144088800d03461e8c3db86bd09d61b0c0d081c700ce4da421f8b97096a16fcaac91a911ce23ac05e8cdf24ca055c2818469033a03cc5b941a38e0e495c559413185a202f40a380db02621a5ca4993592caa46a427e85c10345067e94e96a7067905f6199950c81271fdc049416785f60da467f9249055e0ab417d83b302020cec19e819303161e541e44101a4920ab4923959304be0984495817c812705fc00b801b87d20bec1b492470ac21e445f68ac10679005e00b8d47002e040400d800d18c20f0c049401b8202005c00d817f001a059c4df8d5d0fee08e420d81b303f622b46488c99033e2b520fdce251c76067c58341b39bc634cc57e819f8a3e3d6406295ec82cf1fdc08080170036003430a8167192232746428b3919321eec3cf85c10a3e4fe49f04167802e04040fa821524da059c6a440f7916a05cc07b4167801a4fe2080c0170366005c6a48101002e059c00d817f1a7a1fdca3c8b6117da1e446a2892311d6499466f85c1034a1af42e4851f033a34ea080c17f0036005c0b39479040234f400686410202090c571840d16c20b4c03c8a2a820305fc3c88bb90fee0d2ca3c87a5020225ac5cd88ff01ce2e52080c5c11246069498180e31a8a1e442e480e702021c2c8d08d3e833b01fc3f440939b5222b46c8401b8126351c1e1809300363442049c01b077633f200dc7f702fe5bec0498d470126006c0bf800d0c2a1e44b689257142e05cc20d819f04f62d4c4718527033a2f0a0cfcb45195607ec0d3409382fe5bec006801b02fe18543c896d124ae285c0b9841b0776067c04982150b820d9a10acb9f115a2e12049c00d003605fc3c892572da205cc50b841b0776067c1a585c9068235a421a86410222090c5f687a50402103493e836906e20bfc0d081c51256024c3e986690d95024e255817f24ae04440498ec7001a05cc20d819f069618a42b0860b0162486c26784fd151659544c8811325ad07ee293819c833f2ce464c8c8f231214ac0cec8c111d5006e3fb819d1a9205fc0ce801b0c525b0c0fd401b833a05fc00d8a091c7a2e7c2e081a512460f0c4758da924ca1e4492b89711c3601fc0e7401b801a006c64e419d833a2d4c6a3819d033e2d4c0d941d18b9226f20cfc19d16a635140bf96d102e61e4492b8615033a2d4c25a8d3b0b7e190c29291a911ce23ac66f80f308d21e941b340f3a46e16fc3dd81f50c2a18cc2c9858b0b22111c2249303111e1f8404f80f30da2098a0cec19f02fe18a4006819d15aa326c0e896c3078631da0e8c00d193205fc59c85c11246239c475923719be0b941e18c770f22495c64785250b921e441a0805d136e26d43d28469088a111c3a08c932af224aa0d6d51114322afc559419f9a1a067c5a98cc6833f00347a78c5882ff1fbc000410b847a3efc0854001847a042c0bf85b9033e000430a864704e23efc472876f062e06b45b8823d0b72175c0ff83e90f4a35e40dd87b706e23584a8241ad847a042c7df8558833f08f40858fbf033d042e3fb810b1a42074408581ad1a3e042c000823d03ea0d4429585b90c2a191c479883311d6337c47392371a46345c3dd84a705760d3c68a41d18002042c0d681f51a32347c2078d22835b06b4085c23d0b720744085800d0c2a31c40ffcd35287a363a085c2151ba2042a0e8c7f703a20854085836b03fd0d4629585b90c2a191c47488b506a107fe6c68615047a16e4000864711d2374445a88e723a607d429581ff1a6e06c4981938f01c635ec8d28d7106a303149ba83aa83ff00040fa823d0b72185432388e723a60f3429588e911d6337c45a855b0c6634dc0d892c12606359c07184c11ae2129c0ff83510e160d620ffc52b05a601f435f81ff291a11c21acc2d903fd0d4625380e319be393c2809535088a165c1ac8351225e44f4396893a879b34dc0d8962686d7085408581d1047a00040fa87bb0c2a16e432388e91ba250f469983ab0ab618cc459849b11ce474c45f896d246e34b41b58d291a560aeeaa491a50e16038c15d87e0875716e430a864711d2232c062896511fa4f121b5c0010a561eec30a823d0b72191c479883311d6337c4739237069d074610a810b001a08f40008dd103a231942dc86150c8e23a445a88e7246e003462f8c7318de1eec3cf852b12961f84634870b07561134aa4850118ce038c16c894883a300042938615001a08f42dc864711d23744479883311d6337c45a88e7246e22fc62f8c7318de0744634836b0757003430a849b094e4a34633436b8f760d3e03e962a84f72d4c737410b821634841dd8d11021709ec6a3827b02162d4c6c7427b8216085413d8615047a16e41a783678d4635221a7c23d0b72185432388e723a62d4c9a68d3684f708f400083bb04f50d1e20381bb0f4a175c6ec8371068e0d9c8e2840b10ed0d1e205923e84f7331c02e8f6503761e942eb81f50c2a16e432388e923620d3c46588e7246e474c6a487bb04f60f3c6ec884b06e20d1c0b98367278a471469e86b320fd0d1e6bc83238ede1f6a172d3f902e9085611e85b9000208548c6827105ca2d7430a823d0b72190400680010222) (q (ReplayFast.packedGroup 6 0x4ac22993e4815f040c0518acb17ee2fcc09482e124520fa42e086132ab223a48d88bf5015e059c061823c815f184c5e2852b034a02bc5f1410381562c62051c7f90156028c6988be5001a317c10a8d3481471fdc1008103014602ac137837b039a43cc6c483df1a8509be5dd83bb173108060518bf28207028c05587f717e62db41bd81cd21e6040ca0e8d8715d6594c03c901529ee011402185df213107361d5837b080e437a081cd8907c631b2051c0ab0fee040c00681cd1246028c4758a5115a507360068b33042a2dc2081cb1906ce2fda055c7f9039a02ac41187f70a5a040c00b83c907560802113cbf3044e2b445ea8c53189e162461042278c2654a20e6cbf301561fdc411852d02060e940e6820180ba0d1c796923f2536010c3d281bb0bae0be46de87430af20ccc3cb41cd887207345688bd518a6162462741cd8872184c5e2939b06ba3012081c3e90252089c5ef40ab815610ac6c3817f02ee26fc69a8c711a420dcc53e826f1b1d02ae0558d31085602acb298459040231b449b85e3242606dc2eb822b271a073408186032a4247bc3d5834b151d11668b784499a6231b4100c1f524c23622055c42b02fe26fc00b8201089210340558d0f14fa295c9eb8a54889305dc1e784491e6a0cdc63a4449866e3672100c177040222b4449442b88562fda17ec2fd2d8110e61ae8bfa88571fdc215801f12fe2f82215cbf915962f140fdcbf317ca49e45fa40ab83f602ac06f44218516432220bccbb02fe2f52085ccc1197a042c5eb4415992e325471b4413802e546a1f9c3f316ad0f461e88be487e725f449743e797e60f964f28d4287a32f9c1ef8bf8879b45641c4914c87930f2471a83b71ba90f261e183bb1b450b3e30385f7059e13721dec4fb09fa114c81943b38116054c0ae85391e050eae57582d91b090e965fa82d915950e8e103802107c90dae667961286d3530c4a643678c262b2cb008bf486b3314c5ea8b2d2bfe304a10cc3c3043231f21a8cbc517f22f94aff8b1883ff2d1c646940f1905028e30a80a303fe17045b8432397ee184c5658be517ea580458c4309aca6361a175c3c319050ba65b88ab91a410b96a85886284f7595c10c8d8684e32bdc1e18b148023009400840df8b960ac4138401180320044010819e8027037c009827a858727845f542bf8a2614ac56642bb8c262fda15bd4310ffe50ba06fd42514c9004e314929d285a510c156801301be1a540be42b1a41a5adca74857d0026510c94e427b8b9618a494e827b0b0253bc8c1427b84f610e4026817c84f7037c34b817c84e3172c90696df0b024a740c78a4b230504c600b817f042a04c400689a904e214b4113c5cb1352089c0dd840b26f613b43d285fb0b1e5a8a138c1bb0b96158413184ed0f4a099c2f7837107262862133c26309da1e942f785fb0bfa1edc1b883ad0ad635ca131c309289908563fb81a38146190400681a30486005c098812905a60f0c30a8b5d1a3e2b7c5ff852b00f223cc0798833128107ee15e96428347068c051c3c3026207d405185c116ea49845c141a385be05fc00b8131034605cc0fd87b12d6e085430a83bd01e6099ca6242158c2a1eec191892724a2248c1e18b5c83f71e942e483e903a21edc314942d055e5ac20d1c01705be05fc09881290366068c0fd82018786348a0fdc6150f760c8c4939251124655649708b6f0b7e147c5b2905516cd068e3d285c907d20b7c49c81d10b02496c3db929d285a4834348830705d20abc0be80d9079102aea5881910b96449c6848343067e17d420a825f015628e40cf4131812605fc09881910b961e44a8a413182fe005c049809b83221e444df96c306860cfc20481312859024e3fb8641001a026c1218093169207d493683cf05d5024e04981fb0c82003404d8243012607d40d183cf24d9068e20681a300f22bc44568ae08347185407982cb0bbd067eac994ea828725e40a18417296906762e081a505662ffa0bec2d1055e1c02079c5c1034a499c5ff40ab8666231c2c0409b81360f3c04981f524da07ea04dc17f0f22172400b80f305be067c049801701e60b7c0bf87910b9205f41a1819306020c0c2b08ec72a320b4c1a5800d0c2a102c54d86bd0f5e02ac9ce83a50746182c31481a30136198436382b7057e229400c888302aa071c28187410c9211145cb88eb0b7e337c238807f23922d6204dc00d0b925bb42b095190cfa1b2c158819d01364ab20d1c66914d20adc00c81c6833b00342e496ed02e61854361867d05624ab480180852a2605540d085030c9223ac9328b490b8253140e78289052a42e2055c5c90ac2546454d87af001a50b4929856b015606743658b5109d506762b08475013629ea055c5c924a6158405592571c2e1b2a055c415087e51d496986c302aa46f405540f382fe1e441a580170b92024c2b0800d081a03cc0d981a3253a0cfc19e925302e6064c8eb869f00ba0ab415782c3255a498c37487b70cfa1af427586c30342019c9b481570a0606740fdc9cf16e5067630a864911d6499466f85c11a06067469441a381e6158418089d5074a0e8c0d1939d0c1618a438341a38b9215844ea951901e60e8c18083a5060606cc3c8834b055e04c41a1819303461a343cb41b392ea04f41ab41a38b92158440d92630f6e1b0c0d18a170e01068e2b6843e8263) (ReplayFast.packedGroup 6 0x1e7c3bc93e0820702fc00982df0ff2028c31781d3081a0fa411e83cf0bae5abcb288f19248a079ca518aaf034216c40a1810317e636246c38637079e1eec1388c6d03ea01741e7892d12662f2442a849b043a199407182d112ea098440791fa820701cc11e8111014e30dc2dc8bf902064e9c4758cdf02e230c46278c3b210505c611e85b90f764f843cf8be48207140c73183571ea64a5a05fc01305be1fe4051862f03a6103405f810282cf57fc5f2410387d2040c19b81668207071c0b840bf80260b7c20685d7148a079c0f58aaf036a050cb0982ad07420e7c75792968147004c16f840d07d208f41e787f90222040c05f82511752028c20b8d87033b08f405382428147004c06d82df1d4208f43fc819d17e631b40518b6d2a2e05e4144909283ff2ef446d8e0681472fcc5b680a32801067611e861900260b7c3fc8111014e2c645ff88e723a6042c0ce8fab2be1042e11e861902161eec0ff419d833a0dec5f24251817e040c00982df01b6131420683e9079e1fe408885d72d5e3c6492281e726d62abc0d080730436038c09c8357252e203c9b182ad10560b442fa83af066a1edc35e8267082e2fdc05381f51cd639fc7468e891c0a111c287825084cf08f430c826702161eec0ff8c6c84cf08f41338bf303ea0874428885719be24d41378271a6b634c2137ce6d1d023a2c2dd958a84cf08f430c80a70b722fe41278d332e163032127c7bb0f3e0b0c9f0421b81b625d494b880f055a57a205fc10300260b7c20683e9079e1fe405f823d082e042c30c87bb043607fe000817797a62f1c7ef8bca817f004c11e82df0ff2040c0b28ba9081a0fa41e7817703fe059c05f80010487183c629943d182507fe071823d0c3205c40008b1903fe2ffa0bbc1650026036c16f840d047a0f3c3fc81590a06090c0bb81668487004c16f840d0ff20fa40b8823d000200cc9d3421b84322f420e3c00106a105c610c8bf282cb004c16f80db098a10342eb8a4503ce07acb0981b5055a0e841cf92971d5e134c1ab410380260b7c06d84c5081a0fa411e83cf0ff2174c1d995690a863a84042808f06ae056440780e302ca040c9b19549060205c4385833f03421dbc3d891b30836071c10d8417021618643dd87e5125a46c49ed900f0ae1071e42781c723624f6c62586811775071e30c884f10ae46c449a93db0ae2161c2de92f31779040e37e805d098a043c39180210956071c3769263020617c42d1922b24fd040e93185d305fa040c77141658a860d5c06d84c5010a203cb098209055e0e8401594d3021e159c2b68164846301dc29c8e9284574b3c6c3422998462cbcb5d8bd680d301a419e94b505de0b441518396844f42bc19283270632429210ad041063a407a009c7ef002508062ed893083ff490caf841fb855a02ea0e9c6670cea1c020e6c1a903a505fe9678c7082ef05dc05fcc4b017e2eea0bbc17f17ed059e60180011ba904c60d48e66815f07fc62e8375191902ae0d1889280d30d0c0b6833c806723a48d88be325f62c62009c7f9002602bc1f681c30fee00cc0bb80690c7e13b41d5823d02ce2bac098817900f2102c1f681c30f4a0dc4b4282310c7e073475680ab200e0be43a587b5203a0a5c81e41678c7e0fb40e184ed047a1e941b8817704621adc94289110332482413881790a62102c03c8ab5200d040e2e98228815f00cc00980af0066004c0bb8d8700d2004c019817702062bac20581771a6208c40bb83eb13f21fdc1d59593003e2db403c837b015644bc8a88f99013245f41a98167229207ec3d186c3089e1e5c12f8af883f70c0cac9907e81bf3a3454f8cba802701a412180330026037c6c3951b07d2321c18440df802600cc2248d86802701a412185d70066005c0bf809b002606ec1f4826304ce13b42f7839308165442009c0690486102c3fb8033002e05fc0348409013615842eb806901be0e8ca88801305ca1e5c21a85eb0c521ec492c96df24ae076434e41cd80c640ac372917d244651ba0b3cd6d281616da098c17704622db2081c1772ca500ce3fc80328157102c81b403380d202ac0818bf90fee2fcc5fb824307da18fc0e18acb09da08f43dd968505de1e941b88b27231a239c47588f3246e337c4198b1917ea01e4019852b01c608b4301860705f2174c04c8beb20860d3c2aa41038fee01a40558bf908160e941188acb178a04c40818bf682631e942eb81bb02ce1024098837082cf0f845f341038bae06ec1f48c8717ea2f8c5f987a506e2040c29592e111ce474c45f896d17de18f4276824f047904c67cf8f9d05f1040e7cd8f9905f104061f4826302ce0bec0808213047902ae3fc80ab17e61fdc19140ab80d208c43fb8bf915962f140fd8bf681470694081885080d31fe403480a3015648a4057c17707c902ae3fb80690156005c6c38069082602ae0558069014602bc63883e91b0e0ba40b3817e815f02ac0518069015e14b4310813100f207341e18d1d034631720e6c3e904c6059c91996ab020208f40d0876f0bbe399a098c3e9166604c45b641299b12068c6394103a4ca2dea061cbbd03462d1a057caef15d6068c56940698ff21fdc05781030146089c1f681c30456038c5658069189600cc627406987da070c3d2837104564904303905b17e601e42e086130c8e23cc4198069294e038c1d292090212)))) (q (q (ReplayFast.packedGroup 6 0x9400b83e4804b2fcc5f681930316172402e80a70146006401280d3299217e405889fd0c1a02bc61080bf17a902be1148be7273607fc5e980e71799029e414860d2a51028e3d288050d860cac49586730e3e08c2049c01305be103403483f900ee0174014809b0ff2036c26280a307ce005c04940a38f4a15842e481930f2235a4314843517da285c92b86cb152a19a433593f102ba054c3e981c5098e2e92049c7f9048501a6049806900260b7c20683e900520f3c3fc81c68127004c16f8069081a0fa403b8029013605cc1e787f901262dc49678d03191501de014801305be10341e787f900ee01240bf8bf280ef004c16f840d07d200a41e787f900d201dc4888219045632ea03bc06900260b7c20683e900520f3c3fc807716e2248c96788eb19023bc464540778346099c0d180af018501a63fc8bf30052004c16f840d07d20d42024c017079100a604d8029031206442b080490bae004c55782df0ff210341fc87a5275e06ec9bd84bb02864ac40ac80690c5210d40ea81ac80d3154431e8dbd29de5a4a014c0490052005c3fc83e480531fe45f980290092026c5fc8bb717ee004c78c96af00ba08f42eb8aaf05be10341e787f907f21e949d781bb26f63d9425d8073028600ac034850310a6472c9b1874b1b7a02d44f185f126c101a602e8f6503764ebc3d285d70b72183c5578173274e4f8447388e911d6164443f91b119be4fbc3b787b70d7a21dc238836f18322f2c19980688053012400982df081a00a41fc40498bae004c557809b05be10343fc83e9009206440c4818f014601dc36280b903a625dc05389c1147e294c4548aac8173175c55780db098a043405c85330412043a03bc18f031206442b4801305be10341f485d7155e0f3c0b881d3014e01dc1ab89750a0614e407180df0cee042c4cf41718c2a036c7b384c50172038c06f810b021a140c29986771962069cb378cbe821b13141ab815d00560ab41b5410b8f76039463787bb01ca18540ba893324a2190c63240e58c2a3ce206fc0e318e619dc06f8e6f0a4a3a3a06fc677078636fa051c09b0092004c16f840d07d2175c55787f901be028c5f940df832215a400982df07f6074c05389951e8e269c072898511522622053c18f0312064401594b5055a584a051c09b0092063c0c4801305be10341f485d7155e0f3c06d8f67098a02e40718bf901462f544d28c1318624d8c3cf81b10b7e3104223810c8147004c16f8f67081a0f3c30987bb02ee2f943dd8b4e80931fe402480011b0e004c16f87f90bae2abc20683e90092000405196af1b123c6411e809b02e60f3c138892d2362037c0e9862f014e25cc138893310aa24b43dd86370c36156c0fa88b3093642444ba802b296a203c0fd40df9266215406d84c50172038c6988c6d03ea561205cc0db0436054a051c0490002004c16f840d07d21fe413d40498ff22fcc5fb801305be175c557840d00925abc78c823d0c1e2fe41f483cf0ff2028c0e9862f014e05c42818e6306ae4d8c42940a780ba4a643f985a700ee02e4a5a880f05a209848fd40a380260b7c2eb8aaf081a0124b578f19047a183c5fc85b907d20f3c06d8f67098a05c428180df06ae214c01580f9049d012611e801305be10341f487f9009231346258bd11802304430c88a880932fdc11e85b90c1e156c00982df081a0fa404d8173079e1fe405180a70c5e0124085817101be4d6c966892d236215cc4ee845c8093384455485d7011e138494c8f91036a1b1c0ea804902f9029e00982df013605cc11e80a30b72183c7088aa90ab610341f485d7155e0f3c3fc80db1ece05c4281815d02b20daca69810f055e029c22280df259a042a06fcd330a4a3022053c35703c64b9c4dd9262814716e43078c0518a227748d888e9288e190c61e8f671865026e00982df081a1fe405185c90136029c00b83c900ba5b443c88581067e0d0c8f8819d043a037a0cec5610f4a2fb41b18484814f029c04d801305be10343fc8bf3079e05fe5fb86130339029e053809b8146004c16f840d079e1fe41f4809b02fe2fcc0e3cb6d1b0e04a4138893310aa5004636417f8146026c00982df081a0fa41e787f9038e075c049817f16e1024e04982670251075e0eb81a304a2099e59982c3124509460d180c3191a0c3c64141d796e24b3c640830f191505960d182ea8137004c16f85c9013629140f381eb155e059404781b503a6050c9c485810f1a075c0be41c780260b7c20683e901460f3c3fc825106b2184c1338c5b038d099e82a96d10c26099c3dd826f02ce2ffc161d23902e909be5958b1b1fbe2c82133c613165e30145eb8bff1e4a58a2128c01305be10341f480a30b92026c52281e703d62abc0b2808f2a1606d40e981432c264e2415685812ae61f1a081c01305be10341e787f902060f9400982df0ff21034121c3cf17e6040e11e80170c1e040c0cec6310451028e05187f9033a0f9a10ec3bb08290676009819d014608f416f840d0ff2005c08183cf0452183c31841ffa7362f3a0cec0a3014d040e11e860f002e308420b80bfa736314a053c01305be103491f83f8814708f400982df081a0f3c3fc83e9014602fc08180a717e6361c63681ff04e224cc42a918b1711029e0098111014e2c9c61b819d038f071c5fc419d814e2c9c0ce8416838f2f143dd8be52bfe) (ReplayFast.packedGroup 6 0xd7e1af8aa500ad0d8e74a8e970c150d7e5528b3c86bb1e9409343598d22272a1abc05f17250d4e6ac8d2718c622b46ab409788b6025a1a8d49f23890d3e0ef824881df1aec077434b851e40f20cdc5d703350d1e08e81171fe50b7e08d82de824b41940928b3a86470a44191829922290cde9b68164865700e400986570ade229c40f80cf00162d547294323853e0a4218cd0e520da0454842430f861e393428b8b0c861f14ac2898b0a8613002c60a42ef80162cba175c5c11d4d0ba622292e285cb004c05f42e397f6002c6cf42e18796002c1e342df954a4194089907485a30b446258c29076a3072168c00b1c1e0eec72d41958026090c06f81950ff50b3e0d38224859b06b43a042cb834a399a164c5c913f90b1e505878f06790b0e9248229031500963d087a302cd000601280008583225c00042bd859e000215dd1cb000100460088000833f067c00041e383c6000202ac05500010ade32e800085630f7400040eb81d600020e9c1d3000107460e88000838f071c00041c5838a0002157cf1f000103be077800082cf059c00042ad8dda000213dc6eb000109c6165800084bf097c000426f85920002133c2cd0001098e163800081bb03740004261857a000212dc2c100010946157800081af035c000424f85c60002121c6f7000108fe37e8000847b1bec00042398de20002118c261000108ae168800081a7034c00040d981b20002114c2ad000108768d889a281b7036c000421b967e004c6aa4219aa721092104c1ad0f6d07fe2ce85b10b5e36f200fc01f2889067e00f819e83f7007c5c641e3803e1db2068c01f01a1075e00f876a80ab007c02a41d5803e0dfa075c01f01d5074e00f86b883a3007c4a841c7803e41fa0e2c01f218d06fe00f86f88367007c25f41b1803e20ba0d6c01f24c503be00f80ee834f007c97a41a3803e12c20cec01f2d1d063e00f927e8317007c4954189803e1b7a0bfc01f101d05f600f849882f7007c3e54177803e492a0bac01f237905c600f91be82cf007c8ca4165803e19f20a1cc9f00162f32094c45b0d9500ae00f85ad0b4e019c40791cd0055049e2eb87b6821b3e847618f0e82171bd40004027804e0054011801d12aa4ebc4c341038202002c4bf41018026280a07bc4c50001004e009800081cf095c12c83a713f5037e37f800081ab22549328891246e474c67693212595030e00f8257278102fe4868be2817340bc89e82952225026e0d883d70b72026a05ac049109d02c63dd8f20815f1eec1af40ab986e1922053c78f14160d0a049c0930fb5028e3d2918e800333445ec800d18aa2f640058cc9000233145ec81f5001633243f78cd524c2335a04dc9092441024e3b792d48037006c034850915f630fa034ce49001630e200dc51301aa147c0058c34802f096cae68881204100063f7801319aa1f5400b80010035017686f829f2029005e3fb80170036004c1e18cc28037004c5ec4017802e18fc1f6870e802f1f5400d801700b9004e3fb87ef0025009610382ad1d35004e0098969004901268d888492d9e56f4340403383ea4d14a00402580d2004c012823f1b0e00cc0348013004a08fca8d804880ef142450e871312021cca019c0690026009411f8d870026009411f806918da0094009823f00d2361402481f500ee0094009823f00d200cc4bb80a30f76026c6b6801b012608f44878d750ab613a2051c025002608fc0348d888127004c1f482fb249249749548f6d2bfa4dca03bc025002608fc024965300d301a46388077009200940098239002e00040348b710b824f74174801b1a6901de6c780698092000400b80330026009411c81a300d201dc00d8c6718de1e4449188e90b92147c07b812680ef01240098025047202aa034c0490026009411c8068809301240098025047e2fca024c05d17ee009403b86130092004a03bc013004a08e458c8bf9178a1eec2e095592c522f8a019c013004a08fc0498d87004a01dc0498033002608fca8d40338126004c012823f1b0e01dc0098025006606cc16f80db098a08fc11c80a307d20bec00d9233249208f40e281bf055a00ac12f833d06761dbc3d88173008601449d28ba911a21eec09440a3804a024c03b8013047e112204dc1f5126234c2049c0770066004c0128239002e0004b68801b02e6024c5b88d031a69024e00982390346049c59940778026009411f8bf300ba2fdc3098013004a00cc024c23903662c642e0955911d246c42e08101009101a60d18b3280932f140b38bf88067004c012823f006601245f9805d857654a2019c05d006610d43148013004a08e46b485c90ac20b7c06d84c5047e01dc3d283e904c607443b7839320fe01a4184801304720b7c0498b711a4206b40d0949a812718540098239034605943dd87db124e494449188152ab101de019802500260b7c06d84c5047210242e4856100ee1ec415882e50f2d01de21a86291ad217242b0925b142e50bc15b920d02d217ec55f91bc80bb00cc3148013004a08e411f805d07d207443b78bf717e6184c5fc87bb0fb6249c9288c5b2ab101a6216881280bb0d445f940338026009411f8239006600041844033847a00cc8c68c011652312c5e88775070205ec9504033847a00cc5fb40298f22285a012c01305be103403483f900ee00a404d83cf0ff2024c08187910696)) (q (ReplayFast.packedGroup 6 0x276401e80071dba0a7477440318012483404e85610886180c07a82c513b2004c01887d50c0216942d3810d075e0dbc0af8034821b169400480f5090e0a9490640f5801215849ab82530aca071c26785a30b321b0c24b40e1ad6e1eda04ec77b001100f67ca8f0f1dae3ea4369891a80631584004935701be00be009895e801300bc171800906720eca017c02f133a2762017c5a50b4e0b8c0048333005e0dbc1a2827104620ce40278317055e116c12982a3013a00c47e78faf0ec648541c7803d05ea27bc43a8fcb10d219ea04ecfad1f423e543b18687071e485417982f51dae227c43a80a10072109c43484b905563e8c3668a0680630b8c0048333005e0ce418b85a5068a013c2cc809d242a1edc15185a50b4e0dbc30185ff0ace1acc90480bb03f600c204ec4010ac2159c1c782f310fa065c0e48384805f26744ec9215005d00f62d18599092a123c193806310163cca017c253055e0b8c0048339066609c401785a30b323be424a848f013a1d54a7d403185363ac2017c9cd002627bc017848b00623b747e18fcf1f5e3dc47e580a108221a1c3b186d3049a21b4a674031807a0a0c0188ed2807b180430182a3075e00d67ca8f6b071e03d460340318c02180c15183af08020a0c7b78f771ef20e3c25c8e0a805f00bc7cc8f71050a3ad2017c013005e180430182a3075e0e3c018800b08023dac60340319bbe3dac1a4829b1d4900be7ca8eb1050a3dba004c2e3002600242d3803d236e00d419a83170c061804086802f05ee27641d78f991e1e3e5475689c3071e2e3c005837701c200c2086c99d0c060b8c00485a7007a46dc01a83350c0227641d782711f323c3c7ca8ed713860e3c1068b1c807b00d41718009066a0c5c301860115463e647878fa11f2a00f44ce921513b20ebc76b838f041a004c60b838306ee0604070c2f3107100d690a86010c060b8c0048335133a0ebc4ec8035000e15842d285a71db63b74767838f0802004c7068c1702f2057c14e8b8f06de3ba40439504806b180430182e3000e17fc2f892151dba0a6c1b14009a42a0022017c2af01c1002617182af08b6094c2b285670b4616942d38599006a1254248810d04e2072c0b080091d9e3b9476b842913de1d44a39889f1dda27648f686d3050a19ec1538ed31db61d4c1c3831506c23b82004c161062e001c0178f0f1f4210a410688a3114e20ec40f8183030a002403c963a82c33bbc0038fac821b0b8c0b08271021905861698160806b0b8c22d8aa3038200d408681618702001c777403595460c5c2b086a5006a306c1da8c4702160cac7d68f0f0efa3e8201ac5610d4a2a8c01a800708023b7201ac3870ac21a9418b8ed71f5a3c3c7d08429006a227c45182b9107605840c28f9505f63e641bc8c0e83830b8c55180130c0618042b0831307020ecc4ce81c1075e0bec0af8ed7041a3c3a0afc0071dba0a741418ee902be3b4a1d9c2530aca16942cc8a4902cd0e0608680071d9e15bc77243278c0617fc2b38085027202ec21242e38b320b8c02285a5141609a2189cf27041a3bba171c0130b32168c24a87b114220b8c2b0831316d60ecc6d842e3802616642d184950f62284417183a506270c4c79383271f9d0c4e19483311e290b8e50885990b4612442d391b7062628442d391b7133a276417186030c0215942b383ad075e0fbc1884313848a152c12042e3801615942b0856706260e041e58db105c605e41c78f128703002c2b083b70b362e3c1c08f14869f2fd416b8be88657311435242af855e284490a80df0ac21594157960d069e26744ec83dd0a7e12d42b08ed11e763d2478480a106550abe1a7827104a615940e3899d00260f7429f85410a86116c2d185a70b320abc1f192450d860f7c24a43e38ac2159c2d285a70b32065c19c81ef0e8e049a1a7c2530aca071c00983dd0a7e150c2d1859907c60d3c361849487c70f742a180130a7e09240e48247242a09c41298565038e0ab44ce80df0d32150425a856107c658341f288df001600346d98e5a87cb3c3c7d08fad1dae0cc410695dc87c7004c123824904a6180c2ff85610ace166415786c31472082421289d10176088c1f18f0f1f2a3b5c7cc8f9d041a20d21f1ca5d001a237a1efc2491e7615842b380450e8e065c79f8f090d06485479d84b51da226744ec820d14990f762ff85f1242a13721e5cb6b16f10f265a58b2e878f19a432f83c686ab0a841aa439d86860f221cdc39d073613321e4c9ad05c90eae19e82e4857f0eac15f8517187d0f1e2e4820887673cec784856f1e910eae15f8ace874b2dac5fe40b583ea02d4a0043a387b2100c4488899246e49449f99230873f0e0c44e43978c2259fa1c9d285131a48a21b9c67906e507fe2d481fe8413040c10440cd822203321bfc2df17d10dd6a84822a8637141430b4031863600c21afc03f2881096612c876702c901562b0805485cf143c17341e3847a078a0d9c5ab03650d1e51e821a863317d475440d581aa100a04cc1110131048e8389109024643aa061c05f0185047618c811d20be048c840411d823a599a08cc77f21ca421408c9016824b049402b835f068d0dce0bb86e8868f0d1c7fe42df80162cdc5fc40bf87f60efc05f412585be04921b8c7872db50dae87e909b0ade4402179d1ed05720bcc17a80090cb20aaa1b3c17f075d) (q (ReplayFast.packedGroup 6 0xce2215c47f067102160428338810f021c19c408d811a0ce2214c5c70671105622883388823113c19c440b8ba60ce21fcc10302c90fde20a800b18150fbe1fc800b16350de6208800b16490da6205800b18190d06214800b18790bbe17783f686130c2421542b3886a002c4cb42b18892002c4c0401b803627b20e0d4d125b906c6af785c103520de415941018c7614bcb0381b080ab002c1f28055063e0d4c14c87eb0382086c06f851f0935015627780550016040401781f50c2a0ac414c94e5079e12942e487a505f60b0c2618791058e4a741a0924c8563015432083f480ab13bc11e87830c5618540058101056252442bd83e900a205cc06f816706d22ae421f81e304f61b0ca91805507dd13be00583e489db226c2718dbc843b188c10e882889d3168ca9b424d8c0a12b4126421d83861e942e7853523de17c42ff89f726f2467ca53821c89871b245f6420b8672152c1b041858a12127430f87bb12c6287410584c2817302e40c29025051244920c2c27d030901b603682748927152419c41218fda112c252802e823714fc19c411782363fdc08b90008237046c090906288cf422c83b811320a5078e56b920d26ae014c34f94552b76119c8f882530666009436181e288cf094c9ab91f10b8e119a092c12502af055c1b044678f1200943db4347868e086a1d8c3b105e909ee4ff96050b8e08f413d94750f120822152c05302fe0a92232c74f0435118e249833908c6119c232903a88cf1184233903888c7124c19c9163207a118c8af44e78fd6086a20bc50f09990a4628b85230522002c20b44e58a4e147403444e387c60bec1f8421d84460884564403382f2186ca008033109e02f410e4489836e5abc38c92450086007a185c535067108ee11d836080431e9c0228021061603420cdc16d03361edc8e29678833717240cd43558baa0ce21a5c00b09120fdcb7b84288523148c28b8c348397072c1aa82910696408a270c6b10d5a13fa269c4590531107e20f833888cb45742329162899b2fbc00583d4868f0d1c0058478892b125419c44098812002c61f44c79d82043a262c54106710f0634a84b0823b056408e836082a7054c1e08360898316840c5966a897f06dc10c44bb8a9a0ce2165c179059508660de821885530cbc15444b3a37607ea1c8d64b072207b2258d5010455075e2b381d6889b113419c44a587860b92251c5cd06711286281851b07551036206800b179d09a6022950f14e6197c22e826887f72c8c00583fa8827310c005841289372d041f6409988b60262162c2332ac5004e00982c4832b004c0ca41818026060211ac013046903a600980e882c3004c0b0439380260e4a1d2c0130749050e00981428933004c63f441980261062034c01300d1006e009801a86ff004c1bf448980263222242c01314b111e60098a0e88e3004c5274031802600c2234c0131285117e0098ed888bb004c766445980263e32123c013048d11260098a048873004c5004435802629d2122c0130489090600982408857004c6f944298026392a20bc0131c8d10560098dea8827004c728441180262e8a206c0131941102e0098dec8813004c72644078026395a1fdc01317410fe60098b8687ef004c5d343f580261fea1f8c01307e90fbe0098d1287db004c6a643eb8026354a1f4c01316c50f9e0098ca287cb004c63143e380260fda14cc0131ab1067e748819e82bf14740af40f5a8d20a6407a43e1a8c20e721efc4d901ed0f763d282fb031636f21eac0131a9d001e2b080070e11023e047833886df201c1b743d385120a6c89843cb89260ce21a9c01306a50ee668383388767129c1d5d37906710e1631289f68703002c1da8bf686c7004c5bb8d3885a3004c3ea800b076a0b442928c1e869f004c1a7436180262ba2175c3d305d503ae16182fb07422f6c0e280ea85870b0c9194339966a0ce2058d33b07c202c21a4c639280202d442787d70da90ce60098d4a8493004c12441ff8b4607fa196c6210985057e0bc815e832f004c0cb43278026309428b8c2a8647004c74c431f8026349a18ac0131aad0c4e0dc921c86230b8c8ef95de861f06d40c381ec85ef004c56242f580262fa2146c28d050a0a7c8a0428da2c60a3489842ed80260fc2171c4a72b950b161ea94de857f522cb6894748573004c17642af8d1e0962018cda70dc600c2153c1b915b607b2140c9af0755027604e828083970c8c0e54281a8da0a9c140901e854f0a6448c42a58ada56e2145c1a720b906561228195049100c60188563185909365ed816481272404490809284635c1cb208402844f0c54188822904be1092100c301084907ee9ab8d070e11074e3148582815b02b4987409da8da0a5c04e41cba09a1d9480f41c1ac22177410041979aa600345f4418584fe413a0c1c6910f59060663f851f028501de3dd807682c30afc005830e82bf031430f88f5262a107445c406f816e08aa036c06f00da5bd4a8c410d844e0cec17240e99c8e03a464f40f5851a42e2070c8250b66049a04ec28b0542406a01ec03d1e260cb47aa403d863e0c747854035a28a0e3c8a5403187720f0c60b40098bae1e940dd8825275e0bec6788bb1008a018c0e94007801216942cc80f5090e038400480f5090e15849ab82530aca071c02982c508860274906869f0b4a166401886b51e0e) (ReplayFast.packedGroup 6 0x136483680370226436c05084b5012a0ae4065881910b60aa43d89108819f0254a3a901702464304020826720da033c842886504fe433209cc41515b60ce204ac095024709c4020411d86b20afa08cc75b0435044e12d8040819f038c089815481870c9487a4095a20a430414b90f48083025402080c3050a0a6c86540c3812a0104864828921bd025604a921502c2010413590ca812b0174346828704aa030c115964b008a117409c8f2d0232033c04c8129012a175c03093f0819f030c869906901423cb402e822b2c96117418b804501ee1a342278451087e10d4871811d21ca12e402f8091019e533c87486ad0dae05dc0b281ad02461d7c2da87c103b64252067c0390186434c050886710d6476c40e8427019e1a1c10690eb2d6e425208cc13920d2030c115805d0d1a0a1c08c843502a6439208cc0c321a641a40508f2d050e095402e812902321ab414e90e9145a42520a9c0c321a6028402e964b087e438c25c80390196206440b91db23da109c3298687055643ac19a941e827301743468255051e01040a9825504360b5c16c805d050e030c115964b08ba011407b8283027210d414f8119025215440be81b507ca0a7419a920b137e0afc18f8dff07ae0daa141c2f30506434439790cc85e7566487c429f80ba0a1c061822b2c96117402280f704aa04e421a811902521abc0da8adb053a482c25f83e282a7054c794429d80ba030c115964b08ba01140da81db27e10a3e07b868d0d5a1b5c4008164850f404c02090110506405212ac74f00b9030e0618041133a2082061c0c304aa09ae0b092c9217d095606181610082432a0b0c04102c2432414790b882c30a0c13e90ba8187010408c80c31e523cb40a9c2831e6504663da805c81870174b25845d008a01040a981b50186482c1998bb081870174022964b0d2611740a981b50232030c094866b0d5e4fc456d81db02c20952061c05d1df60114b25845d02a606d408c80c30eb204720dac05d012e1ebc56d415380ba592c22e8efb008a1a4c21a811d018606d40b48152836b0174b2580451df610d408e80c3036a05bc12ac7b1067d06d602e964b08ba1a4c0a9c05d08fe0bf208cc187036a07aa025cadb012d010602e950700ba1acc904805d02a60464020826b0eb22c7c349804b0d66086c09482d90816121c069845d04aa0a743d7829e84d70174020826b050e04647968f2f0eb22b02020c05d0d66010485d90df052a543c809404180ba1acc02082872a1e0462143c86500b9010602e82870d1a08ac359825500821d4410d812905b2121c20580d301b21ebc751829d053f1304806429d9d3a0a6c799428780ba1acc432826302a6289c08e41198232056a135d50700b909a622d821a80bb58cc143805d21ce437c1509013008a09a403192152a1241a418b899d2a16434c0508045068a0d4440396b721ba507c84a82f3102e58ea02ec2872c66485402e8401053a0a6c8379019008a018ca8582f5041a108484f405dac660a1c87b829f00ba09a490a906b133a435c0508063008a09acb7794db21f2533c435881d2c764264210d6b706a10a1e2108bbf21ee0a1c8654421a1ce108486f4269ac66018c0228091012a0d542a982d505b2485410d824304d20bd41f680c51da1154eb19804500c6024404a83551e5a09a6a8581bb04d1154649f83a706c5153e22684870921153623f821a8a9711f427e4549891e09ec19c45478946046c328439f80fe254c29286bf11d6337c9329171073d15162538110887b011c21e44f3894613ca298c4970a61150e10591ba8a832b6c2da809508ed14fe3ae82b881034d5c04092048a7b113424384fe8a77111419c446b80fe11aa29cc4bb079514de19291528a6b12ec10d45338bae33d2298c0db02b914b611d84971519149e121821a8a3b083483c45158d7e14363fa821a8a0310542da42318462100c2c3892889fb104424744f5889a13fa279c20b0ca113c6205844d0671134e19c945f0921044622684fa812b044404a44c382222bca048c11101210d860888552820f0444083410982220422123c111048d0ae608882b8849304441244241822209020aec15d06c105560aa836082b305641b0415b82b60d82245c48b06c1121e24383608117022c1b044bb89760d82042c08506c1023e047836081b7036c1b044a58a8e0d8224bc54506c1116e29e836084af14ec1b0413d827a0d820a3c14706c105460a88360828b05141b0413f827e0d820a4c14906c104ce0998360827704ec1b0414b82960d82127c54f06c104e609c8360829b05341b0414f829e0d8211bc23706c103ee07d836081fb03f41b040ff81fe0d82069c0d306c1036606c8360828305041b0408381060d82117c22f06c10226044836081f303e41b04135826a0d8209bc13706c1089e127836082c3095c113401b8036058207ac07301e90b0eac982c2816b18e405a43d787ae134a1b9c7a106e501560068054812b116c04a443b88b610ea220c45b088110f622d843c8673125c19c448f891e0ce2248c4910671123629b83388903120419c448389060ce2216c42d067110c621883388917150c19c44878a720ce2045c08b067111ee23d833888ef11dc19c447588ea0ce223fc6c9067110be217833888fb1b0c19c445188fa0ce2227c48d067111263638338887f121c19c44358916))))) (q (q (q (ReplayFast.packedGroup 6 0x3403a800d0fea002c02d83e503ea0a641dd87bb24c20d8c18f807b079e02d41f68625094e00ca03dc2fb24923db41de4049801a012424b800b07da0034024824f0416095c03d404980b6003400591bb02be0f941f68dff030a00bc024814f043604cc279808b011e02142fa83e906920eec1e7819f06c5061600686270fe213cc10d81338a360252024c00b001a46ec6ff855b00b60f940fa863902be0fb408188790fea1fb414c821b005e1eec4b184cd0266055407180f901fa02241f48049109e4c12099c13304ce056a099c1330081057e1c2800c829f1fd4006407b899a086c006800b0532163403a405b801a016c005807b092e093c105825704361fb4266802f07da163414c407b80b600340a7807b00e9053e006823723760a1a03dc05b00f600342ad85cf0fea03cc266821b00160fb40c2829881e708dc32885f301fe13ec2d8859e80f7003411b84970709016e0a7805b001a01ec25181ab0e5218ec107802f07760d8c10182870c4627f202dc1ab093601ec0a780f3001a002c11a82b108720c7c0d482990f3e016c03ac7ed005d016e31b85bd02f20314291861b0ab61eec46887710ee6016c2f481f703f20cb424f923711aa22ec99586a724ca1c3403a8b7a80b71eec31b85bd0c36156cb678049108e20fc4968837111e2dec02d932a80f706ac0cb807b0263002c1f48dff02be0fb203dc07b0ede053c29481ab032e03cc00685c50c4649647ed81730836002c1f4831f07da06a49a0894480f701ec0a6836280f706ac0a7800d040601ec09887932b4208f47ed81930e0504c600686230b8a1ca431d89fc80f706ac0cb80f310f2002c1f48dff02f2002c1f4831f1bfe01ec09841ab829e065c0d581cd03fa05cc294800b05b21afc03e873b1216210c457917124ea0fa20fec00d0a52026416c86bf00fa1cec4858831025a08340fe41cd801a0a1414780f300160a1c14a841b046a05e42de868111a609940e6831e852b083c01780c1001a046c251854b055a08fc1b983f8851f10b47ed4287801637fa142c28500161e446ff42858ede003408d84a301e6002c2ad87b1046a05e42ba85bd1192234c132831f053206a43cf8637039e2354039853a8507024419c4235832e085e00583e8841f1fb400641ab801a1fb4079814f032e00343128547070a14bc017800b07d20c7c266800b0bc20a620cbc00d0466053c394808785720102011c087084900560118015299a03da0a7c50d0019053600687ed077600ba079c00d0fda00bc91a80c081db1ca415c40e58ca2025429484a2810706e4041871881135abc212818d0112079a063c1b90a0103061dd836280ab197c34686992a1e1e5a006c00b07d6065c1f2800d07d2185402a831507860b9414c835327361eec0728363079e321a02ac00b00aa037c1f64055801a002c1f483eb00aa140c290851f0a32141c047821b06aa1334226847f06710156060807300160fac30a81970c9223a48d8884907ca07d4319800d07d201546ff85b9018e0d54076820f11ca15cc25b945b0ec21f5c017800b00aa37fc47286150c9223a48d885b90ae61a1c3b783e511ce040c079823505324c7418f835d127211f40b340f380160f9418b8777101a0a644448b5305c103b600580551bfe16e41f2817319ea03b418f40c78c2a192447488b526ca1074adf40c180160fac30a81970c9223cc41980c1048e28a416980408183002c1f586150c9223a48d8800d07d2030402a8dff0b72031c821827700ae408418e821305c9031e00583eb032e00341f480551bfe025425a808f064610f49b2841d0a39030600583eb0c2a00341f480c1043612ec22d84cd2666107402a8dfe8183002c1f58615032e19244758cdf11d2212400683e907ca01540608dff296e16e40b980f3063e031c4eb835481e716e400580eda7ba0a62063ccf5029a482a060c0c1018e185432488ed120e23a48d888e7117e474c0fa8633001610e4158820d01e6053402a8dff0ab616e4472857326ca108c20d84b706aa121c44784cd0fae1d849a880ed029e06ac399934f0d7a111424a41ab8d9e1c4c38885d8829f0e343e28217290a06acab5926880ab01541b182350776256c01740f3841a002c02082d3029e40140798dff00aa064411a40f38c2a1924476890700164d9424384790e6d003600581c905ee003430a8923048a239c8e9804107ca2c0c071828304360ae414283ed0a3e02540a78149050e03cc1068ff0850f072417b800d048a248c47391d300160f9458180e30506086c02082b9050a0fb428f81a505a623b448382871bfe4f0c150873a850f0bdc006800b07ca4b3c02a8012850b002c00683e51606038c06d828500e601fc2458154850b002c00683e515720b940d2892311d6499430a80f316f605ccb688dfe8507002c00683e503ea010416982270e9a01e4a788a2b099a1bbc1f6400980120d8a135c21b036b140c29484f50a2e1332065c3b50195045e08b846682fb104419c4177870e0aea083cec1020d05861db83b08227133c38140cf82521ac435692e6818714ac17b4095a1ea025442c91ed019e044c09190c121b60a5c13e9105219a537443291071cba421204ac1232182025488180c306bd033e09190c1202e0a5487a40cb87760bd204ac1230226025406781530eb6032a0a9c4d90455032e09190c1019e) (ReplayFast.packedGroup 6 0x42c12194cf10ce21ac8f68873103a21bc064963b05ba00b4002803920120dd48248811062e0ccc828802f20820ed477540fb814a412c82792150076072a052d04f014a051c81b82a31fea08ac0508699299e21ac40e80c9000600b401c84b520922aac381904d097604c2052c2a3027e05247ff82851fea0294435881d019200dc138901e807700ec10f82671fea028451880c88077407c01f803b006e41248048ff50bce036c82594f3102215dc07d904f04ce087e81b872f08c9056e80f832f02b5051e0a3901482d70e3c820415ba0a2096410a40fb851e0a54356905102061a3436b8263242a059406c80d32062407c143832f05ca0d0c19e8303060a0d8c0b58425071603ec823821f02b50a5681b873d05b2086a147d05120961d2410d8eb71d6a0ad4818826704e23fd480f80a1006e1a2419782a90016217c291881d03e10a1e75a8eb723721d12142cfff20623974827427b87a640ea132c1d722b60d1c22692e70935002e0058e9e849f002c755423d80160c9a11ac00b069d085e00583c8804f002c013420f80165772106c00b0655033600580cc83fb002c1bf41f9801612120fbc00b13bd07d60058a9c83e3002c3d941dd80160f420ebc00b08e107460058654839f002c32541cd80160f12064c00b0191000e00580028357002c5f241a98016303a0cfc00b1331065e0058b188327002c624418580162fe20bcc00b189905a60058bf082bf002c5e2414fa2960e248ab40ef8e7e1d3c0e880ee826711fc24684f082631cb410d406780ce0412090c1d7084903a625185c50881031629480c18492025201ec00b074a591c01e408d868e1c8c7ae408182d2109202dc3550b961102019c00b05e900a68b583212299004e1248040801b1afc273400b80160b941e1820f005d002e00680750066003425180290c4a151c08d801300b60904040804900160f940fa87f504360a64060840f115a133418f883d0f4a4a02040c103006600a41dd83630f621ebc23e86e9038d008e0468022809316c40ee8338805300343fa8049001a010432780490082086c014800d0066128c009800b026202340ef80e9089a0484040848f018a04ca074c0290092010409881df00e6086c00982d900b6002c14890ab041a41d4739908701d2004c02d84cd272213ba099c21b00260b640248fa3008200a4098800d006618ec22887af03c904c6014800d0066128c098814f0026012400a800d0066128c226833909221a440af813302c9057e00680330946113419c80290026016c31d86af0d5a138427c85ff095e031c082414f8052003401984a3061e004c02480150cc619ac3388371029e113405a849104be01440ce8cf51365053e00680290066128c09841338052003401984a30dae04c422695888263004c02d800b07ca0fb426687c9117a4faa062c52307d9012600687f50572004a019c05b001600cc1f240298052085a019c029006600342e7801300b618ec00583e9063e06ec3d284ed0fea003410d82b90a520b64020864f1f4500ce0058299001a22b403a40298026072401484b5006604c4005805b07ca00cc0098029018a187c00681f5034a5be40b9884124e900ce0098029018a187c25a805b039209040068033099a1fb4285849d005e0254249821b0696127c3dd8a1d116d00ce3fa830b0436148c04a40298026016c0e48241001a002c2e7802909361fd4ab3821b099a0f9400680130fda00bc00581f50a22103c0b981792df2101a014c01300b60724120800d00160ee41f64013801600a41f6800d0a1a187c00681330416004c251802900660124389895d005e1e4c7ed841b04f6142424e84bd123e22d422289032b8a0ce2024c00b0531004e0148879001a00cc31a80490476016c00587ed005e0f941f483ed1bfe0a640fa849d0692156c2de87bb08b217b41e7801305f62334161825f042504ce0068515009200cc006823b00160fa402d83e5034a00a41f6850500fe170c455884d1bfe22c4b7c8265255d00a60068049047600cc3fa8133029e086c28780db092e137c02d8723068e41f4106899b0052518ca30810f02ae010c04b4029801a012411d80330fea04cc014814f8436137c00582d307d20d1c1734029801a5be40b98029083600cc09984470fea086c28780490476016c0a7807300160f941f481a50b8621140e7414f8052106c00680330266111c3fa821b0a1e036c24b80490476016c005815701c60f941f481a51186170c66f846a826700343fa821b0066012411d805b02660d8c00583e507d207c414c41338266003431284a301b61fd424b803309be012411d805b0016053c20d8431085a0f941f48347053237fc50d8681063e2324b0b83cf0585053e2488f5709ba0f2c2088607095211240a6cf01033904ce024800d0476002c1f4800d092e128c06d8049029603dc11f82ad01be00bc1dd836300e606742a5842d083611f4310805b001604cc0a684ef238a37fc3b782ca829b002c18f4133801606a41bd902d080e22b41f34033801a012411d800b07d2016c0058033099a0f940068257029a0d8cb7c81930fda00bc2e285610c76002c0818299115a0c7c17d83dd03fe03e47a840b58946113426940338092016c006800b07ca13346ff81a504ae00cc0718135260a213c42891b124ca1a045bd841b00fe01ee251854e8067)) (q (ReplayFast.packedGroup 6 0xbc13884970fea086c092809700760d5c28780a480bb00d43fa821b0d3e014c22080e900321174003807f00ae125c259813b0e4a0f1c036405b892e08dc259403580320654091402b819600ba011c7b708ea16d200cc45d00a61a7c003825300b6008c02e808f0032076c01540198486094c029802300ba023c34f805b08ba001c00c81b7005701ac2a040198046017421f808f0056091c00c936b024d0066011805d011e086c16c84830056000c1b18335133a09c400c8034809311b42c2847280571a7c029802b009102961da83d48093008c22e8007077211dc0f281df0f46094c3d5833f0ed2071a011c0230d3e014c02d800300e2029405d805d0772046c02483390b5e2094b5b81268177014c34f802b0d3e014c02d80bb0a5a001c129811b03d233d422e882503ba0bb418781b90346045c8e7842481771fd422e8053000e064405d81fa814b485405240bb83b213ac3d78182814b01c434f805300b6000c1b180a519ea00ac3dc83b90236037c138802f024a0ed407181cf063e4c1c14c40a580e21fd434f805300b6000c22e800704a65adc0c881fb03b2037c1568209035a2d0c0c140718486018606f83f480bb1a7c029802badf61102011c62d000600bc06583628033030c10d400380a61a7c00382530006006402d805d04de098401585f30bee0c64314942d06660bec22094b108ba546405280bb00c2008c03882a6814b10140f581b708bd00ae02e8261003252c434f805300b600ac001845d000e094c9638425019206e405287f5048e080c1d783350666449c0f684410045029602e82b90055017600c800708ba000c07d802b0486029410d82d9296203241298053084a134402e81df00460afc080405d8d3e014c02d845d000e017406384150f5e0ce2052c2430032094c02994b1000e117400180fb084a1a7c02d802b055a133c08580a50249042e10d82d908ba008c08e81018a521afc8b140fb840e15b2064c69f00a6016c1298425037207bc01189f3088102760d68ada803300ac13880190fea004a00cc271003200ac001845d00a61a7c003825300ba02740098625077203a4963824104064a8c30584a90996049408480a5835a3b0204ec11b0025017610d80578a5201f42678056803309c401580990906014c048805f0a8a006402e821b05b20d1c391826b22c9017612987f500ba53fc12a405d84920a2a015c02b00b901fe02f809680bb133c06d827100ba055a015c45d00a61a7c00382530056016c04e817f1d8201ae15681ac805700ac09f813d008100ae02e80db00061174029869f000e094c04e85f7040608140bf802b00d609c4156815d048a03a4032c1ad0b6901861b395e90401017602e845d00a61a7c129809d02fe0184032807e813b117400380030ad901fe12982ad05990176001845d00a61a7c003825308820214152400388ba014c34f800704a617d43dc860902ea000c216841100ba036c121848b133a01fc1dc84a30a5a08dc0d9847d0b6a0ce409c81a100e604d4af491c3084a062c18083a7079e027406480a501f60e0c1bb83ee81f726c417781930b7a5c1a052c29907ca0fa40528dfe8193086c16b820d05320f941f480a5863e16f4b0b837b29c1027610d821703f20b5c1c19707046216f40c9407f848601fa02ec24300ba1a7c12981750006104430485f508ba014c003807f0772128c0d9847d027216d4024828280ff1f341fa40638a56145c204405d80061f34262811b07e9000e121805d0c121a7c029844104a61f3c3e6821b00c60624b7d83f502020274001807d00fe125c1bc82170a1e45e204ec2530f9e1a7c029844100ba018c0c486090f9a05d41fa81010d6609c411a8347207e0a2489a40638f9a182412985f507ea173c0d987910f6d017634f805308821f34121805d066a0ccc48983f480bb182434f80530882001c12981750486086c35f845d00ba0bc411483a1046a018c030805f045a13ac0fe915880bb1a7c029844100ba5bec04c405d899e182434f825302ea1f4413880db08ba047434f80530882094c02e80db08ba04d4af4806308ae01841664063812e109453194a48077021403186bf1f8900e61aa84a3048900b63ae821a800b206440b885b23da260c1254003800a1d5c00282b90005001681b800305aa00ca001c005206200b44ce81cb00723fd40029031133a407c01690370006086c5ee904f0e5e412c3d890510d120cbc1278fff027a4052016c00504b640c2001c0052062267411380391fea090c04e803b021a0a04016881110be412440e80030972412c3a881ca813b089cb79403b800a40c411380390dba3fd480f8037206e00ec42f881d03a23ffc43281ca807700e47fa803705260aa482690510d660aba01cc00504c640c2016d01f042a0a041af881120910016002802d17ba1c94016800517ba072c34c86d70072414412986b502ca00ec04e900906620b9417f826c813b013c199819a807700e40029041071e0d8c49c826c807300b40028bdd03961a5400286d7005a2f7490a96b71fea4024050963b102e47b439294a70d6a3ffc12c816b27a500b600286d704ce09c47fa901f014200dc064881910b60aa482886950f624134342809d0d6a056a002d04f014a412c002822704361cac826827100750016052904b209e0a8c81b872f043603ec7fa822b0142) (q (ReplayFast.packedGroup 6 0x1324312863b01ee0ab40018053045608a498d8665037e45cc894831d05c9008612180610042036c121821b0026189401e84dd03fa129c3918347082e43fa010c0db00e200f41f1801304863d5c022863b01761894037822b0042181c253839900961ea41a38723015a27dc296821b0c9a00c40578235012e028c02180698f620e72025c23f055a053404682e4808b090c03080db057a26747ab803d07e20f8c1d78365060e036c31284dd09560af47ab80bb131e27dc01e863b01ee193401880af008a109201ec237070900c606d853102ae1934263401381b6031c07b823f048603841d980130006054c21884d5099201c431d83b9046e012c1a381fd00620fc401083e30732159c075803c809701c41dc8237018e004c001815301c20ecc121834703fa012c018c23522b5008633280b6802701c400980db017603841d980c7048608fc15680f7096a18ec31283b90946137411b81ad095602bc08781570116114411a84250b6a062c0b783e31eda0992009c0db01763d5c07080c70486086c11f82ad01be03dc03f83cb010a08d4052950f02ca102c24785a900e218941dc84dd046e12ac212801306c600c4010830500d1004e1868013133a1e5a010c0f705da008403740e181b6090c0708625094603d405d84dd0c0e129c0e080c909f903d6121872301b6031c26484310006038425183b90c4a090ca68823f055a03dc2a2844d01fa04d415d833902fe1ab40c740e1818e090c3918545089a03fc01d8355011e2f7419c40d585ee144c26640c781aa052c1dc80c681ab089c06a83b3068e031c29680d504e2128c07a80e108fa1ec405c83e104e903d619c817d1f26105413a40ef84a20d8a070c629085210b43d8925281ab031c11383b9094604ec2a280c902fa279a064c6ad13cd031e113806081870d540478490817717c42ff84dc81630d341ce40af95b63b040ab40a58816152a051c0a322d211848b240a3a3024584398917e813308a41b1407f811610c41e540799f463e943958fa880d30f340a7872b229e0e248ad406788aa03f427d4053803a011c029844080bf3e8c78281151dcd015e03483b30811014e0d68b7e806b069c033401b803614fc00180348037015c00d84830902014c001805da8d203d454c405780361204241842b0006015c02e85611dbe4714a8c405d80ae014c00d848b090610ac001839d00a24fd41a6865f26f609ca02bc01b091612ec34d8057240a003c3ee94fb04e9015e00d848b102212ec24084830856000c2b0857b29f63b7c03640538006054401ac01b0902120c0e5401b8006015c01a815100a601442678755003500d6267805d006a130c11c843a80bb00d4029843700b71d54261405780ae000c267805b0d3610ec3c88a5705c9016e00180570739006e34b801b0af610ea02bc05100a71a5c089404b87420fc201ac7ed0a1a1ca401a804b0572125a026c05f0211012e01a82d3005e140c20d896100a21afc24d873b120622d446593310ede244c34b843a806b1ca400184cf0d2e006e381804d0961004e0bf8170800f091404a4003a41a09c4001935700261a7c02987030852078c22e800704a626fc225879128f2546400d8247036e008c2d787a101de0fd200dc00326ae1a7c02987030852001c009947908ba54640c88791067e112c129808f104a0c3c07081b908fe1204212821b046a034c0ab80f90036454c1e98276802700cc01a804b04e2004a025c00303c61a7c02993570e0600d424d83f5005e10a4113847f09762fb4025817905de0c240d8807302660ce420988710a0e0a32025c197035600bc1ec879f2d060bda01ac00303c600bc34f80530e064d5c12980352df205cc3fa821b00ae150c11b805b00960fb41fd834102860b5c03c404b84a61a7c029800326ae1c0c0f1802f006a1fd410d805700b6150c11b96f902e600cc16b804b0a1201741bc840d082601e61ed80d480bb000c9ab87f50436015c129869f00a61c0c0f1802f006a016c01982d70a8608dc105805d030a25ec201889102be4c740d5405d889a117403c405b8416117402e807f12ba016c1f483d506f6113418f80798f4a2fb43a0847d0316093407c84fa80b711741c1837706f20fbc22683b50f4a2fb41b1874108fa05d40e2405780064d5c3fa821b03c600bc16c805700b6017403c895d00ff0fb41c183fa80f34d5c3fa821b05b2015c3c8869f00a61c0c214845d000e01fc1f483d500f20dec18592d7063e028c048407f8d3e014c381935707060ddc1bc83ef0616087412084b280bb0a641c182ee80b70b64025405783c600bc9ab85030a460a4425983ed07f60d0412080af043a0fda025c271297d00ee1228040806b0cd41b64019844e086a001c0350032000c1b1803b0096016c3f6802f076a1fd41f483e50532015c02e404b806a1fb40254057816211344a7404b805e006401a803b07720904216869f00a603a4001836308ba001c1da83e91bfe0a642de83f3063e1e940e1802305f20dba01dc0350fea086c34f805301d20064001845d000e00ec09486b10d5a1abc3f686ab009600bc02b87f506c6016c035c3b500bb0fa41f281f901620a6201dc69f00a611043c8869f00a6110401a87f504360064001836312260ccc35f803b05b2026403e9045207a0e3c13090348077017401a80530032000c1b180db01be) (ReplayFast.packedGroup 6 0x23c2a6801d0006072a01bc005093500d604781308063001424d802b006200d4007802b0c820724122808501fe133201ac4e7005e57bc4739237006900c6015864109ce00bcaf788e7246e22fc00781c9048a00c40d780e3010a00d60d593bd030900c6015864109ce00bcaf788e7117e003c0e48245003214d4205854d006200d400e833902fa000c20a827911b900d603981b1035500c6320808501c2038c17483388057143417b401d8a9a0472008c16105c9003e273802a800b149c00e800f01be00c4002801105b203b403c80f7047e0ab401a8529036a0ecc20594d7021e00bc031863f070a0ed43128221035a16d409c8411016e042201ac00501da00c416c8011006e00d41d940378062001407682d90022048c8b24035801e00c40808004802300dca54805300221894018801d094e1374001800501da05da008c625003a00d401884a709ba011c11f80e900a613dc32880032956003c008840501921e5a008c6250062007425384dd047e011c074865106ae0ab400280e7035a015c04c8011265e18040f2804a80af048408240538062042a01ac13f0062007431284a709ba000c007805311b900760078031000a099c00e80710a1a0b6401a84630006054c46e807f00a72ac4a6d403580e2143400282d904ce003c0188101242a01c4251801d04ce035c06e800f0062001436b8053025e13dc0a183df085e06b401a405384ce007436b80710a1a003c018854502c6018201ac63d006a02a4907403781be010a00ec0530062099c00784d90a4e001416c846300f2037c01b82ad047e037402b83850c9a007404840578062001406280c10766018a029c52701be010c0188267001e1364293800505b2118c26d82c512f259cc0da80cd210d012e28686250062012c002404d8816123a025c24101c900fe17c83d2801f037c01780cb001d00de31d8042801f11945ee8037001e001429484b50a56145c01880570c4a151c1d982b3036a535c035822300ba112423e8082801f001401b85290a2e14ac01884b50132267401f83b3036a042402694d7001e105402b862509460b14248842d0f6202c201fc6ad01de480a01bc13f006e001416c803122a60ca40294037806e485401b86bd000a012c16c82e508ba037c0178031096a3e8c88b915322ba1cec345835f007e2184481885d10be46c444288a1039a09741fe86190b76455c086821280a71ec48b3404b806e0b9422e8031000a135c265815305b23e8c07d40378d7a037c0188005005e04fc05d82e508ba014c115814905b23e8c83a873b006e240c8d8804b22ba135426480fb82261ec419e404b8062454c25a868b06be218442e885f110a22840e6825d07fa18642dd91570096084a029c2e50062001425a899d00060af412f8f5700a6201c199804503a60b648559075228a1cec8ae91670ade02844858687041e06a40fa88430b8657d205dc13f0062001418b81470292267400182bd2c9602ec7ab805d024a047c11182470c7618944c787af0c9a03ec08341498062001416c9116828f00c400282d90a6d050e251848e827f03b400240138e52004a094c729025104ce39494fc826304cc10d41278e520d82091c729068d047629c821a82374b0c1b141178e520f0208ac7290961044e98d8362821f1ca411e40eb81d60d8a086c39b06c5042e394831081f74b1c1b140f58e5208d2070c39306c5036e1b38362819f1ca4164400180020d8a008c01106c503263948b00818f1ca437040b9870e075a05bc1d506c502ce39491de815f1ca4b5840ada46a0d8a052d68d06c5028e22f8362813b1ca4a7d40978e524d62046c72929dd0226a588362810f41741b14085a50a0d8a041c17506c501fe39491c080df1f341b1406b84060d8a030c7290e4101761d6836280a70ebc1b1404b87320d8a022c2fb06c5010e39483f4807b0e1c1f84031806201c200ec01d013900c63fa80050c9e021a009d3f10251001600284970916129410d80df0d7e140c009821a8043020c0444013846a00bc39d890b24a250e417b400580260084113821b00620014292850f007a1022002c021044e086c06f802f000a1af416980130e76242c928943905ee00f6002868d0042089c00981290d6600c406482710c4a27dc1a3814b0171001601980310042089c10d8013082e0084113801301b6037c017821b096a09c412d86bf2256451c83d803703e202841df83b5000900c60188021044e004c34680ce8063129c010822704360b4c00980db006200f426e860d23920bda01ec0130042089c10d803d0d7e129c09b95df09f611143858073083600c41698735121622bc23785bf05ed00f601e8003094e019c02194db00b9010e06d81550c7a4b9c2ce85b10b463f8402e403d804204ec17195df0062129c06f802f00ce089c10d82d300261a5c36b800329b600cc35f8017077e512416882e508320672018c021044e0e1409d83108043090c01080710c4a27dc018872316022f741888003026a2372018c02101b601c431284c90d2e27dc31d80f70062577c97380f9026a168c229800304560b0401e86dd263605d43d88336807b20f446e40318042036c0388697007a18ec07b80130086055c78184410ac20ab400181ad045602cc018404381b6037c017824300e214b401e806b06c60d1c01081fd00261a5c02384410ac2)))) (q (q (ReplayFast.packedGroup 6 0x44c200ac003002a033c0174015806e00c4108801500fe004e001802f0026057200ac003005e1fb40188211048a005422680c2802b005400f802d806e00cc0268063006a458a00fc0310d26007c09a802989c2016a00fc037009a08441228031024a02dc29980a6802b03dc0188211009e005400f8027048a077c0ec81e1024a03e407e842502da061c17296b7072202dc01a8028804f000c03a401f800600540178031042200e42a787ed001d00560018037005e00c4108815d012a0134009c00f09463cda005c5a31371000e01b802d0016140c023804d00a6128c00a91bb00061334033844d026e0ce4009854f0f62014402f4003805a002c281801523761f5400f80030d2e110c062401f805a002c00a8037009a011c27985f30a06014c266804317ba00fa00ac037005a002c023804d00a6140c3ea801502961334013807a802b00dc005804d008e140c01687d5002a04d401e80270a7a007c346806a807b00dc00580530999005601b8015005a002c023804d0946014c3ea803d0006153c266403d818a1a340e54015806e002c02387d500a605040a2807103961a3404b80690999002e3ea8083013200cc01680150cfe1a6434a86970d1a3f6c1ce816902e600f41df800b00aa072a005c033000a00b412d8267001600d4251924f028500f60198037000a095c105831b0999005601b801503e617dc018802d0c3a00f44fb818504ae1eec26680df1e8602ba01ec037006601b40af802d0c3a08ec0cb81a505be061467687bb0752474c3cc85cf016e024a00ac03d0faa015c03687d50dba1b6403c802d0b9e032c02e80a308d20f8c00a87b70c461c7201ec0370d7a1f5402b86db010600b402d803d030a01dc26640a7827604d409e94ad04f6454a036c0330faa020c0168005046e0194393806d01be43e2036c0330faa00b4002823700ca020c39385cf0c7e01b406f8033080243a2036c72704e2037c7a290c500da09f4868402d85ee1f54320802c814b023c9a940a1816600da048c0370113012c04a407f809a025203ec0b90ff901a601b84ad00d6031a033c30b0ca217cc088406581fe019430382572b6203ca032c25701fe1efc079406181ce025202fc0030739010e01b804d00a6012c02184cc8017451c83d912b0142002a021c01f05ed00fe24383aa807b0c2c1d54031800a00ca015c7dd0191007e2268142802b18ec2e780b12c1a4712009c30b0169001601b80d5002a001400985d10c76019c023801f005e00ac01e82df006100f601e83e308d206ec1df82e50112138c27682b7058e180430180eb014500c68ab864f07fd00ae00f802f00ce061404884cd000a004c01580a50466007c01780d5002a122405f402b803e0e02013c69700fe01ac1d54013832e00ac1c18012803f1fb40024013800a019c06a94be800b019c17b80430026091c31f8249003e009c08180d522a63e64002847b03ca1e8c3d081670059009e03382f70086004c1238249003e03bc013800501d2039422681b70c7e1ebc2da80d51f31009e06a9152803f007c35e80130492175c1be82e506ee009c3d281aa804f1edc3c5802c803f004c12485d706fa0b941bb8247036e18fc17b804300ce007c03981df004e00c451280a7015623cc419812b025a038c05e803f03ca017c06a916280bf0024228403f9fce01a402f4031808616bc3d28309019a02cc47988ed1066241c095803101c61c2c03084ff06d1009e021801b1aba02ac47689070159007e00982490bae0df417281c906ee009c12381b70c7e0bdc021806703da0c3c0c68191015623b448380310e1600fc072800501d2113400f84e90892596c032403f8c7e03d403e80d70b5e168c06a803e81eb035481d40ef8026175c12440ed86fa0b92034c27100d103a600280e50036113420f401381aa0102004c0130011016e0948008800b001402d40e78012001409940e5801200140934015800a0052070c39f0011037e091800881bb00142a440d7800a134a06ac0ed0011033e00281e2816b001405a40cd800a0fda064c009000a045a063c4a10011031600480050229030606a80088177002400281808127024c00440b781ea002203bc077001102ce1cb80088163002400280ce8137026c00440ab800a02aa057c963001102b6544800881534724004409d818e002204cc0b30011025e00280af00110246b458008811b254c00440838012001404e407f812e002203cc005011a0022038c009000a287a035c009000a52ea033c2db0011018e16b800880c31c4c0044057800a0e5400440538a120022026c51b0011012e28f8008808f148c00440438a56002201ac6bf001100c639c8008805b010c004402b8012148c01b4009806600ac002802d09ce00bc004849b06b60612016c1ab09ce00bc05f864109ce00bc1da8045005a046c19d876f0f2205cc4728168805b001400480ad048e011400181ff008200b408c809509ca013200cca0d0032089400ec60700cd006650682188013002400c8040801f023c01d4009806600c40cb8005001200ac273802f003208bc0fe83e3001e00741a0841304d200d428c9157080245d200ec22f02be00240d5802b09ce00bc309943d0b7e0072007c0050c26061424d85070c92057c9db81aa8013003c0158031006e065c273802f003a02fc004947902e64d940b4401d8032) (q (ReplayFast.packedGroup 4 0x12c01b4005806600140058009005a002c003801e8017004c003c00701fe057a004c00901fe04ec00a800701760252004c013006e003c0a2814b000e137c02680350012027483d9057211a01640fb809f01e10026007814b0c7a002c27f859d0b6216bc17c801709fe002c31e8008802f00dc0268271002d003e01b80150112003a00ac00700ca057a007c037001e055400384990832006403f808a801f000c01780070122003c3f68498801f03640698065037a1064212801d059d00262d8859d0d1a0022003c037042200540268035001e000c019802f0fda001c16f917b07c60d748bb878b01d9003e00a800f003f1a34014400f806e0054018800f009a04ec04a4015800600c4007802f0c7a113420580dd08fa004c09b80f901fa153c067809900161ec43d78103073a008c02880808027000c017844d0816037404e853c801f000c01b803300c600c400780d901a600bc108863d0fda00ec2eb8013009a00b47d187b10f5e040c8a9837d00820b940a0830f25ae109418983d28027175c31e844d011e030c06e80d70d2211f42b0862b0f12040c0bd80250346008a007c0370062084400a8027005602dc01e844d001e004c01c833910ca007c02582f6807b00dc026802d10ca443a015c15902ae09140ef802b0739007e88b903b04fe) (ReplayFast.packedGroup 3 0x3fc01580c100c10026016800f05ee000c0db8031045e0024002800d270e006ca48819f00420042004c009006208bc030400d800602344758cdf0012004c00a8173001a012403981e6801f00b424c800f016e02a2016c15f005700c41aa822f014900a62438004803b009c00e82f70142239c108818503fa037cb0b401d804e065c00180050036524417b816900620014243801502e6004c04688eb19be140c01a801d009201cc29981aa804b0384019402385d600ca001c003005d007e1d18032803b026c0194019886600da00bd4c1006500569b280368027107401b400f8c2200da005c383006500260268036800f))) (q (ReplayFast.packedGroup 2 0x1c011815e800300341228003000a025400d94910026000c00687a500de1e2c022811b0206000419f825f28c2034401d91e301b5004e0028095001a000c172801b292206643ee90a28023021426680e30031001628180050181003e05b800b002d00360e48009832e0074013800902be00c411781b7010e) (q (ReplayFast.packedGroup 1 0xc417b8001004a00a2000c00105ee0284473923701be01f40c240018002021417b803101fe037c00840018002000c00481a5001d000e24c80090002) (ReplayFast.packedGroup 0 0x4e002400080b700160bdc0c280090b82007c0d540018012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34870 : (runProg 6 (evenMask 217) (s34870,get4 s34870 0) p34870).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [40, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [24] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 54] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  intro h16 h20 h22 h23 h30 h64 h78 h84 h87 h92 h118 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34870 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3319,Z6740,(R u1 Z3 1)⟩,⟨(R u109 Z659 109),(R (R Z4381 u23 23) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u30 Z1636 30),(R Z5122 u78 78),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u109 Z2323 109),Z5696,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z163,Z3598,(R Z7056 u16 16),Z163⟩,⟨(R u20 Z993 20),Z4576,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1875,Z5245,Z1875,Z1875⟩,⟨(R u49 Z2524 49),(R Z5846 u127 127),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z341,Z3826,(R Z7375 u16 16),Z341⟩,⟨Z1286,Z4847,Z1286,Z1286⟩,⟨Z2048,(R (R Z5480 u22 22) u127 127),Z2048,Z2048⟩,⟨(R u118 Z2781 118),(R Z6132 u92 92),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨Z480,(R (R (R Z4135 u23 23) u78 78) u87 87),Z7824,Z480⟩,⟨(R u20 Z1427 20),Z4987,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2205,(R (R Z5575 u23 23) u87 87),Z2205,Z2205⟩,⟨(R u124 Z2976 124),Z6392,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3382,Z6787,(R u65 Z28 65)⟩,⟨Z755,(R (R Z4405 u23 23) u87 87),Z755,Z755⟩,⟨Z1746,(R Z5146 u78 78),Z1746,Z1746⟩,⟨(R u45 Z2339 45),Z5728,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3635,(R Z7185 u16 16),(R u1 Z200 1)⟩,⟨(R u20 Z1009 20),(R Z4648 u127 127),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u45 Z1904 45),Z5270,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2575,Z5970,Z2575,Z2575⟩⟩,⟨⟨Z366,Z3873,(R Z7447 u92 92),Z366⟩,⟨(R u30 Z1314 30),(R Z4912 u78 78),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2064,(R (R Z5519 u23 23) u87 87),Z2064,Z2064⟩,⟨(R Z2836 u87 87),Z6216,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z512,(R Z4176 u78 78),Z512,Z512⟩,⟨Z1507,Z5013,Z1507,Z1507⟩,⟨(R u107 Z2230 107),Z5600,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z6466,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3434,(R Z6829 u92 92),(R u65 Z62 65)⟩,⟨(R Z824 u78 78),Z4454,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1781,(R Z5176 u78 78),Z1781,Z1781⟩,⟨Z2435,Z5754,Z2435,Z2435⟩⟩,⟨⟨Z256,Z3682,(R Z7301 u16 16),Z256⟩,⟨(R u118 Z1125 118),Z4734,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R Z1966 u54 54),(R Z5312 u127 127),(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨(R u124 Z2659 124),Z6007,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z390,(R (R Z3993 u23 23) u87 87),Z7552,Z390⟩,⟨(R Z1357 u92 92),Z4932,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2087,(R (R Z5536 u23 23) u87 87),Z2087,Z2087⟩,⟨(R u118 Z2869 118),(R Z6276 u16 16),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R u107 Z556 107),Z4236,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u30 Z1535 30),(R Z5053 u127 127),(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨(R u43 Z2249 43),Z5627,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u45 Z3119 45),(R Z6540 u92 92),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3496,Z6889,(R u65 Z116 65)⟩,⟨Z927,Z4539,Z927,Z927⟩,⟨Z1849,(R (R Z5224 u23 23) u87 87),Z1849,Z1849⟩,⟨(R u113 Z2507 113),Z5791,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3737,(R Z7335 u16 16),(R Z298 u78 78)⟩,⟨Z1242,(R (R Z4814 u23 23) u87 87),Z1242,Z1242⟩,⟨Z2006,(R Z5435 u22 22),Z2006,Z2006⟩,⟨(R u113 Z2719 113),Z6070,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4068 u23 23) u87 87),Z7670,(R u1 Z414 1)⟩,⟨Z1397,(R (R Z4968 u23 23) u87 87),Z1397,Z1397⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5554 u23 23) u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u49 Z2898 49),Z6328,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z604,(R Z4354 u22 22),Z604,Z604⟩,⟨Z1588,(R (R Z5098 u22 22) u78 78),Z1588,Z1588⟩,⟨(R u45 Z2306 45),Z5654,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3232 u64 64),Z6622,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3325,(R Z6754 u92 92),(R u1 Z12 1)⟩,⟨(R Z665 u78 78),(R (R Z4386 u23 23) u87 87),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u128 Z1661 128),(R Z5129 u78 78),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u109 Z2327 109),(R Z5707 u127 127),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z178,Z3604,Z7115,Z178⟩,⟨(R u20 Z997 20),Z4592,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1880,Z5253,Z1880,Z1880⟩,⟨(R u49 Z2531 49),Z5864,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3830,(R Z7386 u16 16),(R Z349 u87 87)⟩,⟨Z1293,Z4859,Z1293,Z1293⟩,⟨Z2052,(R (R Z5502 u22 22) u127 127),Z2052,Z2052⟩,⟨(R u118 Z2786 118),(R Z6170 u16 16),(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨Z489,(R Z4144 u78 78),Z489,Z489⟩,⟨(R u30 Z1467 30),Z4997,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u43 Z2214 43),(R (R (R Z5580 u23 23) u87 87) u127 127),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z2984 124),(R Z6410 u92 92),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3390,(R Z6796 u92 92),(R u65 Z32 65)⟩,⟨Z774,(R (R Z4413 u23 23) u87 87),Z774,Z774⟩,⟨Z1755,(R Z5152 u78 78),Z1755,Z1755⟩,⟨(R u109 Z2360 109),Z5736,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3649,Z7200,(R u65 Z221 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z4692 u127 127),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u109 Z1924 109),Z5280,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2588 49),Z5978,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3880,Z7465,(R Z377 u16 16)⟩,⟨(R u30 Z1320 30),(R Z4916 u78 78),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2068,(R (R Z5523 u23 23) u87 87),Z2068,Z2068⟩,⟨Z2840,(R Z6238 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u43 Z522 43),(R Z4196 u22 22),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1514 u94 94),Z5024,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2235 107),(R Z5607 u127 127),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3045 107),Z6482,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3452,(R Z6841 u92 92),(R u65 Z66 65)⟩,⟨(R Z829 u78 78),Z4478,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u43 Z1793 43),(R (R Z5182 u78 78) u127 127),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5763,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z268 u22 22),Z3707,(R Z7308 u16 16),(R Z268 u22 22)⟩,⟨Z1133,(R (R Z4753 u22 22) u78 78),Z1133,Z1133⟩,⟨(R u118 Z1975 118),(R (R (R Z5421 u22 22) u23 23) u87 87),(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨(R u124 Z2671 124),Z6018,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z395,Z4012,(R Z7633 u92 92),Z395⟩,⟨Z1362,(R (R (R Z4952 u22 22) u23 23) u87 87),Z1362,Z1362⟩,⟨Z2092,(R (R (R Z5541 u23 23) u87 87) u127 127),Z2092,Z2092⟩,⟨Z2873,(R Z6286 u16 16),Z2873,Z2873⟩⟩,⟨⟨Z565,Z4247,Z565,Z565⟩,⟨(R u30 Z1542 30),(R Z5063 u78 78),(R u30 Z1542 30),(R u30 Z1542 30)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z5634,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u109 Z3137 109),(R Z6552 u92 92),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3522,(R Z6920 u16 16),(R u65 Z126 65)⟩,⟨(R Z933 u84 84),Z4548,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1858,(R (R Z5228 u23 23) u87 87),Z1858,Z1858⟩,⟨(R u113 Z2511 113),Z5807,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z309,Z3759,(R Z7340 u16 16),Z309⟩,⟨(R (R Z1249 u84 84) u87 87),(R (R Z4820 u23 23) u87 87),(R (R Z1249 u84 84) u87 87),(R (R Z1249 u84 84) u87 87)⟩,⟨Z2017,(R (R Z5442 u22 22) u127 127),Z2017,Z2017⟩,⟨(R u118 Z2768 118),Z6082,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨(R u65 Z434 65),Z4078,Z7679,(R u65 Z434 65)⟩,⟨(R Z1407 u92 92),(R (R Z4972 u23 23) u87 87),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2155,(R (R Z5559 u23 23) u87 87),Z2155,Z2155⟩,⟨(R u113 Z2934 113),Z6350,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z613,(R (R Z4369 u23 23) u87 87),Z613,Z613⟩,⟨Z1599,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1599,Z1599⟩,⟨(R u45 Z2310 45),(R Z5662 u127 127),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3237,Z6662,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3339,(R Z6765 u16 16),(R u65 Z20 65)⟩,⟨Z724,(R (R Z4392 u23 23) u87 87),Z724,Z724⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5133 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 Z2331 45),Z5715,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3614,(R Z7173 u16 16),(R Z188 u84 84)⟩,⟨(R u20 Z1001 20),Z4614,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1885,Z5260,Z1885,Z1885⟩,⟨(R u113 Z2551 113),Z5875,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z353,Z3845,Z7406,Z353⟩,⟨Z1304,(R Z4867 u127 127),Z1304,Z1304⟩,⟨Z2056,(R (R Z5510 u23 23) u87 87),Z2056,Z2056⟩,⟨Z2793,Z6188,Z2793,Z2793⟩⟩,⟨⟨Z501,(R Z4152 u78 78),Z501,Z501⟩,⟨(R u30 Z1474 30),Z5003,(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u43 Z2222 43),Z5587,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z2988 124),Z6432,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3397,(R Z6808 u92 92),(R u1 Z37 1)⟩,⟨Z809,(R (R (R Z4420 u23 23) u87 87) u127 127),Z809,Z809⟩,⟨Z1770,(R Z5163 u78 78),Z1770,Z1770⟩,⟨Z2382,(R Z5742 u127 127),Z2382,Z2382⟩⟩,⟨⟨(R u65 Z231 65),Z3660,(R Z7255 u92 92),(R u65 Z231 65)⟩,⟨Z1088,Z4713,Z1088,Z1088⟩,⟨(R u109 Z1936 109),Z5296,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2604 113),Z5986,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z381,Z3884,Z7506,Z381⟩,⟨(R u30 Z1326 30),(R Z4922 u22 22),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2078,(R (R Z5527 u23 23) u87 87),Z2078,Z2078⟩,⟨Z2859,(R Z6250 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R u43 Z531 43),Z4206,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u30 Z1520 30),Z5034,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u107 Z2239 107),Z5611,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z6496 u92 92),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3463,(R Z6846 u92 92),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4492,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1819 107),(R (R Z5189 u78 78) u127 127),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2483,(R Z5773 u127 127),Z2483,Z2483⟩⟩,⟨⟨(R Z273 u22 22),Z3713,(R Z7317 u16 16),(R Z273 u22 22)⟩,⟨(R Z1142 u94 94),(R Z4766 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1982,(R (R (R Z5426 u22 22) u23 23) u87 87),Z1982,Z1982⟩,⟨(R u49 Z2693 49),(R Z6038 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z399,Z4043,(R Z7644 u92 92),Z399⟩,⟨Z1367,(R Z4957 u22 22),Z1367,Z1367⟩,⟨Z2096,(R (R Z5545 u23 23) u87 87),Z2096,Z2096⟩,⟨(R u118 Z2878 118),Z6300,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R Z588 u16 16),(R (R (R Z4314 u22 22) u23 23) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1573,(R Z5068 u78 78),Z1573,Z1573⟩,⟨(R u107 Z2275 107),(R Z5642 u127 127),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u109 Z3151 109),(R Z6564 u92 92),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨Z139,Z3553,(R Z6930 u16 16),Z139⟩,⟨(R (R Z983 u84 84) u87 87),Z4556,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1862,(R (R Z5233 u23 23) u87 87),Z1862,Z1862⟩,⟨(R u113 Z2515 113),Z5818,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z322,Z3763,(R Z7351 u16 16),Z322⟩,⟨Z1255,(R (R (R Z4825 u23 23) u87 87) u127 127),Z1255,Z1255⟩,⟨Z2022,(R Z5448 u22 22),Z2022,Z2022⟩,⟨(R u118 Z2773 118),Z6102,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z455,Z4092,(R Z7695 u92 92),Z455⟩,⟨(R Z1411 u92 92),(R (R Z4977 u23 23) u87 87),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2176,(R (R (R Z5565 u23 23) u87 87) u127 127),Z2176,Z2176⟩,⟨Z2952,(R Z6362 u92 92),Z2952,Z2952⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4373 u23 23) u87 87),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R Z1619 u87 87),(R (R (R Z5109 u23 23) u78 78) u87 87),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2314 109),Z5670,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u128 Z3304 128),(R Z6715 u16 16),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3375,(R Z6774 u16 16),(R u65 Z24 65)⟩,⟨(R Z748 u16 16),(R (R Z4401 u23 23) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5139 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 Z2335 45),Z5723,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z192 u84 84),Z3618,(R (R Z7178 u16 16) u92 92),(R Z192 u84 84)⟩,⟨(R u20 Z1005 20),Z4624,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1889,Z5264,Z1889,Z1889⟩,⟨(R u118 (R u113 Z2555 113) 118),Z5960,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z359,Z3861,Z7429,Z359⟩,⟨(R u30 Z1308 30),(R (R (R Z4907 u23 23) u78 78) u87 87),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2060,(R (R Z5514 u23 23) u87 87),Z2060,Z2060⟩,⟨(R Z2810 u23 23),Z6202,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4166 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1503,Z5007,Z1503,Z1503⟩,⟨(R u107 Z2226 107),Z5592,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2999,(R Z6454 u92 92),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3412,Z6822,(R u1 Z42 1)⟩,⟨Z820,Z4432,Z820,Z820⟩,⟨Z1777,(R Z5167 u78 78),Z1777,Z1777⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5748,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3672,(R Z7293 u16 16),(R u65 Z239 65)⟩,⟨Z1093,(R Z4720 u127 127),Z1093,Z1093⟩,⟨Z1956,Z5303,Z1956,Z1956⟩,⟨(R u113 Z2617 113),Z5998,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z386,Z3934,(R Z7525 u92 92),Z386⟩,⟨Z1353,Z4926,Z1353,Z1353⟩,⟨Z2082,(R (R Z5532 u23 23) u87 87),Z2082,Z2082⟩,⟨(R Z2865 u64 64),(R Z6264 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u107 Z547 107),Z4216,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u30 Z1526 30),Z5047,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u43 Z2243 43),(R Z5616 u127 127),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3105,Z6514,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3488,Z6871,(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4514,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1833,(R Z5211 u22 22),Z1833,Z1833⟩,⟨(R u49 Z2499 49),Z5779,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z285,Z3719,(R Z7324 u16 16),Z285⟩,⟨(R u20 Z1220 20),Z4782,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u118 Z1988 118),(R Z5431 u22 22),(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6056,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z403,Z4056,Z7662,Z403⟩,⟨Z1378,(R Z4962 u22 22),Z1378,Z1378⟩,⟨Z2102,(R (R (R Z5550 u23 23) u87 87) u127 127),Z2102,Z2102⟩,⟨(R u128 Z2883 128),(R Z6312 u92 92),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z592,(R Z4334 u22 22),Z592,Z592⟩,⟨Z1579,(R (R (R (R Z5088 u22 22) u23 23) u78 78) u87 87),Z1579,Z1579⟩,⟨(R u45 Z2299 45),Z5648,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u30 Z3177 30),Z6610,(R u30 Z3177 30),(R u30 Z3177 30)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3575,Z7016,(R u20 Z158 20)⟩,⟨(R Z988 u87 87),Z4568,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1869,Z5239,Z1869,Z1869⟩,⟨(R u113 Z2519 113),(R Z5831 u127 127),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z330,Z3773,(R (R Z7359 u16 16) u92 92),Z330⟩,⟨Z1279,Z4834,Z1279,Z1279⟩,⟨Z2043,(R Z5459 u22 22),Z2043,Z2043⟩,⟨(R u118 Z2777 118),Z6116,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z472,(R Z4124 u78 78),(R Z7756 u92 92),Z472⟩,⟨Z1419,Z4981,Z1419,Z1419⟩,⟨Z2201,(R (R Z5570 u23 23) u87 87),Z2201,Z2201⟩,⟨(R Z2970 u60 60),Z6378,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4377 u23 23) u87 87),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R Z1624 u87 87) u127 127),(R (R (R (R Z5114 u23 23) u78 78) u87 87) u127 127),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u109 Z2319 109),Z5685,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u128 (R u124 Z3309 124) 128),Z6725,(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3321,Z6742,(R u1 Z4 1)⟩,⟨(R u109 Z660 109),(R (R Z4382 u23 23) u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5125 u78 78),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2324 109),(R Z5697 u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z172,Z3601,(R (R Z7058 u16 16) u92 92),Z172⟩,⟨(R u20 Z994 20),Z4582,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1876,(R Z5246 u127 127),Z1876,Z1876⟩,⟨(R u49 Z2525 49),(R Z5852 u127 127),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z344,Z3827,(R Z7377 u16 16),Z344⟩,⟨Z1287,Z4854,Z1287,Z1287⟩,⟨Z2049,(R Z5495 u22 22),Z2049,Z2049⟩,⟨(R u118 Z2782 118),Z6140,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨Z484,(R (R (R Z4136 u23 23) u78 78) u87 87),Z484,Z484⟩,⟨(R u20 Z1430 20),(R Z4990 u127 127),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2206,(R (R (R Z5576 u23 23) u87 87) u127 127),Z2206,Z2206⟩,⟨Z2978,Z6394,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3384,Z6788,(R u65 Z29 65)⟩,⟨Z758,(R (R Z4406 u23 23) u87 87),Z758,Z758⟩,⟨Z1748,(R (R Z5147 u78 78) u127 127),Z1748,Z1748⟩,⟨(R u109 Z2356 109),Z5730,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3637,(R Z7186 u16 16),(R u1 Z201 1)⟩,⟨Z1042,Z4676,Z1042,Z1042⟩,⟨(R u45 Z1905 45),Z5271,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2576 49),Z5972,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z369,Z3874,(R Z7448 u92 92),Z369⟩,⟨Z1317,(R Z4913 u78 78),Z1317,Z1317⟩,⟨Z2065,(R (R (R Z5520 u23 23) u87 87) u127 127),Z2065,Z2065⟩,⟨(R (R Z2837 u87 87) u127 127),Z6222,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4182 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1509,Z5014,Z1509,Z1509⟩,⟨(R u107 Z2232 107),Z5603,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z6470,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3437,Z6833,(R u65 Z63 65)⟩,⟨(R Z825 u78 78),(R Z4466 u127 127),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1782,(R (R Z5177 u78 78) u127 127),Z1782,Z1782⟩,⟨(R Z2456 u64 64),Z5755,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z258,Z3683,(R Z7302 u16 16),Z258⟩,⟨Z1127,(R (R Z4737 u23 23) u87 87),Z1127,Z1127⟩,⟨(R Z1967 u54 54),(R (R (R Z5418 u22 22) u23 23) u87 87),(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R u124 Z2662 124),Z6008,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z392,(R (R Z3996 u23 23) u87 87),Z7558,Z392⟩,⟨(R (R Z1359 u92 92) u94 94),Z4933,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2088,(R (R Z5537 u23 23) u87 87),Z2088,Z2088⟩,⟨(R u118 Z2870 118),(R Z6281 u16 16),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨(R u107 Z557 107),Z4240,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u30 Z1538 30),(R Z5056 u127 127),(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u43 Z2251 43),Z5628,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u45 Z3121 45),(R Z6542 u92 92),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3501,Z6893,(R u65 Z117 65)⟩,⟨(R Z930 u84 84),Z4545,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1850,(R (R Z5225 u23 23) u87 87),Z1850,Z1850⟩,⟨(R u113 Z2508 113),Z5792,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z300,Z3739,(R Z7336 u16 16),Z300⟩,⟨Z1243,(R (R Z4815 u23 23) u87 87),Z1243,Z1243⟩,⟨Z2008,(R Z5437 u22 22),Z2008,Z2008⟩,⟨(R u113 Z2720 113),Z6072,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4074,Z7673,(R u1 Z420 1)⟩,⟨Z1398,(R (R Z4969 u23 23) u87 87),Z1398,Z1398⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5555 u23 23) u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u49 Z2902 49),Z6330,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z606,(R Z4356 u22 22),Z606,Z606⟩,⟨Z1591,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1591,Z1591⟩,⟨(R u45 Z2307 45),Z5655,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3234 u64 64),Z6624,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3327,Z6758,(R u1 Z16 1)⟩,⟨(R u30 Z679 30),(R (R Z4388 u23 23) u87 87),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u128 Z1671 128),(R Z5130 u78 78),(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u109 Z2328 109),Z5709,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z180,Z3606,Z7146,Z180⟩,⟨(R u20 Z998 20),Z4596,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1882,Z5256,Z1882,Z1882⟩,⟨(R u49 Z2532 49),(R Z5865 u127 127),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z350 u87 87),Z3831,Z7399,(R Z350 u87 87)⟩,⟨Z1296,Z4861,Z1296,Z1296⟩,⟨Z2053,(R (R Z5505 u22 22) u127 127),Z2053,Z2053⟩,⟨Z2787,Z6174,Z2787,Z2787⟩⟩,⟨⟨Z495,(R Z4146 u78 78),Z495,Z495⟩,⟨(R u30 Z1468 30),Z5000,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u43 Z2216 43),(R (R Z5582 u23 23) u87 87),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u124 Z2985 124),(R Z6412 u92 92),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3392,Z6800,(R u65 Z34 65)⟩,⟨Z775,(R (R Z4414 u23 23) u87 87),Z775,Z775⟩,⟨Z1756,(R Z5153 u78 78),Z1756,Z1756⟩,⟨(R u109 Z2361 109),(R Z5737 u127 127),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3653,Z7232,(R u65 Z225 65)⟩,⟨(R Z1067 u22 22),Z4696,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u109 Z1925 109),Z5283,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2591 49),Z5980,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3881,Z7474,(R Z378 u16 16)⟩,⟨Z1322,(R Z4917 u78 78),Z1322,Z1322⟩,⟨Z2069,(R (R Z5524 u23 23) u87 87),Z2069,Z2069⟩,⟨Z2846,(R Z6240 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4198 u23 23) u87 87),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1515 u94 94),Z5027,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2236 107),Z5608,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z6484,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3454,(R Z6842 u92 92),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4480,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1807,(R Z5185 u78 78),Z1807,Z1807⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5767 u127 127),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R Z270 u22 22),Z3708,(R (R Z7310 u16 16) u92 92),(R Z270 u22 22)⟩,⟨(R u118 Z1134 118),(R (R (R Z4754 u23 23) u78 78) u87 87),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1976,(R (R (R Z5422 u22 22) u23 23) u87 87),Z1976,Z1976⟩,⟨(R Z2677 u84 84),Z6020,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z396,Z4032,Z7637,Z396⟩,⟨Z1364,(R Z4953 u22 22),Z1364,Z1364⟩,⟨Z2093,(R (R Z5542 u23 23) u87 87),Z2093,Z2093⟩,⟨(R u128 Z2874 128),Z6294,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z579,Z4248,Z579,Z579⟩,⟨(R u30 (R Z1544 u22 22) 30),(R Z5064 u78 78),(R u30 (R Z1544 u22 22) 30),(R u30 (R Z1544 u22 22) 30)⟩,⟨(R u107 Z2272 107),Z5638,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3139 109),(R Z6558 u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3524,(R (R Z6922 u16 16) u92 92),(R u65 Z127 65)⟩,⟨Z936,(R Z4549 u127 127),Z936,Z936⟩,⟨Z1859,(R (R Z5229 u23 23) u87 87),Z1859,Z1859⟩,⟨(R u113 Z2512 113),Z5809,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z315,Z3760,(R Z7341 u16 16),Z315⟩,⟨(R (R Z1250 u84 84) u87 87),(R (R Z4821 u23 23) u87 87),(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,⟨Z2018,(R Z5445 u22 22),Z2018,Z2018⟩,⟨(R u118 Z2769 118),Z6084,(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨(R u65 Z437 65),Z4080,Z7680,(R u65 Z437 65)⟩,⟨(R Z1408 u92 92),(R (R Z4973 u23 23) u87 87),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2169,(R (R Z5560 u23 23) u87 87),Z2169,Z2169⟩,⟨(R u113 Z2937 113),Z6354,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4370 u23 23) u87 87),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1601,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1601,Z1601⟩,⟨(R u45 Z2311 45),Z5664,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u128 (R u124 Z3301 124) 128),Z6666,(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3341,(R Z6767 u16 16),(R u65 Z21 65)⟩,⟨Z741,(R (R Z4394 u23 23) u87 87),Z741,Z741⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5136 u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 Z2332 45),Z5718,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z189,Z3615,(R Z7174 u16 16),Z189⟩,⟨(R u20 Z1002 20),Z4616,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1886,Z5261,Z1886,Z1886⟩,⟨(R u113 Z2552 113),Z5911,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z354,Z3847,Z7408,Z354⟩,⟨Z1305,Z4894,Z1305,Z1305⟩,⟨Z2057,(R (R Z5511 u23 23) u87 87),Z2057,Z2057⟩,⟨Z2795,Z6190,Z2795,Z2795⟩⟩,⟨⟨Z505,(R Z4156 u78 78),Z505,Z505⟩,⟨(R u30 Z1475 30),Z5004,(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u43 Z2223 43),Z5588,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2991,Z6440,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3399,Z6812,(R u1 Z39 1)⟩,⟨Z810,Z4422,Z810,Z810⟩,⟨Z1772,(R (R Z5164 u78 78) u127 127),Z1772,Z1772⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5743,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3661,Z7272,(R u65 Z232 65)⟩,⟨(R Z1089 u87 87),Z4714,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1939,Z5298,Z1939,Z1939⟩,⟨(R u113 Z2605 113),Z5988,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z382,Z3885,Z7507,Z382⟩,⟨Z1341,(R (R Z4923 u23 23) u87 87),Z1341,Z1341⟩,⟨Z2079,(R (R Z5528 u23 23) u87 87),Z2079,Z2079⟩,⟨(R (R Z2861 u54 54) u64 64),(R (R Z6254 u16 16) u92 92),(R (R Z2861 u54 54) u64 64),(R (R Z2861 u54 54) u64 64)⟩⟩,⟨⟨(R u43 Z532 43),Z4208,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u30 Z1522 30),Z5038,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u107 Z2240 107),Z5612,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z3092 124),Z6502,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3464,Z6857,(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4496,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1827 107),(R (R Z5192 u78 78) u127 127),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2491 49),Z5774,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z276,Z3715,(R Z7320 u16 16),Z276⟩,⟨Z1201,(R (R Z4770 u23 23) u87 87),Z1201,Z1201⟩,⟨(R u118 Z1983 118),(R (R (R Z5427 u22 22) u23 23) u87 87),(R u118 Z1983 118),(R u118 Z1983 118)⟩,⟨(R u49 Z2694 49),Z6046,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z400,(R Z4048 u127 127),(R Z7646 u92 92),Z400⟩,⟨Z1371,(R Z4958 u22 22),Z1371,Z1371⟩,⟨Z2099,(R (R Z5546 u23 23) u87 87),Z2099,Z2099⟩,⟨(R u118 Z2879 118),Z6304,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z589,(R (R (R Z4315 u22 22) u23 23) u87 87),Z589,Z589⟩,⟨Z1575,(R Z5069 u78 78),Z1575,Z1575⟩,⟨(R u124 (R u107 Z2276 107) 124),Z5643,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R Z3153 u127 127),Z6602,(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩⟩,⟨⟨⟨Z141,Z3557,(R Z6972 u92 92),Z141⟩,⟨(R (R Z984 u84 84) u87 87),Z4560,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1863,(R (R (R Z5234 u23 23) u87 87) u127 127),Z1863,Z1863⟩,⟨(R u113 Z2516 113),Z5819,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3764,(R (R Z7354 u16 16) u92 92),(R Z323 u23 23)⟩,⟨Z1275,Z4826,Z1275,Z1275⟩,⟨Z2032,(R Z5449 u22 22),Z2032,Z2032⟩,⟨(R u118 Z2774 118),(R Z6106 u16 16),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z459,Z4108,Z7709,Z459⟩,⟨(R u20 Z1415 20),(R (R (R Z4978 u23 23) u87 87) u127 127),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2177,(R (R Z5566 u23 23) u87 87),Z2177,Z2177⟩,⟨Z2963,(R Z6364 u92 92),Z2963,Z2963⟩⟩,⟨⟨Z618,(R (R Z4374 u23 23) u87 87),Z618,Z618⟩,⟨(R (R Z1620 u87 87) u127 127),(R (R (R Z5110 u23 23) u78 78) u87 87),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u109 Z2315 109),(R Z5671 u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 Z3306 128),Z6719,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3376,Z6779,(R u65 Z25 65)⟩,⟨(R Z749 u16 16),(R (R Z4402 u23 23) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1731,(R Z5142 u78 78),Z1731,Z1731⟩,⟨(R u45 Z2336 45),(R Z5724 u127 127),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z193 u84 84),Z3619,(R Z7180 u16 16),(R Z193 u84 84)⟩,⟨(R u20 Z1006 20),Z4636,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1890,Z5266,Z1890,Z1890⟩,⟨(R u113 Z2556 113),Z5962,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z360,Z3866,(R Z7434 u92 92),Z360⟩,⟨Z1310,(R Z4909 u78 78),Z1310,Z1310⟩,⟨Z2061,(R (R Z5515 u23 23) u87 87),Z2061,Z2061⟩,⟨Z2819,Z6206,Z2819,Z2819⟩⟩,⟨⟨Z509,(R Z4168 u78 78),Z509,Z509⟩,⟨Z1504,Z5008,Z1504,Z1504⟩,⟨(R u107 Z2227 107),Z5593,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u43 Z3011 43),(R Z6456 u92 92),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3417,Z6823,(R u1 Z43 1)⟩,⟨Z821,Z4434,Z821,Z821⟩,⟨Z1778,(R Z5170 u78 78),Z1778,Z1778⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5749 u127 127),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z244,Z3674,(R Z7295 u16 16),Z244⟩,⟨(R Z1094 u87 87),(R Z4729 u127 127),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1961,Z5305,Z1961,Z1961⟩,⟨Z2626,Z6000,Z2626,Z2626⟩⟩,⟨⟨Z387,(R Z3978 u78 78),(R Z7526 u92 92),Z387⟩,⟨(R (R Z1354 u92 92) u94 94),Z4928,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2084,(R (R Z5533 u23 23) u87 87),Z2084,Z2084⟩,⟨(R (R Z2866 u54 54) u64 64),(R Z6266 u16 16),(R (R Z2866 u54 54) u64 64),(R (R Z2866 u54 54) u64 64)⟩⟩,⟨⟨(R u107 Z548 107),Z4220,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u30 Z1529 30),Z5049,(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨(R u43 Z2244 43),Z5621,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u45 Z3108 45),Z6516,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3491,Z6872,(R u1 Z92 1)⟩,⟨Z883,Z4516,Z883,Z883⟩,⟨Z1837,(R Z5217 u22 22),Z1837,Z1837⟩,⟨(R u49 Z2503 49),Z5781,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z289,Z3722,(R Z7326 u16 16),Z289⟩,⟨Z1221,(R (R (R Z4799 u22 22) u23 23) u87 87),Z1221,Z1221⟩,⟨(R u118 Z1989 118),(R Z5432 u22 22),(R u118 Z1989 118),(R u118 Z1989 118)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6058,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z404,(R Z4062 u22 22),Z7664,Z404⟩,⟨Z1383,(R (R Z4965 u22 22) u127 127),Z1383,Z1383⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5551 u23 23) u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u128 Z2884 128),Z6318,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z593,(R Z4336 u22 22),Z593,Z593⟩,⟨Z1582,(R (R Z5089 u22 22) u78 78),Z1582,Z1582⟩,⟨(R u45 Z2300 45),(R Z5649 u127 127),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3179 u54 54) u64 64),Z6612,(R (R Z3179 u54 54) u64 64),(R (R Z3179 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨Z159,Z3578,Z7022,Z159⟩,⟨(R u20 Z990 20),Z4570,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1870,Z5241,Z1870,Z1870⟩,⟨(R u113 Z2520 113),(R Z5837 u127 127),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z331,Z3774,(R (R Z7360 u16 16) u92 92),Z331⟩,⟨Z1281,(R Z4837 u127 127),Z1281,Z1281⟩,⟨Z2044,(R Z5460 u22 22),Z2044,Z2044⟩,⟨(R u118 Z2778 118),Z6120,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z475,(R (R Z4130 u22 22) u78 78),Z7803,Z475⟩,⟨(R u20 Z1421 20),Z4983,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2202,(R (R (R Z5571 u23 23) u87 87) u127 127),Z2202,Z2202⟩,⟨Z2971,Z6382,Z2971,Z2971⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4378 u23 23) u87 87),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1625,(R Z5116 u78 78),Z1625,Z1625⟩,⟨(R u109 Z2320 109),Z5691,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 (R Z3314 u127 127) 128),(R Z6732 u16 16),(R u128 (R Z3314 u127 127) 128),(R u128 (R Z3314 u127 127) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3322,(R Z6748 u16 16),(R u1 Z5 1)⟩,⟨(R u109 Z663 109),(R (R Z4383 u23 23) u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1659,(R (R Z5126 u78 78) u127 127),Z1659,Z1659⟩,⟨(R u109 Z2325 109),Z5700,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z174,Z3602,(R Z7062 u16 16),Z174⟩,⟨(R u20 Z995 20),Z4584,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1877,Z5247,Z1877,Z1877⟩,⟨(R u49 Z2526 49),Z5855,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z347 u87 87),Z3828,(R Z7383 u16 16),(R Z347 u87 87)⟩,⟨Z1290,Z4857,Z1290,Z1290⟩,⟨Z2050,(R (R Z5498 u22 22) u127 127),Z2050,Z2050⟩,⟨(R u118 Z2783 118),Z6146,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z485,(R Z4140 u78 78),Z485,Z485⟩,⟨(R Z1436 u60 60),Z4991,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u43 Z2212 43),(R (R Z5577 u23 23) u87 87),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2979,Z6402,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3385,Z6790,(R u65 Z30 65)⟩,⟨Z772,(R (R Z4407 u23 23) u87 87),Z772,Z772⟩,⟨Z1749,(R Z5150 u78 78),Z1749,Z1749⟩,⟨(R u109 Z2357 109),(R Z5731 u127 127),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3639,Z7191,(R u1 Z206 1)⟩,⟨(R (R Z1063 u22 22) u23 23),Z4680,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1913,Z5272,Z1913,Z1913⟩,⟨(R u49 Z2586 49),Z5974,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z372,Z3875,(R Z7450 u92 92),Z372⟩,⟨(R u30 Z1318 30),(R Z4914 u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2066,(R (R Z5521 u23 23) u87 87),Z2066,Z2066⟩,⟨(R (R Z2838 u87 87) u127 127),Z6224,(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4184 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1510,Z5015,Z1510,Z1510⟩,⟨(R u107 Z2233 107),Z5604,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z6474,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3439,Z6834,(R u65 Z64 65)⟩,⟨(R Z826 u78 78),(R Z4468 u127 127),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1784,(R Z5179 u78 78),Z1784,Z1784⟩,⟨(R Z2457 u16 16),Z5757,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z262,Z3684,(R Z7304 u16 16),Z262⟩,⟨(R u118 Z1128 118),Z4740,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R Z1969 u54 54),(R (R (R Z5419 u22 22) u23 23) u87 87),(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨(R u124 Z2665 124),Z6010,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z393,Z4004,Z7572,Z393⟩,⟨Z1360,Z4935,Z1360,Z1360⟩,⟨Z2090,(R (R Z5538 u23 23) u87 87),Z2090,Z2090⟩,⟨(R u128 Z2871 128),(R Z6282 u16 16),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u107 Z558 107),Z4245,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u30 (R Z1540 u22 22) 30),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u30 (R Z1540 u22 22) 30),(R u30 (R Z1540 u22 22) 30)⟩,⟨(R u107 Z2269 107),Z5630,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u45 Z3125 45),(R Z6548 u92 92),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3517,Z6895,(R u65 Z118 65)⟩,⟨(R Z931 u84 84),Z4546,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1853,(R (R Z5226 u23 23) u87 87),Z1853,Z1853⟩,⟨(R u113 Z2509 113),Z5797,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z304,Z3756,(R Z7337 u16 16),Z304⟩,⟨Z1247,(R (R Z4816 u23 23) u87 87),Z1247,Z1247⟩,⟨Z2009,(R Z5438 u22 22),Z2009,Z2009⟩,⟨(R u113 Z2726 113),Z6074,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z423 1),Z4076,Z7675,(R u1 Z423 1)⟩,⟨Z1399,(R (R Z4970 u23 23) u87 87),Z1399,Z1399⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5557 u23 23) u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2916,Z6332,Z2916,Z2916⟩⟩,⟨⟨Z609,(R (R Z4366 u22 22) u127 127),Z609,Z609⟩,⟨(R Z1593 u23 23),(R (R (R Z5103 u23 23) u78 78) u87 87),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u45 Z2308 45),Z5658,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3235 u64 64),Z6630,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3328,Z6761,(R u1 Z18 1)⟩,⟨(R u30 Z688 30),(R (R Z4389 u23 23) u87 87),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R (R Z1672 u92 92) u94 94),(R Z5131 u78 78),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨Z2329,Z5711,Z2329,Z2329⟩⟩,⟨⟨Z182,Z3609,Z7158,Z182⟩,⟨(R u20 Z999 20),Z4600,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1883,(R Z5257 u127 127),Z1883,Z1883⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z5868 u127 127),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨(R Z351 u87 87),Z3837,(R Z7401 u92 92),(R Z351 u87 87)⟩,⟨Z1299,Z4863,Z1299,Z1299⟩,⟨Z2054,(R (R Z5508 u22 22) u127 127),Z2054,Z2054⟩,⟨Z2789,Z6178,Z2789,Z2789⟩⟩,⟨⟨Z499,(R Z4148 u78 78),Z499,Z499⟩,⟨(R u30 Z1470 30),(R Z5001 u127 127),(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u43 Z2217 43),(R (R (R Z5583 u23 23) u87 87) u127 127),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u124 Z2986 124),Z6420,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨Z35,Z3394,Z6801,Z35⟩,⟨Z776,(R (R Z4416 u23 23) u87 87),Z776,Z776⟩,⟨Z1768,(R Z5155 u78 78),Z1768,Z1768⟩,⟨(R u109 Z2363 109),Z5738,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3654,Z7235,(R u65 Z226 65)⟩,⟨Z1076,Z4704,Z1076,Z1076⟩,⟨(R u109 Z1930 109),Z5287,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2602 113),Z5982,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3882,Z7480,(R Z379 u16 16)⟩,⟨(R u30 Z1324 30),(R Z4919 u78 78),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2076,(R (R Z5525 u23 23) u87 87),Z2076,Z2076⟩,⟨Z2847,(R Z6246 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R u43 Z528 43),(R (R Z4200 u23 23) u87 87),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R Z1516 u94 94),Z5029,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2237 107),Z5609,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z3080 124),Z6486,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3460,(R Z6843 u92 92),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4482,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1815 107),(R (R Z5186 u78 78) u127 127),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u128 Z2480 128),Z5769,(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨(R Z271 u22 22),Z3710,(R Z7314 u16 16),(R Z271 u22 22)⟩,⟨(R u118 Z1137 118),(R Z4761 u78 78),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u118 Z1979 118),(R (R (R Z5424 u22 22) u23 23) u87 87),(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨Z2681,Z6032,Z2681,Z2681⟩⟩,⟨⟨Z397,Z4036,Z7638,Z397⟩,⟨Z1365,(R Z4954 u22 22),Z1365,Z1365⟩,⟨Z2094,(R (R Z5543 u23 23) u87 87),Z2094,Z2094⟩,⟨(R u128 Z2875 128),Z6296,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4252 u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u30 (R Z1545 u22 22) 30),(R Z5065 u78 78),(R u30 (R Z1545 u22 22) 30),(R u30 (R Z1545 u22 22) 30)⟩,⟨(R u107 Z2273 107),Z5639,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3141 109),(R Z6560 u92 92),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3525,(R Z6926 u16 16),(R u65 Z128 65)⟩,⟨(R Z962 u23 23),(R Z4551 u127 127),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1860,(R (R Z5230 u23 23) u87 87),Z1860,Z1860⟩,⟨(R u113 Z2513 113),(R Z5810 u127 127),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z318,Z3761,(R (R Z7343 u16 16) u92 92),Z318⟩,⟨(R (R Z1252 u84 84) u87 87),(R (R Z4822 u23 23) u87 87),(R (R Z1252 u84 84) u87 87),(R (R Z1252 u84 84) u87 87)⟩,⟨Z2020,(R Z5446 u22 22),Z2020,Z2020⟩,⟨(R u118 Z2770 118),Z6090,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R u65 Z440 65),Z4084,(R Z7691 u92 92),(R u65 Z440 65)⟩,⟨(R Z1409 u92 92),(R (R Z4974 u23 23) u87 87),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2171,(R (R Z5561 u23 23) u87 87),Z2171,Z2171⟩,⟨Z2942,Z6356,Z2942,Z2942⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4371 u23 23) u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1604,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1604,Z1604⟩,⟨(R u45 Z2312 45),Z5665,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u128 (R u124 Z3302 124) 128),Z6680,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3353,(R (R Z6769 u16 16) u92 92),(R u65 Z22 65)⟩,⟨(R Z746 u16 16),(R (R Z4396 u23 23) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5137 u78 78) u127 127),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 Z2333 45),Z5720,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3616,(R Z7176 u16 16),(R Z190 u84 84)⟩,⟨(R u20 Z1003 20),(R Z4618 u127 127),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1887,Z5262,Z1887,Z1887⟩,⟨(R u118 (R u113 Z2553 113) 118),Z5954,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z356,Z3849,(R Z7424 u92 92),Z356⟩,⟨Z1306,Z4896,Z1306,Z1306⟩,⟨Z2058,(R (R Z5512 u23 23) u87 87),Z2058,Z2058⟩,⟨Z2801,(R Z6194 u92 92),Z2801,Z2801⟩⟩,⟨⟨(R Z506 u78 78),(R Z4160 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1477,Z5005,Z1477,Z1477⟩,⟨(R u43 Z2224 43),Z5590,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2992,Z6450,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3401,Z6813,(R u1 Z40 1)⟩,⟨Z811,Z4426,Z811,Z811⟩,⟨Z1774,(R Z5165 u78 78),Z1774,Z1774⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5745,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3670,Z7275,(R u65 Z233 65)⟩,⟨(R Z1090 u87 87),Z4715,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1943,Z5299,Z1943,Z1943⟩,⟨(R u113 Z2614 113),(R Z5990 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z384,Z3886,Z7509,Z384⟩,⟨Z1342,Z4924,Z1342,Z1342⟩,⟨Z2080,(R (R Z5530 u23 23) u87 87),Z2080,Z2080⟩,⟨(R (R Z2862 u54 54) u64 64),(R (R Z6256 u16 16) u92 92),(R (R Z2862 u54 54) u64 64),(R (R Z2862 u54 54) u64 64)⟩⟩,⟨⟨(R u107 Z542 107),Z4210,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u30 Z1523 30),Z5045,(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u107 Z2241 107),Z5613,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z6506,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩⟩,⟨⟨⟨Z87,Z3465,Z6863,Z87⟩,⟨(R u113 (R u65 Z872 65) 113),Z4508,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1828 107),(R (R (R Z5208 u22 22) u23 23) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2492 49),Z5777,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z277,Z3716,(R Z7321 u16 16),Z277⟩,⟨(R u20 Z1218 20),Z4773,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u118 Z1986 118),(R (R (R Z5429 u22 22) u23 23) u87 87),(R u118 Z1986 118),(R u118 Z1986 118)⟩,⟨(R u49 Z2700 49),Z6052,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z401,(R Z4050 u78 78),(R Z7647 u92 92),Z401⟩,⟨Z1372,(R Z4960 u22 22),Z1372,Z1372⟩,⟨Z2100,(R (R Z5547 u23 23) u87 87),Z2100,Z2100⟩,⟨(R u128 (R u118 Z2880 118) 128),Z6306,(R u128 (R u118 Z2880 118) 128),(R u128 (R u118 Z2880 118) 128)⟩⟩,⟨⟨(R Z590 u16 16),(R (R (R Z4316 u22 22) u23 23) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1576,(R Z5071 u78 78),Z1576,Z1576⟩,⟨(R u107 Z2277 107),Z5645,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3158,Z6606,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z146,Z3559,Z6976,Z146⟩,⟨(R (R Z985 u84 84) u87 87),Z4562,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1866,Z5235,Z1866,Z1866⟩,⟨(R u113 Z2517 113),Z5828,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z326 u23 23),Z3765,(R (R Z7356 u16 16) u92 92),(R Z326 u23 23)⟩,⟨Z1276,Z4827,Z1276,Z1276⟩,⟨Z2035,(R Z5450 u22 22),Z2035,Z2035⟩,⟨(R u118 Z2775 118),(R Z6108 u16 16),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z466,Z4116,(R Z7742 u92 92),Z466⟩,⟨Z1416,Z4979,Z1416,Z1416⟩,⟨Z2178,(R (R Z5567 u23 23) u87 87),Z2178,Z2178⟩,⟨Z2965,Z6372,Z2965,Z2965⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4375 u23 23) u87 87),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1622 u87 87) u127 127),(R (R (R Z5111 u23 23) u78 78) u87 87),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u109 Z2316 109),Z5678,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u128 (R u124 Z3307 124) 128),(R Z6721 u92 92),(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3378,Z6781,(R u65 Z26 65)⟩,⟨Z750,(R (R Z4403 u23 23) u87 87),Z750,Z750⟩,⟨Z1742,(R Z5143 u78 78),Z1742,Z1742⟩,⟨(R u45 Z2337 45),Z5725,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z194,Z3620,(R Z7182 u16 16),Z194⟩,⟨(R u20 Z1007 20),Z4642,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u45 Z1892 45),(R Z5267 u127 127),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2557 113),(R Z5966 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z363,Z3868,Z7441,Z363⟩,⟨(R u30 Z1312 30),(R Z4910 u78 78),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2062,(R (R Z5516 u23 23) u87 87),Z2062,Z2062⟩,⟨(R Z2834 u127 127),Z6210,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4170 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1505,Z5010,Z1505,Z1505⟩,⟨(R u107 Z2228 107),(R Z5597 u127 127),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u43 Z3016 43),Z6462,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3432,Z6824,(R u1 Z44 1)⟩,⟨Z822,Z4450,Z822,Z822⟩,⟨Z1779,(R (R Z5171 u78 78) u127 127),Z1779,Z1779⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5752 u127 127),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z247,Z3675,(R Z7296 u16 16),Z247⟩,⟨Z1122,(R Z4731 u127 127),Z1122,Z1122⟩,⟨(R Z1964 u54 54),(R Z5306 u127 127),(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨Z2628,Z6005,Z2628,Z2628⟩⟩,⟨⟨Z388,(R Z3980 u78 78),(R Z7528 u92 92),Z388⟩,⟨(R (R Z1355 u92 92) u94 94),Z4929,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2085,(R (R Z5534 u23 23) u87 87),Z2085,Z2085⟩,⟨(R u118 Z2867 118),(R Z6270 u16 16),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R u107 Z551 107),Z4224,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u30 Z1531 30),(R Z5050 u127 127),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u43 Z2246 43),Z5623,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u45 Z3115 45),Z6522,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3493,Z6875,(R u1 Z100 1)⟩,⟨(R Z908 u22 22),Z4521,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1838,(R (R Z5222 u23 23) u87 87),Z1838,Z1838⟩,⟨(R u49 Z2505 49),(R Z5785 u127 127),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z292,Z3733,(R Z7332 u16 16),Z292⟩,⟨(R (R Z1225 u22 22) u23 23),(R Z4801 u22 22),(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨Z1991,(R Z5433 u22 22),Z1991,Z1991⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z6062 u92 92),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z405,(R (R Z4065 u23 23) u87 87),Z7667,Z405⟩,⟨Z1384,(R (R Z4966 u23 23) u87 87),Z1384,Z1384⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5552 u23 23) u87 87),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u128 Z2886 128),Z6320,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨Z596,(R Z4350 u22 22),Z596,Z596⟩,⟨Z1584,(R (R Z5096 u22 22) u78 78),Z1584,Z1584⟩,⟨(R u45 Z2301 45),(R Z5652 u127 127),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u128 (R u118 Z3195 118) 128),Z6618,(R u128 (R u118 Z3195 118) 128),(R u128 (R u118 Z3195 118) 128)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3581,Z7024,(R u20 Z160 20)⟩,⟨(R u20 Z991 20),Z4572,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1873,Z5242,Z1873,Z1873⟩,⟨(R u113 Z2521 113),Z5843,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z333,Z3823,(R Z7370 u16 16),Z333⟩,⟨Z1283,Z4838,Z1283,Z1283⟩,⟨Z2046,(R (R Z5463 u22 22) u127 127),Z2046,Z2046⟩,⟨(R u118 Z2779 118),Z6124,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z477,(R (R Z4132 u22 22) u78 78),Z7805,Z477⟩,⟨(R u20 Z1424 20),Z4984,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2203,(R (R Z5572 u23 23) u87 87),Z2203,Z2203⟩,⟨(R Z2972 u60 60),Z6384,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4379 u23 23) u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u30 Z1626 30),(R Z5117 u78 78),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u109 Z2321 109),(R Z5692 u127 127),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3317,Z6736,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3324,Z6752,(R u1 Z9 1)⟩,⟨(R u109 Z664 109),(R (R Z4384 u23 23) u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u128 Z1660 128),(R Z5127 u78 78),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u109 Z2326 109),(R Z5701 u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z176,Z3603,Z7112,Z176⟩,⟨(R u20 Z996 20),(R Z4588 u127 127),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1879,Z5252,Z1879,Z1879⟩,⟨(R u49 Z2530 49),(R Z5856 u127 127),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z348,Z3829,(R Z7385 u16 16),Z348⟩,⟨Z1292,(R Z4858 u127 127),Z1292,Z1292⟩,⟨Z2051,(R Z5499 u22 22),Z2051,Z2051⟩,⟨(R u118 Z2784 118),Z6152,(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨Z488,(R Z4142 u78 78),Z488,Z488⟩,⟨Z1466,Z4992,Z1466,Z1466⟩,⟨(R u43 Z2213 43),(R (R Z5579 u23 23) u87 87),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2982,Z6404,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3388,Z6794,(R u65 Z31 65)⟩,⟨Z773,(R (R Z4408 u23 23) u87 87),Z773,Z773⟩,⟨Z1754,(R Z5151 u78 78),Z1754,Z1754⟩,⟨(R u109 Z2358 109),Z5734,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3641,(R Z7192 u92 92),(R u1 Z207 1)⟩,⟨(R (R Z1064 u22 22) u23 23),Z4688,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R u109 Z1918 109),(R Z5276 u127 127),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2587 49),Z5976,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3878,(R Z7451 u92 92),(R Z375 u16 16)⟩,⟨(R u30 Z1319 30),(R Z4915 u78 78),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2067,(R (R Z5522 u23 23) u87 87),Z2067,Z2067⟩,⟨(R (R Z2839 u87 87) u127 127),Z6226,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4188 u78 78) u127 127),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1513 u94 94),(R Z5020 u127 127),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2234 107),Z5606,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3041 107),Z6476,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3451,(R Z6840 u92 92),(R u65 Z65 65)⟩,⟨(R Z827 u78 78),Z4476,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u43 Z1789 43),(R Z5181 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5761,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z265,Z3688,(R Z7305 u16 16),Z265⟩,⟨(R u118 Z1131 118),Z4749,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1970,(R (R (R Z5420 u22 22) u23 23) u87 87),Z1970,Z1970⟩,⟨(R u124 Z2668 124),Z6012,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z394,Z4010,Z7618,Z394⟩,⟨Z1361,(R Z4936 u127 127),Z1361,Z1361⟩,⟨Z2091,(R (R Z5540 u23 23) u87 87),Z2091,Z2091⟩,⟨Z2872,(R Z6284 u16 16),Z2872,Z2872⟩⟩,⟨⟨Z559,Z4246,Z559,Z559⟩,⟨(R u30 (R Z1541 u22 22) 30),(R Z5061 u78 78),(R u30 (R Z1541 u22 22) 30),(R u30 (R Z1541 u22 22) 30)⟩,⟨(R u107 Z2270 107),(R Z5631 u127 127),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3127,(R Z6550 u92 92),Z3127,Z3127⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3521,Z6898,(R u65 Z125 65)⟩,⟨(R Z932 u84 84),Z4547,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1856,(R (R Z5227 u23 23) u87 87),Z1856,Z1856⟩,⟨(R u113 Z2510 113),Z5798,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z307,Z3758,(R Z7338 u16 16),Z307⟩,⟨(R (R Z1248 u84 84) u87 87),(R (R Z4818 u23 23) u87 87),(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨Z2012,(R Z5439 u22 22),Z2012,Z2012⟩,⟨(R u118 Z2764 118),Z6078,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z429,Z4077,Z7676,Z429⟩,⟨Z1400,(R (R Z4971 u23 23) u87 87),Z1400,Z1400⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z5558 u23 23) u87 87) u127 127),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2928 113),Z6340,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4368 u22 22) u127 127),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1594 u23 23),(R (R (R Z5104 u23 23) u78 78) u87 87),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u45 Z2309 45),Z5661,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3236 u64 64),Z6654,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3331,(R Z6764 u16 16),(R u65 Z19 65)⟩,⟨(R Z693 u16 16),(R (R Z4390 u23 23) u87 87),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1678,(R Z5132 u78 78),Z1678,Z1678⟩,⟨(R u45 Z2330 45),Z5712,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z185,Z3613,Z7160,Z185⟩,⟨(R u20 Z1000 20),Z4608,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1884,Z5259,Z1884,Z1884⟩,⟨(R u113 Z2550 113),(R Z5871 u127 127),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3842,Z7405,(R Z352 u87 87)⟩,⟨Z1301,Z4864,Z1301,Z1301⟩,⟨Z2055,(R (R Z5509 u23 23) u87 87),Z2055,Z2055⟩,⟨Z2792,Z6186,Z2792,Z2792⟩⟩,⟨⟨Z500,(R Z4150 u78 78),Z500,Z500⟩,⟨(R u30 Z1471 30),Z5002,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u43 Z2221 43),(R (R (R Z5586 u23 23) u87 87) u127 127),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u124 Z2987 124),Z6430,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3395,Z6803,(R u1 Z36 1)⟩,⟨Z808,(R (R (R Z4418 u23 23) u87 87) u127 127),Z808,Z808⟩,⟨Z1769,(R (R Z5156 u78 78) u127 127),Z1769,Z1769⟩,⟨(R Z2381 u78 78),Z5741,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R u65 Z227 65),Z3658,(R Z7238 u92 92),(R u65 Z227 65)⟩,⟨Z1077,(R Z4708 u127 127),Z1077,Z1077⟩,⟨(R u109 Z1931 109),Z5290,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2603 113),Z5984,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z380,Z3883,(R Z7502 u92 92),Z380⟩,⟨(R u30 Z1325 30),(R (R Z4920 u78 78) u127 127),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2077,(R (R Z5526 u23 23) u87 87),Z2077,Z2077⟩,⟨Z2850,(R Z6248 u16 16),Z2850,Z2850⟩⟩,⟨⟨(R u43 Z530 43),Z4204,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1517 u94 94),Z5032,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2238 107),Z5610,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z6494 u92 92),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3462,(R Z6845 u92 92),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4484,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1818 107),(R Z5188 u78 78),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u128 Z2481 128),Z5770,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨(R Z272 u22 22),Z3712,(R Z7315 u16 16),(R Z272 u22 22)⟩,⟨(R u118 Z1140 118),(R Z4763 u78 78),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1981 118),(R (R (R Z5425 u22 22) u23 23) u87 87),(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨(R u49 Z2692 49),Z6034,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z398,Z4041,Z7640,Z398⟩,⟨Z1366,(R Z4955 u22 22),Z1366,Z1366⟩,⟨Z2095,(R (R Z5544 u23 23) u87 87),Z2095,Z2095⟩,⟨(R u128 (R u118 Z2877 118) 128),Z6298,(R u128 (R u118 Z2877 118) 128),(R u128 (R u118 Z2877 118) 128)⟩⟩,⟨⟨(R Z587 u16 16),(R (R (R Z4313 u22 22) u23 23) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1572,(R Z5066 u78 78),Z1572,Z1572⟩,⟨(R u124 (R u107 Z2274 107) 124),Z5641,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u109 Z3150 109),(R Z6562 u92 92),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3545,(R Z6927 u16 16),(R u65 Z130 65)⟩,⟨Z982,Z4554,Z982,Z982⟩,⟨Z1861,(R (R Z5231 u23 23) u87 87),Z1861,Z1861⟩,⟨(R u113 Z2514 113),(R Z5816 u127 127),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3762,(R Z7345 u16 16),(R Z321 u23 23)⟩,⟨Z1254,(R (R Z4824 u23 23) u87 87),Z1254,Z1254⟩,⟨Z2021,(R Z5447 u22 22),Z2021,Z2021⟩,⟨(R u118 Z2772 118),Z6094,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨(R u65 Z446 65),Z4088,(R Z7694 u92 92),(R u65 Z446 65)⟩,⟨(R Z1410 u92 92),(R (R Z4975 u23 23) u87 87),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2175,(R (R Z5564 u23 23) u87 87),Z2175,Z2175⟩,⟨Z2946,Z6358,Z2946,Z2946⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4372 u23 23) u87 87),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1610,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1610,Z1610⟩,⟨(R u109 Z2313 109),Z5666,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u128 (R u124 Z3303 124) 128),Z6713,(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3372,(R Z6773 u16 16),(R u65 Z23 65)⟩,⟨(R Z747 u16 16),(R (R Z4400 u23 23) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5138 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 Z2334 45),Z5721,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3617,(R Z7177 u16 16),(R Z191 u84 84)⟩,⟨(R u20 Z1004 20),(R Z4620 u127 127),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1888,Z5263,Z1888,Z1888⟩,⟨(R u118 (R u113 Z2554 113) 118),Z5956,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z357,Z3854,Z7428,Z357⟩,⟨Z1307,(R Z4903 u127 127),Z1307,Z1307⟩,⟨Z2059,(R (R Z5513 u23 23) u87 87),Z2059,Z2059⟩,⟨Z2804,(R Z6196 u92 92),Z2804,Z2804⟩⟩,⟨⟨(R Z507 u78 78),(R Z4162 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1492,Z5006,Z1492,Z1492⟩,⟨(R u43 Z2225 43),Z5591,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2997,Z6452,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3403,(R Z6819 u92 92),(R u1 Z41 1)⟩,⟨Z812,Z4430,Z812,Z812⟩,⟨Z1775,(R Z5166 u78 78),Z1775,Z1775⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5746 u127 127),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3671,Z7280,(R u65 Z237 65)⟩,⟨(R Z1091 u87 87),Z4716,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1950,(R Z5302 u127 127),Z1950,Z1950⟩,⟨(R u113 Z2616 113),(R Z5992 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z385,Z3926,(R Z7512 u92 92),Z385⟩,⟨Z1343,Z4925,Z1343,Z1343⟩,⟨Z2081,(R (R (R Z5531 u23 23) u87 87) u127 127),Z2081,Z2081⟩,⟨(R (R Z2864 u54 54) u64 64),(R Z6261 u16 16),(R (R Z2864 u54 54) u64 64),(R (R Z2864 u54 54) u64 64)⟩⟩,⟨⟨(R u107 Z545 107),Z4212,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u30 Z1525 30),(R Z5046 u127 127),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2242,Z5615,Z2242,Z2242⟩,⟨(R u124 (R Z3102 u92 92) 124),Z6510,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩⟩,⟨⟨⟨Z88,Z3467,Z6869,Z88⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4512 u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1830 107),(R Z5209 u22 22),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2494 49),(R Z5778 u127 127),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z283,Z3718,(R (R Z7322 u16 16) u92 92),Z283⟩,⟨(R u20 Z1219 20),Z4775,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1987,(R (R (R (R Z5430 u22 22) u23 23) u87 87) u127 127),Z1987,Z1987⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6054,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z402,(R Z4052 u78 78),Z7661,Z402⟩,⟨Z1377,(R Z4961 u22 22),Z1377,Z1377⟩,⟨Z2101,(R (R Z5549 u23 23) u87 87),Z2101,Z2101⟩,⟨(R u128 (R u118 Z2881 118) 128),(R Z6310 u92 92),(R u128 (R u118 Z2881 118) 128),(R u128 (R u118 Z2881 118) 128)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4318 u22 22),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1578,(R (R Z5072 u78 78) u127 127),Z1578,Z1578⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z5646 u127 127),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u30 Z3165 30),Z6608,(R u30 Z3165 30),(R u30 Z3165 30)⟩⟩⟩,⟨⟨⟨Z152,Z3572,Z7010,Z152⟩,⟨(R Z986 u84 84),Z4566,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1867,Z5236,Z1867,Z1867⟩,⟨(R u113 Z2518 113),Z5830,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z328,Z3769,(R (R Z7357 u16 16) u92 92),Z328⟩,⟨Z1278,Z4833,Z1278,Z1278⟩,⟨Z2041,(R (R Z5453 u22 22) u127 127),Z2041,Z2041⟩,⟨(R u118 Z2776 118),Z6112,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z471,(R Z4120 u127 127),(R Z7754 u92 92),Z471⟩,⟨(R u20 Z1418 20),Z4980,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2199,(R (R Z5568 u23 23) u87 87),Z2199,Z2199⟩,⟨(R Z2968 u60 60),Z6374,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4376 u23 23) u87 87),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R Z1623 u87 87) u127 127),(R (R (R Z5113 u23 23) u78 78) u87 87),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u109 Z2317 109),(R Z5679 u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 (R u124 Z3308 124) 128),Z6723,(R u128 (R u124 Z3308 124) 128),(R u128 (R u124 Z3308 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3380,(R Z6783 u92 92),(R u65 Z27 65)⟩,⟨Z753,(R (R Z4404 u23 23) u87 87),Z753,Z753⟩,⟨Z1745,(R Z5144 u78 78),Z1745,Z1745⟩,⟨(R u45 Z2338 45),Z5727,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3632,(R Z7183 u16 16),(R u1 Z195 1)⟩,⟨(R u20 Z1008 20),(R Z4646 u127 127),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u45 Z1898 45),Z5269,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2558 113),(R Z5968 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z365,Z3869,Z7442,Z365⟩,⟨(R u30 Z1313 30),(R Z4911 u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2063,(R (R Z5517 u23 23) u87 87),Z2063,Z2063⟩,⟨(R (R Z2835 u87 87) u127 127),Z6214,(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4172 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1506,(R Z5011 u127 127),Z1506,Z1506⟩,⟨(R u107 Z2229 107),Z5598,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3018 43),Z6464,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3433,Z6826,(R u1 Z45 1)⟩,⟨Z823,Z4452,Z823,Z823⟩,⟨Z1780,(R Z5173 u78 78),Z1780,Z1780⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5753,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z249,Z3680,(R (R Z7297 u16 16) u92 92),Z249⟩,⟨Z1124,(R Z4732 u127 127),Z1124,Z1124⟩,⟨Z1965,Z5308,Z1965,Z1965⟩,⟨(R u20 Z2647 20),Z6006,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z389,Z3984,(R Z7529 u92 92),Z389⟩,⟨(R (R Z1356 u92 92) u94 94),Z4931,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2086,(R (R Z5535 u23 23) u87 87),Z2086,Z2086⟩,⟨(R u128 (R u118 Z2868 118) 128),(R Z6274 u16 16),(R u128 (R u118 Z2868 118) 128),(R u128 (R u118 Z2868 118) 128)⟩⟩,⟨⟨(R u107 Z554 107),Z4232,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u30 Z1532 30),Z5052,(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u43 Z2247 43),(R Z5624 u127 127),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u45 Z3117 45),(R Z6538 u92 92),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3495,(R Z6885 u16 16),(R u65 Z115 65)⟩,⟨Z926,Z4537,Z926,Z926⟩,⟨Z1841,(R (R Z5223 u23 23) u87 87),Z1841,Z1841⟩,⟨(R u113 Z2506 113),Z5789,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3735,(R (R Z7333 u16 16) u92 92),(R Z295 u78 78)⟩,⟨Z1241,(R (R Z4813 u23 23) u87 87),Z1241,Z1241⟩,⟨Z1996,(R Z5434 u22 22),Z1996,Z1996⟩,⟨(R u113 Z2718 113),(R Z6064 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z406,(R (R Z4067 u23 23) u87 87),Z7668,Z406⟩,⟨Z1385,(R (R Z4967 u23 23) u87 87),Z1385,Z1385⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5553 u23 23) u87 87),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2893,Z6326,Z2893,Z2893⟩⟩,⟨⟨Z602,(R Z4352 u22 22),Z602,Z602⟩,⟨Z1585,(R (R Z5097 u22 22) u78 78),Z1585,Z1585⟩,⟨(R u45 Z2303 45),Z5653,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u128 (R u118 Z3198 118) 128),Z6620,(R u128 (R u118 Z3198 118) 128),(R u128 (R u118 Z3198 118) 128)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3589,(R Z7054 u16 16),(R u20 Z161 20)⟩,⟨(R u20 Z992 20),Z4574,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1874,Z5243,Z1874,Z1874⟩,⟨Z2522,Z5845,Z2522,Z2522⟩⟩,⟨⟨Z335,Z3825,(R Z7374 u16 16),Z335⟩,⟨Z1284,Z4839,Z1284,Z1284⟩,⟨Z2047,(R Z5474 u22 22),Z2047,Z2047⟩,⟨(R u118 Z2780 118),Z6126,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z478,(R (R (R Z4134 u23 23) u78 78) u87 87),Z7820,Z478⟩,⟨Z1425,Z4986,Z1425,Z1425⟩,⟨Z2204,(R (R Z5573 u23 23) u87 87),Z2204,Z2204⟩,⟨(R u124 Z2973 124),Z6390,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4380 u23 23) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u30 Z1627 30),(R Z5118 u78 78),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u109 Z2322 109),Z5693,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3318,(R Z6738 u92 92),Z3318,Z3318⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34870 ok34870)
