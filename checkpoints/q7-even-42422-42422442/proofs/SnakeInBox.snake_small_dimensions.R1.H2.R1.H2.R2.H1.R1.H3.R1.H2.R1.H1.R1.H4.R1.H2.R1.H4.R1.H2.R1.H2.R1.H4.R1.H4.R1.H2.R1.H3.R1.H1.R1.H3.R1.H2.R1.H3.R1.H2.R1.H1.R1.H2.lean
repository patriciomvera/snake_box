import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s28281 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144037463741677664) (lf 57349) (lf 57349)) (node (lf 29140480991253) (lf 1134999473396072488) (lf 29140480991253) (lf 29140480991253)) (node (lf 2056403) (lf 114354578456596) (lf 2056403) (lf 2056403)) (lf 2089153)) (node (node (lf 1155085) (lf 9371810759746200797200) (lf 1155085) (lf 1155085)) (node (lf 1630403) (lf 1080962874132086836) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 1098981675117740082) (lf 15906709733) (lf 15906709733)) (lf 3227961)) (node (node (lf 2080612379) (lf 1135006070465789980) (lf 2080612379) (lf 2080612379)) (node (lf 100344827939109294114897932) (lf 9298077853035035983936) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 132507057873069) (lf 3162479)) (node (node (lf 1368199) (lf 7084360459103108497438) (lf 1368199) (lf 1368199)) (node (lf 132505178595529) (lf 11409186858) (lf 132505178595529) (lf 132505178595529)) (lf 68727329300565) (lf 774711505823563816))) (node (node (node (lf 2483134469) (lf 1080943082922541072) (lf 2483134469) (lf 2483134469)) (node (lf 134153036538034) (lf 7084360466799689891884) (lf 134153036538034) (lf 134153036538034)) (node (lf 8389369885) (lf 129753378816036) (lf 8389369885) (lf 8389369885)) (lf 3252619)) (node (node (lf 774698310208405636) (lf 8855446040869469945872) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1630279) (lf 8855392017465150701620) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 1071971073140834384) (lf 16040927463) (lf 16040927463)) (lf 3408201)) (node (node (lf 10551960982613777399822) (lf 1080969471201902620) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 130306960629901) (lf 9372081002112122585152) (lf 130306960629901) (lf 130306960629901)) (lf 9298240007368015970476) (lf 3416479)) (node (node (lf 15772000427) (lf 7379562407478526738462) (lf 15772000427) (lf 15772000427)) (node (lf 1745107) (lf 15839518828) (lf 1745107) (lf 1745107)) (lf 8523800679) (lf 1008913530995081268))) (node (node (node (lf 13355835527) (lf 7084306408210998558736) (lf 13355835527) (lf 13355835527)) (node (lf 94905178124557991190806554) (lf 7379562415175108132908) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12986944728738600517712) (lf 129753513033766) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522833)) (node (node (lf 10671480971) (lf 1134993975837704220) (lf 10671480971) (lf 10671480971)) (node (lf 12101532535098593321028) (lf 1008916274136809530) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 15638241449) (lf 3178833)) (node (node (lf 303139) (lf 1008919572671741980) (lf 303139) (lf 303139)) (node (lf 8191291231262545068174) (lf 9371954907919625748556) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 17114718443) (lf 107212047859728)) (node (node (lf 130303739076749) (lf 7822347315643144585246) (lf 130303739076749) (lf 130303739076749)) (node (lf 729159) (lf 93467883945996) (lf 729159) (lf 729159)) (lf 14020088513050675347548) (lf 954868685058244672))) (node (node (node (lf 900812294115606660) (lf 864770297587777552) (lf 900812294115606660) (lf 900812294115606660)) (node (lf 1564831) (lf 9371873825534146887724) (lf 1564831) (lf 1564831)) (node (lf 1876163) (lf 15973449838) (lf 1876163) (lf 1876163)) (lf 3227941)) (node (node (lf 14026940559) (lf 900814488306286620) (lf 14026940559) (lf 14026940559)) (node (lf 15772262603) (lf 1135030259721961530) (lf 15772262603) (lf 15772262603)) (lf 16846282987) (lf 3318163)) (node (node (lf 99517145063557) (lf 7084306415907579953182) (lf 99517145063557) (lf 99517145063557)) (node (lf 62127843418185) (lf 9372081028500401651824) (lf 62127843418185) (lf 62127843418185)) (lf 132507192107217) (lf 131952334995484)) (node (node (lf 16040583311) (lf 7379472340983537303592) (lf 16040583311) (lf 16040583311)) (node (lf 761931) (lf 90169483231246) (lf 761931) (lf 761931)) (lf 139104664527037) (lf 954875282128011340)))) (node (node (node (node (lf 1106053) (lf 1144052856904466556) (lf 1106053) (lf 1106053)) (node (lf 64325255864357) (lf 8855301938875533361192) (lf 64325255864357) (lf 64325255864357)) (node (lf 2056347) (lf 129754989428756) (lf 2056347) (lf 2056347)) (lf 2072801)) (node (node (lf 42333143965709) (lf 9371846788543219826704) (lf 42333143965709) (lf 42333143965709)) (node (lf 97926681079912863791333380) (lf 7527136372163099492404) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 129754989428792) (lf 16443613413) (lf 16443613413)) (lf 3522875)) (node (node (lf 10671579275) (lf 112155286781980) (lf 10671579275) (lf 10671579275)) (node (lf 130305886871749) (lf 8855365002464456196160) (lf 130305886871749) (lf 130305886871749)) (lf 132507057823949) (lf 3342703)) (node (node (lf 31338833174565) (lf 8855247890182446678046) (lf 31338833174565) (lf 31338833174565)) (node (lf 123709085556937) (lf 1728568) (lf 123709085556937) (lf 123709085556937)) (lf 16443662517) (lf 1008913530189774888))) (node (node (node (lf 1155205) (lf 6641539514444890226704) (lf 1155205) (lf 1155205)) (node (lf 12752142502) (lf 8855247897879028072492) (lf 12752142502) (lf 12752142502)) (node (lf 14832804045) (lf 9002812838871671652388) (lf 14832804045) (lf 14832804045)) (lf 3350935)) (node (node (lf 918828891648401540) (lf 9372080975723843518480) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 13893181639) (lf 9371954894725486215220) (lf 13893181639) (lf 13893181639)) (node (lf 16040911015) (lf 1099008064067895404) (lf 16040911015) (lf 16040911015)) (lf 3162443)) (node (node (lf 12819095707) (lf 954873077803057180) (lf 12819095707) (lf 12819095707)) (node (lf 8707854109071898132620) (lf 8265069196502723313736) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 69826572574827) (lf 3539325)) (node (node (lf 59926403964965) (lf 8265006123018195828766) (lf 59926403964965) (lf 59926403964965)) (node (lf 1744981) (lf 14161510456) (lf 1744981) (lf 1744981)) (lf 8523849851) (lf 112163272884282))) (node (node (node (lf 13490069639) (lf 9371702673355143708688) (lf 13490069639) (lf 13490069639)) (node (lf 105565801316524) (lf 8265006130714777223212) (lf 105565801316524) (lf 105565801316524)) (node (lf 1585320401457315920) (lf 1062952877561839658) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375389)) (node (node (lf 13892837519) (lf 864783491727163420) (lf 13892837519) (lf 13892837519)) (node (lf 14027399367) (lf 1008918473160097850) (lf 14027399367) (lf 14027399367)) (lf 8855486620552901755048) (lf 3375445)) (node (node (lf 1351843) (lf 1008922871206674460) (lf 1351843) (lf 1351843)) (node (lf 1712209) (lf 9298113889528636407886) (lf 1712209) (lf 1712209)) (lf 17114718415) (lf 94568939094044)) (node (node (lf 1062944631225090188) (lf 8855392005370522796062) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 679959) (lf 107761535320076) (lf 679959) (lf 679959)) (lf 14020088513050675347548) (lf 1080969471201902627))) (node (node (node (lf 5033271307) (lf 954842291477364752) (lf 5033271307) (lf 5033271307)) (node (lf 1581121) (lf 8855446056262632734764) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 114362363281476) (lf 1892547) (lf 1892547)) (lf 3227943)) (node (node (lf 1712273) (lf 1008900880973791260) (lf 1712273) (lf 1712273)) (node (lf 44535388921869) (lf 1144052852273938490) (lf 44535388921869) (lf 44535388921869)) (lf 15772246187) (lf 3473761)) (node (node (lf 125905692565637) (lf 9371702681051725103134) (lf 125905692565637) (lf 125905692565637)) (node (lf 62127843418129) (lf 1004410478438940684) (lf 62127843418129) (lf 62127843418129)) (lf 16175177961) (lf 878300893987373086)) (node (node (lf 130854635782286) (lf 8264916056523206393896) (lf 130854635782286) (lf 130854635782286)) (node (lf 614427) (lf 801730896981164052) (lf 614427) (lf 614427)) (lf 14093884496544902529118) (lf 954876383787122766)))) (node (node (node (node (lf 1204359) (lf 810727101253779472) (lf 1204359) (lf 1204359)) (node (lf 11363716797751741530132) (lf 7822338313941447966760) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 6510321741) (lf 93469494558756) (lf 6510321741) (lf 6510321741)) (lf 16980385985)) (node (node (lf 81000833945388945089052676) (lf 9298077826646756917264) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 125908377215173) (lf 8855301945472603127860) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547813) (lf 1062963868517138488) (lf 16443547813) (lf 16443547813)) (lf 3440961)) (node (node (lf 10478164980977407000588) (lf 131948912001052) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 130306155323589) (lf 8855392024062220468288) (lf 130306155323589) (lf 130306155323589)) (lf 132507057627309) (lf 3482023)) (node (node (lf 1333122667058085924) (lf 900806791725006878) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 132505178579089) (lf 14966833214) (lf 132505178579089) (lf 132505178579089)) (lf 16980549813) (lf 864785697394393132))) (node (node (node (lf 13221601413) (lf 7526983229984559317008) (lf 13221601413) (lf 13221601413)) (node (lf 12752142502) (lf 900814488306401324) (lf 12752142502) (lf 12752142502)) (node (lf 778319) (lf 855787294299766820) (lf 778319) (lf 778319)) (lf 3293453)) (node (node (lf 43431850270727) (lf 86865311154204) (lf 43431850270727) (lf 43431850270727)) (node (lf 13893165191) (lf 918839882200645690) (lf 13893165191) (lf 13893165191)) (lf 62129453998121) (lf 3342667)) (node (node (lf 1302673) (lf 1144024264971190300) (lf 1302673) (lf 1302673)) (node (lf 61028197556239) (lf 9372081006510169096264) (lf 61028197556239) (lf 61028197556239)) (lf 13503584177088541573222) (lf 3441023)) (node (node (lf 103915460059301) (lf 7822320294045380313118) (lf 103915460059301) (lf 103915460059301)) (node (lf 102762089264516544363790356) (lf 116012436914256) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17114833147) (lf 123158389325882))) (node (node (node (lf 1187973) (lf 9297933711458680799248) (lf 1187973) (lf 1187973)) (node (lf 1135012671898681516) (lf 7822320301741961707564) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 942181) (lf 12751192120) (lf 942181) (lf 942181)) (lf 3490077)) (node (node (lf 1225023080250851340) (lf 954855485616750620) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 15638077641) (lf 1008919572671742010) (lf 15638077641) (lf 15638077641)) (lf 7315742763) (lf 3490133)) (node (node (lf 1351717) (lf 1080987063388209180) (lf 1351717) (lf 1351717)) (node (lf 44535523155985) (lf 9298167936022699835476) (lf 44535523155985) (lf 44535523155985)) (lf 62129856946257) (lf 105564055535644)) (node (node (lf 11476983951) (lf 9298167906335885885470) (lf 11476983951) (lf 11476983951)) (node (lf 974871) (lf 134149814779916) (lf 974871) (lf 974871)) (lf 16980598973) (lf 1135014321366990912))) (node (node (node (lf 10403029131) (lf 1143993478645497872) (lf 10403029131) (lf 10403029131)) (node (lf 175926223028280) (lf 9372026947921477763116) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990851) (lf 129756331606096) (lf 1990851) (lf 1990851)) (lf 3309867)) (node (node (lf 115460667555987) (lf 98959939239964) (lf 115460667555987) (lf 115460667555987)) (node (lf 44535388872717) (lf 8265042170506912530496) (lf 44535388872717) (lf 44535388872717)) (lf 68727060930637) (lf 3228003)) (node (node (lf 8412490009117514285188) (lf 7379472335485979164702) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 62128917192721) (lf 1826836) (lf 62128917192721) (lf 62128917192721)) (lf 7852679219) (lf 918841536971112478)) (node (node (lf 12148170899) (lf 810740295796162600) (lf 12148170899) (lf 12148170899)) (node (lf 1810643) (lf 1098968476816801812) (lf 1810643) (lf 1810643)) (lf 115457101795695841518534718) (lf 1008922877850550356)))) (node (node (node (node (lf 1597587) (lf 918813493921284112) (lf 1597587) (lf 1597587)) (node (lf 134702322573477) (lf 9298167911833444024360) (lf 134702322573477) (lf 134702322573477)) (node (lf 8389369941) (lf 12617809956) (lf 8389369941) (lf 8389369941)) (lf 1144052859925168320)) (node (node (lf 112711552835723) (lf 8265096187314162008080) (lf 112711552835723) (lf 112711552835723)) (node (lf 7822338331541218279556) (lf 7822338320538517733428) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274535) (lf 1098982775300456510) (lf 7047274535) (lf 7047274535)) (lf 3547567)) (node (node (lf 1279072873654419468) (lf 918839882200645660) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 130306155323533) (lf 9298167925027583557696) (lf 130306155323533) (lf 130306155323533)) (lf 139104127393965) (lf 3187075)) (node (node (lf 1400875) (lf 1008893184392511518) (lf 1400875) (lf 1400875)) (node (lf 8855446076609906966672) (lf 14161674320) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 139104664461493) (lf 1144021519279570988))) (node (node (node (lf 4764852231) (lf 9297870661063897497616) (lf 4764852231) (lf 4764852231)) (node (lf 11584834533905444192282) (lf 1008900880973905964) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1827023) (lf 9002947946860493013028) (lf 1827023) (lf 1827023)) (lf 3375377)) (node (node (lf 9961593097067841052682) (lf 927828389891653660) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 99135754527527676485877828) (lf 1080969471201902650) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15638257865) (lf 3490125)) (node (node (lf 1581201) (lf 1080976068271767580) (lf 1581201) (lf 1581201)) (node (lf 100949364644900102929432590) (lf 9298113888429124780108) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16175194343) (lf 89619861569552)) (node (node (lf 130304812884139) (lf 8265060166213724373022) (lf 130304812884139) (lf 130304812884139)) (node (lf 120960574963908) (lf 103363488415756) (lf 120960574963908) (lf 120960574963908)) (lf 17114816747) (lf 139646432993338))) (node (node (node (lf 1384593) (lf 7822230214356251344912) (lf 1384593) (lf 1384593)) (node (lf 69823350956063) (lf 8265060173910305767468) (lf 69823350956063) (lf 69823350956063)) (node (lf 106994141370981130044981282) (lf 13154877508) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473695)) (node (node (lf 9731956877) (lf 1144006672784883740) (lf 9731956877) (lf 9731956877)) (node (lf 7181295691) (lf 1080980466318344250) (lf 7181295691) (lf 7181295691)) (lf 16040960235) (lf 3359067)) (node (node (lf 88255274378863047984037892) (lf 1144046255204073500) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 62128917192783) (lf 9372081013107238862932) (lf 62128917192783) (lf 62128917192783)) (lf 1657386792662171728) (lf 116559171977244)) (node (node (lf 16040419471) (lf 9372080983420424912926) (lf 16040419471) (lf 16040419471)) (node (lf 14899888326) (lf 1062926485121597452) (lf 14899888326) (lf 14899888326)) (lf 16980549821) (lf 918844288233209928))) (node (node (node (lf 11476787339) (lf 7822284257551779889168) (lf 11476787339) (lf 11476787339)) (node (lf 1581245) (lf 918833285130829876) (lf 1581245) (lf 1581245)) (node (lf 7852630117) (lf 130857453863016) (lf 7852630117) (lf 7852630117)) (lf 3227955)) (node (node (lf 10182981059645083369476) (lf 927840484519739420) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 100344237589254090412032012) (lf 7600977398250670227520) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 110016824881924623630630988) (lf 3178861)) (node (node (lf 10847144904496058220550) (lf 8855211861385427648542) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 123709085573325) (lf 14161313828) (lf 123709085573325) (lf 123709085573325)) (lf 16846315699) (lf 1008913529518686238)) (node (node (lf 1482805) (lf 927833887450021928) (lf 1482805) (lf 1482805)) (node (lf 1827019) (lf 97860293378068) (lf 1827019) (lf 1827019)) (lf 2089213) (lf 1135030264486920288))))) (node (node (node (node (node (lf 155653) (lf 1135039060579942512) (lf 155653) (lf 155653)) (node (lf 64324987412517) (lf 1144006672785031208) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728667) (lf 134148203675668) (lf 1728667) (lf 1728667)) (lf 17114734785)) (node (node (lf 15944059559947) (lf 7527172381168909221904) (lf 15944059559947) (lf 15944059559947)) (node (lf 1663171) (lf 1135006070465839156) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 104466221613112) (lf 16443580645) (lf 16443580645)) (lf 3359035)) (node (node (lf 3959660571) (lf 1144013269854748700) (lf 3959660571) (lf 3959660571)) (node (lf 114912724082885) (lf 9371864829330008408128) (lf 114912724082885) (lf 114912724082885)) (lf 139104127639757) (lf 3211631)) (node (node (lf 1892519) (lf 7527082316872943042590) (lf 1892519) (lf 1892519)) (node (lf 114912858284177) (lf 14161362986) (lf 114912858284177) (lf 114912858284177)) (lf 68727329169461) (lf 878296496611885096))) (node (node (node (lf 4630618117) (lf 1134986279256293392) (lf 4630618117) (lf 4630618117)) (node (lf 134152566751396) (lf 7379508371979579588652) (lf 134152566751396) (lf 134152566751396)) (node (lf 15101305045) (lf 130852890460196) (lf 15101305045) (lf 15101305045)) (lf 3293443)) (node (node (lf 918813498284261508) (lf 9298167898639304491024) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 5302198343) (lf 9371900851529957670964) (lf 5302198343) (lf 5302198343)) (node (lf 15638257863) (lf 1062977068025610344) (lf 15638257863) (lf 15638257863)) (lf 3424585)) (node (node (lf 10551960982613777367054) (lf 1135012667535654940) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8707854109071898132676) (lf 7600977402648716738632) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 9298226494919463764140) (lf 3441021)) (node (node (lf 1053936882281627786) (lf 7527136360068471586846) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1728707) (lf 15973736558) (lf 1728707) (lf 1728707)) (lf 2007273) (lf 1144021519816441908))) (node (node (node (lf 13356032135) (lf 7822176171160722800656) (lf 13356032135) (lf 13356032135)) (node (lf 106115557138605) (lf 7527136367765052981292) (lf 106115557138605) (lf 106115557138605)) (node (lf 12986944728738600517712) (lf 12617859114) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178773)) (node (node (lf 13892706443) (lf 1144001175226662940) (lf 13892706443) (lf 13892706443)) (node (lf 128106595147973) (lf 1144024264971190330) (lf 128106595147973) (lf 128106595147973)) (lf 16175145161) (lf 3211601)) (node (node (lf 319523) (lf 1080977167783411740) (lf 319523) (lf 319523)) (node (lf 8781650092566125297806) (lf 9372026965513663807564) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16040943823) (lf 954852740864573456)) (node (node (lf 130304812884109) (lf 8265069173412979130398) (lf 130304812884109) (lf 130304812884109)) (node (lf 974937) (lf 846770197829599244) (lf 974937) (lf 974937)) (lf 1711436586065756268) (lf 954870336271843392))) (node (node (node (lf 1138699) (lf 900799095143612432) (lf 1138699) (lf 1138699)) (node (lf 2089151) (lf 8855392013067104190508) (lf 2089151) (lf 2089151)) (node (lf 1876131) (lf 16376103028) (lf 1876131) (lf 1876131)) (lf 3309861)) (node (node (lf 1187981) (lf 918828887084204060) (lf 1187981) (lf 1187981)) (node (lf 13758980235) (lf 1144037459110920250) (lf 13758980235) (lf 13758980235)) (lf 16040943819) (lf 3375457)) (node (node (lf 125906229469349) (lf 7822176178857304195102) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535388905489) (lf 14966423564) (lf 44535388905489) (lf 44535388905489)) (lf 16175194345) (lf 138549404860444)) (node (node (lf 104465014505614) (lf 7527046293573482151976) (lf 104465014505614) (lf 104465014505614)) (node (lf 1007709) (lf 12617629710) (lf 1007709) (lf 1007709)) (lf 139104664395965) (lf 954875284275494988)))) (node (node (node (node (lf 1138821) (lf 711647907975233552) (lf 1138821) (lf 1138821)) (node (lf 64325255864341) (lf 9298023796645367906344) (lf 64325255864341) (lf 64325255864341)) (node (lf 9224371956932425629850) (lf 134153036005396) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2072769)) (node (node (lf 42334217707533) (lf 7822338300747308433424) (lf 42334217707533) (lf 42334217707533)) (node (lf 97926681115943859833552900) (lf 7600923348458071916596) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676933) (lf 134153036005432) (lf 15906676933) (lf 15906676933)) (lf 3350935)) (node (node (lf 86871821664394) (lf 113254932627484) (lf 86871821664394) (lf 86871821664394)) (node (lf 112713566560397) (lf 9298086860234290741312) (lf 112713566560397) (lf 112713566560397)) (lf 132507057823917) (lf 3375473)) (node (node (lf 57727112241189) (lf 9297969747952281223198) (lf 57727112241189) (lf 57727112241189)) (node (lf 132505178579145) (lf 1826872) (lf 132505178579145) (lf 132505178579145)) (lf 139104664576181) (lf 1144021519011135528))) (node (node (node (lf 1351813) (lf 711647909854298128) (lf 1351813) (lf 1351813)) (node (lf 1556658) (lf 9297969755648862617644) (lf 1556658) (lf 1556658)) (node (lf 16980353237) (lf 103365099323428) (lf 16980353237) (lf 16980353237)) (lf 3178765)) (node (node (lf 1171471) (lf 756691601501437980) (lf 1171471) (lf 1171471)) (node (lf 15503794375) (lf 9372026952319524274228) (lf 15503794375) (lf 15503794375)) (lf 15503777959) (lf 3195211)) (node (node (lf 12819095695) (lf 1008916274136809500) (lf 12819095695) (lf 12819095695)) (node (lf 8707854107422429315212) (lf 8855392028460266979400) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 69826572574823) (lf 3359103)) (node (node (lf 59926403964941) (lf 8855301933377975222302) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327403610133) (lf 14966816824) (lf 64327403610133) (lf 64327403610133)) (lf 8389615723) (lf 113262784528442))) (node (node (node (lf 1384583) (lf 774698304637599760) (lf 1384583) (lf 1384583)) (node (lf 138551351550132) (lf 8855301941074556616748) (lf 138551351550132) (lf 138551351550132)) (node (lf 1843421) (lf 11945836594) (lf 1843421) (lf 1843421)) (lf 3391773)) (node (node (lf 7600770206283894702214) (lf 900812289282998300) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 15638012103) (lf 1135019264605519930) (lf 15638012103) (lf 15638012103)) (lf 1925227) (lf 3391829)) (node (node (lf 1368227) (lf 1080980466318344220) (lf 1368227) (lf 1368227)) (node (lf 44535523156041) (lf 9371900865823608832078) (lf 44535523156041) (lf 44535523156041)) (lf 9372026984762366017742) (lf 107213926793244)) (node (node (lf 1062952877763674252) (lf 9298113863140357341214) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 778263) (lf 114358605185036) (lf 778263) (lf 778263)) (lf 1711436585663037532) (lf 1080969474624847936))) (node (node (node (lf 2885804043) (lf 1008885487811117072) (lf 2885804043) (lf 2885804043)) (node (lf 175926223028280) (lf 9298167914032467279916) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990891) (lf 127556503011396) (lf 1990891) (lf 1990891)) (lf 3424553)) (node (node (lf 3422724115) (lf 1080958476085461020) (lf 3422724115) (lf 3422724115)) (node (lf 59928551710789) (lf 7527172407557188288576) (lf 59928551710789) (lf 59928551710789)) (lf 9224444023324234301610) (lf 3490145)) (node (node (lf 125906229436549) (lf 6641602572536254922782) (lf 125906229436549) (lf 125906229436549)) (node (lf 62128917192777) (lf 1004417075508805644) (lf 62128917192777) (lf 62128917192777)) (lf 16175177937) (lf 86865915363358)) (node (node (lf 130854635749518) (lf 8855211866882985787432) (lf 130854635749518) (lf 130854635749518)) (node (lf 1007643) (lf 90163711868948) (lf 1007643) (lf 1007643)) (lf 14093884496544902398014) (lf 1008919579315667022)))) (node (node (node (node (lf 1597575) (lf 79168729743376) (lf 1597575) (lf 1597575)) (node (lf 11363716796102272647188) (lf 9371864816135868874792) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 8389402717) (lf 846770199440212004) (lf 8389402717) (lf 8389402717)) (lf 1974497)) (node (node (lf 81000834017446539126980612) (lf 9371864802941729341456) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 125908377247941) (lf 9298023803242437673012) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 1098992666072973368) (lf 15369543845) (lf 15369543845)) (lf 3473729)) (node (node (lf 1279072873654468628) (lf 138546787074076) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 114912724033677) (lf 9298113881832055013440) (lf 114912724033677) (lf 114912724033677)) (lf 139104127590605) (lf 3506545)) (node (node (lf 11342766245) (lf 918821190502924318) (lf 11342766245) (lf 11342766245)) (node (lf 123709085524113) (lf 14161576004) (lf 123709085524113) (lf 123709085524113)) (lf 16443547861) (lf 878307491996762156))) (node (node (node (lf 13221798021) (lf 7822131135164449013776) (lf 13221798021) (lf 13221798021)) (node (lf 35737953542185) (lf 918828887084318764) (lf 35737953542185) (lf 35737953542185)) (node (lf 1040479) (lf 936852087592583204) (lf 1040479) (lf 1040479)) (lf 3211535)) (node (node (lf 43432789811215) (lf 864777994168942620) (lf 43432789811215) (lf 43432789811215)) (node (lf 8486430125394151096454) (lf 927847081589604410) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13282160193960349040680) (lf 3375437)) (node (node (lf 1581215) (lf 927853678659469340) (lf 1581215) (lf 1581215)) (node (lf 100949364644900102929465414) (lf 8265069198701746569292) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 13503521126143666995278) (lf 3473791)) (node (node (lf 95119232770189) (lf 8265042151815214858270) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726248130400632852) (lf 1004417079266902084) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16980599027) (lf 131954482479162))) (node (node (node (lf 11342585989) (lf 9371720687753653223440) (lf 11342585989) (lf 11342585989)) (node (lf 1564735) (lf 9298059827641410191404) (lf 1564735) (lf 1564735)) (node (lf 876647) (lf 13959299128) (lf 876647) (lf 876647)) (lf 3522845)) (node (node (lf 1225023080250851340) (lf 1008898681950502940) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1044949476249747652) (lf 1135020364117164090) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 7449960523) (lf 3424599)) (node (node (lf 29140078370853) (lf 1135030259721961500) (lf 29140078370853) (lf 29140078370853)) (node (lf 53331750412361) (lf 9371954912317672259668) (lf 53331750412361) (lf 53331750412361)) (lf 62129856913489) (lf 107215269134364)) (node (node (lf 16040419495) (lf 9371954882630858309662) (lf 16040419495) (lf 16040419495)) (node (lf 103367511432038938879508502) (lf 103363488710668) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 139105067245757) (lf 1144019866924613667))) (node (node (node (lf 11476770955) (lf 7379562399781945344016) (lf 11476770955) (lf 11476770955)) (node (lf 21475369016) (lf 9372080991117006307372) (lf 21475369016) (lf 21475369016)) (node (lf 8929278100447367282850) (lf 130855843250256) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326251)) (node (node (lf 46731190509587) (lf 864790088797028380) (lf 46731190509587) (lf 46731190509587)) (node (lf 59928820162573) (lf 8855337980866691924032) (lf 59928820162573) (lf 59928820162573)) (lf 68727060930605) (lf 3309923)) (node (node (lf 8412526037914533249156) (lf 7600833264370896437278) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 101553901283135817486237712) (lf 14160429076) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 7986896947) (lf 927848736225869854)) (node (node (lf 16308936883) (lf 7084360464600666636328) (lf 16308936883) (lf 16308936883)) (node (lf 1810635) (lf 11945787412) (lf 1810635) (lf 1810635)) (lf 17114816751) (lf 1080980471888609364)))) (node (node (node (node (lf 7158066364012550996100) (lf 927820693310242832) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134702859460773) (lf 9371954888128416448552) (lf 134702859460773) (lf 134702859460773)) (node (lf 6241820701) (lf 104464611000356) (lf 6241820701) (lf 6241820701)) (lf 3187075)) (node (node (lf 95117487743109) (lf 8855391997673941401616) (lf 95117487743109) (lf 95117487743109)) (node (lf 8412634141899923931268) (lf 9371864822732938641460) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986864231) (lf 936856487249707076) (lf 7986864231) (lf 7986864231)) (lf 3227973)) (node (node (lf 1302559) (lf 927847081589604380) (lf 1302559) (lf 1302559)) (node (lf 130306960629957) (lf 9371954901322555981888) (lf 130306960629957) (lf 130306960629957)) (lf 9298240007368016167116) (lf 3219847)) (node (node (lf 10994736881380184383522) (lf 1080950779504181278) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8855446076609906933904) (lf 14966980688) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 139104664330421) (lf 864790095440904244))) (node (node (node (lf 1171591) (lf 9371657637358869921808) (lf 1171591) (lf 1171591)) (node (lf 11585104751532957909018) (lf 1080958476085575724) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2089183) (lf 11140530214) (lf 2089183) (lf 2089183)) (lf 3408145)) (node (node (lf 9731956875) (lf 954849988058529820) (lf 9731956875) (lf 9731956875)) (node (lf 12101460473106039095364) (lf 1135012667535654970) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 15638257833) (lf 3359055)) (node (node (lf 1843345) (lf 1135019264605519900) (lf 1843345) (lf 1843345)) (node (lf 100949364644899552838074382) (lf 9371900864724097204300) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 140203907735759) (lf 79168729800720)) (node (node (lf 130303739125901) (lf 8855355976573503766558) (lf 130303739125901) (lf 130303739125901)) (node (lf 134155184283858) (lf 90169349013516) (lf 134155184283858) (lf 134155184283858)) (lf 1144052860663513322) (lf 139651063988282))) (node (node (node (lf 1646737) (lf 8264952072126085890064) (lf 1646737) (lf 1646737)) (node (lf 69823216705567) (lf 9298077842039919706156) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892581) (lf 13960183888) (lf 1892581) (lf 1892581)) (lf 3490079)) (node (node (lf 9731956877) (lf 810742494416699420) (lf 9731956877) (lf 9731956877)) (node (lf 5302214667) (lf 1135023662652096570) (lf 5302214667) (lf 5302214667)) (lf 16846266603) (lf 3391835)) (node (node (lf 88255274414894044026257412) (lf 1144052852273938460) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 53331750412305) (lf 9298240000213807661152) (lf 53331750412305) (lf 53331750412305)) (lf 1657386792662138960) (lf 116561319460892)) (node (node (lf 12819161231) (lf 6641602578033813061672) (lf 12819161231) (lf 12819161231)) (node (lf 6510288981) (lf 936852085981970444) (lf 6510288981) (lf 6510288981)) (lf 16980484317) (lf 927851487487967304))) (node (node (node (lf 11476885643) (lf 8265006115321614434320) (lf 11476885643) (lf 11476885643)) (node (lf 565315) (lf 927840484519788596) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 130857722298476) (lf 7315693605) (lf 7315693605)) (lf 3309875)) (node (node (lf 2080563219) (lf 954862082686615580) (lf 2080563219) (lf 2080563219)) (node (lf 100344827885064449117683724) (lf 7822338327135587500096) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 110016382146554406048989228) (lf 3195245)) (node (node (lf 1324114368157466630) (lf 9297933719155262193694) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 132505178595533) (lf 14966620196) (lf 132505178595533) (lf 132505178595533)) (lf 1126034063570387122) (lf 1080971123556745246)) (node (node (lf 31339638579237) (lf 954855485616898088) (lf 31339638579237) (lf 31339638579237)) (node (lf 2056415) (lf 103366038798356) (lf 2056415) (lf 2056415)) (lf 17114833089) (lf 1144037459110920227))))) (node (node (node (node (node (lf 90119) (lf 1144046255204073507) (lf 90119) (lf 90119)) (node (lf 64324987412501) (lf 7379562412976084877352) (lf 64324987412501) (lf 64324987412501)) (node (lf 2056395) (lf 104466221613076) (lf 2056395) (lf 2056395)) (lf 17114603713)) (node (node (lf 15944059559941) (lf 7822320286348798918672) (lf 15944059559941) (lf 15944059559941)) (node (lf 1613893) (lf 1144013269854797876) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 107764756545592) (lf 15638241477) (lf 15638241477)) (lf 3391803)) (node (node (lf 3959676955) (lf 105557411708956) (lf 3959676955) (lf 3959676955)) (node (lf 130306155323595) (lf 7822347334334842257472) (lf 130306155323595) (lf 130306155323595)) (lf 139104127639725) (lf 3244399)) (node (node (lf 15503515783) (lf 7822230222052832739358) (lf 15503515783) (lf 15503515783)) (node (lf 123709085573265) (lf 14966669354) (lf 123709085573265) (lf 123709085573265)) (lf 16980549875) (lf 864783498371137576))) (node (node (node (lf 2483200005) (lf 1143993478645252112) (lf 2483200005) (lf 2483200005)) (node (lf 134153036538020) (lf 7822230229749414133804) (lf 134153036538020) (lf 134153036538020)) (node (lf 15101305037) (lf 801730897383931940) (lf 15101305037) (lf 15101305037)) (lf 3318163)) (node (node (lf 918828891648401546) (lf 9371954874934276915216) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 6912811079) (lf 8855446060660679245876) (lf 6912811079) (lf 6912811079)) (node (lf 15638257831) (lf 1071984267280367720) (lf 15638257831) (lf 15638257831)) (lf 3457353)) (node (node (lf 86441664369572064459407374) (lf 1144019866924613660) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8117504253868195217548) (lf 8265060189303468556360) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9298240007367613317292) (lf 3473789)) (node (node (lf 1417261) (lf 7600923336363444011038) (lf 1417261) (lf 1417261)) (node (lf 1990867) (lf 16376291444) (lf 1990867) (lf 1990867)) (lf 1999080) (lf 105564055535674))) (node (node (node (lf 1187975) (lf 8264898028930557345808) (lf 1187975) (lf 1187975)) (node (lf 139101174472885) (lf 7600923344060025405484) (lf 139101174472885) (lf 139101174472885)) (node (lf 1585320401457348696) (lf 129753781469226) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227925)) (node (node (lf 10671480967) (lf 774711497837576220) (lf 10671480967) (lf 10671480967)) (node (lf 13490512069) (lf 927853678659469370) (lf 13490512069) (lf 13490512069)) (lf 16175145129) (lf 3293521)) (node (node (lf 352291) (lf 1135020364117164060) (lf 352291) (lf 352291)) (node (lf 8781650092566125265038) (lf 9372081008709192351820) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 17114718439) (lf 954870333050617872)) (node (node (lf 846771849111306380) (lf 9371873817837565493278) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 729111) (lf 12617613324) (lf 729111) (lf 729111)) (lf 1711436586065756252) (lf 1008911880586788928))) (node (node (node (lf 1006739467) (lf 918813493921529872) (lf 1006739467) (lf 1006739467)) (node (lf 17114325151) (lf 9298113870836938735660) (lf 17114325151) (lf 17114325151)) (node (lf 1925351) (lf 114361960628286) (lf 1925351) (lf 1925351)) (lf 3326245)) (node (node (lf 14026940557) (lf 927836086473162780) (lf 14026940557) (lf 14026940557)) (node (lf 13893197963) (lf 1135039055815114810) (lf 13893197963) (lf 13893197963)) (lf 16040943787) (lf 3408225)) (node (node (lf 99517413499013) (lf 8264898036627138740254) (lf 99517413499013) (lf 99517413499013)) (node (lf 62128917192781) (lf 116011094343692) (lf 62128917192781) (lf 62128917192781)) (lf 132507192074449) (lf 138551552344092)) (node (node (lf 130854635782310) (lf 7600833269868454576168) (lf 130854635782310) (lf 130854635782310)) (node (lf 761883) (lf 129751902421006) (lf 761883) (lf 761883)) (lf 9335178535360133824700) (lf 1008918479804039244)))) (node (node (node (node (lf 1204357) (lf 756683904920027152) (lf 1204357) (lf 1204357)) (node (lf 64324987297813) (lf 9371810772940340330536) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810525) (lf 1098992666072973332) (lf 1810525) (lf 1810525)) (lf 16980517089)) (node (node (lf 24740957888517) (lf 8265060158517142978576) (lf 24740957888517) (lf 24740957888517)) (node (lf 117111747322053) (lf 7822284277342989189172) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676901) (lf 936856480001851448) (lf 15906676901) (lf 15906676901)) (lf 3375425)) (node (node (lf 15944730714125) (lf 116553870163996) (lf 15944730714125) (lf 15944730714125)) (node (lf 130305886871693) (lf 9371873836529263165504) (lf 130305886871693) (lf 130305886871693)) (lf 139104396091597) (lf 3408241)) (node (node (lf 57728185999399) (lf 9371756724247253647390) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912724066449) (lf 1728700) (lf 114912724066449) (lf 114912724066449)) (lf 16980549861) (lf 94568939208748))) (node (node (node (lf 1613957) (lf 7084261372214724771856) (lf 1613957) (lf 1613957)) (node (lf 1458342) (lf 9371756731943835041836) (lf 1458342) (lf 1458342)) (node (lf 16980353229) (lf 936838887815708708) (lf 16980353229) (lf 16980353229)) (lf 3195149)) (node (node (lf 17043571204107) (lf 774706000279355420) (lf 17043571204107) (lf 17043571204107)) (node (lf 13490512007) (lf 9372080995515052818484) (lf 13490512007) (lf 13490512007)) (lf 1071984270166769830) (lf 3244363)) (node (node (lf 105014032031887) (lf 1080973869248479260) (lf 105014032031887) (lf 105014032031887)) (node (lf 8707854109071898083468) (lf 9371900862525073948744) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 62129856897103) (lf 3383707)) (node (node (lf 59926403915789) (lf 9298023791147809767454) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327135043605) (lf 116011630624824) (lf 64327135043605) (lf 64327135043605)) (lf 8389615675) (lf 116559171977274))) (node (node (node (lf 1646727) (lf 7084324422609508073488) (lf 1646727) (lf 1646727)) (node (lf 138551351550124) (lf 9298023798844391161900) (lf 138551351550124) (lf 138551351550124)) (node (lf 1843409) (lf 12617924658) (lf 1843409) (lf 1843409)) (lf 3440925)) (node (node (lf 1187857) (lf 918826688060915740) (lf 1187857) (lf 1187857)) (node (lf 14027399365) (lf 1144026463994478650) (lf 14027399365) (lf 14027399365)) (lf 7449976939) (lf 3424597)) (node (node (lf 1400995) (lf 1135023662652096540) (lf 1400995) (lf 1400995)) (node (lf 53331750412365) (lf 9372081009808703979598) (lf 53331750412365) (lf 53331750412365)) (lf 1974385) (lf 10939219996)) (node (node (lf 1062952877763625100) (lf 9371900839435329765406) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 974919) (lf 129751768203276) (lf 974919) (lf 974919)) (lf 16980599029) (lf 1080969471201927232))) (node (node (node (lf 5033517067) (lf 1080943082922786832) (lf 5033517067) (lf 5033517067)) (node (lf 175926223028280) (lf 9371954890327439704108) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925315) (lf 129755526299716) (lf 1925315) (lf 1925315)) (lf 3162411)) (node (node (lf 1812127763) (lf 1135001672419213340) (lf 1812127763) (lf 1812127763)) (node (lf 59928551710733) (lf 7600959383852160712768) (lf 59928551710733) (lf 59928551710733)) (lf 1941613) (lf 3514795)) (node (node (lf 6641602578041397330052) (lf 774706001218994206) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 53331750363153) (lf 1062972117002059788) (lf 53331750363153) (lf 53331750363153)) (lf 16175145169) (lf 107212987383838)) (node (node (lf 1466419) (lf 9297933724652820332584) (lf 1466419) (lf 1466419)) (node (lf 104576584825608356753915930) (lf 103365099159572) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 14093884496544365527102) (lf 1135020368882270286)))) (node (node (node (node (lf 1204363) (lf 864770297587531792) (lf 1204363) (lf 1204363)) (node (lf 103915996995749) (lf 8855392010868080934952) (lf 103915996995749) (lf 103915996995749)) (node (lf 6510321693) (lf 97867541135396) (lf 6510321693) (lf 6510321693)) (lf 1974465)) (node (node (lf 81000834017453136196747268) (lf 7822347307946563190800) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 117111747289221) (lf 9371810779537410097204) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003074085041038983332) (lf 882809993186279486) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3506497)) (node (node (lf 1279072873654468620) (lf 139646432919580) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 130306960662733) (lf 9371900858127027437632) (lf 130306960662733) (lf 130306960662733)) (lf 139104127590573) (lf 3252619)) (node (node (lf 15637749925) (lf 927828389891883038) (lf 15637749925) (lf 15637749925)) (node (lf 8265082710607389065360) (lf 14966882372) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 16443547829) (lf 1008900885470511148))) (node (node (node (lf 1543626759) (lf 8264852992934283558928) (lf 1543626759) (lf 1543626759)) (node (lf 171528109367348) (lf 927836086473277484) (lf 171528109367348) (lf 171528109367348)) (node (lf 778271) (lf 1062952877159186468) (lf 778271) (lf 778271)) (lf 3244303)) (node (node (lf 43432789794823) (lf 900806791724777500) (lf 43432789794823) (lf 43432789794823)) (node (lf 1646665) (lf 954868679756480570) (lf 1646665) (lf 1646665)) (lf 16175145191) (lf 3391821)) (node (node (lf 1843359) (lf 954875276826345500) (lf 1843359) (lf 1843359)) (node (lf 100948774286038799349235726) (lf 8265096220299510841420) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 13503584177088541573198) (lf 3506559)) (node (node (lf 130303739125925) (lf 9371846796239801221150) (lf 130303739125925) (lf 130303739125925)) (node (lf 102762974726246480931749908) (lf 78074720927756) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16980599019) (lf 138551552344122))) (node (node (node (lf 1384581) (lf 810727101656629264) (lf 1384581) (lf 1384581)) (node (lf 35738356244511) (lf 9371846803936382615596) (lf 35738356244511) (lf 35738356244511)) (node (lf 843843) (lf 15570108472) (lf 843843) (lf 843843)) (lf 3359007)) (node (node (lf 149538950225934) (lf 1080956277062172700) (lf 149538950225934) (lf 149538950225934)) (node (lf 1663051) (lf 1144027563506122810) (lf 1663051) (lf 1663051)) (lf 7449960491) (lf 3490135)) (node (node (lf 88253503491431971867082756) (lf 1144037459110920220) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 62127843434569) (lf 9298239993616737894484) (lf 62127843434569) (lf 62127843434569)) (lf 62129722695761) (lf 112163272884252)) (node (node (lf 12819193999) (lf 9298239963929923944478) (lf 12819193999) (lf 12819193999)) (node (lf 1728711) (lf 882782497342423052) (lf 1728711) (lf 1728711)) (lf 16980549869) (lf 1144019866924638272))) (node (node (node (lf 13624254603) (lf 7527136352371890192400) (lf 13624254603) (lf 13624254603)) (node (lf 12953575613) (lf 864790088797077556) (lf 12953575613) (lf 12953575613)) (node (lf 7315726437) (lf 134154378182736) (lf 7315726437) (lf 7315726437)) (lf 3457325)) (node (node (lf 46731190509573) (lf 900818886352863260) (lf 46731190509573) (lf 46731190509573)) (node (lf 59928551661581) (lf 9298059838636526469184) (lf 59928551661581) (lf 59928551661581)) (lf 62129722466349) (lf 3342691)) (node (node (lf 8412526040113556504708) (lf 7822194193255813709854) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 101553901350691461298487312) (lf 116012436029460) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 16846332147) (lf 954870333990141982)) (node (node (lf 133602810945683) (lf 864783491727310888) (lf 133602810945683) (lf 133602810945683)) (node (lf 2056413) (lf 458772) (lf 2056413) (lf 2056413)) (lf 17114816703) (lf 1144030866671910996)))) (node (node (node (node (lf 1089541) (lf 954842291477118992) (lf 1089541) (lf 1089541)) (node (lf 103366241173668) (lf 9372080988917983051816) (lf 103366241173668) (lf 103366241173668)) (node (lf 8389369933) (lf 114360215797796) (lf 8389369933) (lf 8389369933)) (lf 3195139)) (node (node (lf 112711552868493) (lf 9298113855443775946768) (lf 112711552868493) (lf 112711552868493)) (node (lf 8412670170696942895236) (lf 9298086853637220974644) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927751) (lf 1044949475376562256) (lf 7449927751) (lf 7449927751)) (lf 3342661)) (node (node (lf 10551960965571011592206) (lf 954868679756480540) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 121509793800333) (lf 9298239982621621616704) (lf 121509793800333) (lf 121509793800333)) (lf 9298240007368016167084) (lf 3375485)) (node (node (lf 10994736873683535806474) (lf 1134993975837933598) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8855446076609772716176) (lf 15570985064) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 9298262528114529304756) (lf 878307492533633076))) (node (node (node (lf 1368199) (lf 6346436645261274316816) (lf 1368199) (lf 1368199)) (node (lf 11585104751532957843482) (lf 1135001672419328044) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1826975) (lf 12617826342) (lf 1826975) (lf 1826975)) (lf 3440913)) (node (node (lf 113810124972175) (lf 1008893184392282140) (lf 113810124972175) (lf 113810124972175)) (node (lf 12101532535098123534404) (lf 1144019866924613690) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 16175145189) (lf 3408207)) (node (node (lf 1843393) (lf 1144026463994478620) (lf 1843393) (lf 1843393)) (node (lf 131405532684431) (lf 8855446073854818779212) (lf 131405532684431) (lf 131405532684431)) (lf 17114734831) (lf 89619861815312)) (node (node (lf 103915460010125) (lf 9298077834343338311710) (lf 103915460010125) (lf 103915460010125)) (node (lf 134154714497220) (lf 846766899294666764) (lf 134154714497220) (lf 134154714497220)) (lf 2072701) (lf 918839882200645667))) (node (node (node (lf 13490266257) (lf 9297969740255699828752) (lf 13490266257) (lf 13490266257)) (node (lf 1581247) (lf 9371864818334892130348) (lf 1581247) (lf 1581247)) (node (lf 1925349) (lf 15570796648) (lf 1925349) (lf 1925349)) (lf 3522847)) (node (node (lf 1187983) (lf 94561892663324) (lf 1187983) (lf 1187983)) (node (lf 99740291179273090748661770) (lf 1144030862041055290) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 15906726091) (lf 3473755)) (node (node (lf 99517413531813) (lf 6346436652957855711262) (lf 99517413531813) (lf 99517413531813)) (node (lf 62127843434513) (lf 9372026976508780085344) (lf 62127843434513) (lf 62127843434513)) (lf 1657386792527921232) (lf 123156241842204)) (node (node (lf 16040583335) (lf 774711498777133096) (lf 16040583335) (lf 16040583335)) (node (lf 5973385289) (lf 1062952875548573708) (lf 5973385289) (lf 5973385289)) (lf 16980484285) (lf 1135017070347386952))) (node (node (node (lf 13624500363) (lf 8855301925681393827856) (lf 13624500363) (lf 13624500363)) (node (lf 614467) (lf 954862082686664756) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 103366038847538) (lf 7852564517) (lf 7852564517)) (lf 3391797)) (node (node (lf 2080563207) (lf 1008905279020367900) (lf 2080563207) (lf 2080563207)) (node (lf 100344827939109294114947084) (lf 8265060184905422045248) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 110016824868412175078228012) (lf 3244397)) (node (node (lf 1384615) (lf 9371720695450234617886) (lf 1384615) (lf 1384615)) (node (lf 114912858316945) (lf 11140751398) (lf 114912858316945) (lf 114912858316945)) (lf 2007157) (lf 1135014319085289502)) (node (node (lf 31339638579221) (lf 1008898681950650408) (lf 31339638579221) (lf 31339638579221)) (node (lf 1826971) (lf 1098976173398310932) (lf 1826971) (lf 1826971)) (lf 2089201) (lf 1144037461594194016))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144046255204073539) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339638464533) (lf 8265006128515753967656) (lf 31339638464533) (lf 31339638464533)) (node (lf 1663131) (lf 114361826410516) (lf 1663131) (lf 1663131)) (lf 2072817)) (node (node (lf 24740957921293) (lf 8855337954478412857360) (lf 24740957921293) (lf 24740957921293)) (node (lf 46734412161093) (lf 7379562419573154644020) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 114361826410552) (lf 15638241445) (lf 15638241445)) (lf 3506491)) (node (node (lf 10671579283) (lf 109955995090972) (lf 10671579283) (lf 10671579283)) (node (lf 114912724082829) (lf 8265069192104676802624) (lf 114912724082829) (lf 114912724082829)) (lf 130307900154029) (lf 3309935)) (node (node (lf 1384489) (lf 8264952079822667284510) (lf 1384489) (lf 1384489)) (node (lf 132505178595473) (lf 14966734898) (lf 132505178595473) (lf 132505178595473)) (lf 16443662549) (lf 918841537642201128))) (node (node (node (lf 4630814725) (lf 6346391609265000529936) (lf 4630814725) (lf 4630814725)) (node (lf 12819259559) (lf 8264952087519248678956) (lf 12819259559) (lf 12819259559)) (node (lf 16980386013) (lf 846774597486788644) (lf 16980386013) (lf 16980386013)) (lf 3326211)) (node (node (lf 918828891447050372) (lf 9372026932528314974224) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4899528711) (lf 9298167918430513791028) (lf 4899528711) (lf 4899528711)) (node (lf 16040911047) (lf 1071986466303623276) (lf 16040911047) (lf 16040911047)) (lf 3490121)) (node (node (lf 10671579279) (lf 927851479636181020) (lf 10671579279) (lf 10671579279)) (node (lf 8707800064226900869260) (lf 8855355999663247949896) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1957999) (lf 3506557)) (node (node (lf 24741897609229) (lf 7822284265248361283614) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728659) (lf 16376389748) (lf 1728659) (lf 1728659)) (lf 2056315) (lf 107215269134394))) (node (node (node (lf 11342585991) (lf 9297915697060171284496) (lf 11342585991) (lf 11342585991)) (node (lf 139100905971885) (lf 7822284272944942678060) (lf 139100905971885) (lf 139100905971885)) (node (lf 1585320401457348688) (lf 936852087995236394) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3293461)) (node (node (lf 13892706439) (lf 92362869375004) (lf 13892706439) (lf 13892706439)) (node (lf 128107132035271) (lf 954875276826345530) (lf 128107132035271) (lf 128107132035271)) (lf 15638012073) (lf 3342673)) (node (node (lf 417827) (lf 1144027563506122780) (lf 417827) (lf 417827)) (node (lf 8781650092016033906830) (lf 8855392031758801862734) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16040911055) (lf 92369915805724)) (node (node (lf 1062952877763674276) (lf 8265096195010743402526) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 974931) (lf 104463000387596) (lf 974931) (lf 974931)) (lf 1711436586065690716) (lf 1008913531800387648))) (node (node (node (lf 2885787659) (lf 927820693310488592) (lf 2885787659) (lf 2885787659)) (node (lf 17114325151) (lf 9371900847131911159852) (lf 17114325151) (lf 17114325151)) (node (lf 1990887) (lf 129755123646526) (lf 1990887) (lf 1990887)) (lf 3162407)) (node (node (lf 14026940557) (lf 954857684640038940) (lf 14026940557) (lf 14026940557)) (node (lf 1679437) (lf 1144046255204073530) (lf 1679437) (lf 1679437)) (lf 16846250155) (lf 3440993)) (node (node (lf 125906229502117) (lf 9297915704756752678942) (lf 125906229502117) (lf 125906229502117)) (node (lf 53331750395921) (lf 122608164110348) (lf 53331750395921) (lf 53331750395921)) (lf 16175194321) (lf 878294296917508126)) (node (node (lf 130853293572238) (lf 7822194198753371848744) (lf 130853293572238) (lf 130853293572238)) (node (lf 1007691) (lf 11006148628) (lf 1007691) (lf 1007691)) (lf 2089087) (lf 1144026468625399884)))) (node (node (node (node (lf 1138823) (lf 774698303697944592) (lf 1138823) (lf 1138823)) (node (lf 11363446580124630417428) (lf 9371846801737359360040) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 6510321749) (lf 91270471270436) (lf 6510321749) (lf 6510321749)) (lf 16980517057)) (node (node (lf 42334217805837) (lf 8855355968876922372112) (lf 42334217805837) (lf 42334217805837)) (node (lf 125907840344261) (lf 8265006135112823734324) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547845) (lf 1062957271447273528) (lf 16443547845) (lf 16443547845)) (lf 3408193)) (node (node (lf 1279038238836817932) (lf 123151745237020) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 121510062301381) (lf 8265096213702441074752) (lf 121510062301381) (lf 121510062301381)) (lf 139104396091565) (lf 3457393)) (node (node (lf 57728185999397) (lf 864777994169171998) (lf 57728185999397) (lf 57728185999397)) (node (lf 123709085556881) (lf 1827004) (lf 123709085556881) (lf 123709085556881)) (lf 16980549845) (lf 864785690750451747))) (node (node (node (lf 11074117765) (lf 7379409277394614468624) (lf 11074117765) (lf 11074117765)) (node (lf 1556646) (lf 864785690750566444) (lf 1556646) (lf 1556646)) (node (lf 794719) (lf 1098968476816965668) (lf 794719) (lf 794719)) (lf 3244301)) (node (node (lf 17043571204103) (lf 810734797835190300) (lf 17043571204103) (lf 17043571204103)) (node (lf 15503843527) (lf 900825483422728250) (lf 15503843527) (lf 15503843527)) (lf 1908841) (lf 3293515)) (node (node (lf 999903581552459918) (lf 1135017065582231580) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 61028331806735) (lf 9371954905720602493000) (lf 61028331806735) (lf 61028331806735)) (lf 69826572574799) (lf 3408255)) (node (node (lf 1351139264859242508) (lf 9371810767442782191646) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 102762974726248130400632900) (lf 134154579509304) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8523833403) (lf 116561319460922))) (node (node (node (lf 13490266247) (lf 7822194185559232315408) (lf 13490266247) (lf 13490266247)) (node (lf 138551150149804) (lf 9371810775139363586092) (lf 138551150149804) (lf 138551150149804)) (node (lf 843877) (lf 1540152) (lf 843877) (lf 843877)) (lf 3473693)) (node (node (lf 44531361898509) (lf 927833887449874460) (lf 44531361898509) (lf 44531361898509)) (node (lf 15638012101) (lf 954876376337989690) (lf 15638012101) (lf 15638012101)) (lf 7315742795) (lf 3473749)) (node (node (lf 1466531) (lf 1144030862041055260) (lf 1466531) (lf 1466531)) (node (lf 62127843434573) (lf 8855446078252865290324) (lf 62127843434573) (lf 62127843434573)) (lf 62129856946281) (lf 13086703644)) (node (node (lf 12819194023) (lf 8855446048566051340318) (lf 12819194023) (lf 12819194023)) (node (lf 581655) (lf 130851279847436) (lf 581655) (lf 581655)) (lf 16980599021) (lf 1135012670153392192))) (node (node (node (lf 9597722763) (lf 1134986279256539152) (lf 9597722763) (lf 9597722763)) (node (lf 21475369022) (lf 9298239971626505338924) (lf 21475369022) (lf 21475369022)) (node (lf 1925283) (lf 127557308317776) (lf 1925283) (lf 1925283)) (lf 3244331)) (node (node (lf 12013756563) (lf 1144008871808172060) (lf 12013756563) (lf 12013756563)) (node (lf 59928820162629) (lf 7822320312737077985344) (lf 59928820162629) (lf 59928820162629)) (lf 68727060930661) (lf 3539297)) (node (node (lf 8412526040113757855906) (lf 7084324430306089467934) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 62127843385361) (lf 14966439950) (lf 62127843385361) (lf 62127843385361)) (lf 1085498367919587536) (lf 878307491057238046)) (node (node (lf 11289920812058490978322) (lf 9371720700947792756776) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1827037) (lf 936838887815544852) (lf 1827037) (lf 1827037)) (lf 14093884494345342271550) (lf 1144027568137027662)))) (node (node (node (node (lf 1597579) (lf 900799095143366672) (lf 1597579) (lf 1597579)) (node (lf 134702859460787) (lf 9371900844932887904296) (lf 134702859460787) (lf 134702859460787)) (node (lf 6241820749) (lf 11006312484) (lf 6241820749) (lf 6241820749)) (lf 1843393)) (node (node (lf 95117487743115) (lf 9371873810140984098832) (lf 95117487743115) (lf 95117487743115)) (node (lf 8412670172896167502018) (lf 9371846808334429126708) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449944167) (lf 936853188714823742) (lf 7449944167) (lf 7449944167)) (lf 3522881)) (node (node (lf 10478164980977407000588) (lf 900825483422728220) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 121510062301325) (lf 8855446067257749012544) (lf 121510062301325) (lf 121510062301325)) (lf 130307497500845) (lf 3449251)) (node (node (lf 127554691580068) (lf 954849988058759198) (lf 127554691580068) (lf 127554691580068)) (node (lf 8855378520966094717072) (lf 13959323728) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 16443416757) (lf 1144008874291871788))) (node (node (node (lf 2617368583) (lf 8855148803294062952464) (lf 2617368583) (lf 2617368583)) (node (lf 34638576115755) (lf 954857684640153644) (lf 34638576115755) (lf 34638576115755)) (node (lf 1843423) (lf 1098981674178215972) (lf 1843423) (lf 1843423)) (lf 3326223)) (node (node (lf 9961593089371192508422) (lf 918821190502694940) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 57729796874309) (lf 1008911876090232890) (lf 57729796874309) (lf 57729796874309)) (lf 132506789404841) (lf 3457357)) (node (node (lf 15100797073) (lf 1008918473160097820) (lf 15100797073) (lf 15100797073)) (node (lf 100949364644900102929465358) (lf 8855392030659290234956) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 13503584177088541540430) (lf 3539327)) (node (node (lf 103915460059277) (lf 7822338308443889827870) (lf 103915460059277) (lf 103915460059277)) (node (lf 1098999269653364932) (lf 9395404812) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 17114816755) (lf 139646432919587))) (node (node (node (lf 1646725) (lf 7084360451406527102992) (lf 1646725) (lf 1646725)) (node (lf 69823350956091) (lf 7822338316140471222316) (lf 69823350956091) (lf 69823350956091)) (node (lf 843811) (lf 12752224318) (lf 843811) (lf 843811)) (lf 3408159)) (node (node (lf 149538950225932) (lf 1134999473395925020) (lf 149538950225932) (lf 149538950225932)) (node (lf 5302231115) (lf 1008922871206674490) (lf 5302231115) (lf 5302231115)) (lf 7181262891) (lf 3539287)) (node (node (lf 88255274414894044227608610) (lf 1135039055815114780) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 44535523123217) (lf 9372026969911710318676) (lf 44535523123217) (lf 44535523123217)) (lf 13577312605488510992464) (lf 113262784528412)) (node (node (lf 16040583339) (lf 9372026940224896368670) (lf 16040583339) (lf 16040583339)) (node (lf 1827015) (lf 936825693676175372) (lf 1827015) (lf 1827015)) (lf 16980549853) (lf 1144021520621748288))) (node (node (node (lf 10403045515) (lf 7600923328666862616592) (lf 10403045515) (lf 10403045515)) (node (lf 1581247) (lf 900818886352912436) (lf 1581247) (lf 1581247)) (node (lf 7047258181) (lf 129757942218856) (lf 7047258181) (lf 7047258181)) (lf 3162419)) (node (node (lf 46732801187861) (lf 918833285130780700) (lf 46732801187861) (lf 46732801187861)) (node (lf 100344827939109294114947140) (lf 9371846814931498893376) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 68726792233005) (lf 3178857)) (node (node (lf 1368103) (lf 8264916051025648255006) (lf 1368103) (lf 1368103)) (node (lf 114912858317001) (lf 11006533668) (lf 114912858317001) (lf 114912858317001)) (lf 16443662515) (lf 1008895937332641822)) (node (node (lf 1089970077883973778) (lf 918826688061063208) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1810587) (lf 1540116) (lf 1810587) (lf 1810587)) (lf 1148555359906676926) (lf 1080987068958376032)))) (node (node (node (node (lf 1409392645) (lf 1008885487810871312) (lf 1409392645) (lf 1409392645)) (node (lf 1098981675319574692) (lf 810742494819418156) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6241755165) (lf 127554355527716) (lf 6241755165) (lf 6241755165)) (lf 3227907)) (node (node (lf 112711552835717) (lf 9371900831738748370960) (lf 112711552835717) (lf 112711552835717)) (node (lf 8412670172895966150788) (lf 9371873829932193398836) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 1062963873886077008) (lf 7449927719) (lf 7449927719)) (lf 3375433)) (node (node (lf 10551960982613777399830) (lf 1008911876090232860) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 130305886822541) (lf 9372026958916594040896) (lf 130305886822541) (lf 130305886822541)) (lf 8855504637150434525356) (lf 3391869)) (node (node (lf 11611234443) (lf 1144001175226892318) (lf 11611234443) (lf 11611234443)) (node (lf 696403) (lf 15571083368) (lf 696403) (lf 696403)) (lf 8523800691) (lf 927848737702264884))) (node (node (node (lf 1630343) (lf 756683906128085008) (lf 1630343) (lf 1630343)) (node (lf 11585104749883086422042) (lf 1144008871808286764) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1843297) (lf 127554489745446) (lf 1843297) (lf 1843297)) (lf 3457297)) (node (node (lf 13892722831) (lf 1080950779503951900) (lf 13892722831) (lf 13892722831)) (node (lf 12101532535098593321030) (lf 954873077803057210) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 15638241481) (lf 3457359)) (node (node (lf 123158188507280) (lf 954876376337989660) (lf 123158188507280) (lf 123158188507280)) (node (lf 8781650092566125297862) (lf 9298167931624653324364) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16175194319) (lf 79169333968912)) (node (node (lf 130304812884133) (lf 9371864810638310735902) (lf 130304812884133) (lf 130304812884133)) (node (lf 729171) (lf 91268860657676) (lf 729171) (lf 729171)) (lf 68727732084845) (lf 927848738507571264))) (node (node (node (lf 1646761) (lf 9371756716550672252944) (lf 1646761) (lf 1646761)) (node (lf 17114341567) (lf 9298086849239174463532) (lf 17114341567) (lf 17114341567)) (node (lf 1990885) (lf 15839232108) (lf 1990885) (lf 1990885)) (lf 3178789)) (node (node (lf 14026940559) (lf 864785690750451740) (lf 14026940559) (lf 14026940559)) (node (lf 13893214411) (lf 1080987063388209210) (lf 13893214411) (lf 13893214411)) (lf 15906726059) (lf 3490139)) (node (node (lf 125905692598437) (lf 756691602709479454) (lf 125905692598437) (lf 125905692598437)) (node (lf 53331750395977) (lf 9372081019704308629600) (lf 53331750395977) (lf 53331750395977)) (lf 16175194349) (lf 123158389325852)) (node (node (lf 16040386703) (lf 7084324435803647606824) (lf 16040386703) (lf 16040386703)) (node (lf 6510288969) (lf 8707800028486463782924) (lf 6510288969) (lf 6510288969)) (lf 16980353213) (lf 927853686511222860))) (node (node (node (lf 7453250302387237781643) (lf 9298023783451228373008) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1614019) (lf 1008905279020417076) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 1098976173398360114) (lf 6778560549) (lf 6778560549)) (lf 3424565)) (node (node (lf 1269787) (lf 1080962874132037660) (lf 1269787) (lf 1269787)) (node (lf 100344827939107644646129676) (lf 8855355995265201438784) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 132507057873101) (lf 3342701)) (node (node (lf 15503532199) (lf 810734798238023710) (lf 15503532199) (lf 15503532199)) (node (lf 123709085573321) (lf 14966636582) (lf 123709085573321) (lf 123709085573321)) (lf 68727329415253) (lf 1144021518340046878)) (node (node (lf 64325255864371) (lf 1080956277062320168) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728715) (lf 12616925204) (lf 1728715) (lf 1728715)) (lf 2089185) (lf 1144037459110920259))))))
set_option maxRecDepth 524288 in
private def p28281 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x279413080c903d204bc0cc80ff13ba16bc12b823c99ff0e8467f465d8d3219726c4c6e31b0f1cb43418d85847635360f68d4c9b0709b42d781050d1a1cb46984d818d1a1a5439686ed0caa1bac08f83e50889347e68f811e9a3b347439547838f0618044ef4d4f9a9e19526bfc5b90b6e11ca6b7c3a107791e0e46287830bf227b4098895d020227742d682551ade34aa1ddc3a1077535f615083d8877710a41dd4d7b990e081c6194d7987420eea1dbc28d076d35de04081149aeb13c42e54d7387420eda6b8c6ed0dd535b608181128f0720f421d89e30bf217f42ff89ed13d627a4209842f06e2111c37586ed0d2a1c4c6b187830bee149c6b2c55b1a4f12bc2d247839a4e25742fc89ed107a17f44f585ff13d20dc42178413088e1bac37686951ac610ec4f187810f06100420485b90b6e08bc09781810192169465f84a508e612fc1594d6384a609ba6a1c2ad07b134be32a872d1a571a341374d279a4e17e44f64d27907a10d42fe89eb0bfe27a42098371088e1bac376869504de09544ee49e393c6358c4ae49e7878a11124f1cd2b13de350c2d889ed080215f409a8131118a27a441e8d2f085e359438f87210dca349c2238cab13c60db44f38d1113c1358e69589ef1a86358c4ef89dd0b4e09540828d6d0d1a35be3968683047607b4131822a9adb358c13789de9a87350c4f387810b26161c1d08d2b13de1e0c131843b0bee08bc686854108e5350e69589ef0bf227b42ff89e9082615f46a14d6b8b0e164c6b4c5410a8a11ca6b3c5890b2a11ca6b2c5a70b8934b61cf8d2c9ac734ac30089ee9ac316b42e24d5f8b8a357638f87211ab71a3c1374d45886635126a7c72d0dc534c62198d309a8b1114371872d1a6319543958d309a6b10cc6a74d2f883610844f3858f13d934ae46289dd0afa34ac4ed8d2f13be095c69a89e7073e106c07b8d3d13d218244f68d1b1a6e1c9c1e186ed0da20eca69ac9dd04ae040c2d7857d0b1e27b42108d1b0e3a1cb43418caf03da08ac699826112b934ce2108d349a5f277446281030b5e10cc2be8d2f13ce163c4f684210266257412d8d329a5f27744628d2b13b616bc2be841b01ee351437687271a5e182c4f64d2f918a106c2e24d2b93ba23142d784330afa16442cb89ed13ce106469789df0c2e34ac4f44d45873e1b441d983db1a8934be2cb89e713ba16444f684190b2a040c2d78d2f0afa1e0412b8d1b0e3a1cb4341823b03da087401581709ab332ac1368d578dd61bb434a4d558e5a1caa693c1311a4e111a69ac2591a69354e12e822a9a5f34bc4f3858f0b2e093a6a8c5eb0e561cb4346826c9a9f104c68d8d370e3e0f0c39086e508893536130822a9a971c8438f4d49886a0954082811e9a8f1c8c36683b29a771b946554d2f9a7634bc6a2c61713d11b2e16086cb0e421a82697c8c508360e7c2be83db1a5e0ecc07b89db0b2227b46a1c9dd0b5a35062e28cc1195534be1ed8d2f13de231420d86cb0e421b9421984448d9b1c5c3664d3f842e08aa69ec41b1a730e7c69c4d3b849a16441244d3987b60ecc6658caa9a6f10cc2d48d1b0bd61c7c390872e9a6b10cc2d48d339a361c7c39086570e5e34c608f83d10bd534be69785d913d934be2de8601049934b61d986cd0e2e19340894d2b87b634a62e284451983330438f4d2786ce20f2692c57d0b89348e2c2858d08e5196e376865a9a431c843254d1f84da195468ec72d0d19346e2d485c49a33088c2d28d178056121c0b84d158caa344e396864882b3009c0ac4d1188520a341dc4d0f85ca32da686c4ab07b1342e235846f01de07da684c1a108e5341e03980a09a0b053403981b70345340e26f80730376068a054c07b08150296052800b0151340626a806b033933fe21183ba99fb131c2d24cfb865a197a27ec4d109f933e62a6851a99ef136428e462d8e3618b267ac54308e5187630e800699e7123428e429f84fe0c7c14f4cf188560eea677c31b0612102a33bc7190ced33b6202832899d719e438a866e99d301041ec4ce784fe0a7a37fc04307b11886033819d0cde188433c81ee8de3052437846298c521bfa333c7190ccd1bd60a48033092605ca30dc6670c361bdc25946698c4219a20cdc19b09a219cc22c86290de9066e268819a99cb136c26e840a8c570cb43154ce384fe00cc249829a8c8f09fc01984930539189607c86250c8d0cb638c866c864f0cb41f983268c631b843184ce18c5e1a6e38a869a99bf15dc0fb417b828605ea66ec1490066124c0b846618dfa13a638a8660804b11ec012815a80fb13a403e81a28de312442bb81f7001a05d2292c6210de21162290c52108ba149266dc72d0ca91a9638886a499b310dc66bc3a107b1335621b837905be0d02669c4391971334616183d8999f2e545c983d8999b13842a544e38a2a04bc084801a89c3138c270840a99971b94664c7210d95331e20d83b102221b3438b864c998b105408884431987192c660c7210dc932fe21d83d8827b04f445943cb87a20f2c2f54cbd88720aa416f8377068132ee21b837f19730aa41a24cb7855210dc1bf8340996b0b7c1914cb38af207da658c5eb0cb61bb439a4caf820608ea656c07b03451456083812e8a07140c28984728a0b141428a84729947154c2a88ca2995710bc1ed840f08890be6208836705f101d603880750815) (q (ReplayFast.packedGroup 6 0x29241ed8a4d084210bc22286e50e42192c6a38a2e94a329241358a4d148e19b41ed8421085e111437287210e3e130c2fe8a4f0b5229446d7c57d0b49351e2108d6c8cdb291c3368a4107ba1e043098a4b096204ec426836f1b861cb46a347978b061e5a6a3c13512de25742ff8a4e92bb25745174d318e4e1ae637686b894470e7c2108a228cdb292452083dd04d6293421087810cda292c258879506d61b9437387210e2e192c38f86a3145e040c2d681130b8a0eb41604d298202044a68cc1311baa21323c7c487099119b6524842f14820f741cf826b149a10843c7854d088a1b8c372872d0e421a0c36c864b0e3e093451781030b5a0fb408985c50b8e045407b857d0b02133c03482ed144213ec37c82210e3207b4336819d047d32b62d48a5188421712512c42f1a51288e2e280f71a8d1e664268a4b149a290c29080a509e202245e64797884236da3cac42f08891e3616f842506f20c8a35dc39f0b5210cc2f58d310e5e1cb439086c90e3a1b6c1d785c107da0a1417584ed05aa0c8c52146978e421c7c2e2457386a63712135c5f90ae61aec3c0869704d608cc304810314da1e5451385af04ae1644137868d0e5a1a0c11d81ed1a3109ae2b9826b0c1229b2135c6bb0ae61a5c30482570b5e040c1358d510d1a0f443968d1f0d0636144bb46978c1228e22b9c4150d76181c3c08a5104661e340818a23144a1a5c6d985730f321e5c5338cab0b4a1b9437584b90e421bb43258695022a09bc040825304aa08ac4be8131059e0b440f98daf0a060c9a2b9c42f0ae51a5e2178a2d0ae716bc12b857304de0f0c34b85eb0d321cda512c591144a28b41ed857294471aec3038a510f0208cc3c68415085e288c2b98a7114aa28b41b584b1088216446d986e50dd61b9c53387210dda1c5c32586950d4635b4137825512fa10f415f82c105422e961d68ba507b11e3651d8a3f143e16446d985a5146e32ac37586ed0d2a1e34137825912da10f4098884b05960b441b88b9907b1314e2da85b308e51e3651d8db3146e32ac37586ed0e261a542c885a5095e1e34518836b0ab6149c2978a35087209bc1298259045e25b40c180c9099204bc22e8cad03d1294635d86070f02372c6e98a5104e61a5437686eb1956314a6e9c415085e28ec13986950dda1bac6558447146e0d942c7842b076e28ca6e5c4150d7610bc30387811ba629445388dcb14a9374e20a842f147628c46e5cd95088136ee1fb84090bc932e638b86a298a733c45334a5184ae314a511c3db07be29446d98a2298a716bc2b983c31aa12e5e3778d6d0ca71a64329472b8a7e32e2310c72d08661cac2f545738206105421785af04ae111437186e50dd61cb439086ed0d061cac3258695047608f42f585ed1ada04546d8814701d615cc26a86208cf31c5433c46bb8bf2293c35d860914911aee51785af0866181c52581030f0210546e8896f087a374c4268371088e1b8c37586e70dde1cb437687170d321aec36c872b0e261a8c3208dd514822e5c62982531a2610f4201812f015636ea629c43d086617ac2f683c70a4e14bc1f68a4505aa03241548346972f10cc3c08b9718a62e641f683d905aa0aa4522852f05ae372c2ad85591486063c276832319ba30726eac37107be12c415f80d50ab60a8415180ab0a4e0f6452283ff068d374e6e8813112dd374620a85af1b9f040c12d8d459a8a37361e283c313dd372e1f8842d07b2290c15082d7066532e621e80c919710ec61cf83b09b930f6425184c89b8f3484347463d8d461c5c31e4dc585460afa6e1c69f0c720afc06a80d705420a8c0558089148a33545214d8d883e3632696c41b1a5928962c8858f1449370612c826e9b7f128c1ec4dbd850e0ae26ddc05b01aa21326dcc0f7022536de07b8d2c9b6b19ec311c0070dc2188a6d9c59b1b3136c6119826c9b5f214c0448a5c9b5b1b94390864b022936ae690863a8da31bb43684da98d3219026d3c72d0d75369601480a09b470fac1f181129b4308140894cf1874233c21dbc3a1076d367e1d08d108e1f1c443874d9d8466313a6cdc3a10b1e10ac1db4cf18b1e33c26ccc3a119e1365e0e8822e9b2b1bac376869504e5364e286842d0bc9347e21a8d1e9b23352c3474d8f84b627be21989ee9aa310cc6a84d8d811204426c5c2df0815345e203832a9a270b241ec4cb18ca21bb439349ef9962047a4aec5af12b927b668e826e93d70144022801a8d0b1c8434249e9873e0a1c1d749e78d321a5a4f2c7330d7f1c4435f42f985f227761f4811492bb096c0828d3088830f7c1b58440918b0e1c1a2483d879a0afa3c1c2a1057d1e063c088c50f0627bc21986170c2a182c4f489eb13da10542d481330272257441e810106e2111c371872d1a62096c4ee49e3820216a412d81131a2634c24f0c3df06da110a4efc0bf1979276e0f6822a8f03277c462878313de278c3c085a513c2257412c810113ca27b42d484211a6634c4396868d0c9209b4089820b13b6093468b822493cb1e0c4f7843304b2040430489e9082a09bc32ac68d0d2a1cb437686550dd6279c08f49e193c616944ef88c50f0627bc09a813113d220f420a89e50c3215b426189e106da2774126825704c2325a4f2c83d087a278c2d284af13be1e0c4f784330c0e27ac1b884470dc61bac39686ed0d061c4c2ad85270a5e) (ReplayFast.packedGroup 6 0xca26becd7d057d390620783db06be0a1c6f74e3f853a122c1944e3d825e37ce06080c5003536be1bd82df1be51e463c886071b5d38b670f85e4996b0dec65a4daf9b5e29326f8c4cf0d1536be5248791148e1e4c26285fd149e16a465586e5081e36bc34b4793877a237a3c8c8df0cda016409f804b00aa38f43c887931c8229247168a4114960dac52383db081e110c3718da70f221e4c52282a31be20ce40558e3e9c7b237c33687910f26016402a804b027e38f45228e41819238fe13084e2800f189c0034e3d9492292c52688df1c5a29041b58a4707b6103c22186e719721b946a582a3057e12bc6d78dca9c77033409f4e39898211ca71bcd230b4938d62498ce69c671afc3744e31879e0cd2717c34d1a7138b646f805f0cd938ae2978339066e0f3c37bc3e902391b6626c851e8a631bdc36c85308d970a1c20b86cb076138a629385e89c4f32e41604e2599720aea711c58f1ae53886132822a9c3f101419542918b260a446b94e1d84ca17da70dc0ab025d386617e8e178d6e193a70ac6bf0cb1384e2d485e89c2300b401483269c1f0c8c018829c9c1b0b842394e0b84c235d2704c1f30af5381e1f385e89c0b047c701c3eb0bd52f7e525884d14860da446f8a4b149a213452180a50a4202242788bde9c0315241a14dff8afa35e26fec2a9068137ee01682989bf3122428e4df780de029a6fac0bf068537ce29f83429997332c1d746cf8d6e1b3a6f8c52f0bf2293a6f7c3b1199237b637284429bd71b5c39a4de98b5217aa6f3c4c50b4937966d185c49bc713c42ac4de183e203c26efc48f0535377616f833e9bb70a8c19c4db787d20cd2311c253025d11663118458945f096c5174d8f884235826c0c17d03d535d60be822e9a8713c42ab4d418066124c0ba4d3985ae0cca663c4150afa163c6ba8a4c998b169414284af0571278e2c785a4918b231404949e182fa08a2182c30508150fb616a82df07da291435f852f0665231630f862e8e5b0aa416947218afa170238dc02d07711c6601f83d885270a4c6b9471784a6138a38ac4ed0b811c46214828d076e0c9c192848905c21472222c5bd0889066e0a2819a8e13106c6db47018826350237dc42113c51bce2178d808cab10bc32a44e3887a138a376c39f198d1b862178cc48dbf103c69c46dd8872231234cc42f13c1056623f8158889310f46a140258282009209ec1350279048621a8120851310bc22441ef828e07ba0cec145033909ee13d8288851709ec14541578282055a0adc14102b50cd6218833487670e7c1d943af873e0eba1dac39f0769111e21784468bd710cc2f54125886a049208ec4350239048e21a81228bdb10cc2f645e9886617a22f8c4330be10cee218833a867310c419c433388620cca19bc431066d05560a081548d131a6434446d78dda1b5a354c6ed0d51194637686508d4f1bb4353461f8e2a187a322c7150c891a0638a86808d571c6c355461d8e36187236ac71b0df51ade38886b68ceb1c4433a463f8e2218fa358c7170d6119ae38b866a8cff1c5c33f46d38e421b4a35ac7210d6919f6390867c8d171cb436a46838e5a1a0a313c68b0c4d1b6e34587088d8f1a2c363469d8d161a72357c6e10d5d1b1637086c485bb1c6416e46d98e321c0222cc6f308b10fb636e83ec8daf1b7c1f646d58db20fb2369c6db07d90f4e36b83d28d631b4c1e946a98daa0f4a16ec6a905b91abe35782dc8d571aac16e46ad8d5a0b72313c6b105b9001e31380068c3f187c00341798b5e04146c74143828605e2220c42f0881047e21a811e888710bc2214dd9802a07da1dbc429076d17be21985ee8e570e043954d01828a340266fc14f19bd1bc610c86f09967053c6594175829205d20b9c14902e50a5e13f8296853b09fc14e457b874a15ea078c3a701e105be0a4816e82e305240b8416d829205b21dcc3a107710a6613f8298853709fc14d434188720d02159c2810565068e0a681a2868710e41a1433f88720cfa1a2c43906890d1e21c83468bef10ec2fb41f7829e07da681c14d1a0501f60a6807c8a2b10f428a4dd7898616926eac261025f10f40974d1185560f6238fc2df06510ef61de866d07421e6438f8a448f3310e415483d88e3f0ef46e9866d074229241de826b149a10bc2108131109a0d6c22386e50e421c7c2228a4f0bfa34443cc44458bce16a430c85c5098636ba1dec66d074209ac2228a210b2e0ef466e86a3849a0892325c5a50c8312bc160444584d607e41288a4d149229041ef8421085e111437387170d461b94390871f0c9619b41d087910f0219044b7813f0202044c028816d0dd617142d48a4f087617f41ec8a4b1b870a841b58d1989620afa375c20b041a30aa320c3df085e111437786990c821b9c38b86a30dd61bb438986e50e421c7c21e81311a320f644268a4b05420db42fe82bf149e12bc528c5a91ba9257616583d88cdb09ac3368a51086e291c5268421026a25bc2ff8a4f0b52370c4ae872d0e3a2e946eacd250b492e962d182cf05962e946674dc394a209ac5268421026a25bc2ff8a4f13c628ba511c58314451e66135879894a309ac523866d149229446e18dd50afa0eb42d28dd3149604c442682cf05a20dc46344dd5949210bc1358a4d148e0f6c21084450dca1c8438f8dca9ba7016c09f4dcb884217142d68a2e9b87))) (q (q (ReplayFast.packedGroup 6 0x103c46b88cd11a2166c1dd4005800a2e3a3c3c40f12dd01ae21d843d1d4210ec21e806b12c2199e12d8a0c80d710ec21e8666800b01ac0028215037208aa333c25504ae25a20dcc1db045901ae0028247048601ac04083fd07f205240b2815d0362085403f81b907fa03c421d843d0f0e199c45588c711b2235c08282550b5e104c6a24787886e1e243c3466787fa03c421e86670ece1e1e00d81810459199e33382530455199e08084150372198e32a826e8cbf10ec424878b13d506e621d8437087a282c4b08a0d140e27d44648155884216b46e7400596f601ac121802103f206940aa86630c6206e43c3865f0cce10e41eb8437170a00143f182e705e60bd45cd8ccf059a03a41ca47e3886e10f471d8092800b00140328b6f03b2074474e8ba28f0f06940aa865f065a13443f141b9974201ac0ab806703f206940aa86630c62008412183d7086e10f40dc809305ce04fc028805b01d22e6c17886ed199d06e621b843d1c75055e5d081b9170901ae0d28787171e2d8c0e181b703f22e845c28e9708f613445b7815719f601ac0ce4e97887210f40378e969d4f0b441cd4e9781b23a5a752c0cd01453a7674e8b7e9d4700dc74e4ea193ea257c74fc25914053a7624f81428f0f1e1c5bd4b6d8a9a3a3a5b3c50708e51e1e3c381b103662d9a5b5c43913f20fe41f78b6b06523a723c3ce9f0f0e2d9a5b4c101082a04423c3ce9f02ba059c0b2814907fa0fe421b843d07de090c0df8215043604fc5b680f11af2016c02280dd01d20a7403f8b6b06522da400d82ef0f0d3a7e0de8b8e9d3b0d344fb4e8b8b2e3a2a520c3db14813a6e6d684469d3310dc21e813e9d2f00ec065415580420552749ce9317153a561038c369d272e7c0c78b7a9d23008c13d8ce101211f8e033819c8fc31f8c3f0801a9cf700a406c8e7a982b081c0fe8c1496470d945914b25869e0d545924b2386b20dac5914e8f89b2146a711c42b1c453a361678485005a0a72745c3bb1d033a046b746a387ba1a8a744c3df06a6110a743c3df05113a161e083cf0886353c08f4e3386b214bc74285e907860f342218e3306653a1639987350d7e35c419983c1088539261ef836b1c913a0e5e28c19035a317a740c5a51cff00b424282cf053537b607180e9064931fe38786e8989310ac2168ce697fb00340514bc398922ff45e181a917792ff60d58bfc98932f7461a81a7189128ce42588dd011228ca614cda90ddd309604480d682df12440b74c139826023c04388649827204c045890897fb06b46094bf99a4237b2029c07500a602825f4cbf917fa30a41058be897fb08241038bfc97f331fc5fc820d18490466043886a821f043c1f281189cfb10442214e7b80de028a17cc6e50d6a348420a82f89cf301cc0514e7780660ee273ac3e706650b96172801a9ce70d0c203812e80a700c41dc404780a6011c00d4e718b5e3922737c405064539b62c186de8ccb199413d4e6b820e03c2734c029014527764ee82fc9ccb13c47324e678112107c08a4e658b5a171a351c417050e1a8a36bc6d70e4d398e0d181d91cc316e42fb4e5f89ee171a287c50f0399397660c8c43034e2f1272dc1a918bd396624881749caf0f8c3ca4e559caa0d021d9c40f07651b2e1b086ca9cab078419f4e499c92110a729c287076139466b884429c9f040c21081149c9b0dc42234d29882a34a2725c103022932d62868cb49c9318843714d3b9a4234ea718c42d0a1a0c8a370c36701121b826f2c0c91979372e26182d2948f106c5238caa99e701e400d4bdf8a4a1ab2527c673033929362d48a229497137c6794a478dca34846944a41881e110a517c5831ac128860c0801a92df041412d85af1a89237e0178174909b05f40cb416382c6065a38ac12f0e23077c11746f781661bdc19b469d81660472332c69d0cc91bb6245829a8d9f0a1c07b86ec8d77040408f46a785660f62351c3af0d9e0c02336c5ad0d150fb6718811c877b0ef430483bd0c260ef409a896f11be04045268dcb149e16a452583ed08460e84210813b109a10dc2268bdf19b20a843518d250e4e1a9c328811501021c441dc8a41050a0a5438c836f057619b403046a399fe0ef21f6c3bd0c260fb2336c3bd11be04d44b78101078a0f0c4f782531ae90fb61de813512de237c0808a4d148e19b43518dcb149e292c09d884d00be015452083dd06de1e5c5108595053a113422583ec8d1308ec344872887db0ef446f813512de04045268a47145e16a452586a30afa0e7c210843502762f7c35d83d1079a047c1f686570646352c38a4dcb8bfe0ef2351ca4d077a237c3368a47026a25bc080805f14820f743cb8a210b4a06543514a519a52292666187948f2335c43ca43bd877a33c43c8479380de02821deca4d1492104c6e58a4107be1e543728d4b0f260ef426285fd14a2293a6e5c05f0f25331e154833e877b1e4467883bc948b34846a58de494870f9c17e43bd94962924526841311be0ef452084410dd21c3c3738cb90dca352c35a836b07be1e446e58a4309e2331c6bc8d6f0b4a0fcc14284af06020bdc15c855701120b5c1508527109a29141a380e1067d372e5258a49149a104c46f83bd148211043728d4b0f220eec2be8dca877b0ef45248a4b149a104c3c88d9f19fa290c1b28cc71c8f1c9c6b884469c8b0b5c3454e43880e) (ReplayFast.packedGroup 6 0x171a521c4f70116290c7824f0f99620452786c70f0e4938660448e191ccd3c2e27889509e1307440e44f07874a0f62782c41d1cbd16662cc858b08e53c0e1b08dbc9ccb09547324f01833208f217fcd3105fd3bfe27685c29dfb149c69c4efb880a3be613185f69def16a42d68abc9d9710747654ef59dea2adc12c8ae29deb095412d8b1a98fb00bc76a4c2b985631f41008bfe8d131a246b04ef387fe0d1a778c40307b138d60198e349ddf13d42ae4241828a051c1204eed82ba08926efccff1bbe2882775c4df03450c060a4814d03890bee17d83e10601300e60187249dd306640f6823e9dcf12340b94ee589be146a771c5750b750cd605983349dc31a0c11d4edf8b5a16a45734edd82fa078a76dc45f08d6146a336c4350cd93b6624681749daf13b40e54ed5892205ca769c2b1068d37d61c3853f1be93b4621c82a919ad3b3e063801a9d9b33046b04ecb8b5a397a764c16503993b1e2808472800b07ac00281e89d8b05744264ec389ee022c17e4ec1869a2c2275fc03d00c1332e1af82871996110a730c4891d1e398428d4ebd830635fa75dc1490439221e1af88869ce3096c7384e65883a35747324eb98b8e290e1f18a429d6f0abc66c4eb1889a316a74cc44d193d3a562268c869ceb041412a8ca89cc7068c22e81748137025c04d801a97a331a45e48c6b05e615a46364bb797a20eb45db4e53829e052c1164e51874a07dc1164e3998b2318c1d68bf6992b301464a83ad193138c612c825712fd37f6342823a9bdf0e7c20b86d28cdb04143364de384c635d26e7c0bf070637f2609c4171ca528ce6098a329b971074732407980f2398a365c3dd0d95353e2c187009a7f09746ba418582960612592c359164934ce1058e948d5f09f435742dd84fa0b72356c27d0d59189e13e86268d5709f43554159820234ca0a0c14102b134061ed840f1bdd33ee0f6823f0332072c10a81c8999f14bc73a85ec948f03dc5234b878b5209646a2465b84761a1c342865b0e5e2e1a654cd2f02410b961a2834305620b92644c44106d61ba4601c70f0ab92fc61a982a306652ece66d84350b5a352408283c90d152e9e01f82c50565288e3cb83eb14452e8e2d78e3297433224654820918692e6e02c84c8972b39443934b91884635ca5c5cbe9180607ec5f84b87820a2e1612d8b7f8bd61f7e1e8811e8d470d8c35147db88762daa3ecc34916e22dec3ec834d06be1f6a3ecc7df06a61f625bdc27f050638c25b8c27f0502372a5b7c40f1b5a29025b5c3a305020f625b1c3691bc51cb61c0872c9443108c1dc45cb897638e22e1c5c307c6172a4fbc4f30ab11f9e0db85a48fc7111c6a78120853f00c4245829e8fc305f411647678922121c2d24755859e0c9233cc4eb08e5197e24885a488a3121c11cc02f02e100960128269086e10f40df4025804a2dbc1348450804b2e3c0128269000619e4126402584d210dc21e80250373016409f4157898a1862012c00304d202ac0128b8f036e10dc21e81b9027e373c06680e900a2055a0dccb8f04d2000c303824c82af09a421d84370c32168c2ee8156836f121c0db415787fa37841fc83ef0652094c001843702ae088c3b8814f03da1e040dc88c713ee27f40478b6a837310f40dc87e3115506e61fe83f9020606e403f819904721a146ad41b9886e10f400d865f0f1237443b341b7832a01ae0158170804b09a41fc8437087a0fbc5c88b8f0eaa1f842ee813f1b6608bc115817d042a01ac74980e91d1a0ca40db80250372096412b89928fc32e3c134800304991d5669f8b8e8cf317642d244e985ae16a4719447d8132006a228c0dd1d3106fe071813e830b11a40c2801a82f700f401d81e6800b067c5104003971e0014121800302f6094c1fc843b086e10f41f7813f0456085410b8e931af23a3407480e31bda06dc0dc8ab11346096c58141b997360bc45b141b787ae333a0bdc25308720fe421b843d07de08ac10a82171d2635e47468025027e03a402d8ded04b2095c4cc8995132e26444c98353050e2eca012c3ef07f23a6407480e31bda0fbc6bc843b174e2dc45ca8b9b16c60eb41788b3a804319a40bd4003972200140d281f9037200845bd8b63038606dc5d08b8508f600943b881db03ba089c5b78ba300062e1a012c02116c606dc5c281c3174206e45bd81a503f21d540ed81dd16de2e8c5b88d010cde13a401240038ae2340433784e90cf2056c00181ee82af089c1114021837206fc23e875503b6077411381a503f22dec5c3815716de2e8c0108d0116e219bc07584e90cf2056c22881ee88fb06e400281f9034a1dc40ed81cf03ba2dec5c28b6f1746008423e8d0119f6056a3b8cb8b16f606245bf41bf810206e421d8243048e00141fc843707de13b40e4814d0342073c75887550afa18642b684c3097a35e41948297037e0bcc17a8bb28eab08b410b8ba6837f3ac41fd843b086e10f42be8e090c3212d425e84730fce1dc43d487551ba21f920dcc3fd07f20fbc0a48165036206fc10a821b037a08b40dc80f11af2060403f801b04fe0cac5d08b71174e2d8c5ca83ad05ea1f8275ac67703dd3ace268819c9d632dec5cf818b16fd3abe2448ead89021692755c17f032d3aa61ef8aee9d43104c4b74e9d887610dc2ea86189b9f10dc21e8045027d1f8e21b843b11a623644b784130822)) (q (ReplayFast.packedGroup 6 0x3f5c0f68f1704760f0c342872f0bd51d0e2be8cac818b17f444d88951132227420988690b5a098c6c2884f1fa61b943778d4b13ce372c4459013106603144218858818b1d143a18263018a08ac11785410a8a07cc0f8818103a640142395013820a09547eb40c584c617dc7fc822b045e03140f8818303a240146bf4fd3888e11047c98365110a15241bb888a9b0b225444c84131f7a1c9c3948d7113ce3f4c13782551065225644a8d84a023363c0f6857d0445225644a85ff113d403e0ae85cb032d225644a88330c422072806c1011e69402e080881c9fef0de47be4895912a21a26c2c609113922562ff889f04ae361439788950c26226a6c2c5ff113e095c2d78685103a040c6c248958b5e17b4293852f112a0984064844d1ce53f4e2238f9306923fda421cfb310851a262d686889087378c4214e039fa61b8a379c68d0de619546aa83c31c051c4e1ef836b0aba1c4c6b88f62949f293c5c286e2a0130e9c1ff812f06460ca40188df2a00f09647d48d2a8a1314242394e2587be0a8c7124ddf88461c6c6ef500582ce145c0e490038132400604f801a9cfb0d3473e85f10dc519e61d183a507fe100433c4fff9b9a17da7fec485053919de33b81ee8cc31444193415b8cc2056a7fdc00f00160182640c1b5036d30de6408bed186e08146134c8199022fec1018c0a990308341008c8081f303ac07c41ef8ae207ba7fcc5f7081204ba7fbc2670a923fd60648e7289fb06a427e4ff38a5e3f4a7f8c40f0822105449a4fef883e108459f4fed9a423fae37284468fc704043f14fe99852034a692cd2519fd3f9e77381cb02d93f966618d469fc71c9c6b88a409fc300ac7efc48702e52fe620e808917f2393a7eec35b1f7d3f6e1e283cf057d3f6627381a29faf1b8c3418fd593b608ea310c5a904b20404697826f07a218827e9cda71aaa0cda7a9c71d1ea6363a7e8ccab1982363a2cec3b90b39381e032809297d72fac1028c2e8d4f343435343ed9b4e336c1f649e588220d9c22343c18e161c4c6d38d71088e0a241f083c1066517c621884111c890ce61d083a50b390cde19c8337079a381a19dc53f06f9048e0918121079e0f441f483eb067627942f84fcf819a3e14578836f162d3f3607b8bb89f9704046974d959b2a393269bc3c31a6d3f2620a87949f8f041412a81209edb031c7b6478389621e0a0f0ccbd06ee077c0f0822e9f8b3a341954fc39afe3c826e6c4bf097235fa527c1050b5e373414446278c4e293a7e0cabd0a5e2ae27dfc413088d0cd61ad8db70dc60cd27dec4131ee50a4e2c9829287670f6c1d943af87b60eba609c3dd1825014e1d08052970f104c5c346cf87ba1b3a7ddc4131d9a3c5a7dcc2190aee1672714c2a1079a38a41a34fb188263dd25c2c1051aaa336c2d78b849c2b09642978fa8866b02cc1ad8fb105120f941f083c10242385419a48478466211a7c9c44719563e4a37bc0b306b63ec422382530dc617dc66d8da70a4e1bda795cf2b0ddd3ede746802d053a123c2d24fb586da3a1a7d9c23304e53ec61ad84471b6e1b8a7d7c5a51f5b15b42b483269f57151c1a346978d2e1a3a310c6210d193ea666d8d550bda17bc1f587de9caf12442ce46f384b21a3434a86f31aaa35c472b83ca9f4f12c46444fa583963b9c0e24fa38b063c927d0c0cf088d3e7e72c829302e93e76141827f06553e6e2d485c69f3315241be4f978bde0f346674f6d85be3b4a5b4cf6d16d22bca7b6c36b1ed936de6d38cdb0166048c09083cf1b6d355e1b88d569f2b098c1188f209aaf355c144451f891a057428f4f9386b222527c8c2e300fd3e3e20985c69f1b0dc41444f8b90e60d6c5764f859f0a21cc1b88af29f130cac19382df07353e1e1b6835310ed3e161b6836b10f93e0e2098d1a9f031c640304ebb829e3aea7bfc87f1b6621e21bec0bf06fa3df616f83429ef714642f24f798b5a3dde2098f171eeb33042e343af881e0eba7b9c5ad1ee313cc2e34d8b8872362a7b7c295077138ae0598e2a9d9f030c7674cf583c607a40c18cf48def3dbc1ad86f69edf0f3c19c437785be0ddc6634f6980f20792744cd9f11110fb605983ec8dbb02fc36e4e2586a638947444b6986d63da2524c41514922da27b6c35915d9294620a8a509d830d947604f6b86d60d945754f6986a62c227b3c48b19cd3d9622f81f69ec70dac1444e9f84aa3a7a7b0c2a31d0e1b8c6d38e2e9ebf1e4434a4f5d84aa096448a4f2d885a027428c8f2c9eb7140c2f24231829e052c1184f5998fe156a7abc65504d93d5612a825915853d4e2be8cfe88b303d422c4f5199b635227a7c0ab19791a9635286e89e9b14440e6434b85460d2c15d4f4b81560d027a4c3551b893d1e21084f71e6a3d1665885c69e8715f46b74f4188ca147279fc03b00353cf61378dc7022938fe71f83249e77044c79ccdc704dd3cde1f081149e6b107c04781149e6707b411d4f31820a196a797c391064d3b8634681ed1dc1189607586249e5b0b7c1be83289e57279c13746258c4a19ea794c08702293c9e12a8d5e9e4b13cc2e14d2f9a5e047a791c4f1084202241b481151d73193c32986b70e523ae2790cd691df13c7e37a83269e3b10646b04a9d8a922a726afc5ad1abd3c6e0598ca89e33355c78b4e259c4a1b9a78bc4130f293c5629e8ef89e27152477c4f1185da) (ReplayFast.packedGroup 6 0x10c43be879f083a19623bec5af05ae041421884170cb11dee3b487e50ed2410c3ba875708e20e8c00c82810ef61fdc65f8b6b1002009470a81f70f421a343f08fb30f111dee82187750ed21d7c134813f04fe0a0c1d1828107222dec3fc8421197e2dac40083ef064a020472d47758ed2386c3bc47698eae410c3b4827f07460a043c5877d1c461dd465586e31aaa181c3bd87a3197e1dfa3d1c2570fd11e2e82187690f461f6c3c547a384aa1d5c8218769149e25bc1ac87d9081e1fb23c5c25508e200643df8b6b004a07dc3d187e10f1608cc6ac47698b5a104c3ed876904aa04146a286550fba09b41e28f170dc61b945b586831a96009411d8d6103fe1e8a3b4c7db0b5a09fc3bf82571a6a15f45b583ef004a35cc3b48d4f0ee91f7612a90188fb31d5c1a983490fb22dc43ee47ed84fe1fcc71188028cb3095c1e586590da51fa62d7852f0bd91efe13f87f51c4620223cfc27f0f3d1eae1308fd68f3f1fe471187f08ee715f478e4757a0821d5c3d587bf04fe0e8c1408cbf16d6410c3f780250ee61e7c7c98a470fda388c3f44b8b97d22e2c0fe8201185d1fae0ca8fe08f571eac82187730fd61fb48208ea10fb61fba3f5d0430ee61d5c3d590450fd2106c2fd86170fde25bc3f550478b2e35ba822c7ab0c2e1fac13f8e230fda18043f78ea10ee6410e21e8b6a8f2f0f743cb50418fd6386e21b8b6a8ae710041fd83d88a6f0fbc1f88dbe8a6b0f7c2b940d1822a034407f8e1a88a714d42298536a07f39dc7ef503d885635ca81dce1100c140e6047808711253f8e0478b6e9d8f142c7634fb989223ee2517c4131fc628ba81ac37113dd0a9615182a517bd40c63248e66a04f1b946908e4ea04b3c5c1e18de89c07068c0f44d2b9b7e1692661c42d1b1531561ac852f1c0529ce2938a6f81563fda535c13b101d2996304885094b703246d745b3831231522c5c58b0b6528f62d78f3092f716bc4f648ed880e0c8a428d02512f610f46958a6b11da40d44288a5b077a32ac37789e71b5229941178183049a28f453985fd14de0dc45c680d518b60f640558c9f0a923fe251ed02b14792996812826112f5296e812813312f528ae30083bc91db34ac535903510a229944768a3d020628ac52d8a53a04e2792515ca2b1b3e294a52fc08913ca330c0874a2ba06a21446958a6b1f6a28ac3c09025206128ae6958a6b206a21443738cb906da0f7c1d08a5f0dde279c2588a6f1d1628ac30a8fb3077940966958a6b206a23b420a811b027e1804539896f1479297e15f8dc50542409452f503582720ef4098897b1a5640d4535503784a2313a81aca3d11da40ce0828255082a198a818ce0b12f534ae695813b10a140be1ae902e9a57033430b83bd0bfe184c5399033206234aa819c257147940c630b83bd14de2144819897b089a40c2819cb85147940c651e826f0b5e1a344f68f970a4e297c1308ff49f2f35546d3852f06ba3e5a817c259024714bc19b80b3024540b630b83bc910b13c41b4888493db27b42f6502b84ae09ba36bc6d70b8d40a673b8e589a2b052c0a48196823f04046948d15023d409e6618e66996b10b465a502588720f62811c38d0651407e0808796893310a480f4143893200dc0a14f37926a022c0624639834a0292069c0b30202021c06986390c760fb46908f368d4f060435350219be6138a318c63101253ea666e8d6e9d3709647d449ef882a040c39bc0871d3519661e483c713dd0cde32e87370cb21afc059852f066d17be7fb85270bdd0f2e39786570b5e0f2c6a44fd782063f5a80fc0331ae5407612c901b970a34aa80cc1051a5d405e2d785ec9d870b5c7614e039c062902614cc2901a93c6678c826ea02b0404697826f07a21a343478d551a42368c2f545b38b663822809c4211cbd362620a80871b11402e20a8d6c9a6334c42e34f059e6a0fac7824fe98a4e39ca7e9c59707753e4e0808b869ee332c46564f5f99b61aea7a8c6491a42355437285eb07861e527a0c41b1aed396e0808259022a192466d8d550d760f446f44e2d9e1e346a6dcc5971af136267f484469b0b02ac6b1812e98d30a1c6344d398afa3e0a68fcd610e3a1c9c66d8d711a920f1478b4ce1885a1464716461b859613220a1c61b0285146e240851a994f099c0648ff882af055c2d247d78fb61f5a652c07d09be02a40d142f7874a07da15cc2f70a9e0ae204acce10129328e0d58c109943116c7a04c9f859200fc1594c8b829605340f34bff84b204042d48d5107a2347a4eec9dd194632742a78c9e93bb32846528555194d227e60c8e5b18851bae3758bfe913b34cc375c6eb1915226e117804500b61a9a44cc1010f2e222c44ac3c51ea21922445c41b1b71221621080891f361c9c32886b913b921e6297835d0b522d8c3858da71aaa34e4434c3cd0bd121662108f70909f0d9422348438332072a419c4ed19f5031643480c510f2180444f825d045607b432d81331065196e2d7810504b6196a40ec5ad195d0316062881d0bf2227a40ec81d04ae21a240ec86910861b8c40e85af170a040c6c488329087210c06288951132111c3ca83df110a181c44d8f9306ca07844454843912a226420a881c8f233d7c137474587861e42062c895018a227c44e88990e8a20cc8058b868e8b2274062889f0b52225444c881d04c221a412b81030456)))) (q (q (q (ReplayFast.packedGroup 6 0x115c2d88269049616e4204840108762dac24e8cbf0bfe08bc1158131025e34346598473002a003424d862d0b26124424185fd0be6378c02084050b4e10041fa80610f320b243fa81d113ba028c5e181c714c6353c534462d8b4a1fac37545338d2e09ca27cc4210b4e0fd46a58dff0b89115e22b8269093b1014200843b04c617fc09f80e901ba380444d447f9b3a259a22bc2690b62092c23f8265081238846f185bf002604bc06081310462115c24e822e893f36fc159449d996600342db84150b7216c420283f503060744239849b093a12447f386f51ae6020405183230692111c3728d21022a043c08180f715b512760e3889f10a1126e24684890dd511fe2d882690496378c2ff8d9d143111ee341868c88af098c11785b104d2092c0be8d9d11ad1156626823718850bde1d382f688a732b439489e702fa358c117444f86f20b7c707871e86e70dcc22785ff0c2629942de8269089a093462d845314e20d741b78a6114aa07841b48a5c88a7188480e88dc889f0dcc53285bd086e09a4309813512f211341268c5b171a0d741b783d912e60aa44b843d389e2300c6e5437386e604ec09a882686eb1f7c6f4437394ca17fc09d8a6b0c42214a197c44d06de316a16ec5af04ae0a2e1368d510e8a1a520adc47b02b613ea095c12b01c204fa13ac1d30313075c11740ed84a608ba05cc4d90912175428e4091975e0eb45d640398afa349a01bc02d1ecd00d62c885a4804300a41d183a700de3cfa000c56d0ad206940008bcd004231b473f81b71d06308413a866500fa0ca42ef824c8043158c2b4856d16f600045f28c7118f60cbc5e680cf00ca153412981a5050a008c1788fad036e3a0c61082750cca11fc0e78c4100fa00dc1a180b715f218d431b86690d361b1c751828b06ea06246ac40018ada06940008bcb035a06dc60e40018ad22dec0d28001176a06b40db8be08003158c2a681a500022f3c0d681b7184500060d2802100022efc0e78b7080030cbc26684af04a606940d581ad05e6019406780010c6a18cc31b849f0daa1aac36386db0e5e1cc41ba83730cba14cc2298cb9085e113c22a8457093a126c27c84130b5200e435886d3006a03b430f8023057900e65be81cf17010006067806505e60cbc05b80b9000200e401a870505ba1c0c383862d0d8a02441ba865d1f923d7c37142dd886a0bcc266853308a6113c24d83d30cba1b0436182dd0c5a1b5404884f9084204046f485a91bd519761ba83df06e50f4e21a83d30d52197439a8e048e0b06dc5bb449f899a18cc31b86d50db614cc229844f093637a427c4021899a0cbc01b849f0a6600843824b7b83aa06945bd8bcd0cca06dc6104b7b834a2dec33281ab036e30425bdc1a516e32f040d481b717752c9e62f8bc50356310a527c36d06e22c9a4f4c3dd13d1292e0808ca884e309c468e85ec85df2f5c1778bd88dd71bac6998bed0412302a462caf5050e2c4a177c2ef17a920261bc813e900718642d185e48ff32edc5e447f79f620a223fac2ab058a327c19146f384b21bca3f9c36717f1050612a8a4e804f009c0a046fd883a1bf23f8c4211f3513f623d84fc8407104410147ef874e39423f6c1b514951f9620a8fee852710a414944458c2a1112002cc8b00091f8e1ae8e2a8fbb10a47cf47d9813a3d3220fc3df1ec50f9e20f87d907d20f9c7a28e668fb3107c04482fd1c321adc1f587250b8d1f5e61486988f7f040479447bb9a5e09bc1e28d568f6b041420986628f6714143d8c183045d1ea601487928ccb06b40d38c44828311fc33281408f4303bc66f479f9a1613822d9c4291edd062e2d9818b182e063460f45b3981e30ec0c78c3e8317062c2d9478b86b627ba37ec3511d8519de15a82b28c8b10543f146439b96024a2dfc549194d134628883910cc23a342b7432d80ca02d446240f98b7e1b9469086e30d06040c6b68e4f1cce007c0418087065a134411f80f901d619dc321432d89f61be437e832d0c8a067407c823e8f1315242fb477f8c92222a088c41b010a03d4088477d895e14d23b6c2191ae51d5e7868f9a8027386c009412386ba048a090c10102410cde690888a84ff0d7419b401384fe004c3d8427fa08609fc00987a90f121f6c00987b30eae1db4009877d069a104422386e30f4e38543dd477d8efa004c3dd477d8eae004c274860b0f691db6009876c89d31044274427f8eae004c3be87410f121ecc1ad827f0dc6369c66d87db0f7638ac3bf427f84fe29043d78e231f7e1ed23c4c0130e9e18543d385fd0c0e1eec3da8f930eff410c3b6477d96d60fbc13f82831bd91dee2588dc48eeb10a41dc476f8842351c32987291ac11da62d782570a5e27b215cc35914821b9c65c86e50d6a103c1ef82a305ae0a1c15c8f608cc30e4404e86608c5709947fc447183be04ba236c0871b5911a6040883284070f6c66540198b2e0eda00bcb8b17d207fc1018bea802718ac70d8013208604fa009c6150c560974236847107460064140801708d2004c65f8b6b208608ac2a580cb03ee000c701462b9c3618ac09c87c704fe1da43e88e230f86103c821876f12de1f5a3b4c7c70ea604c43b781550fad19662be8d608c57386c32c40938b5a10847278d470b8e007c03380930c563aca32cd0430eea1da43ab83a305021dec32c8cbf100119662d782d7020a) (ReplayFast.packedGroup 6 0x4bc3b381d1038d2eee55a8ad9020209643dd4bb7976e04c44cb4bb7882a2ed612c86f304dd2ebe5d7860115b92ebe5d78133132d2ebe56c8415027203141b884470dde36a43738cb90dc635546d38cdb0fc62b3c16f8ad906e209740f0822f157e05f41ef89fb0962182c06a82bf15b602ac2d48e28975b3cac7264b978bfa11a456e8bad082a2ebc4cb8131018a2e5c22386e51a421bbc4f38623146e14441308607045e2b6c0c08bb4972f0db41ad8b97157d2ed63d787ad1f7e1b943778d4b13ce36a4656857d0b4a15b470886c0975f2eb47c9860715b52eb630a8ab4972f1cac5674b9589622afa5c5c2650456126c2fb85270ab612bc2d28cdf0a2a02ac06a4b4786e20d6c5a349b18882111c4d8835913be2702284c4ff0a112e0604f8ec896f7027428b81c8966b352c59a4b778cc21bd43ec4b3b868e004a39bc3710e6d2ce66908d4b022a171c59bc0811dad2cd668d857d0c592bee28381a103952b1e3728fc895333ca41f58858936f0c4c0e64935819207a20cdc19b18851eae043810e88d32a6457d846916761eac59b860716ed1eae54c8afb171626dc09880c516f62cd449a846916762b1c7f882570b5e1eac7264a99953204cc4db4a9996f62cd42348b3b158e374449a4a578dde36a4363446988d226dc5c08a5688d311a452bc60115f511a649a84690bfa2cda234c5f916722dec59a841308d23654508c131018911a656382650bf22ce45088a99026203141158b7b166a040c2d68413206a393452b86e30dca1a0c6908d4b1c9e11a42e34a11846628425bdcb7b0c2e2bea5c5c93516f62cd45c08b3b1ba22b1a5c0cb810bf22ce25c0cac716f62cd45bec2550f6928466f18a1096ef2ddc59c4b7b958e2dec12a8135136d2dee137868d0d1e1a0c6908d4b126a007c3048b38803f040c40e84211b1e351c7278da1003d2dde563825716ee1ac459a4b77826a40744db4b71805e3f7a538c35f1d0d27a617982ee817b02f41c382610a7e39ca20bc41713d129ae6278bf703fa313250fca27145a236c50f8dd112d529960a98c1694c70d8414382fa94c310ac6a090292079237e46f8a291ec929568148d72834f069c0d4c1a9035a328a0d4cbbb03522f02522cd0d1b7e062a100ca4514aa2fd41008c4a94ab081c0fd8bf2948b305c60a8be69453005400680a093bb04544b9cb850c9125c622e845f1bb2068a0b6c02b02d91f7e0cf81c88f3b0dc42ae479b802a2ff23a2c42d1ef51976006865c8e6b0dc45ca4731990630c41038c048e2f040c3444707885235ca382c38d0a320c9a381c519085a3e2236dc4131b960d94723409385da024a36ac36909e217d2363c08701ad1b161b28d428c471054794826f1b1203fc31145ab8b5637c42e346c380ae013436046238156188a360c0d504de02ac38b45c1875a17020d3cc21188a069c5e646b184de1a3434a86ab9aaa35c481246a988420da404484f10bea399a34dc415172e32aa34bc10504aa3d5a334c2611c7919962108a448cbb086476a4625885a0ca22bdc1f50af517d61f483eb1a620bf22e4c1031e4513e608186bb023e195c0fe8dfc899b040c2108f0f1b1d127632483c51ebd126e30080418bfa17d42ff85c90b62092c24d84cd09f2040c2108041080210ec7298b6b197e12741178131095618b46bf857d0b2635843938d710ca2222c5888b0f1c9a03122e4c5ff0c4913be27785810b9118960208625151d18de7de86428c4b010426684f9093616c4125879b0f3a040c21085a7080232fc2fa85fd093a08ac1178a91026207b425588571afe0dc44f785311f7e0ef454486e30dca145c3418d21047e04540cc8081039515c62788b168a63108473384f101123ae227cc0410c0213e42fe8ab889f313e4020860114e913e624d84cd008214c43008421080a17cc2ff8ab7148e2ad427c86e508823efc557834906b2331c55945318c0214c402085ff156d14c6266849b084201042db85b90b4e100421d86010f4a1e9c4c7813110c20dc422386e51a9617142e3857d0b0613c455a8ab1052634ac23944d39eea110a24dc6010082134c47987530ea217cc2fa85fd124208ac2d8824b0b6e16e4200843b196612741178cbf00220034686813100c20b2c23982c909362772269c0410ea624143a884cd0b6e16e42fe85cb124216942be85ff123e104c6b087271ae2110402f8916899b16c426680410c02248a266c4d30266134c26680410b6e16e42d8840108762aec3e787d1020617d4098813510fe2c6420a85fd163a0dc422386e51a42222c7338b1316020a4c2398d0d045d14b624284831ae5134e300849c899b16c40208601152512ce00680608523105434c4147828e040c209842f1a421a146a586d31e52399c11e85c50b8e09f4269806d033a15c423c866f0ce219cc29286af0c5214b427d40eb8aa235742e3401f81d6007c31281ee808312cc12980410b6209a412585b70b72102420083f50876394c5b58cbf045608bc24e8cb31a1a04c4097800d08e617cc2fe84cd1b9a0b2414885a51f7212240e889dd113e071c51444cd880232fc0218de300c112ce2fa85b104d2092c62b445788ea133429884b2808316c4134824b008217d460284571932082c64144578b6e16e4200843b1906081c6188149092208bc5b58d0d08e5028e4868255117501062db82530462)) (q (ReplayFast.packedGroup 6 0x276c11f47b58c022d623d7cb8520611e2e0808103132d0f9e278836907cd1d6e6a58d211e09011e76e89e1033e07c4023475982063cd201ac617006903e62d48270806b03e4173803515ad1c162a98c5c8d87192438e8685003d183e20086a681f3185c07c45b7821e13e66d580d689a7097462b4271884221646588f2881f30b9c01a860116a616bc09989c704b6097411581ed1e61028e0cc8ed680f3104c2d684d2806b11a4361801d01f2247403c80a3117600d42fc87b5129901e60988079129603e448e80c504e222ec05181050f7509c601a826500f2252c1b8843b0eb21d6c2fc822b045e25342098fbf0dca1bbc3748d4b1b521c3c6b08f73171616fc2be88e703e607c42d28bd90802373435340f98c0200d603c80f909f205ac4a7891d04ae16bc4a58131018a0dc470588d10b6e24a40f0893f0a5e0f04138855b046612bc01a88fa8b6f0dc41ef8fb509621b8c3738d55197220f42f544f9826603e64a788bb04b603e480d891c82f32e143718f8d078a0f0c0bc40f98c1603e203cc5fd00f224744a782570c0e1ac44a6407980f211e609988ba80f301e430780f99d42253203cc603129d00763618469178613e400e85b70e0a01e41268131018a099411785bf03062d1c5c68c5b193e32fa03cc5b70e0a04c4062807904ca08c421e841516d608ac1178de30b7e2d1c22386ef0dd2279c6d4870f01f22e2c06a81f303e236142048bd881f31bbc4f386e51a962d5450a85ad0b8e363c23c8273046603e223dc47b04751c160b585b78bf201e42db81311c160314081841504d640d40438b5704ae3cf22dbc41502620314130843d1ca62dac705822f03062efc2db8b57142e2a8c1198d948b6f095c16e8bad154101e62db8079077a2c4481a8a108b6f2c4420a843f162616b40b58131018a2ea43728d211a96393c2e38d8f010213b42be85a51d1a16fc5db416b887e186203cc5f91622105458a80790dca1bbc6908da9026203141b882610262031428c842d0f861f04081822f0302045404080d5015604bc271815b880e00b41954079882a11045d48aef1362031200ec4f917861b0c234854d0f5e181c126870504ca08c478a8a5b0a7a10242db849b002618ac6f081f900f219a4117801d030614246bf8c6118be310c0b584d5113e056c60c47058c0e1c1452d8261026203145a48a670f162d2a3d7c4f908d214443d7826504623c5452d853d0812126c009862b1bc219a4117809f02ca3c223d7c6c3151a11a427c8131018a2f0c2a684150c0e1ebc52d826117ce2d245ac8b4b1fba1b946a585c71b1e11e407c4b49882a095c33d844706b61ac45a44be784c207e41258be51c16367450b4be584ae315a5ebc35b088d2a3623486c309f22f0c2fe8131018a14440818415162a16bc3038b1317ae34843428d4b1c9e007c68d808104a62f845468cfb04552f866908d470d0a07e4102824b0f592f5e372844706b6296c5824bd5813e05942874bb79d4e0c9a5d4c4151c9926c628c809d1e5a0e343128b0505aa2e8a404c0871e791c161de813114b603143c58b0489f32f0c3618103082a11a45ea8bd709f21c145e589c912ea272c81a85ad10b203145db87268e0b10545898b11077a16b442c90350e4e03146b8844100b62bba27cc4690d862f0c5eb84f917aa1c1421d8e5316d62ea44e489cb1362094c115822f02fa258c404824b1b3a26124d8c415159e39344d880c4975311a43618bc317ae40cc27c4aa1954208cc50a44f997aa2c4458989a70f861f04382843b09f22ea4129822b045e20260f881f303062f641fa8401080a16e46bf8d670a2e169425f84850d4e0c8c7cc880897b306042fb8f9503a640125d4c415159e111c220837115de016c06244f9962616b45888103082a126c1258a8d09f2094c2fb822f0a92074c5828b3906b23faa27cc5ad082a2b3c3ca844708820f141ac8aef09f22c145d4879897af11a43618bc30bf21c125eac5fd0e092f3e1fa840506492f2e12a86628e0b10543828bcb17aa40cc4e489cd12ea095c81a826f018a2edc34a4bcb97aa181c5e58b7d139a2f3612b86b08e0b10fc5e6813f087e1864729809d085a14647ce8bcf071a1c1431283ff07f20b846888cd11c6d2f3e0748fb7064d2f365e68bce97ab269c6e88b14979f10fc09f4bcd80b63edc3304bcb96b237444e54bc38c021b0c30a860b027203140998bcb0f5e040c20a89cb13920dc481a8447178625d25e5c7af020610546e88b5716b20dc481a844714ce2f0e37186e50d0634846a58e4f003e171c2e2808104a613b42be822b0b4a09e467d8bc18fd607325dbcd7113612e6e02d8b9a8cf716bc12b8fd68c6318c433d47ad82061eb411f4baf82063ca25cbcf3304412b3e37186e50d06348455fcd4b003d28de05584e28f5f16bc2d68b588f5b066459c477d86b6110a361c90d08d22e5c56c8baf146e2b745db826315b22ad46f189fb082a031472686ef13ce3ecc53e822b1b521b9c65c83710f5e1eb421f8bbb132e16fc5678bc10f5e1eb410b86c30b4a1df455f4bc198b61b0c1cd4bbb887e046c09f4bb784c63e6456783590876226c0748b98946f2b6455a8415087e2edc06283711c9a1b943778d2113ce2eec4cb8623146e09842f38ab50f5e1eb4705822f13f6060c7d98a7d0c322efe2168519048e16442f2840918a6) (ReplayFast.packedGroup 6 0x3ac05688a6815f13b438440ad900a201c081841b073e04d44eb843504aa292c7e5893f04de02bc05980ad01f60224042868d0d1e187c5d98d4b0b561ab2075cae7026a3072069c0d3181e307c172841b073e0904147810301d6040c20d83a9026a276412a8f3d1e3632a40408089169a02ac5a2837905be32dc212844f9f6e0c92147c2e5183e303c069824108362ba409a899d205e2b4c12c810104de32a46978f3d0d1a02ac1e880891aaa17bc5654241915221bc12b8135203620e2075c43304ae16bc4bd8f3d04de2024294852f0112020c34686830d16189c11e40d3981e307c069844f0482188409a828f01d625fa147c2410c4216a420d858317f214cc1298233045e05f44af40eb910a09043108e53086e2dac09a89930b52106c147825304de27b434985270a5e03ac31f899514de0352147c269051e09344b684f3010e18ec62f8bc506de0d7418687a9132232dc4ca428f884a08bc115818102fa060c0f98b670b6e0e2414745b7889a40ea120c8850b5210cc20d839f0206095c4bd8d5f1e7a09bc294852b0a5e15fc2c080830d1a1a0c345824104fa2f7a147c28f013e20f2227c0d3181e307c22782571821113e09a86211055034e6178c0f183e0b9409a844f01a61aa42db8a8c8d53040c20d839f086a26c412a893f01ea03cc1378a4b1e36020c346868f015e352c5a445b7820616b413883730b9210dc5b58e5308360e7c4df84250b6e1aa40f0804d0712015c4e28431107a094c1378f3d1abe1a34040857d0d16169416a8754907b08ac11781f303e2060c5b3801b01320a3a354c969075226d47db8ffb07ba0dbc25886a904a609bc6af8691075a389a354c43716d6394c115822f107a07c40c090008b6f17244df8425020616b41388373086e2dac7298d6d0ede3484329857d0d1e1ca42d2826f0b8e094c276822b045e07cc0f88181030630c44da84c9089a0dbc2428327010216da069c135089e280c4cf86a901a603dc54240d3826a113c4cf81011e462b34212843716d6394c20d83a9182e07841c48ad506ba3c6c5f580d304a604541b9822b045e02040f9818316ce0a3a60bc1011e462b34501826915863edc1b784b1182e094c117818100c200a441e824d1d61305e1b7826f1f961a4465c8fda907b10dc5b58e53045608bc0f9818316ce113419346a982023c8c566841b022619343278beb19721b3431f8ad503c22b0c60b83dd06de12c415f80d505be0de41508f4a889f10dc1d48e5316d61f840be81ed045e094c137868d0d1e1a0c690883d0cca20743548373150a267c5668ec503e6040478d805f0976130456a8b67089d30c61c49003051f0c9c194828f1c1930be60f82e510e2303c20d8135154220ea227c425089d18f61b483dd09620a1c612863d058130a61bc8ddc8e1310943844a8d931a2a344b4463b907a18ec3634c2381923df2610c0811e79199607b8664983f04ec6074c1d8c42266a60bcacd18262b0a60ac9d107b61e42608c41b0c85303e1728c0b84d21862602c25504dd300e72d86fb170a0f2c07a80f30e3a1b4c31882ed0fe12ff6130867a97f3106c2c18d3714992fd64458dc71f652fce24d8f148ccb160c3324beb8c9e18fc059835d01a911ee23d826e97d3074c10a81a68c6316b4080843508360e7c3428d4b0da6207411e8d610b8e01a40f781ab0c612f9e25882c096cf145c5b34bd986ce02245b7483d9a42352c41e4bc3884a1c7e1bc871e977f09941174bb7860e0c5c2054b71838e2dc40e542e58bfa0b92384c41b075204540408fc4893b040424e42e58bfe0b9224ec88b093a1c225c5c549002635a2508c1ed168d0b961728a1104d204fc020c5f904d2092c02082670bee16fc3ed843b1ca608bc5c6818103be1a9c5bdc05709c52d5607b85830edd084607b8583042128461728269027e127e132822b03e608bc72987db0b7e06040c18a111c3a127c2ca8d7e942310ec2a081df1ad2359c09785a5080612fc353449f8bee15cc200843b0b4a284424f42e585ca09a4020843b1df2098c2a4822b05ee226a172c5f9087609a47298b6b04c60b925a5c1ed0466084244ac1010836044c44a8d2c969316ac341810108360e7c2d68e650cda090413e800694cf09340db822485cb08ac53381f1049a014407480dd171a0b925a3c1030c6e16b411f4b2b93fa367453f4a6784c608ac0f981f1045e060421d8b6b1ca6014406e89eb000a067c6b487670136299a551ccb10b852a8612a86438b5a040c137868d0d1e1a0c6908d4b047a3dcc3214a8d81ee160c7d986650d1d0b9644d854905c9299e5bd81c9142f39847564a1581ee39b2508cfff0b49276e2d68e4f02063c446f749b184aa040479d4973a022207249fc10104aa3cf241ec42115311f0e38e8f9a88f31a1455f4035806a11e430a8139018a00d4486894b0c2e18044a48179129d1ed61b2835f1655184673c81c68a6313d442840358c2a04cc01a84690f6a04e4062853115b2272441e86110f8520f656c808916aa1ebe4b98e4e8a6300d42348139018a1e2c3d785310c22294c56b453186d214c456d47af806a11a409c80c50f161ebc2e489cb0c22294c4e347af82721ed43c5803508d21ebc06247c39ba22d3a3dac60b0c2e00d409c87b5018a11a43c587c315ae2b641b285308f8702247278d210dca17244f28b4e8f83))) (q (q (ReplayFast.packedGroup 6 0x15c7db80290c7513e604682e5087a2dac0988e5308360df4130822b045e07cc0c180290056015c016863b0c4e10bc1ed8f170dc61b9437786831a42352c6d4866b09f2040c2d687f3175e171c4198a5c89f32b0c27c8acc8cd7352c690841b10e2276c449462795c622945978b410c4e36ac27c463b887a296c35385090c6b0fc41ff832a8c4f040c21e8baf1cce29b45a0851114b6072435381d1080604ba108cdd70b4a1a9c25e85690cf1009e20d80f71446160c1ee8cad0e4e1c8c32886d10cfe043c1da82110426021c0448233004d188e4548a1510bd14ce2be8efe89f30d8c612428f81ee160c147433789861cb2147cf71021d09ae12b8bf882ef07b423d40af820616bc12b8b96815b129c666408d815a182404680ad05ca09ac0668177051e13e4134833719561b946908bbb015d13e65ae89d7148e2aaa147c177051e13e465586ef13ce0984705867b13fe3ecc54044f995be2a9421ac1030b5e095c4458d870c910a3e20d8b5d155632ac07b86e51a420a3a0bbc62704d200942c8837d01a605da135c08d05ca09aa057c41b133602bc4c4433784d2273c56f8ef5154a040419b83ca84d709ac21a841b09f20f6c299899b0b6f095c3c844f984d2273c56f8ef5203510d621a8cab02622ff4436443582622282135cb5d114e0f6c20d826a851f35b4573426b8262275c573820f84aa1e420adc4f9175d05461308e0b04562d2c50d408d815a182404680ad05ca16dc0a8828f019a09a409f841b175a095c1298cab0dde279c3728d2106e209a43118e531c16410c117826b0302056c07b888b1f66368c07f83e9025e38cc06489f882b7106c5d6825704a632ac3778da913ce0dc41078b6f17b202040ad8a78841f03fc1f483eb025e38cc0648a7a82a30a3c0668269027e10d4130822b1c1608bc0f6847b14fe27f407b82331f661a3c690867d021e222c1078081011203fc0a88ac9025e1464784447b820616bc12b847a886b0334134824904c208ac705826b010e315c5e282571452237c53f8cdf0dd50a3e066841b04d218d46558371175a1b9437782531a42279c5dd822f02fa10d4147862304d518d61348635027d0a3e65586ef1b52279c3728d2106e210f420d8bad04a608c45b58e0b045e0a3c0c081031c96222c5ec80811536056e06a842d0a3236140ad86c08c6b2b8c5548103111634843478fb31c16286a2dbc08d0b6e189e1348e3a8b6f02b42c880250b6e034c1be45b7815a0234012826902ef16447298b6b1c1617bc135808702ed0df67298b6b0bdd05de01680290ff10236056860905ca09a4046817719560df409f86e51a421bbc4f38e0b04c216dc081867b1116217a2dbc8551f6620fa1bec2e502ee04c402c8cab0dde279c172837d2056301421a437d99561bbc4f382e5051e16dc4af8fb312fd0a3e5018fb3150905de0bb886b10b62294081888b0c9234845c2868f106a3ecc705884482ef04c40bb810300b20a3c12b901b130e2fd44b2417784d229fc571899901ee3bd480a40af81ee35b2046c0ad0b2200941728269011a02bc2db837d1ca62dac0bb80d3027e17be130822b045e07c40c8c181204105de2c885a5095e00945b58e5319561bbc4f386e70cd6106c1d482690bde382c130826b045608bc33d81f102ee060441f90211d1a015c01481910ff2218c0d68c888bdf40ac41545b787b6106c299c2590f210df60988591004a394c5b585a50a6603741be453380b216442d284af19561bbc4f386e70cd6106c1d4826904d609bc1298257045e257c0bb805b01c63edc4c887f9191206b40c840af811a32ac37789e70dca348420d83a904d202bc5dd8101022a02042c8802504d2394c5b585a500b23a3406e80e906fa09ac0db826f1e6a089412a85dd064e2b321bec247044a08840b381f1173627ac0c185ee815f023465586e70cd61b946908591004a106c1d480af10e220ec6b68e4b0102382c13085a5109208bc2578e8d02ee06440a882250bba177c123885320722e947c440af99561b9c65c86e51a420f6c2c8841b0262267c6b685a500b612bc4da80e906d60b041d68c74811b09a4299813f04d2106c2db8ef502021644012808d1ca62dac2d28627015e09bc79e90070d1a023c293852f170a2b441be8ac88c4f0ea412380d300b608941108ffd008a03740b381f1192a006c5cd82270bdf067c25081e6815f3bd451c826b0b5e02ba046c269083616dc77a81010b222b8c3ff87fb0b4a12bc2f78a6d1cea09bc6978f3d00ca1a441e280fd01f6023465c861f0c6a02dc02d8f49165d17be2c588010ffa009420d83a9048e09bc79e8c63171a1a3c0408dbf1a4214146b681cd075a059c0b2805b053a31622dbc5330b22266441a89d30206095c2d785a50b6e25dc79e897b011e149c29789b906fa270a2dbc58b02061de43bb8025048e09bc79e8b8d0d1a02046df86830a0a210c11e4533826221ac45285298206095c2d7826104563b841374435931a3ecc4b4428f93a62aa450d810117e9034e1238165044902b606980ad01d70b946078ae516c2095c137868d170a04d44ea40af9e6207b43f040ad81a60b9476f8c0f183e106c1cf80eb020602b42198257051e04d4310826f1e7a357c346868f011215f43458d211a9626ec2d282d5015e1fc2147c25717f210cc081841b073e04d46018836815b) (ReplayFast.packedGroup 6 0xe8421e85a51bae158c2b68ff50d4d11e674582fc86fb0004098804105fa3a2c1308e0b045607b423d826904962caa17ec269018a127420a801d08f202241b389e514a61b941f481030d6a352c56d82fd195a13b42be8e0b06fa27ec1258d9d14f912762948ad68127279417c86e5050a352c3a18d6e808304c40008041012610d6711858f074210f41ec86070b4a36fc24282c31c161322049c0c50bf2024c5a98add0206294a020c2690262010424e849f1d16092c21a84f90206294c60584d11b3a13ec7058a1289f7382c50e83bb0afa3eec1ef8d9f141d13460818a53082a134227cc041093a09a4745824b150a36747058a02886b09a47458415115221c442f85ad020613e444984351e8e1b944298d4b17c2358227cc269049622a4438885f09f215f40ab8d9d109113e67dd83df1d1113465568a9b09a2352c1358d6089a31b947ee8a5b153d0fae4f28a5305f21b941f582851a963d0c2e242f981120be44f2449f808212741348e8b04962aa47058d9d14351276745849b074210f41ec87db0b7e099c2fb82311ad62efc2d282cb0d4d01060988001018a01040498b5316b22b740448367204e3efa23cc01d011210544f286e51a42392c08a8adb0daa2b62020c49f008110d63ca844707be0d344448ed1112d10c625383d8876f022436a8f22869716a420a825705cb2b3c7a8902508f21cba0f1c14b029a078a135c57d077508461db84c8816f339428e4093803a2d4a046c527200d009e2188e44800302343098001016e009c04680930c0e106c1088f9312de291c541421184b204040a3849d11162fe42be8d210b4a1a3c262826d046628620a3c621154d024e303841b042232ac3728d21012603dc50a8d6d1339024e65586e51a9634843718d550d0610cc20d839f12fe262c71881030b5e08f472581471f36024c3454211930e266413589d08003023430980b7011a181c000825904220f6c27d42118c42181c80e8ae08003023401380b705ca106c60a8269027e0b9410886b100b6266420d80010b4a15f46af400193660f744cc810308360ea42578563000225dc26889b9050e10d415e834b05421b744e14435820616a4219841b073e1a7c350868b1a42352c72782ed1f3500066108000842300945b58e53083608ac11781f3086a32ac69a86e50cf615f46a585a51bae3e6c25e84b5042211ca21ac22b03da11ec4cc42e5804a2dac729841b04d2094c12b822b045e26644ce81f3030632ac3728d4b195a3e6c222857d0b4a12f4239813f042316942b182e5034207a405f821085cb2674134824d12da13dc4c98b8d06761a9a107c35f1b7902de013808d05ca02dc309820f0c0e10d427c83db04aa13ee20d879089f32d7c44c8aa8886b2ba45718a151509083e4c689d3142a181c4ec40b7811a181c046861305ca023401384f909f60f6c20d80b7041e2ba205bc3a919561b946908d2904d22eec02d8fb701d20334080841b022a020407980f50dce32e46a586e319b60f6c0fc85330c461aec09080fd00ca02dc5d985ad086902de3dc87b715862b3430e8287069618cc05b462384aa3d54566835f18d114ce79785331f5d13ee5af826915c63bd420d83a909f62d04311813f00b6038c0748f271bf615f41d685a5095e2f42311c41b1ada2254326857d0d9a375c6098b2e89f7106c1d48f27127e09bc2be80810d1a1a3c6eb8faf0d06352c323897289f30b94046802708360ea41cf899f13b2274c08185ad085e32ac37186e50d1634846a58e4f1ac2171c040857d05da26fc7d78dd71f6d10d62e382ed0c6106ae0558342804f0234303802682a3023c4464027811a184c04682e504d213e4125802702a206ac21a8cab17fa32ac3728cc91a420f6c20d8a8301ee34f40878a5f076215f40408acb050a3eba21ac3db08362ab457480f702061b846b68b451a42296c372877d169906ae1ed8f170dca352c3718d550d06285420d839f0356051c656857d088a169453b856d06da316a0d5c3db1e2e1b946a58d210dc61a0c50a842f0a9a106c1cf8a85020616b43f98baf1ac2351c2d585c7145a15fc2c080f30f5a13ec75a86f882a3009c0a88cab0dca34843488103111604c442e415187b63c5c3728d4b1a421b8c3418a15085e106c1cf81510b521fc421a810304ae392c345823d012706ac0494435826221520a8c1310c45009e134824b0c4e009c5af8ae1086a2a9a013c41b02a216a4013810304ae20245fc8a271ab6040c3428f011671009e0a88a7f1a9a009a0a8c41b15522b8c07b85831ada193433f81508c4f189c09888a28c4f189c31d825717f204c442d4627826222922dbcb991af9051e2d4814689f313e4046841b0cd60f6c33e86930b6e32ac3778da9011a0ea43138acb0d530d9c61246938cd632ac3728d4b04d232b43f8857d09da0df20a3c10304ae08ec0a385ec86fb10f47298b6b06fa09842d2822b097a12d40f98473005200ac53381a1039119f63358cab0cfa2ff4348c13110dd19f665586e719721b946a583db08360ea465681310afa098431384450b4a19ec4328863095e0d7c14382c08cd710f41d4837d04c2189c11581ed0052015c016866b08f62b245608089050e2f22335c47b0c7704c443544f9811a0b941d4813109f22d7c57488a902062f645a28627887a2dac729837d04c208ac11781f30306)) (q (ReplayFast.packedGroup 6 0x16942ef85dd0ba2102c08381f708be13243cc8cd1058e2c1c191853385ae2bf2266cd230bc2174c2f1879f09d50e1e0008387077a13340998976899b0e1c000902c870f0e1c2998133130e27444cc825d045e05f40c084cd16aa271a266c999099a10a44dc8139106a172430a89ce899b266409c8dff106a133404489b90e36164e6cf80608a67000458c8a8f0f8a26a43e38ab7049614cc5aa8b0e8a67098411781830456382c316857d0b26161c66f84cd08e6003404081a11f4913565b885a4870f185c0008135131e26044d6838716aa269a1c3c001135e3364000898f02761354129822f02fa06041c344d59ea635543418001027620b421984210b5a040c2f585ed047a0f1c26a868b00da184c0ce89ab0ce217243f486ae8a5b160c65645299522160c58844fb83e239aa27cc1df16f5134602b8a3701a90546043815080a702942148052893f1bb40e64479801611e223fc5a910b111ee2798aa3048111e61718e3e83570b540d5446386da1f5a229c2a90fe910d606d879281b303643d440b98abe02e21e5c03512390cbe1f8900883c7078c67a42a584fa0a92141c46320090a0612d83ca848310843df41779ae22f5a0acc3df1e2d010614082831675007e1b28fed1e69000600f8613003e000421a858f0afa01040bb8241065e056480e8ae4865f17fc2c7857d02ee2d842108f2715cd09060008435003e336421b804107420cbc120813b0e320e1a120c58f02ee15f40ac82590bfe040409d87e1048207b48178a3d00be401c6548ad314e6377a1c3c42308f22882197c01f000210d42ff858f1d1609a41c38aad04960cbc6ce8a1c865f007c00084350bfe0e1c2c78e8b04d2092c09d88a900be0cbc5984387886e17fc66c842307420e1c510813b0e361c6422943879d1609a42c7824b0afa04ec3f0817d03da08bc02f8253070e2b0c197887088f31c6c229c2c500c110d600f8cff000105de21a8e8b08a6163c2ff898b04d2092c23f899d02ee2762229c4370bfe10d421183a117221694304852d1b7e33444ec84c9133a05de0bb87e0886b336421b8423074217fc67f857d144204ec38d8719058a01843f0817d03da08bc129838708a6267a1c3c4210e2d051e2268c9c8003007c30480010082007c0a383870bfe2b6c80e8b58870f000400f8041028e0e1c00f85ff000218841378add0d1a1a3c79c8683157d0e1e12a82590bfe2b720a3c9c9139617fc4e68147132e16a421089ed08f6190c293852f03da22144e0822b045a11a4145c1db1fed051e2ff89cd04ae265a057c1cb0436072200fc01f0c0e007c020800119e202bc14584150bf2051c5ab896f15b1051e14580af0bf2007420a8365088e1bbc4f38dc1070d02be145801d082a02bc4e4898506ca111c37789e71f66258c02c8146869708cc62840af9d160d2c2fc84150b22169425780af176a0e1e00e841516ae0d9422386ef13ce301456e40af803a10544e489cd06ca111c37186e90d061c3c7778975048e02bc4cb434b9d160a2e2fc89c716a6407456b401f808209a400f813e828f1e2c049411f8dee2a72049c0c514a6007200fc041000209a421a811f0126007c0a381b9082a1bcc4b78f9304b209b454182331401051e13481b904d2092c12c81470516286457082331b050a2e12c842117fe2cd411983cb13f9007e2fe82690372007c20a810106961954136828b155a08cc50e428b882a0a2c1198a0300b62b3c1f48a0e85172a1420a805b159e0a2a1a5c26904aa092c5018d9d1509007e5548b5f143608cc1a5826d0d1a1a3c3418d211a96007c571434b84d23bd2145c79507be2a5a049c0010082024c21a811f08f20e1c20a8269093e06e41a582dd051616a44ce434b89a20d2c4c5823312cd13464af823312fd127e134825304ae08bc0be824b1c6236744af449d802610e45b54387882a17f44c6805912d208cc24e86ef13ce09b41298386893b1e541ef805b13690fa61ef8794870f08bc4c683a104d205f44b4823307d2092c5bb8bab00b626fc35389b506be0e1c64344798bfa261c4e889d308f22594119849d04da1a3434786831a42352c00f8998893b095c4cc447984d206e21f4c269206d0bfe27b808f1e8e404c1f482fe886b302c049811f093610ec1d082631df2152444d437d84c63be41188b8a823f3a2c04940d19a52047c69083c5158d024e0208001012603442fe837d13962b6c6e88b5886fb0df47c98add04aa016c5678b2d07be3f221bec99706962732068c9c716a22b5c12a85fd16a62e1436183ca81270004020878b01a2105400e809306fa2f2c56d437d9f2610d456c837d1bc62b7221ac01d082a0954567844700b61ed21bec01d082a1b6c1b284f113f6111c374870f00b62e542ae40938126272a068c001008203344e38b5115ae2d3c2108aa08127272436d8996808304d409880010082024c21a80d085fb394c0c840d185fa1054062801d01120d9c4f286e50dde34846d4826101a10bf6678849c832309840c8822e81270104098800106fa09a423c824b01260bf41308be485fb2a0c7058d9d1401024e17e847909a209a42f3809306960984705822f0456060424f857d19be32b400685150e4e03240308d711b3e3f74562449f84c208bc24f861889a311e4134824b082a134416e834b10ba382c42344d190aa382c6ce883e893f) (ReplayFast.packedGroup 6 0x2962128c087011e2242109c07d06460ca4018829d08ba34120d7c0870f5d05b622f846b0a39054e27385ba821f0b5c297834f021d05466e58b850e39051e00089ab0b92268a087c4330da61af43978869066503e62108e2c81db13cc27b8b3c80a7014c09c810e80a7014c305810e80a7043c07c805301da051c080815302a21f9408a86530e5205b4451888d0b52397a0b6c7e5020204543248b8515c204042d482711e8e185459e415381da014c07c810f028e054c42d88a30b0a21aa0a9c0ed00a603e408781470202021c0a98035083604543248b8515c2014c07680870202043c01a841b022a19245c280f9099a29fa0a9c0ed021e014c07c8147034a10a40a9816d154e2b84127825b04ba1cc20b6c0ed010e043c02980f9028e04042d487af04e2185456f41539a8229520a3c133130e20d44e88087084216a41478035028e26e427b8f4705fe0edc2fa8285139e0d8c1a889b3066e270a0a3c133106a27442d483a108520a4c4e881a504f218544e784f304e2317c5c780ff016d043e07c805301da0004547810f02a604c44d4816d0002051a0b6c00115fa05b46788b1882db00042d490130e4e1944098900d1351054e07c813f01da069408780a501f2000457e808f151e054c58782491f99054e0a980f9021e03b40d28a61034a02940008afd011e2a3c1248bbd17a6081c5dc415381da069408780a501f2000443d8afd011e014c58c82510b5213dc8098bdd0c321c9c2b586b917b61bf41b18b070e562bc2087c0f90002054c4d48a8f00a6051c07c800102a626a40878a8f00a603b40d28a610b1e2adc77a8249147a07b461b415381f203b40008a8f026221ec04381a502da382c1308a070456054c5e288df183105b60d28248821f03e4000810f0ba226a2087c05301f2000458c8a8f01da043c58780f70a5a1c9c32881310f5621ea087c13101f203b430c8a5b1b3e000457885b3034a0a4c0ba887b010e0e8421e8251151e2c1c0b6810f113a168c3538719032e01820b6c3570c9e18fc36340f98c2e014c076816d0c1204ec3098101000206bc07c88570a5221fa07cc1010002084c54880f91525084e0808001076a16a41388386835f184c00081af10fe21f42d488590e3a2e1443041af8516184c08080010b5209c427e8ab882db014c0768609035e06940008251026a26044d689a70b52293429683c307ba1c744d08d550bd2149c30989ab0a5e269402f8cbb06ee015c0b68df70a423a0a0d7c609034a00041288135135a16a400089ad084204ec41681af13460edc30989aa835f00044d68423074210dc0d28613052626ac279827101fe367c05b89a106de3a6208bc001010e023c43a405381da000410980531636182c5af800116362aa40768139114a0904329872908f62d0408b80351f4606ba23dc0011636040479181af8c2a2d7208bcb5f01da000458d8139114a10a430a8b5d1bfe11ea029c6170c1206bc0008a950202069459082510842014c58a80f7022e194c3948fa30c262c7a029c00100a62c820d7c001010e04ec4404053886e04040d280010276220404382410c9e194c33a87290c262c7c2798f2504e206bc10485a700a62f4a109c0010426274c0998b1a8427185c0008135135d03b62e980ed0426178c12e822b03da196c12e822f02fa08ac53f82790bc1178e13c8aa904ba08ac117817d0bc3313c5fb862d040e337c32e8c188b0b096c2c245d381da084c0008a8f1636174c0a3cb0f156e04040a345d399e200042e8ca8f16322c6c55b8ef50b0b1bec5c28a3d0e3a081465640ed8c1203b20a3cb850efd03b61098617000203b454a81470276215a0a3c0011526051c21081010c262a4413f83b715162a241bc82df03c2109453a87af0102113a0a3c00109fa29d2076c001077a03b40a3828a876b2c4c08083b511150a2e08080010c262c7409d887f05162c0473383b58c922e1455d428b9576096c51e812303da2c2c115822d03ba0a2a0a3c6130202051c1da8585099a04ec0624585884204041c384cd076e11a21dac10102760ed4294c4cd01890ed60808001070e09fc2668b0503c22bbc1b7824b156a3a5412d86fb03fa28f21c3c001162214a41da41478002051c09d83870842000427e8ab90a670edc5584147800204ec0a3838789fa21820a3c5a90842394c21b8b6b0202000427e8ab904fe2acc75b81470ca61ca46924147884604540408cff0e3e161c5b340ed80022c8421084370c262c7c09d8881076e2c0c1258abd1dee0e1c58a83a105263d4c6cf868315ee0dbc0768eb7028e1f840be81ed045e094c657414795ee2c7c50684c9028d03b658686a701da36da1c3c1010002407c3328797078a0e1a27ecb851ea5051e1b784b1028d13362c183b59ee2222a13fc27f0a5e1a743f183d10d7e1ccc70943878cae2bdc08e869d015632f458640a38102028a109c3870c160e1c3048001077a2a3c3e289a90f8e2c6c21e843319e22c3c098839f083603dc43d8ab7020616bc3038e0b04c208ac11781ed05ee060c1ec82a11ada192432686830d16133433f8cb90d9a08fc03684d7033a19cc31482130b4a12bc1da84bf0f32314c58387450a650ed65788fcf05d70f7415f4213845607b42de857d0b0a0ed410987b318120bac27e44cd887a0bdc1ec81ed156e1f1c3e286830d1608fc16a8199099a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33ea03cc1550d7608a421e8079000204c441280011d16253c1ed8cab0d261b9c25784c3197224c42b6836d0b6d01e611486d902aa1aec4928131000f220408187d30faa104c2178e8b162a0e7c1ed8bd90d2612bc2618af70d320db437186e50dce2dbc2998d211972020c042811300f214d415f80f3099e0a9c0034155979a1b642098155054a25bc45942a58db21b741de815500061aec09888151d160f2c1ed8cab1f761a4c37384af098632e448b856d06da0b0415f83ad05422dd41ec4155854a1b64057813f054a055436c86bb082610bc7458673073e0f6c6558fbb0d421a4c37183ad098614cc4d082d50ac615b406e8e2506862692152c6d90d7601a60818413085e04c47458093073e0f6c6558fbb0d421a4c37186e50dce15f42bf8581075a12bc26185331a42352c65c8fb7022a3e6c2d5808100d20bb47d78aeb0f7a0a9415e46dd834a093436cc6150d751aae38e86ab0e4d1b5600089548da71f8446946d19352000445e46cd87ee345a361c0af0cf6000455b468d84b20f9613783e38d1a1bcc66d8d5507ca0f8c5bf46c196421af6000895a8d7708a405782790c311ad6064881a8d5b04e443846a19fca3c5a33dc0af121d15c67468f888567103c5d642298c0208a207ec99b105615c44ce40d1820616b421780d11f923eec37186e5159e336c341862701ea03cc35d823d103a01b40f780fd1b6908a62fe82b3049a378c33d843b16d608a42d2467b88762dac72980af04c619ec115822f03e208540c1813f01c613244f584810fbd1a76655801c88e30f6c75442b3887609945df8e21042e2dac2d285bf0302060c33d82b30d4e15cc20184711c391a4e2d2857d1f751a461d28b8a8d1f103c2798f75195519fe2098a248cfb19ec2d2422984c608c42ca8217045219d233dc263046212fc6e6867586fa1624704464d998a1c1a17ccd6f07760a1417c8ab08c672c6400089528c53279466089e506ce1b9435a8a428c4f0e7c20c86d28bc7098c2f14571884215c2310c4130e6a3ef22f1c17d1ed236022b8cba90dca34846a58a988a6716b4081868a88fb385c531445384ae178a225c1051209108e4a28001161503ae0758b1c87cf26b400088c087a7095c4bd43b78b5e08f210dc21b0fcd06b6030802b178e319c0d68c1a815f184c057413d9bc62352057c135027a02bc2ff8001122222fc80e8958871f1f8446a40af8c2e04f405786130c122c72057c135027a185c21f85ff071e02bc029438f8c262482057c13b0c26185c09e85ff0b7a21f44d58b1f0c4e2bfc30b80ae82b70e3c193413d8c1204f430b824a82a3021c0ad413d8bfe04d40a88001027a18244ad88c1038740744894151827604f430b864d026a185c0e1841b02a1070e30481471625054630b85ff02a218245908abb160221fc4d68103011227720a8c6170c1202be057824c827b04ec09a86170b7a093409e85ff015e054400089151186399449e4151924a22041f38b02815f051c212844d015d04f60a3813b0279051e2118db8827b185c2de824d089a112c09a80af0386094c09e8667044624242f18904827b094c09a814702a204f20edc1ed0cb5054680e826f1b22188209ec13d02a224620a3c54d00020f4c0a3865b03da08b43f081db03ba073c1db43d3905a054443a43b78206108400085e70b7a15340a383b704fe1ebc3198af9010213b466985710391070e30b822b03da085c2d284af0386199c1118909120a22c41b4825918c9088e00084210a65070e30b854d0cb619940a388b706d20f4a057c43716d611f405782170b4a3a340e183ff05be0f6438c8dbf05960aca0e1c1c3064502be21b8b6b1ca608b43f081db030607740e78ff7015e00ac70882230b122d9a057c03d16d6394c75f80af074e37841ec8407174e114c0e1c1c3064902be314801b0b4a02642c48b67015d11f6729822b045e07c410b81f3007a16940c18e8d16ce0c9c708847c8ce7269c00088ba8cd70004458466790c200044094665905a0004405465d9342000445a465790e6000440b46558a923bec19f463396062ac44d18b010c6611a2114cebd0451193630489228c8704044c7463b92c2199c4fa4633970a10643e142ff96420bfc4d64631887e17fc02946298302073c00d809905c60c9403f840319a1189e04487af1571188e30b89aa8c4322dc6e588b08c3b407448845f58a5e0d744fb433789e20cda2f0c4f10bc1178e13784f10d1e17866a583368ba70d747f941f583ea03c22e8c257118d172622d84650a4516162c2875c86af2c8c1ab40cf819e2f122c2c0010f89033e5f180cf18b5008e0118e068ae300ac75f439d856a0e722b2c821000221f22b0c02b1da902860d280a08a630fdc476452d87ea33b2294c3f51c3d13f61fb8e4289cf282400088d483fb2c5c000895083f707ec61381fd17d907ee0fd820717f513360f9822c88f700bc019832a872f0ad41cb43b5856a0a6a168c2d10aca0ed21e1c80d06ce23321c3c5610db109ee1c38367149d019603280cf07290256011809504f50ed625081950f1d0e1e1c38365110d0e5615b82f108ee3a421c3c88f06d6220a1bbc2b507290d5e5928b2906c22cca1a8cf5d120a096c492428b85162c6219bc41d1f350bfe12d8259157503b60768b5b0a622cfa147c9531e1624da145c57115f903b60768a6909e2) (ReplayFast.packedGroup 6 0x115a068c461050502c617b879e811f001c5ea4079815e3ac2009c0c9002637ca012ce5d1dd63a0a00fcba90dc610bc20a85af02060e7c345827d0dca3484088868314a608fc08a8113028a019c26b80f3033a19bc338861f0d5e02c42e94007800e17e40578007003e00944878245123e255412b8079203a22f401280af003e001c0478937048e23a440f808b014a09845e34079804a02bc00f8007048a247c487807912a9023e04785f9000d023e012801f000e02bc4aa8245123e243c047901d117a091c47482570b0a03442c58e0b04c21ec428185ef0012015c01481ac811f02bc0038245003e009448f890f00f304c480e88bc804b07240124027811e1d6427a847c804b001c2fc80af000e091400f81fd000236cc587841b073e2adc0818247077a2c6c21985af004a2bf4047875909ea192432780270d1618fc35b8b0705aa298c5788dcf10f60da46124025815e007c003824500022c6c0fe8db3161e106c55b8247077a00940aa887b175e192466d8da702a226a403c87e302423d3c5834151800e09141238001077a007c0578db3161e106c55b8de5160e0d740a8415580b60096057801f000e09140008ab71b662c3c20d8247077a009443d8fcf02a100960008007048a02bc00f81311352001c1228001003e02bc58d8007048a000400f80af1b662c3c20d8ab70206091c1de8b850c92084a00fc1c9000e36cc00f8001048e17e401288dd0e9e1d3448a8911121a0f6c2078cab0f221ba412c870f116204c44098371032100960038db3003e00040aa802512960f6c0d3c40f0f210096003801f1b6617e40aa8e53004a2dac000826f0d2a35c4655841f129e24a480e80570bde22ea0aace53003e00945b580070bf236cc000824704ae055409888ef12b2253c4128cab06e21ba4387819082ab000412b82551185007e0e48007048a0554057813f000e007c6d983cb081e0f6c1228155102a24841b884430dd21c3c12383bd0ea21d4c0c8c007048e382c13087b109f616440c8822b0b4a002c02b8215095e13242ae845d1b4a068c0d44155800e17e40038245003e36cc1e5840f120a24944b781311165007e0e48155082a001c1228247077a007c0d3898f1572199c0808736834f040c20a801f000e091412383bd034e045c08a8d210dca32ac2ec85df1af2024a0d3c2e7003e10540038245048e0ef40d38565175e27bc6908f850dca367c34e41a7820605540038245003e105412383bd0b7a40d43328dd111023dfc65586e51a420454040821a803f055420a8007048a091c1de8217131e2ae408081a7003e2ac20d3c155000e09144c78101082a36cc55a8cab0dca348408a8081048e069c1de4217842e001c6d98245048e0ef41148aff162234ec3ac4229800e091412383bd02aa040c6d98217048637442fc8b0304522c52121c9ab134619cc114c3651fc5086e00385b10b160df477c8263045608bc2898be8842f001c6d982e7003a34ec0038245048e0ef408184150427045404081a7800e10b46d9824700b61774074821b0426069a0aac007048a055410b81c91571085e0038db3048a055455a83db082a091c1de81310cce021c1b884430dde36a406b41c98c0e001a0aac0070c0e04c408180071b6610541228247077a024c65586e51a422ebc3ac8115022621d40408007085a36cc21e80af0b2216942ee8ba50ae1001e057800702aa1b643194155800e08a40aa86bd0452055400386d91641063e12c83e282ab063c0008269000e244c0aa83e712de103c745894c82ab063c134824d0d76000400387650ec605520c7c0070db2248c0c78abb1ba226b20c7c007026609343e787d102aa1aea003c229015e001c0c786d5031e02bc11480070db22c6a0c7c0070db21b0c36c824d000602bc00385850452072403c85a908661aec745813f042e22f448f8949020a0a0432d84190d0a352c31381ed076e11140c782d5045a066425a84bd0ad2158c6fa86790d4d085e057800113523a2c0578001161e10842d486fb170a1a7c324871d00b6393c65685c715e23edc2be83ad075619842d28afd095e0bcc16041c98db2001c35d80af049a03442c28154831f3a2c2d2877312910556130822b045e17bc10b821503e6060c01485a51d8e072425e8d0881a31d7c00087c6810b2e745bc818f171101e677a82571351001e114800700f2020c114800700f2021204dc8c3000226ba03cc079000e026c00088b104b21ac204dc5a900f2001c20986bb0dba055406881011a8a094c30a87a50f4e0934057822b045e07c410a81f3027e06040c18ec713d6026c3ef415592da090c4c740d1920a090c46e407980f2001c114808300f208a400380858d76185455e40838002245203cc13100f2000400386bb102600043a6874f0b523a2c13085ef121a08ac02b83db1956085c48386e700523edc2d2836d19723ebc3fc84af0fee0b0417a890880f3001c03c86bb0c2a241409888610b2e0be203cc6bb026218542d48007156a21841ed8f170cfe1b94373857d1a9632e41ed8413015e169422284af0ac615b4557836d0582371415f828715660a846ee8ab0800f05541148079000e00045be88c2800f055436c86bb045224940038e8b00f2055411486d9135e1b741de89250fa61f5435d8b1507b61a4c08285ad03f232ac06886e304a61a0c115856901c6)) (q (ReplayFast.packedGroup 6 0x21ba049c023000a00d41ed801312fe267c526860b1339008e002803500463744141813910bd008e0028035002604e41418828800b00d4003822302721d0439e887110da32ac3728d4b0c1609746a9886f049608bc3d881f108fe060442580230086006c061819f000a078c2a185950ece03442d2851b038d010e0038165042e00a46b381a10389008e20a886d002620ac65586e51a9621c42d484ef02021b8c217839f0d1611fc6648d550e761cfc1ed8867057a024c29782db05b202d42f485a10b3e1494021862f1492008c1d842238c1600d411181391152229c7e88cab0afa1b8c372821b0d0634846a58a10844700d40098dd10b5e32ac37186e50d0634846a58139107220dc3478069104d024e1ed839f002613a42d4899b020239f2034c007082a0922009c093002604cc0008abd0bf217f4009813300022ae40498abd050a2ad4745849b00d22aec5d482230dce32e46cf83a1054e2abc1ef8aaf087a335c15087a70f4a099c3268d6b0bed0a1600981330126000455e85fd002604cc0008093157a01a455c837117521bbc6d482850f4e1e94133804d09a10a1603480010266004c55c8ba90dce32e41b883db01262af42df8aaf15722acc3bd82a482ef03dc7204093802604cc00087a50bce024c148817700d2004c099800119561b946908285065e29d407b80c91bca2ac46c680ff1ba90cbe1428013026600043d287a707450a160348cab0dde36a40bb8013026600043d285e7012610fc557836d065e29d407b8d011c820a145588cb507510cbe3038591065d0ea606680010d8e0ef406b80810e050cbe1308e0b0b4a1ec426482c18ece085a0bbc013026600043d285e7012605dc148ccf1156905de20a8069002604cc0008ab306b6111c374870f0dca33243d285e7012605dc53a80f7076615f43038ab91f8235920bbc41500d20d6c22386e90e1e1b8c009813300021e942f38093000e181c2c88ab91f82174c7cb80ab04a604bc6dd84ed0ab1024e00981330002024c55e416b882a0faa049c0690126004c0998001035a2aec53a8a15156a05ac4f282911562367c557416b8dca352c0a28f82812701a40b58013026600043d3800709f60e8c13087b105fa2abc12582c1077a00ac0148ec7039901a60008133002604c4430404381e61162009c0130c0e040c034813314a6010c049800100263b446eb857d02ee367c58041778206294c20a80011b3e358457c81770e4d024e72980130752181c02181310026040c0998001065e024c07b83db1526130c34943a98086093e21e8b6b074501a60988069018a04c409980010086004c081843d082a17f41db8ed11bae220443f88770afa05442d78fbb1b3e1c741df85f110e901a61ed80130086130c098813300021694303857d1f7621fa021c3ab075e004c081860714a6010c2fe824e8087040c0348a5302620db4021424f87420ea40098133087a000457b8af515d6093c129822f14b61a9a1d7c001026601a4098801310ae195c1ef8607035a21fc1d6cfbb028b15f40a243ab8262040c04983ab000204cc034810305060eb45298a88875b04cc034800105062a1c1b6801305ce181c034813100850eae099800100d204c442b8283018901a60d480690227165c8238fd319c6085a034c0130bfa04c40818093000204cc23884150f2a1b941d586e719723324089801302660004238860700d21fcc4628af5075e0d9c15dc57d0c9501a6303813300022c0c0348b008227044c2fe80128227044c1d58001087a04cc5b584fb0262004c15d82610f62092c28489ef077a0cb417e43ab8026181c098801302660004440806910fd0cb60038b8085773e1c7c5411394b6004e09880130659010e09981ad082a111c3738cb90dca352c21e80010086335c15081130afa363c57a8b0107be0aec142877482270eec0a28a888087105422386e51a42040c09981130dce32e40008471012603dc5498a871f761a4c1d6864080271f6c132822b1ca62efc009849b05ee17dc65f804309f20eaa1f1c5bf0d4d004e729826509f60eac02b8012875704cc21f80011f0a17e40d68bbf087a16fc1cd8bb10d4d0cb6098832d07550ede1d0858f1c4633442d243ab8756015c0b58cf1087a2dac081813300020cbc04980f71956215c54886ef06e236a406a80ab04c2145417e43ab826605ac6788fb7082a00047c284470dca3484081843f065e0454049808101ee215c5d78a53077a1c0c544416b826605aa009c43d16d6004c810812f080611221d1c0570bdd0d0e30881cc865f10540898d3b01250cb6099843d087e2dac72986190b2216942f780d3036e085a17cc43d16d60bf2172c44106d612c47ac42c1882a0db452b8698857f153c63942bd90e221b462a8866854f0db41ad8aaf0f322aca152ce0b13e90a0e07b869a850307b400f427d8d0634846a58b46849f16bc20a82e4849b338c24f424b83e608aa124cd8f0146091e2be824583da086a051c1031c9e16b42e380a3047d090e2be821684530f747814111892e0442112c0011eb908860038eec843f00d4339421d9b66298210dc0070441085e0038224842b001c10f4213800e093a0e4c007049106b6003824a8353001c75d4191800e2e3a059c0b30659055611887b282a3184c222414583f218b2020c3a3065d001602080048243001c10e41118a9e) (ReplayFast.packedGroup 6 0x1a401a8cab0dd21c3c3728d4b07b616f40028413087e066c0b584f30c421e7448a84af0b521c842d242119f7624520f1ce831a0e227a068cb8b0bc502964b788dc80d3185409985bd0c02018c209800304ba08bc0be80690afa04e405288ad117e230c455880b09e63c947d38725116a1c3c76885f511710296745806902720974117817d1aa602946cf80d0814b000c745825d045e01a409c81e302fa05bc00180a50b7a000c29082131d05078e40788eb11de05e446e406984ba08bc0be87b10826000c2d284af042201a445b88ad117e230c27b83650eae3bba034c25d0f6208bc0be85a50422000c0db84af1d1616f409c81e300d209ec27984f712710846149821084f7000c2908213174101a647f881109e60dc4034879c83c70e8440788eb11de1e040bc81e284d7014c47e40038272182c001425f88020fec6df8c528493240c0098aa884871bd473b8ed51ae50906029881e846b090c20b4223887e181402942058aaa3172001cd3f000505ae4ac88bf12de2442001c617026605ac00186011aa607b403189fd12ca196c50d416b8266000c300816a83530da449d400384f2000a0cec2471b1d000e0ce80630c02000c029419d8c2e185409981a90c02354c0cd8003044608140ce4223917a243c12d84d2800709746a98231034a09a4001420588260bdc0f1896f117e22bc1b88a2f1f7e313c01a86e51a9635846e5857d041222dc2d28c19085240fa0f1c91111620dc47df86e30dce336c6d38cb90fc6242c21c879907b2241c15083df1a3106a630a825d0c0204cc461895512b6104c4128231034a09a44ac83711aa63efc0f686e30dca1a0c6a58915020a06a4001c1f91d16000c01a41a98b5a35842e3823f0afa13b40cc84d4833b255c48981791181066e409880b1046207c750882482d7234c46b88c711b23a84455414592ba372208fcb63119904766878e68822b018c029410d8026014a07ec40707ee0c940e0832281f30c444db40d78b2e044c67e8fa9042d02d617982e90dad018e300806280d331fc7df40638c2a01a405a8063159610545728365088e1bbc6d481390d5221ba05ac615016903460118cde816b035c0318069016a007c0688acd02d61ab2068c01f00c6034407c813904f63efc3728d4b066e05ac43640f98202007c1d081390f3203e41a684e905ae3efc43683ed0dc503e60b5886681a329e409c886501a209e40a240b5803e004c4c9816b016901a6031806901f237445a281030272294c45440f980d2040c0318013137a04e4529883880d3018c07c80690c2a040c5298dd1003e03f45a1406981f2018c30a8dd1021a1b6c034410d8272224a07cc06301f218540818a53003e004c4dd80fd97521b946a58d8f0afa3a0207cc0630c2a004c07c8139106d03e600981390db620c206bce8b003d034608084150b523e0c07c867f0e3a1c9c1e28cdb1ae23e8408e4063803e367c00f85b300c6033412e822f02fa3afa037c7b11f85018e300861500c61ab4031806f003e367c09c888907be02461358fba80c702446e88063003e16cc08084150b5235141298139045e05f40c085928123004c04880b5827220aa048c013012204e441c4091803e10a46dc8013082a367c09c88371052024441740a389b2152a048c3df08821a847dd86e30dca081413e406f827222a2034c139114d018e09c886e808707340e581671a11008e00884b2803f182c002c035000a07e41418a47004500160028013082a007c0218a8313163744556849b04be047c2fb404380c6010c00f8005082a0974034849b0bee1bdc2a48a7a80d3007c031804304ba00d41ed8415000a1e543738cb90dc6369c66d8a851aa608bc17b861502fa2a044f883710fc629ec21c879907b21e0c53b40638c02007c0218005006a0f6c20a87950dc61b9469082411a961a0c009843f143e354c13c81ed0145010e00f803507b6105400287950dca352c6908013004616b45d78e4f0b8e25ac04084ed04f22f04349401f84ba018c00f8035000a06a4066800100d2010c4284069800a040401a83db082a11b43ca40638c2a007c01a83db082a00143ca86e51a4209040d480cd0002180403480b504ba010e6a9800380062dac3d8804303e208bc0c0801b033e018c1258d75000e3afc0488217038e07146b384d900de07a2048c767043211cc2d284cb1d1a25745c1819d0cde1a0411a809116e502d61ed84150f2a1b94690824102021bbc6d486e719721b8c6aa8da719b610bc51d8a3f06e21f8c2d48375146a189c1298d7505aa1e0406680d701aa28cc05581e11c5234645184069800e00d41ed84150f2a1b946a58d210dc61a0c7e8857d0d26086c10b81ed014606da00fc615003e004c4ea8013133a001401a83db082a1e543728d21175e004c30089d90502354a00fc6010c2a105401a83db000a1e5437281a9000e1ba438786ef1b52352c69086e30d06004c068825d1aa61ec40c8822f03da07c45b58181003e010c034801b0ed6267c4cd819f0b520dc427780b50dbe15f42bf85a5095e156c2ae852b033502d600380b5021a035a00fc01312f225f400f896c81a303340098415175e03f2061c42d1eb502d67cd8b370229024e0158216800b18540024023802625fc50a899c800b180401a80050046024c05a8a47150902d601a83db0c1600d409c8855149a))) (q (q (ReplayFast.packedGroup 6 0x3692035c1a500d508e60d2823881db0694076416d834a05b210ec1a504390e1e0d283868443088400f4445888a007a05bc1a5016d034e069801e808f011c00f451395f6007a047c08f003d14460d2897081b3069406c450f9e5a007a285c1a5194910d60d284348173069405c4509834a3baa0aac155003d0fae1f5801e8a0f06946a0450599c2007a0b7c1a502dd0ede1db801e8a0706947ec45018fb2007a27cc1a50fb913d60d28e5889df06946fc44e9834a3b62271c1a51cc5135e67d801e836f06940db4451834a114226ac1a50f251346287801e899f069466e407d834a01f2265c1a50de10dce1b9801e8967141c00f41c18382007a0b2c165003d05d60d28174837b06f400f41b38366007a0ddc1bb003d027e04f801e836b06d400f41b18362007a0d0c1a1003d067e0cf801e8133026400f415d82ba007a0b8c1a502e1127e280801e893b144400f4497834a148223fc1a50a45029e0d280a6834706940d1447d8a2e007a0afc15f003d11ce285801e82d305a400f416782ce007a0e2c1c5003d11c60d2851c839306940e44097812e007a1d6c001122209b480e847084fb06bc490827d00a609b4075892101262ae40cecb850cb61c740ce438f8e8a007a15ec519003d09f630481fc84e7252c0008b10813b027400f40438086007a136cb1f000225620fec1fd0c022d741368b5b03fa000c00f8adf027222844a88133010e1ebc4e7426d8c1607f20acc1af0126056421f85ff00a6248430e895882b306bc049826d0bf2056400081fd0446046c13983df1ba62bca139c00103fa03ac55c81ad075905660fe80eb0826088c4908911020a095413e86970b5a15f40ff8233047623543438cfd1ae20564496426d835e07f40498273124225640c7892112b2096411189110cb609b40f68233071d09ce0d780930002105458f896f157106be04986170c02182c09c8003003e00144a88b5d11422b7c0d78b5a8127024c13982bd08e6273c00289aa88e7004c09981fc857b024c09a862284e7024c09ec921000a185c4a84093800211c44ac88bf027a09a42fc80eb00021d842ff8e8b12a2252c65586e51a96244478e857d01260fd209ec001027a17e415e8269026215940758233000217fc4a882730d2a35c47ee8fb51956250c4968ed1129511c62f3800104d222fc09a8619000222fc09a895104d204c42b284710dde279c815891088e3000465589e51f6a252c49c8d9b12590ec61d885a488db38e401a425f893a097a021c49d0085118e24e8ece88c3127480140c3893a030a037c49d00dd116624e8fc288af127433e4449893a4082222c49d16cd0fd624e85ee808f127402343ed893a19a20aac49d02a90fae24e8ec6878b12742cc43bd893a3ffa1dbc49d201d0ece24e8f20876312742e543af893a314a1d5c49d1acd0ea624e8d22874712746bf4375893a138a1b9c49d0a090d6e24e84728037127400d434d91ee004c4c14335917e22dc1b088b48507121415341cd839a0a0a197c1f900a50a3e4d18001116d0a2e076828f000600041454301856a132217ecb6915e22c1c1aa8b1685e734341164213835a000c10942e98006182c10942db8006182c29042d980021d32160c23314c90afe0a681490602397400f41c7838e227c00f4223844623fa15ec2bd15220afc3028aa48447000454882bf04462a9215fc2bd000a2a4215ec00111fd0a9e1fa8e6e852312740a68cf2850b2a3c00088fc85073a0c00f41cb964e072c00f42819fe2111a13ec4131a3d091e2ca82c0834f07cc4f041638a8e30a206bc4c102c5007e00f81a7000228aa00fc1a700020ef406b801f00a60a9c0d38001077a035c00f8a6d04fa106c0998977034e00041de82a70c1628e44288b850e3a196c1238d6081af035c0d3828100a6069a140c0010521069e0d382810c2e069a140c00511d1069e0d382bd11d1069e1de81a705060a0414288dd057e22b4082860710a22e1c2fe88ee850b23ac1b2836b11c6277c4704283877a0a1447782bf050622b215fc131034d0a160d38285026222b2142c3bd028223720d3c2a711d20a4446e82bf11de069c45682a711d2203c082896f02822e1c208840f06da0a1215fc1a7115a0a9c4748601077a0a0e2fc88dd16fa21420d3c283034e16fc47741a7854e23a414882a711d20a0c064874b04c22374097851504ae0fdc20182fd0f321c6c470827d07be069a153c37320590a0e1538283057b0dcc1de42a78c2e0a0e4748283052300141de4283901e23a4472835b05221bbc4f3828311de40ac46e42a58b52353a148ca411f7e3ed44f2828584fa21444708d9b11c50a0e40788e511d20a0c456874b0e920a14293862b1df202ac24d85b107462144470841308c50a1613488e5101e23a41ad8283115a07241e08c6104d2072429e88eb0ab61d2c3a48de30f0212c447083a31b3a236a141c33504aa2372140c8e506b60d4c407805b11c109f601a83bd0002239a13dcafd000224da12ec0011265066e3e580010ec105e63c280010e8d05ae4b08001115502960528c6f18ee154463c40a5814a15542a98c7a814b0afc6384069977a30d41798c32800b182c03180051226001430081330c2a256c460813912ae05e44114005827204cc2de8069000a000c0b588ad014a180447740a580d216f40028413000602920b5c6010c2a) (ReplayFast.packedGroup 6 0x3ec00b80070262008c0fb41e381f6001c0578159027e03a40718209064e0cd40f18f6b123d08966b780fb000e02bc000823b02b204fc07480e304120c9c26c8f6b044a03dc3658af08477001c11d810c84470d341114623819a248c58c8013027d188624d8f128c3f04840fd82228c3b02940d74611940e00044694605836e085a2ddc4db0b7507fe62781ff189917d60a4814d038d17c618c84968bdf17bc43d8815082a2204430896f0a5e20b22f7c52f105a1824430843f10fe20541978857033a22022f4c4631da6006a297c1350a5d178e2c583728117045c04545df8c763a7c0b545dd83f604841a645d38b9a16ea045c815011624620d8c823036220922e5c2150699172600581708a8704fc272c543140d07ee0fd8c2a89b311a41b08aee87cb139426c81c6837b1d8c00087ce836300045e68812835b012c00d4173806a2ad2024c049074238d41ff83f1171a001c28381bd035a0b3419440df83021182024c049009f001c5c6404987ca05240b9802b07aa1fac169804f03620124057800308060ffc1d3804d003601fc0958449027d012620183ff074e012406f807f0035013e015817302920e9c2e484910672158402785d50036067c0e545c98fd616920b9c05f005e1d9c0b9453b86ca0dc440c42518a76094449d42db8c2a0b6a2d5c0770ae2042a2d0c19303cd09f609c863884f313a413e40b98c2a09e417485a1038a175400184970632316c05c86010b4631742a981ae8b4309e417485c9000607142d585a08b930ba42dbc2170dd60d322a9c55318c116ae2ed8321092d16866bc81c5006a0a7c71c427984f2071a158c05f0539031e15880c7068102de31c80a1064201c403a85cf016d14ee128808b104511fe26f848d08fd145605e88f2884301cc28b43c1817a014c479434d8c0e02f41a688f3078210fc5f9805287832fcc05e834d11e62a3c00989811526108454a896f0a790d36301861704d3001413540bd800202f445782690a7a041412a834d10220a1424d8ef90a923c6c47c434d850a0d345f98222869b0004142834d0bfe23f21a6c001069a1bbc4f388f1017a000460288ae869b107c02d88f4850b000405e88af120609a480e853c817b0a142ff828500020d3405e8223000204c440888fd06e209a4142849b1c3a149c29e83c10ab612bc00085f90b4a24042be84131d9a3efa142c2690a7a02f41118001120614ec05e82610456382c21e80c90a2a0a1229dc76911f102f600080bd17e6240a05ec001017a184c47e40bd817a098421e800104d214f412b822b0c0e0bdc11789010d4e104c3558150817b000429d89030c2602f447e453b893614ec70e40bd800202f412b88f0817b000439588f504c202f44088fb50dc61a0c13480c90a7a37542d780ff1fa9167e208884e841f0f7c107459d9fce07122ccc4bb1d55164e2bc8152838b39740e2414f829e15dc1ad4041880601022c0c3eb008515fe5768001124d0eb626783ad064d0a4601d82908ae303bc10d455d8a1206d22a3c2bd064d150e00988c88a7f2e745cf840a8a5f21ec0098814803b000400e8b0e860b0c54182420d8aee1672104c20917de30e41058c2c8413081c60682091801081e103820d1925143e29f8934835b17740d64419883221ec1b481fc88330d9c1b2887c84bb00040098ab116063744147423d8a9a0d941ac825d047906b600181ac86ab0bf40008354847b3b041ac8af8844b02bc4dc8afd03c709a40d68607047a089412a800101f617e40d7841903c633c44a78d590466016446c41e3847a089412a800104d203ec4b78141031e196c207841106d63ecc0f687e111a2078c6cd88ca883308f4112810504aa1eec000868d10490a1617b8cdf050a07da11ec269035a17e4057800112aa089407d823d0cb608cc0f686d287cb00ac124c76702e9089611282690bf206b2112c2490002245411283e4850b169422f81448493000433d423d84aa360a0f7c4191a3503ee07d80af000e0ba414240fb84920ba400381ef01f608ec54a8dd111e508ee2fc821283df150c1748249000e004c47940fb800e09241748a7480db16b4082825508260f6c6558f791f761b8c66d86831766352411d823d00da03ec0f78ceb1d650926134824903590d362df88f88493001c124860704450926057855d000e00042a3840f11f617e412483e1023610441a688f104ae09a40e48d9b11ea14bc47c850f10223cac7da452f8f4614bc39986bf17e1151e2ae8007000202bc47885f90492095c3038223175a151a2aec007000209a42a188f1035a157411185710bf2240a2b8c001028225bc1b2836b081e23dc47a8d9b11f5157613485558c0e06b22a3c1311021150e0038543000e02bc00289868a87260400088ae8a7b23c40008a748a6b13940d14533956e0004487452b891a11c2292c48d0349148e498852f124d0d56291894106aa24aa291c36b06b2249a290c4c50add1476000801316310eb62468171093909f6283832284db067c03f41e3815e09ec0038919127a23dc466818f1b6106be0d783ad124209b40f189ab04fa374455c41e3875a2484009827c834b069467b4025834a0092068c1a501a103f60d281e2803f03f400f446188c2007a196c32d003d0d0e1a1801e81f303e400f40038006007a126c24d003d146e0d285c88a3306946504517834a)) (q (ReplayFast.packedGroup 6 0xc309813e86ab0d0c24e81cd013e184c00182f9027d058e157816285eb000c48c801304f509ae00182fd06aa0004496894306a607f20b0c9130f0e253203ec161092201f40354161838a07342ea826a80fb000c03e81cb0baa13bc29286190b7217dc13380590223000c09f407d80060bd42488187057e01f42eb86190fda168c2c485e71716138c0538111027101f617a859702c2124419a87ed00fa0cac19482cd05390cd62c882f5805613d2177cc8d19220bd417740038c2e000a003c00706690bc600382f0840b001c10244c1800e17d225ec0070aa511b600385dc87cb001c1f24455800e1602228c00709a110d60038504871f001c1c74343800e140215fc007057d0096003802480d3001c03442db800e364a07ec00701f9010e00380428187001c0614277800e0d0a07cc00701f10936003824c819f001c0674269800e38e212dc0071b7508e60038512846f001c5354215800e1672109c0071b39072e00381ca83ff001c40141fb800e1baa0e2c0070389078e0038c84834f001c62c4175800e326a0b6c0070bc904e60038c608267001c5c74119800e315a08ac007192d03b60038c0681a3001c61e40b9800e2f6a057c007178901ee0038c4680c7001c6214035800e14ac26d84dd171e2e34205402f800e313a002c1a701a1000e03d860b000a000c4a980af0c2a07f2001c60b0c0204540038277000600bc01a807b0c16138c00286151c1608ac07684cf0996084c236402f80f609dc305802f00c6001400180b9001614d428185f70c2a07f40578ae116be096c4e840b9817209dc01a800313c2132c085c1b70b4902e600180350ece05c2053c00718b900be01a807b04ee000c00381cb005e029c11c84510cbd02be00180a989e6138a053c007039610d476e4063800e134a01ac0350216048403185fb04d1018e03d84e3021600d400180a700c6001c2ee81210c3e13cc55340a7800e01ec271810b006a000c2ee81210c3e13cc480403580f6001c01a810b03f500d600381f90006141c054817509ea117c05781f70a2200540e580a71c7213e401a40af83f202a427a800703fe1302054c00703f2002c006802f0396068c23581f714d501ee305807b0c2a02a40178003091a08ec2928277027213540f440a98006123411d81330152001c031800304ee315c09c8bc5189a310c11b81188153001c099848d000608ec13b8c5708aa02ba03dc0b9000e04cc30582db0006137c03d84290636078c2ee84ee80f7001c001850900f62e3c5c6807d09be04cc20580a904d605b410a849b0b7502a60018603015212f230ec0db0b22085a2ecc00719390f065788013122d0a160008013160d036e00384f70baa1bac06d41c7800e071418c81c681b7001c06d83c1044602e40e281c70632316c05e8a8f06e2215a06dc0070782088c05c85f9038a071c18c8c5b050a2a3c1b58359150e2a2c06d8cbc878302e42fc843f078107c64fa8001118d037e11781f101bd089e00382270bb9172e0038d7a8b6f145405e8013151d15de30b85ff0bdd15560d8881e89ef001c0e344e988a206ca271c00718bd13665e184fd199913060038c6284a3001c62d4211800e2e320f7c14b1a2a062c0bc408b800e2ec2043c00717c5005e30a8613027e001c04386390b2e15f430a86130bfa181c00b8001022e004c28e85ef16ca2c3c57e8b1b03de13dc39386a30d722bc437e8799160d005e00386390c2a184c2fe86070422005c04585ef123e246427b836717ba15ac5ed40178c0e184c30a82110bfa005c260893d0c522092108c0070c7209445e240878b2e184c30a86070bfa021c10886c11246254c4a6840f07b61e4412b89128423021c2cb857d0c2a184c2fe8211123e24941e585a90e01084604385970c2618542fe857d002e13044a783db042113062d48d350cfe095c1ed890c802f25244aa81ef0e52279c00b826e810f0b9c2cb86130c2a181c2fe857d0002004c00e851d163607bc39386510bfa185400085ef010e184c00986070a3a393c29944bd800e30dc2e54499800e131424184510b6d120e0db81cd800e073223dc36906ce07f2225c07d0a0e11ec195807309c50d5e09781d1032d0cd6233845f075e0e3a0f9c3ab03e60852178cc5b0e0a3182174c4c1092902a60d18ee300fa02a213ec6130fd909ae244823b89be11c2112c0070b6d08266898f80840b081462d40b7805e123405b41338006042c11284cf04120b6c0998fd319fa191a112c10b05b6082410980030266078a109c4290ed9082616d810b000604cc27484990a0e078e003846c826715dc10c85d51cae141c3ba410b8006001c0f1810b038a073426f85d50411042e001827d000e084c0e3807300062e345c781e30a6a140c11280ef0266042a112cbb70b46180430a861c8427340c05c42098c2a13ba0f1c617000e1bac10b80050c0209aa0e4c02b09d106e617782f113d2323a07dcef70b5e2aea003c2130bb2001c2d240af8c2e001448740238046040c3214023889622ca00bc2570a65001e1748555000e0ba470580af0371001e01181e30b4603ec003801705ee072421e814483930ba40f185a3000e03ec00b82f7042633c42fc81af0392008c057813f1d1a038c0a280e900b6151c21c83570411078e00387ea80470ba422f84870902120c24284c1097a12fc257822503c6) (ReplayFast.packedGroup 6 0x231217fc00305fd14d600186668a57000c3324523800615921a8c00306a1045e00181168257000c09541ff800607fa290c0031ded14760018ef48a27000c74e451180061f22284c0030f99141600187508a03000c3e244ff80062c0a27ec00315f113e60018afe89eb000c57e44f3800621d2273c003123513960018b0889c3000c58644dd8006269226cc003160d13560018b1489a7000c58744cb80062c2a25bc003163112b60018b128923000c580445380062412206c00315610fde00187a487df000c48f43e3800624621f0c00312450f4e00189248787000c54743c1800618621dec00311650e4600189aa86b3000c4d343578006263a1aac00313010d0e0018a948673000c58d433380062af218ec00315750c2e0018ab88483000c2f780010aa9005e00b83f708060ff42048241063e0c2c28581c48617090427f82dd0a0e133c2628de70abe165c1d586470556064c2564241802e0c2c27e824103990c2e00b80710062038c05042dd89820c7c15f401785ba005c2b4830b0a0e379c2cb864700ba0cca185c2dd002e15a442642418722141c2b68332802f0b7402c82410a0e0b7400b8de6848309040e642dd8482133c16e831103990b7612084cf05ba04cc0e6821119dd0b7612084cf038a14b428685fd0b2611b2132c53904c90906120831f06260c7416e81490926133c18583af07460fec200852109c23b8c6f3430b8a720c2a199c0170b490c2e16e84cf096e0c4c18f856e85bb090418f84f700e6140a132c4b50add09061088240849b0e84024864684830c2c18e81330815083602d80d684030eac2d241f18006242c0008ab2837f017c06b416b998e035a0abc18b023d044e132843b177e044c2fb840107c5044e5df81df04ca10ec097840307c5035e0ab81bf000224b42fe8113041a06fa002c0d70009055e001854d022606fc0008931040205ac10081f1037e00040ab892f16fa241a100c1bf022600042ff893082d719742df816a83db378c08f4157822606fc00085f91261044e0df8001120e06fc0008257040207c4089892d03da1ac44974113800606fc1008001022614543038003037e00040f882570bce24bc2098d3505ba15f41198157023d044e0df820103e2095c00081130c0e24a449783db1e31080609a8003040206fa0f6c003037e07b409a8201a03a19720f6c1bf000207b4678892883db000c0df800103e2095c1598787102e04c432e41bf837e182400181ed134204d40df41ed80062bd40df843f122e17fc1978a87000606fc2ff8af7122e000c0ce8aae837f000c0f68af7037e19740f889171ba22aba0f6c0030bfa2bcc48b81bf0cba04040f885f904c62bd411581ed04822bbc65586e504022aba120c263045e10ec1d081130c421a9a106c001126107c60018af1000224aa0b5c00102d624b412086e3041a24c40f885f9125d0906000892b04d609040f8892e848300044968001120e2904494843d02d617e466b89310a460a843d187330d7e0ccc1f08e4d0262205a106c0011aaa1e8c48341f184d6000c21e85bd026204d41cd808b0c321a9c5df41799c16047a0b5c0030afd05461b8853b1b36205a09bc0011f6a107c3038820823f000c08f86ef13ce04dc000816b03e240ac46c411f8006054409b8001023e18446558cf111a105460018137000205ac46c81f104ae047c30888d7082625bc4558131101a18647da86ab02a2232a0b5c003023e184409b80010bf2235c20985fd09ce05ac4678359087605e40f88b7d1156099c098880d1c9a1b943748d4b0e1e2efc6b0857d0b4a12bc2ad85271c3a0ef4307416b800604dc000811f0c2216fc2fc816b03e22df446b4137826e17e4001811f0a86000c505811f0c2223242728961026e17f4273820d0dca352c69086e30d06040406681f10b5a18dc13187c0841b000c5d4841f1082016c5024201800616b469086851a9608fc71d8636826f000c08f84e512c218444648415141a25bc4fa411f8006047c00081370bce10fc3048a0b065e27cc0018137023e000409a8961033a27d209bc003023e00042ff8a0c823f18242ff81370c26047a09bc003119223640f88137203a05aa08fc11f0006139c00188c911b2233c3b481f0823f000c08f88cd119223641bc81f1203a0f4c45585271845047e00184e71192203446c88d710f2233c08f80c902d64074463411f8006236427388d7040232f408f820d1199080600184e71192236446b8201119a114c0f8420d91ae178438642018006235c46c85a911923fdc29382010e1635542e885ec8403000c2128cd506f23fdc29384a707aa139c40688cb06de10dc2ac84ed0f1a13640188f80823f203465d8cbd0a4e047a0eac029005607320e8c0030a3a248a0dfc003078106c62b585f0827f000c0df410d8006043430381070c262fcc1a6813f036215a4239849f00a2038c02c805b049a1694100857d067207b4106814f07de103452281f102d6177c082865b0d1228720d8c003021a184c09f811581c60732086c107026204340e6802904ed04360018bf30c0e184c0868131036215ac2b48241038a033c0ea81d1024e0d5c0c588c911b207c41a1825702290d0e00183c30c210906098879b068506c600185ef036209021a1c02905f1041e1a1849d09ee0d542488107099513460e78356899709846cb8dd48923)))) (q (q (q (ReplayFast.packedGroup 6 0xf441e3812503561a2a002c0c30002009c0028559096e07441f3841512de0c72013c0050c2603ac080813b004e184c023837f0186000424880eb003202241b4811d0171011e002861301d6011c080c1c30845011e0f080278276009c211843f000a15640618019026a0f9c08081bd170a1924023842505be0de40f98147018600042568f411c7d07ce00085b3095a106c5d7809f089d06f606180010639051e0a38052808f030c08180190002399c24840278c2603ac0e18005800a126c06180010bfe12dc5f98ef901d6009c06b81ed0a4e105417240278bfe030c000857f00b60062002c1bd000a098c125806f0b2a115a002c5fd04c6030c00080270bfe10ec2bf80191f3200141e485f6800b035c01385ff018600042bf801901d63e6421180c3000217fc25b841507be1e543718da706d6149c6ed80ab037a0014172811e800b011c0be8004804f030c00084911d16030c00085ff096e035c075836b082a0f7c3ca86e719721b9466484ad0a8608d418e802702ba2f9c08f41c38276006409a8559018600041f382ff024506a60be815d03d20edc2cc81f2831f0dfc06b416182760062061c161003204ec4a980c301ae06a4211818f06d60d7c4ab833b1275063e0b080190276254c104855907c204c40c783e68353058400c813b12a608242ac83e102620f9c06180d706a6063e0a0891282c3058409a83e707c208240e1855882c3030c06b82090ab20f844a98fb50dde279c81589128187030c1f382090ab206a400c813b00ba254c08f818f1d1605820c7c2090ab20f8409d8953031e09646d8851483530f84104855901860f9c06681110c2603ac817842306fe1e640f081a91731030e104855907c2089c28a80c31225089e0de824e84130f840de822707ce044e0898de3049e082408f422787c2378c131811f0bfe254c489810504aa0d2c28a8e8b129a103c3314209842614520f4c1a1010905660178159014d06c60e784cc835f15742e481b481cb0da41ae8932810b11ac232845d08de11641f281c509ee00a419881e703d205f408f81b1044e3a4c0d780e5010a08220d7c46b08ca1174237845907ca13dc0e2833103ce05f40f481b1044e0fac17881ae844f1194237846b09ee0fac1b9845d09920b2c10883d9086e0f020d8c3e508ca11741088133044e0f640d7861b038a13dc2d280a70baa06c425e8250866339ec06c84b2861713dc17681a085fb128c250834482af065c0ab42ed839a13dc03980e30a2d04de09b84e2847b08f413d834f05531364000894084f30fe40c88278853f0dbc1284289875e10b40b6427382fa047a120c34900f104e61c580d6826f04dc09c41fd839a122406241f98ad60f020cdc3d507420a7c169418d84a2154409c4159831a03420a8c251014e0adc0d341378a9e029a062c1cd1dca071205ec2a901ad006600c8577018a14ac00080bd104a407429a40c5826a006205ec5ff0033056412081590aca00044128535103e181c03680190a561e1c0a080c506d6054200cc1590aca14d400c80bd02b2159400088250187095c70582610696047a00cc535033604dc06b81590aca000440f8db3018a103c00c88250b5e095c39c85910c0e01b41b584411c921b8c1e68da71aaa333c2c586b504c237543d88409018504de0ac8565000204dc00c419b8a6a05642b280011032207c6d980c5003220942d7825719561b8c3738d55197216442f583cd0336035c693820e833705642b28001026f1ce4127401982b215940008825103e14ac4b78b850f0e104437180c51032006409b80d682b30444089805f0a5e000439c8113023e093c10980bc827b106427a84f306e213e2036c06d0a4503d60ec81c48167137400088b880db06bc2fc809300da04f40d785ff03fa0564059858501d610741858e8b04e60e7c65583db0dc61b947bc866d1a420bb4727406d82b203d400081af0bfe07f40ac81f901d602cc2c28cab0dca352c4888ecb00d903d6745827281e717fc0d740b3835e17fc02d80b3000224440d781130166000445f81fd16fa17e407540b3866204f40fe80d707be06bc08983911f921b8c6d382890a92139417e8ddb035e152427285450a8204f40cd85f901d6056415181fd07be3f243738cb90dca3484284851105ce0eac326830b003a1a8472780f301ea02cc30285a4866306bc21d8ef904c63e64200889a851307f406b83df035e044c21d85270b3a0a2409e8391066219141298ef91f320f26307822e866304f40fe8fc90dca04040d785270616352c09e81fd085e3be47cc85a70b62139407583311b1e189c2be83bb04e50a262ce81fd01ae0f7c0d78113000222fc14486e303fa336c2db8001122235241e481af0a4e244477c8f990b62250c0758331082619b22dbc0011f8e24422cec1af1f3209aa2c2c939000213e2177c947000213820dcc1b905dd047673d811c850b07640e5400380060a120f7c00303dd160600185b68aff000c31140fb800603ea011c00300450076001801c8a5f000c2974565800617ba0dec0030379145600185148ab3000c3604533800614ca147c003051d155600186d084e7000c139419b8006066a20cc003083108f6001823c84bb000c12e453d800614f217ec00305f9154e001858484f7000c13d409b8006026a075c00301d5108e001842287cf000c1f345438006) (ReplayFast.packedGroup 6 0x184c036827f0c120012041c04d0891002e21f80690222002c0b98e8b0026114c29e821302f1002e09d823505820b640058083087e0f02041c0010225002e16c8235000a04ec2fe8083054a14f41fa8261001600ac014824b0f62009422a42d980d210fc08842c1887e01a415d8452846b01a421f860700da0dc41ed840f08861b9c65c82c1046a053412c86ef1b5203540558111087a075416c803d007e1c642b987ef0b2209e216cc13b04c20dd2160c43f0c0e01b40348057009a0f6c207837108861bbc6d489e702760b0422980d5022204946c242c1887e0aee0098110846b0f7c10182870575082e38c83d900c20782103c0bd040a0d120f1c5690fd607320b9c90d000205ca0bbc5ff0105051610581e280d303a40b0817700d2051429e8059023e14cc106805100b2038c1038ee71e3d081e1608049039a0dac0dcc49d00d905de0348059023e0834229816101ba14cc16c83df0d4a3f22034c06902c214ca034c14d028a14f402c811f041a0d7c034823301c6014402c8215009206bc37a81b880d308341ef814d08220d7c22186e51a42114c00980231aee05340a2853d041a114c0bb81730026051c1ef841106be110c3728d4b00b20144034820709da3d0c71185c30009081e02c81cd0ac235ba034c35f07be0ed437a848f091601a41038a50828b016408f820d00a20514229816101ba03a4071853307be3f2437286e719720b640a682351b6600143ad9047076a116c22f848b008508d61af8173046a31a216cc3df05b207c416f8daf0682370c03642d986a609420a2c16102890b4e309806c828b04c4299819100b2047c10680e905a601b41b584b1173231bc123814485a7051c299868d0bfa020a167c48f048505be0b783d881e7056c06b40cd81923752036c0f300d901860668060859b03341cb42cb819a0dda164c0cd073909560668254814303340504209819a0e62065c0cd0195044606681108033082400c4205840a0062106c20d0031027604e8018858f0e1400c40e181c20062073c0e7003103a60748018817f02fc00c4097812e0062071c0e3003101160228018826304c400c405180a2006205dc0bb0031037606e8018806b011c01a40ad87ae02b2037c26300dd0b1602385e28513096414442c38aea174a047c047011d034e02380d2835f12340d742bd88fe06d20f7c14903dd001e023800681f7179c07d423b808e08ea15ac0470a8d0ab602385248557011c228429d808e10d20d2c04703490a6e12c86248533011c2774297808e11c2146c047092d09e6023838e84ef011c28d426b808e146212cc0470579018615a806084ab0ad41cd424f856a0a5a121c2b5053908d615a829881af0b4c06b42318702035a113c2cd01ad087614680d684130e3406b42058706035a0f9c2c901ad078616280d683a30b0c06b41c38986035a0dec4b901ad06b616580d6835712fc06b419b858e035a0b8c2cf01ad013602680d680af015c06b416f855a035a0adc2ab01ad0556729835a829b10340008908828f19ac1ab413d89fe000449e408381060cca09dc2d907ed010e260804280df08c40374129808e0552093c2af1f55046e742820e822f0f547794101898e035a07ec00105ea0a3a076c0d707260062075c4450651016602c8018818710fc2ff814681270e2406b406d812601b4066811b022102de02383af06e605b202fc20509c5016e71a858f1c6a00cc2498c491af100de0168037092638d46718c491b66017c12140498b9603b201bc02d006e123c6788ce6806f39fc02489e3006d012601680470092016c13b40499b3237ea023c04903aa011c07e81b7066a1692024c117009202dc12881c5091a00ac0b8804701861434306801901d606fa061c5d50b9e012405b8251038a123401581710392084409980c3020215c4672840b0a3e0b7c304805f04d504063048049016e09440e2848d005605c415f80470186049c00d8101043a017c23c41278092071424681098056012c0b840b780920714246802b02e207241088133057e030c05b85cf0baa15ac08485710359042667283050a3d02de2e782110266011c0938305021202da093c56b00920714246802b02e2064c0e482110266030c1c3851f19ca01dc0f340b78c120442024c0470842012202ec19b024d0126014804701860174286861d06320c7c1868279016e06dc024812781ae100c2008b9317320adc29f411d8b9e14b202ec639008f038c023805d038a045e09980c30422173c285405d808e1234093404781c6011c09481cd00ba0472023c0e3039a045c06b8ce3034e011c0db80a68253045c07181cb039a1304061816d0a06002c09481a700b6035c02380a7090e0ebc25d8170808f0adc0234129892604a414d411781c6072c0e680c3022e05b420285290896408c6d98646822f073408b8f2f02b601f208bc11702530174267412780b201aa092c12702520dd208ec59102dd045e323859b0a0d04560a4814d0c39042e1f1836707dd040600c813d08f6000413d853b0b0903961ae836901ca000427e40c38186175c08540eb86da0d8c13d40c38bb6030c213842d0bae045400c8111044a04f423d811b0126000429d827a8187030c04085db039a10ac2168e35018609442eb80e9022e09a479b40c3885a011c31c80ae808f03a4128402799b635542f685eb0a4e)) (q (ReplayFast.packedGroup 6 0x18242fc806d085a09647298019056a0a6c08e86f505c202440ff80db0752004405240198012096400c8c7d0dea0a9c13c401980021454004825901b607ec2d18147001b074c0ab400784f216d47298007076100260008009046e1452004c0090b9a013c00c8609008e003412c842d01060cac17083f907fe00240278e5307b2056c1d44083809e089a006c083001a0bdc5db40839ca6100c1fe80ef02de1182027c0090f42002402785b50b620b0a027c2f70c0e1824661825501d100462548188801b10f4088400984f20fec17b800907b2066c2d24009885a35e4729800703ee0034008827907f60bdc3048047001202dc121825f1a1a0a741ec809d094e013c0d9822f0256079a027c19700c100260008515001a0044004848703f50026023800902be124c14e80610139010e25880138c0e01b2004c259008e03e424a400380ae004a000c043009e0024309806d086e000403c821107b20d7405e800280d70e9c1ec404f8086037c004404382c2002200ec18d09c5004e026801a801300040048e5300d6004c00e804f078500760218005003a03dc2c1876f001501ae004805280d304042d2404f89f6098402b808280130024034804f00da0dac0748250809f01a400e83dd00860014511834d0322394c02c811f009e002400e83dd00860014511834d002604fc2fe801d19561b8c341801307ba010c00280010016008c2908f791f7613b42be84d7043501a615d800880ab1c640304009800200741ee8043000a288c1e181910a02015408f8009009f013c22d806b04222912027c04f036e0224035404f842e0bb41d584df010900260218001003a0f740028a230786064402a811f00121404027816500c203740718069012e04c42aa81670016067419c83a30275025e6df8d0d02b101a61d383ff080609b400d404f823e064410b812103d216540a7804f148900260088009012e011202ac05500d1025e17c811080d3000400e83dd0086001451183c30a0201641fa8110808717e4021405382220832021c04300a6064402385911ca601a412e82790802085c0b38d2b051101a6303806d00860074655841b00a6394c2c886e3002610bc1cf80010016008c2c585a5012e25bc2d7810f09ba1a2c16a8069058a04a425184a1024e04ac19f406980a616442d280d30086394c009825b1bc201a204bc0530b22010c303806d06ca16942c580010026008c069801d1956106c72986e719721b8c6d381910136025c12d8de100d2138405a82b9035502d6048804704be05b41f8853707b20d6c15081a11dfa13aa04bc4af0b160b1409481bd04a6046a021c0530b22034c00083390a020fd400585550a3a010c0c181db0459010e005859101a6000428083f50aaa16bc01185a50b16181c0368047003a106c1cf82c504b6378403484d9021e048c27a809d008501a6048825b008e01a2048c3f3080a05b2034c46300d217a400d8181018e08bc168807f83ae13da034c19f00fe044404b4053803a106c000805301ee16041e18355039e0d0a029c053003a32ac3728d212016002a00ec001003a134c03480910bf20244745849b016a0a4c1dd80010a02161c1d940b58516138c76d849b04c6285c1be409180a636cc1e040698002007426985fd065e3a2c1e1401d8016004c0008069003a0d646e884d50bfa01b42cf86e51a96372c040c5f9000901a6081841500d217f430380050b5a02440e18e4f010203f405a86e30dca1a0c6a58d8f1f1e15f427681cb03e206646d0823e816b10bc78b8447077e02d207ec0fd1ba204f20e1c607000a348432986e50e523c5c6c783df0afa070c2d2406980d2081e678800480d302442d6806d082a01a46b783b90afa0fcc2e287271ae2111c2cf8ba9069208f412e80bf1c0101a604885ad0b7a01b420a820709c63ddc2e3848b07be1c9c7478d71088e2ea4034823c840f01b41d084f104ba098c65f8e8b0f622e9c24d878883e30d340e58199048a08fa048c00b01220f7c10e8774831f12340354003831e18c40018110839f25bc005418f839e04440e784dd0bfe1824270818f0995073e09a8002831f06740054177894e19da045c36f011505ce67480ca82c70c441da407380e63a920a6c7eb036e12942748c81039e092c0214147814a15bc036413b848e19d2089c1c300d903ee0de80f281d702f40c78654818707cc1ec408988ba0802034c0bf040d00f601e80608017002c2998177001614cc034808901860534309806d01d60de40f8902f026a051a075c00b0a66030c0a6861300da02240348135028e40bc0f882df01d602f46148cd51caa1c42075c00b0a6601a406fc61300da0dbc03c40c3801614cc309800b0a6601b4034836900f102260058533086e01a42298135028e008c08981f1018605cc06f814d0112063c05e80eb07b2094c1ff822f067e077c1a04089801614cc229806901be0534044861300da030c0b98135004604ec31e86cf023e14f430481a9000a03ec13840eb8c2601b41b48089083610cc304800501f613c401386490d661c746c685c105f5037e005853308a6044c0f8861300da030c0b9841b0bce04d40118147086604ec034842505be058c1bc8609000a03ec19782710a7a06a408f80df04a6395401382a1017a1a7c1b784b105d5037e11580df049603aa089c00b0a6604d4011814700d2) (ReplayFast.packedGroup 6 0x3462a683008197153416440c38a9a0b3205fc54d041102ee0f1806c817315340fe4017802e01b2057c54d08f50276236806c812b04340364093893201b2047c22500d9021e1d6806c810b1154036407d8a9a0ab203dc50f00d901de2a6828c80e715341354071893e01b2037c5fd00d901ae2b1806c80cf157c0364065898a01b202dc53900d900fe25a806c807b15342a5403b8ad201b2010c54d07810066007800702ba004418c8031078a0ba41444015802a0014304800f0022005400283190982027c09f83f5000d005600883190982003c04c85bd0032003c00a81c70022061c04f800d007a018401f818b0ada008421b803584220f62010c00d04aa06247b64015830e00540078011013e00340d98021007a079c168856700da12c40534021801e00442de83190982026400cc139012607cc00183a70031005600883190982003c04f800d1d2e008401d806101850046007800d002a11f401a8065027200440e6816900b5019601a800f002a11f4036828508fa07342438136806b11340078031002a11f4366800d1baa044200ac035048215b4007849d0396067c11c82bf039a00c4294800d0222005416d8007011e0f140ae811b030a01460ac811e802b00d4120856d001e12740e680310c6a04e41bd800d022210f41ec8c9f002a1dd42d284671cad00d6120800d022210f40078031006a099c2df825500a2394c24d85f717160e94061405184820034088800f006200d42df825504ce10f42fc80511ca61694085819b0bee1a441ec40518b12003c120803100de00d61e08051000d0056006832d02ba0152007c067001e0c5400a800d00ca12340c781930ad600d411d82ad03ce07940bd8077025a032c2d5837900f90196032800e80cf003c0e48065838e021426f856b05321692007c015039a07541248015008e001400680a900da04e400b86cd039a06dc05381d509c6011c00280a903960afc6f0829100ca003c0308187032611d4043814301a101960d1801b08ba042200ac00d0632075426080a100e2005422683ed027d01462c8829c801b03a40064045893a01ca006c051001a005c02280a704a2069c15b820c80a301b4006804500be0bc40d282ad0916094407180a701ea069c0578065010d003602282e7013a02fc24e806d001a00240da805102ea176403d80b908ee019c04a84b100c7016408f4051814e069c057806300ce037a006c2f1001a0712022c0590206027405d81c5033e0afc07c8481093a047c028820d008a0c0400d84a3094a1dc403540bb8056040c04e80f9036a002400f80bb032a03c205dc0bb1f2103c604e82bf036a08540c88009023a1c645e7801f0036041c10c80f0823b0fc41ff8324820f027410a81910e320afc10a801b0af636fc222410381f206dc042c4810ad20a5c11d808481f3038c24180bf813a01ce081832680b700ec0304037805a00c40838147001200dc02d84370876064408683c080b701cc08380090316060c018805b00e6061c00481e9029603e41ea84ab017d00de12c8036817f0f6410581e1174e0ed405f8f7c820f00c402d80731cfe047400481e905ba061c0b88e8d0742041c1ad87711b7d041e23381070601047600481e905ba12941ad8e8d0b0e0eea080cdbf060103e6783835a81cf051c24e82f100d901ce018805b00e6047c01682b080e709cc08f803100b600b408e80090062016c0f484291af208b42cc814e80b7122c24281468063089c004803101ce03e40e6856b01ce016a018c00901f200c412082c9049e11cc039403184820444004810100620a5416482cb0b7e073415581f8824307ec10b80ee80b70734245805b19e2093a080c10100e7002407c8072820700240e641018916058a062c0db009d01ce0e684f7006201ca034c597059d016e1da8031018900ce0e0805e8013040437a8121024e002403480590dea0c0c1878313062200cc02d824d0292012c058849b0aea054c0e540b1822210f4092840a80130024034c1210202124c01986f500d20eec121400982420024184831b093a049c019810100b61bd4126814900960f04289849b0816040c02c40098202048400481270dea00cc24981490252090c21485870096048c0aa809d08c204440ca843d1cd602c40a34129820206fc37a412782021bd40df8121092600cc12183bb0242124c019844d0486184c036810100b61bd412685a300be012c2c3813502c210dc0a4827d088a049c0fb82f2824f005466b8d0d094e0abc06581e68247002419482e102a9048608086f5092600cc08ec3b5037d016e003805a821f08c40364101820238d42cb849300660ed40c8824d021d046e10c8e6a821f16940e883d88203124c0198101032209340f083d882170f042d281bd0745040e092811082033f4c12140fd83b2033a07bc37106ba0aa2000c001021503be000851480cb000403240958002025206fc0010729036e000835081a7000428240c78002139a05bc001129102d600083ee815b00044a740a580020f8a04bc0010795022600083d2810700044aa404f80020ef200cccbf078100460af81cc8013099403680090942017a004c265003a01b2003c6070022001c2c680090c1217e42168259009e0ffc1fc8405080e0b7c0ff842d04b20062027ccf1085a0964023829b0646027c158401987b202b40a340118012))) (q (q (ReplayFast.packedGroup 6 0x3600780b5004a00340098253025e096c276817900360072009d01700150036007857d0b1e0032007c019002e00ac098800f002e001400585f9203a004a00bc0190016005c007800102c22df402d40178032000409840118bfe0222003c5d500d100060038079005e004408f8001095e08cc0778057003e3a2c2d2805500ba15f42c886e5000a352c6b0800a8003004408f823301de044421e8057003e002400b8e8b048e015402e86e51a962e641ec80010b4a15f42c8800b1ac20012000c0010359005e00f806b000600c40f9904700ba1bbc3748da90e1e035400b80ab0a4e045c1ec405f8b46024202bc05b00ca09440888261045e06042a9806b0006032402b83748013011c004800480570014015860900b500ae00285f90026002c02f8cf10055017e12b805e8003028c00040718e260002037c0d10001000e00180cb000101b60008003018501ae0008003017d01a600080030171019e000800304790196057800080c3167c000405f8566000202ec0030501016e001827a80ab000c7f8405185ca0002026cfa70001012e19b8000809308a400040458d8a0002020c2b9000100fe70a8000807b107c000403b9746000201ac00100062db2019c4f1000100b60018cf9000100ae001846880530d84000402586ca0002010c3690001007e1b88000803b155c000401b8962000200cc0030149005e2ad8000802b00840004013800604f2007c003051d0026001800100ee02a2003c00100060dbc1b4837104f602940728349026a0a3c003813d017a10e41ec83ff011a05aa003c00100060dbc1b4837104f603ac0724001800e000416981108003000c03780090002003c09a8007014a02d44f286e51a96094416580890026044c0028d390b49003e001800104a2043c00480a505a602d453886e30d0601bc0448013000a16a4007800b04c20334115807b01fe3ba2007c111000d00060018009000e0b4c000400985a6003c005800900de020c12b8118801f001c1698261022100260048013000a2f3400540098006001c0078013000a01bc09e8629002a088c00489e50dde279c1378253208e08ac0568fb904d10056001843f000e01bc09e89e50dde279c7d9811f0023382c088400f8006001c037813d13ca1b946a58013000a104c0058d610afa023a006c203012d001e00180e901c60374009800d001e001c0c1805b03ce051c15e82770129001e00780e301ba03a40068013000e051c00881c503ce00ac0be82148023000c15e84df0b4a12240a7809c801f038c007800780ce001a007c00301c6037415f80e9001a051c0078277030606a40f381af02ad003e07180dd057e03a40068147001e07140f3817d031e01c4100400f81c6037415f800d09be0802006c2bf007601ac05d803f0b4601940e681cb0126053404281b103d5001e13a81ca8007003c00d8017002200642128007001a05240048015003e0c9c19280f305c600ac0df8445000607d410a400d8036003c0198011001a07140e982f0801b001c0df801c800f001c019800d06de003c090804901de00a40168068800f00640078425086e001c0088017001a002400a801f179e04741928d8b05c605cc0158035004a16840304035803210dc38c40198032001e0088017000e00dc00480f5001e033c00640338022005c0078044800f0044007800d026a005c19381b9000e00842df80f704a100960bb83d88023006c007801105a6009418f805e804b00442ff804100220094169801b001e00341ea808b01ad009600b81bb0096047c012803307ca00d401e804d067a3b72026c0330022009400d8cd503be055a01ec01105a610dc01284310079012e0128011084a003c1698437002e027c00d800d030e0104186805d0e32018406b80fb017a01b2020c01105a6006c007805e806b00940ee801b02ae00ce00882d3002e006c00780328023003400b801b002206e40038025006a044403f80090eea01047358fb90b49010600b801b002206e42608025006a0774230804b00a100d6007800d002e044421e801b002206e4260809f008200d4298812500121bfc0ab4035801a044438a8024802300440038021004a00342a480f6804b006c007801701cd007608f801b0315005e006801d05a6005c00d8057022201340f781251baa003c00e8017001a0b4c08881bf00ae036406080870049005e00e80170053006c0078150803b003c00d805f003a003c006801b063e00a4190807302a204cc1088251014e12f402a80bd00da17cc01a40558036003c06b403580ea028200ec01b001e017c007800d003a01f407e81c4803b006c00782f08037006c003801d00aa06b401a405580360034007829e803b10dc21d80208037003c006801b087a019408982110076384402a401b85a60066088800c802b003c00481b5064d00460078250800f0964009800f00be001c00884a10b2209642168115001e05b414182888023003c12c801d0025003e0078015023d003e120800f0032378c010400f8022003c0788319098200641838317013e026406f800d0096006c1d3811101620ee4735849b00ca164c2bc84f71cae1692078c00f02ba071c00883190982027c00681110096049403284d102ad00660088319001e001c0ae830b022a0064233817f076d037e007803081471534080406d8a9a028a022c04500d9) (ReplayFast.packedGroup 4 0x9e01f8002804b050400140239c5e003a010c203001d007e720800e803b3524001401b850e003a00cc411001d00560008206800f00440718015039a001c090401580220834008801500c6003c014801b18dd0056008848701ba016417e806e8003003c00a800100420582000c2510002006400a806d02c100660018019002900060018015000203b200cc001058d00562de8019002a003c01984e30b7a00b426d80351df1006600780331d5e138a008c00100050036030800e8007003c0018089001a00cc040400d800602240068011016a01c400d81ec8023000c008400d800602242ff800f0032001405a80610dca1ba46a5870f00a602d4007841d001a002c32c85a48033000c2fc8088801b003c001808901a612bc0de81ab008a0e8c2938e1c8007003c2f3800b0b5e007405a84110006013c06280231a89000e005801d016a004c0638003017a10e477880cc8007003c005801d016a004c063841100320fa437186e91aaa1c3c00f804f04c20324098800d00063fa200fc00f0016007405a841107d21b8c3738cb90dca33241ef8013018e009400c80470b5e179c21980db020a39c401383cd0062388c00b8096803b182400cc00b0bce005400c8135170a013a00cc00f000a1c740254017801e105c01c80488027003c20882d70075)) (q (ReplayFast.packedGroup 3 0x2c00080110261000600480050aaa004400a821f0036007c01080290afa02cc003803101c2000408f8221005d00060048001000e00c400d803d0dce32e400c804300a201340078c6b0a4e13b4150805f068d00160008011000a17e409885550136004c0594005840a001a001c001000a00440168003055217e404180270d3e1b2410682a3002e005405b40038056000400480670006149c01b8e23004a004417780ad00520832001c00d0dc6369c66d800305de008c1e7801d00150096012800a805f0514077402d800e0044074402b8bf20002002c01102c100060008004801f083c00740298082003a001ce9b0005) (ReplayFast.packedGroup 0 0x1801102c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28281 : (runProg 6 (evenMask 217) (s28281,get4 s28281 0) p28281).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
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
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [18, 23] [40] 0 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h24 h30 h64 h74 h76 h78 h87 h88 h91 h92 h93 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u107 (R u76 Z2278 76) 107) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have u75 := (R u107 (R u91 (R u76 Z548 76) 91) 107)
  have u80 := (R (R (R u76 (R (R Z614 u74 74) u75 75) 76) u92 92) u108 108)
  have u68 := (R (R (R u76 (R (R Z615 u74 74) u75 75) 76) u92 92) u108 108)
  have u4 := (R u68 Z141 68)
  have good : Claims4 f s28281 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4708,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1315,(R Z5371 u93 93),Z1315,Z1315⟩,⟨(R u109 Z2323 109),(R (R Z7251 u74 74) u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨Z247,Z4867,Z247,Z247⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5604 u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2549 113),(R Z7703 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3583⟩,⟨⟨(R u45 Z622 45),(R Z5125 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1969,Z5766,Z1969,Z1969⟩,Z2764,Z3818⟩,⟨⟨(R u91 (R u87 Z979 87) 91),Z5237,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z2081,(R (R Z6401 u24 24) u88 88),Z2081,Z2081⟩,Z2963,Z4254⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4764 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1356 u74 74) u92 92),Z5433,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u45 Z2339 45),(R (R Z7430 u24 24) u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3322⟩,⟨⟨(R Z294 u78 78),Z4894,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1784,Z5639,Z1784,Z1784⟩,⟨(R u113 Z2602 113),(R Z7784 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3653⟩,⟨⟨(R Z748 u16 16),(R Z5153 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1989,Z5788,Z1989,Z1989⟩,Z2784,Z3875⟩,⟨⟨(R u87 Z1072 87),Z5268,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6480 u24 24) u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u43 Z3016 43),Z4452⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4789,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1492,Z5464,Z1492,Z1492⟩,⟨(R Z2456 u64 64),(R (R Z7508 u24 24) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3399⟩,⟨⟨(R u87 Z340 87),(R Z5071 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1863 u4 4),(R Z5720 u93 93),(R Z1863 u4 4),(R Z1863 u4 4)⟩,(R u124 Z2669 124),Z3689⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5173 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2044,Z5831,Z2044,Z2044⟩,(R u87 Z2828 87),(R Z4008 u93 93)⟩,⟨⟨Z1140,Z5292,Z1140,Z1140⟩,⟨(R u43 Z2212 43),(R (R Z6959 u24 24) u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3179 u64 64),Z4566⟩⟩,⟨⟨⟨(R u68 Z190 68),(R Z4849 u93 93),(R u68 Z190 68),(R u68 Z190 68)⟩,⟨(R u91 (R u87 Z1615 87) 91),Z5493,(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u113 Z2509 113),(R (R (R Z7657 u24 24) u30 30) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3491⟩,⟨⟨(R u80 Z388 80),(R Z5093 u78 78),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u109 Z1924 109),(R Z5745 u93 93),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2718 113),Z3756⟩,⟨⟨Z923,Z5198,Z923,Z923⟩,⟨Z2061,Z5871,Z2061,Z2061⟩,Z2869,(R Z4174 u78 78)⟩,⟨⟨(R u87 Z1194 87),Z5318,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u45 Z2299 45),(R (R Z7070 u24 24) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3202,Z4626⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4732,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1322,Z5378,Z1322,Z1322⟩,⟨(R u109 Z2327 109),(R (R Z7261 u30 30) u74 74),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨Z262,Z4875,Z262,Z262⟩,⟨Z1754,Z5609,Z1754,Z1754⟩,⟨(R u113 Z2553 113),(R (R Z7737 u30 30) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3596⟩,⟨⟨(R u109 Z659 109),(R (R Z5140 u78 78) u93 93),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1975,Z5770,Z1975,Z1975⟩,Z2772,Z3825⟩,⟨⟨Z991,Z5243,Z991,Z991⟩,⟨Z2086,(R (R (R Z6454 u24 24) u88 88) u92 92),Z2086,Z2086⟩,(R u124 Z2976 124),Z4296⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4771,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R (R u91 Z1408 91) u92 92) u123 123),Z5439,(R (R (R u91 Z1408 91) u92 92) u123 123),(R (R (R u91 Z1408 91) u92 92) u123 123)⟩,⟨(R u109 Z2360 109),Z7442,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3328⟩,⟨⟨(R Z299 u78 78),Z4903,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u107 Z1815 107),Z5646,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2614 113),(R Z7792 u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3661⟩,⟨⟨(R u80 Z753 80),(R Z5159 u78 78),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1993,Z5797,Z1993,Z1993⟩,Z2789,Z3879⟩,⟨⟨Z1102,Z5272,Z1102,Z1102⟩,⟨Z2155,(R (R Z6534 u30 30) u92 92),Z2155,Z2155⟩,(R u45 Z3108 45),(R Z4524 u93 93)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4798,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R Z1566 u78 78) u93 93),Z5468,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7601 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3451⟩,⟨⟨(R u87 Z346 87),(R Z5078 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u68 Z1870 68),(R Z5727 u93 93),(R u68 Z1870 68),(R u68 Z1870 68)⟩,Z2677,Z3707⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5178 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2049,Z5841,Z2049,Z2049⟩,(R u87 Z2833 87),(R Z4130 u78 78)⟩,⟨⟨(R Z1144 u88 88),Z5299,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u43 Z2218 43),(R (R Z6975 u24 24) u88 88),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R Z3183 u30 30),Z4573⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4853 u93 93),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1625,Z5499,Z1625,Z1625⟩,⟨(R u113 Z2513 113),(R (R Z7667 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3501⟩,⟨⟨(R u80 (R u68 Z397 68) 80),(R Z5097 u78 78),(R u80 (R u68 Z397 68) 80),(R u80 (R u68 Z397 68) 80)⟩,⟨Z1947,(R Z5752 u93 93),Z1947,Z1947⟩,(R u113 Z2726 113),Z3761⟩,⟨⟨Z928,Z5207,Z928,Z928⟩,⟨Z2065,Z6076,Z2065,Z2065⟩,(R u128 Z2877 128),Z4204⟩,⟨⟨(R (R u87 Z1198 87) u88 88),Z5322,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u45 Z2310 45),(R Z7191 u74 74),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3232 u64 64),Z4652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4755 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1330 u30 30),Z5391,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u45 Z2331 45),(R (R Z7411 u24 24) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u128 Z3306 128)⟩,⟨⟨Z269,Z4881,Z269,Z269⟩,⟨Z1771,Z5613,Z1771,Z1771⟩,⟨(R u113 Z2557 113),(R Z7755 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3616⟩,⟨⟨(R Z693 u16 16),(R (R Z5144 u78 78) u93 93),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1981,Z5775,Z1981,Z1981⟩,Z2776,Z3830⟩,⟨⟨(R (R Z1012 u4 4) u24 24),(R Z5259 u93 93),(R (R Z1012 u4 4) u24 24),(R (R Z1012 u4 4) u24 24)⟩,⟨Z2091,(R (R Z6464 u24 24) u88 88),Z2091,Z2091⟩,(R u124 Z2985 124),Z4330⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4776,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u91 (R Z1412 u75 75) 91) u123 123),(R Z5455 u93 93),(R (R u91 (R Z1412 u75 75) 91) u123 123),(R (R u91 (R Z1412 u75 75) 91) u123 123)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7453 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3378⟩,⟨⟨Z307,(R (R Z5062 u78 78) u93 93),Z307,Z307⟩,⟨(R u107 Z1828 107),(R Z5709 u93 93),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2647,Z3670⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z5164 u78 78),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z2012,Z5816,Z2012,Z2012⟩,(R Z2809 u23 23),Z3883⟩,⟨⟨Z1126,Z5279,Z1126,Z1126⟩,⟨Z2177,(R Z6578 u30 30),Z2177,Z2177⟩,(R u109 Z3134 109),(R Z4536 u93 93)⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z4811,(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,⟨(R Z1571 u78 78),Z5475,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u49 Z2492 49),(R (R (R Z7644 u24 24) u88 88) u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3456⟩,⟨⟨(R (R Z375 u4 4) u16 16),(R Z5082 u78 78),(R (R Z375 u4 4) u16 16),(R (R Z375 u4 4) u16 16)⟩,⟨(R u68 Z1882 68),(R Z5733 u93 93),(R u68 Z1882 68),(R u68 Z1882 68)⟩,(R u49 Z2688 49),Z3713⟩,⟨⟨Z883,(R Z5183 u78 78),Z883,Z883⟩,⟨Z2053,Z5855,Z2053,Z2053⟩,Z2843,(R Z4150 u78 78)⟩,⟨⟨(R u87 Z1186 87),Z5305,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u43 Z2224 43),(R (R Z6980 u24 24) u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u128 Z3188 128),Z4584⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4858 u93 93),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5505,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2518 113),(R (R Z7674 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3524⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R (R Z5116 u78 78) u93 93),(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨Z1956,Z5756,Z1956,Z1956⟩,Z2748,Z3769⟩,⟨⟨Z932,Z5213,Z932,Z932⟩,⟨Z2069,(R (R (R Z6188 u24 24) u74 74) u88 88),Z2069,Z2069⟩,(R u49 Z2902 49),Z4224⟩,⟨⟨(R u91 Z1283 91),(R Z5341 u93 93),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R u109 Z2314 109),(R Z7200 u74 74),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3237,Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4760 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1342,Z5410,Z1342,Z1342⟩,⟨(R u45 Z2335 45),(R (R (R Z7425 u24 24) u30 30) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u128 Z3314 128)⟩,⟨⟨Z283,Z4889,Z283,Z283⟩,⟨Z1779,Z5626,Z1779,Z1779⟩,⟨(R u49 Z2579 49),(R Z7774 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3620⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5149 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1985,Z5781,Z1985,Z1985⟩,Z2780,Z3866⟩,⟨⟨Z1042,(R Z5263 u93 93),Z1042,Z1042⟩,⟨Z2099,(R (R Z6470 u24 24) u88 88),Z2099,Z2099⟩,Z2990,Z4368⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4782,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1487 u30 30),(R Z5459 u93 93),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7477,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3392⟩,⟨⟨(R Z324 u23 23),(R Z5066 u78 78),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1858,(R Z5713 u93 93),Z1858,Z1858⟩,(R u124 Z2662 124),Z3677⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z5168 u78 78),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z2021,Z5826,Z2021,Z2021⟩,(R u87 Z2820 87),(R Z3978 u78 78)⟩,⟨⟨Z1130,Z5287,Z1130,Z1130⟩,⟨(R (R Z2203 u74 74) u108 108),(R (R Z6908 u30 30) u74 74),(R (R Z2203 u74 74) u108 108),(R (R Z2203 u74 74) u108 108)⟩,(R u109 Z3145 109),(R Z4551 u93 93)⟩⟩,⟨⟨⟨(R u76 (R u68 Z184 68) 76),Z4832,(R u76 (R u68 Z184 68) 76),(R u76 (R u68 Z184 68) 76)⟩,⟨Z1582,Z5483,Z1582,Z1582⟩,⟨(R u49 Z2505 49),(R (R (R Z7653 u24 24) u30 30) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3464⟩,⟨⟨(R u68 Z380 68),(R Z5087 u78 78),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u45 Z1904 45),(R Z5739 u93 93),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u113 Z2708 113),Z3733⟩,⟨⟨Z906,(R Z5189 u78 78),Z906,Z906⟩,⟨Z2057,Z5862,Z2057,Z2057⟩,(R (R Z2864 u24 24) u64 64),(R Z4166 u78 78)⟩,⟨⟨(R u87 Z1190 87),Z5312,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R (R (R u107 (R Z2241 u75 75) 107) u108 108) u123 123),(R Z6997 u92 92),(R (R (R u107 (R Z2241 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2241 u75 75) 107) u108 108) u123 123)⟩,(R u128 Z3197 128),Z4592⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4862,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u128 (R u80 Z1667 80) 128),(R Z5600 u93 93),(R u128 (R u80 Z1667 80) 128),(R u128 (R u80 Z1667 80) 128)⟩,⟨(R u49 Z2527 49),(R (R Z7679 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3557⟩,⟨⟨(R Z483 u12 12),(R Z5120 u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1965,Z5761,Z1965,Z1965⟩,Z2755,Z3810⟩,⟨⟨(R Z960 u27 27),Z5218,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z2077,(R (R Z6302 u24 24) u88 88),Z2077,Z2077⟩,(R u113 Z2937 113),Z4236⟩,⟨⟨Z1307,(R Z5366 u93 93),Z1307,Z1307⟩,⟨(R u109 Z2319 109),(R (R Z7238 u74 74) u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u128 (R u124 Z3291 124) 128),Z4704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4716,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1316,(R Z5372 u93 93),Z1316,Z1316⟩,⟨(R u109 Z2324 109),(R (R Z7255 u74 74) u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u128 Z3299 128)⟩,⟨⟨Z249,Z4868,Z249,Z249⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5606 u93 93),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2550 113),(R (R Z7733 u30 30) u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3589⟩,⟨⟨(R u45 Z628 45),(R Z5126 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1970,Z5767,Z1970,Z1970⟩,Z2768,Z3820⟩,⟨⟨(R u91 (R u87 Z980 87) 91),Z5239,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z2082,(R (R Z6402 u24 24) u88 88),Z2082,Z2082⟩,Z2965,Z4256⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4766 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1357 u74 74) u92 92),Z5434,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u109 Z2356 109),(R (R Z7431 u24 24) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3325⟩,⟨⟨(R Z295 u78 78),Z4896,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u43 Z1789 43),Z5642,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2604 113),(R Z7787 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3654⟩,⟨⟨(R Z749 u16 16),(R Z5155 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1990,Z5789,Z1990,Z1990⟩,Z2785,Z3876⟩,⟨⟨(R Z1093 u93 93),Z5269,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6484 u24 24) u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u128 (R u124 Z3089 124) 128),Z4468⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4793,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1556,Z5465,Z1556,Z1556⟩,⟨(R Z2457 u16 16),(R (R (R Z7569 u24 24) u30 30) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3412⟩,⟨⟨(R u87 Z342 87),(R Z5072 u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1866,(R Z5724 u93 93),Z1866,Z1866⟩,(R u124 Z2671 124),Z3690⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5174 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2046,Z5834,Z2046,Z2046⟩,(R u87 Z2829 87),Z4026⟩,⟨⟨Z1141,Z5293,Z1141,Z1141⟩,⟨(R u43 Z2213 43),(R Z6962 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R (R Z3180 u30 30) u64 64),Z4568⟩⟩,⟨⟨⟨Z194,(R Z4850 u93 93),Z194,Z194⟩,⟨(R u91 (R u87 Z1616 87) 91),Z5495,(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u113 Z2510 113),(R (R (R Z7658 u24 24) u30 30) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3495⟩,⟨⟨(R u80 (R u68 Z390 68) 80),(R Z5094 u78 78),(R u80 (R u68 Z390 68) 80),(R u80 (R u68 Z390 68) 80)⟩,⟨(R u109 Z1925 109),(R Z5746 u93 93),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2719 113),Z3758⟩,⟨⟨Z924,Z5202,Z924,Z924⟩,⟨Z2062,(R (R Z6056 u24 24) u88 88),Z2062,Z2062⟩,(R u128 Z2871 128),(R Z4182 u78 78)⟩,⟨⟨(R (R u87 Z1195 87) u88 88),Z5319,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u45 Z2300 45),(R (R (R Z7109 u24 24) u30 30) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3203,Z4628⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4751 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1323,Z5380,Z1323,Z1323⟩,⟨(R u109 Z2328 109),(R (R Z7263 u30 30) u74 74),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨Z263,Z4877,Z263,Z263⟩,⟨Z1756,Z5610,Z1756,Z1756⟩,⟨(R u113 Z2554 113),(R (R Z7739 u30 30) u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3613⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z5141 u78 78) u93 93),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1976,Z5772,Z1976,Z1976⟩,Z2773,Z3826⟩,⟨⟨Z993,Z5245,Z993,Z993⟩,⟨Z2087,(R (R (R Z6456 u24 24) u88 88) u92 92),Z2087,Z2087⟩,Z2979,Z4312⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4773 u93 93),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R (R u91 (R Z1409 u75 75) 91) u92 92) u123 123),Z5441,(R (R (R u91 (R Z1409 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1409 u75 75) 91) u92 92) u123 123)⟩,⟨(R u109 Z2361 109),(R (R Z7444 u30 30) u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3372⟩,⟨⟨Z300,(R Z5057 u78 78),Z300,Z300⟩,⟨(R u107 Z1818 107),Z5649,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2617 113),Z3663⟩,⟨⟨(R u80 Z758 80),(R Z5160 u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1994,Z5803,Z1994,Z1994⟩,Z2792,Z3880⟩,⟨⟨Z1105,Z5273,Z1105,Z1105⟩,⟨Z2171,(R (R Z6536 u30 30) u92 92),Z2171,Z2171⟩,(R u45 Z3113 45),(R Z4528 u93 93)⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),(R Z4802 u93 93),(R u76 (R u68 Z175 68) 76),(R u76 (R u68 Z175 68) 76)⟩,⟨(R (R Z1568 u78 78) u93 93),Z5469,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R (R (R Z7633 u24 24) u88 88) u92 92),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3452⟩,⟨⟨Z348,(R Z5079 u78 78),Z348,Z348⟩,⟨(R u68 Z1873 68),(R Z5730 u93 93),(R u68 Z1873 68),(R u68 Z1873 68)⟩,Z2681,Z3708⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5179 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2050,Z5842,Z2050,Z2050⟩,Z2834,(R Z4132 u78 78)⟩,⟨⟨(R Z1145 u88 88),Z5301,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u43 Z2221 43),(R (R Z6976 u24 24) u88 88),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R (R Z3184 u30 30) u64 64),Z4574⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4854 u93 93),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),Z5501,(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z7668 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3510⟩,⟨⟨(R u1 Z414 1),(R Z5098 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1949,Z5753,Z1949,Z1949⟩,Z2731,Z3762⟩,⟨⟨Z929,Z5209,Z929,Z929⟩,⟨Z2066,Z6080,Z2066,Z2066⟩,(R u128 Z2880 128),(R Z4211 u93 93)⟩,⟨⟨(R (R u87 Z1199 87) u88 88),Z5323,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u45 Z2311 45),(R (R Z7192 u74 74) u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3234 u64 64),Z4656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4757 u78 78) u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1332 u30 30),Z5396,(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u45 Z2332 45),(R Z7414 u30 30),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u128 (R u124 Z3307 124) 128)⟩,⟨⟨Z270,Z4882,Z270,Z270⟩,⟨Z1774,Z5615,Z1774,Z1774⟩,⟨(R u113 Z2558 113),(R Z7757 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3617⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z5146 u78 78) u93 93),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1982,Z5777,Z1982,Z1982⟩,Z2777,Z3831⟩,⟨⟨(R u68 Z1018 68),(R Z5260 u93 93),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z2093,(R (R Z6466 u24 24) u88 88),Z2093,Z2093⟩,(R u124 Z2986 124),Z4332⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4778,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1424,(R Z5456 u93 93),Z1424,Z1424⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7455 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3384⟩,⟨⟨Z309,(R Z5063 u78 78),Z309,Z309⟩,⟨Z1833,(R Z5710 u93 93),Z1833,Z1833⟩,(R Z2650 u60 60),Z3671⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z5165 u78 78),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z2017,Z5818,Z2017,Z2017⟩,(R Z2810 u23 23),Z3884⟩,⟨⟨Z1127,Z5280,Z1127,Z1127⟩,⟨Z2178,Z6632,Z2178,Z2178⟩,(R u109 Z3137 109),(R Z4540 u93 93)⟩⟩,⟨⟨⟨(R u68 Z179 68),Z4812,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨Z1572,Z5479,Z1572,Z1572⟩,⟨(R u49 Z2495 49),(R (R (R Z7646 u24 24) u88 88) u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3458⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z5083 u78 78),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1884 u108 108),(R Z5736 u93 93),(R Z1884 u108 108),(R Z1884 u108 108)⟩,(R u49 Z2693 49),Z3719⟩,⟨⟨Z894,(R Z5185 u78 78),Z894,Z894⟩,⟨Z2054,Z5856,Z2054,Z2054⟩,Z2846,(R Z4152 u78 78)⟩,⟨⟨(R u87 Z1187 87),Z5306,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2225 43),(R (R Z6992 u30 30) u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3191,Z4585⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4859,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),Z5508,(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2521 113),(R (R Z7675 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3525⟩,⟨⟨Z466,(R Z5117 u78 78),Z466,Z466⟩,⟨Z1959,Z5757,Z1959,Z1959⟩,Z2749,Z3773⟩,⟨⟨Z933,Z5215,Z933,Z933⟩,⟨Z2072,(R (R Z6194 u74 74) u92 92),Z2072,Z2072⟩,(R u49 Z2908 49),Z4228⟩,⟨⟨(R u91 Z1284 91),Z5342,(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R u109 Z2315 109),(R (R (R Z7227 u24 24) u74 74) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u128 Z3239 128),Z4680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4761 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1351,Z5411,Z1351,Z1351⟩,⟨(R u45 Z2336 45),(R (R Z7426 u24 24) u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3318⟩,⟨⟨Z285,Z4890,Z285,Z285⟩,⟨Z1780,Z5631,Z1780,Z1780⟩,⟨(R u49 Z2586 49),(R Z7776 u30 30),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3635⟩,⟨⟨Z724,(R Z5150 u78 78),Z724,Z724⟩,⟨Z1986,Z5782,Z1986,Z1986⟩,Z2781,Z3868⟩,⟨⟨(R Z1064 u23 23),(R Z5264 u93 93),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2100,(R (R Z6472 u24 24) u88 88),Z2100,Z2100⟩,Z2991,Z4430⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4783,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1489 u30 30),(R Z5460 u93 93),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z7502 u24 24) u88 88) u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3393⟩,⟨⟨(R u87 Z329 87),(R Z5067 u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1859 u4 4),(R Z5715 u93 93),(R Z1859 u4 4),(R Z1859 u4 4)⟩,(R u124 Z2663 124),Z3680⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z5170 u78 78),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z2022,Z5827,Z2022,Z2022⟩,Z2821,(R Z4005 u93 93)⟩,⟨⟨Z1131,Z5288,Z1131,Z1131⟩,⟨(R (R Z2204 u74 74) u108 108),(R (R Z6934 u24 24) u88 88),(R (R Z2204 u74 74) u108 108),(R (R Z2204 u74 74) u108 108)⟩,(R Z3153 u93 93),(R Z4552 u93 93)⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),Z4833,(R u76 (R u68 Z185 68) 76),(R u76 (R u68 Z185 68) 76)⟩,⟨Z1588,Z5486,Z1588,Z1588⟩,⟨(R u113 Z2506 113),(R (R (R Z7654 u24 24) u30 30) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3465⟩,⟨⟨(R u80 Z381 80),(R Z5089 u78 78),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u45 Z1905 45),(R Z5741 u93 93),(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u113 Z2712 113),Z3735⟩,⟨⟨Z908,(R Z5192 u78 78),Z908,Z908⟩,⟨Z2058,Z5864,Z2058,Z2058⟩,(R (R Z2865 u24 24) u64 64),(R Z4168 u78 78)⟩,⟨⟨(R u87 Z1191 87),Z5314,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u43 Z2243 43),(R Z7003 u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u128 Z3198 128),Z4596⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4863,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5601 u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2529 49),(R (R Z7682 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3560⟩,⟨⟨(R u43 Z525 43),(R Z5121 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1966,Z5762,Z1966,Z1966⟩,Z2757,Z3811⟩,⟨⟨(R (R Z962 u23 23) u27 27),Z5220,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z2078,(R (R Z6304 u24 24) u88 88),Z2078,Z2078⟩,(R Z2942 u123 123),Z4240⟩,⟨⟨Z1309,(R Z5367 u93 93),Z1309,Z1309⟩,⟨(R u109 Z2320 109),(R (R Z7239 u30 30) u74 74),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u128 Z3294 128),Z4705⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4717,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1317,Z5373,Z1317,Z1317⟩,⟨(R u109 Z2325 109),(R (R Z7257 u30 30) u74 74),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u128 Z3300 128)⟩,⟨⟨Z258,Z4870,Z258,Z258⟩,⟨Z1731,(R Z5607 u93 93),Z1731,Z1731⟩,⟨(R u113 Z2551 113),(R (R Z7734 u30 30) u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3591⟩,⟨⟨(R u45 Z634 45),(R (R Z5138 u78 78) u93 93),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1972,Z5768,Z1972,Z1972⟩,Z2769,Z3821⟩,⟨⟨(R u87 Z981 87),Z5241,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z2084,(R (R Z6404 u24 24) u88 88),Z2084,Z2084⟩,(R u124 Z2973 124),Z4274⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4767 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1359 u74 74) u92 92),Z5437,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u109 Z2357 109),(R Z7434 u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3326⟩,⟨⟨(R Z297 u78 78),Z4897,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u43 Z1792 43),Z5643,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2605 113),(R Z7788 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3656⟩,⟨⟨Z750,(R Z5156 u78 78),Z750,Z750⟩,⟨Z1991,Z5791,Z1991,Z1991⟩,Z2786,Z3877⟩,⟨⟨Z1095,Z5270,Z1095,Z1095⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6486 u24 24) u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124),(R Z4514 u93 93)⟩⟩,⟨⟨⟨(R u76 (R u68 Z172 68) 76),Z4794,(R u76 (R u68 Z172 68) 76),(R u76 (R u68 Z172 68) 76)⟩,⟨Z1558,Z5466,Z1558,Z1558⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7574 u24 24) u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3415⟩,⟨⟨(R u87 Z343 87),(R Z5073 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u68 Z1867 68),(R Z5725 u93 93),(R u68 Z1867 68),(R u68 Z1867 68)⟩,(R u124 Z2672 124),Z3694⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5176 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2047,Z5837,Z2047,Z2047⟩,(R u87 Z2831 87),Z4028⟩,⟨⟨(R Z1142 u88 88),Z5297,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u43 Z2214 43),(R (R (R Z6973 u24 24) u30 30) u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R Z3181 u30 30) u64 64),Z4570⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4851 u93 93),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u91 Z1617 91),Z5497,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u113 Z2511 113),(R (R Z7661 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3496⟩,⟨⟨(R u68 Z392 68),(R Z5095 u78 78),(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u109 Z1931 109),(R Z5748 u93 93),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2720 113),Z3759⟩,⟨⟨Z926,Z5203,Z926,Z926⟩,⟨Z2063,(R Z6066 u30 30),Z2063,Z2063⟩,Z2872,(R Z4184 u78 78)⟩,⟨⟨(R (R u87 Z1196 87) u88 88),Z5320,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u45 Z2301 45),(R (R Z7114 u24 24) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3209,Z4632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4752 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1327,Z5381,Z1327,Z1327⟩,⟨Z2329,(R Z7281 u74 74),Z2329,Z2329⟩,(R u128 Z3304 128)⟩,⟨⟨Z264,Z4878,Z264,Z264⟩,⟨Z1768,Z5611,Z1768,Z1768⟩,⟨(R u113 Z2555 113),(R Z7748 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3614⟩,⟨⟨Z676,(R (R Z5142 u78 78) u93 93),Z676,Z676⟩,⟨Z1979,Z5773,Z1979,Z1979⟩,Z2774,Z3827⟩,⟨⟨Z998,Z5246,Z998,Z998⟩,⟨Z2088,(R (R (R Z6458 u24 24) u30 30) u88 88),Z2088,Z2088⟩,(R u124 Z2983 124),(R Z4326 u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4774,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R (R u91 (R Z1410 u75 75) 91) u92 92) u123 123),Z5442,(R (R (R u91 (R Z1410 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1410 u75 75) 91) u92 92) u123 123)⟩,⟨(R u109 Z2363 109),(R Z7447 u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3373⟩,⟨⟨Z302,(R Z5058 u78 78),Z302,Z302⟩,⟨(R u107 Z1819 107),Z5652,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R Z2626 u123 123),Z3665⟩,⟨⟨Z764,(R Z5161 u78 78),Z764,Z764⟩,⟨Z1995,Z5806,Z1995,Z1995⟩,Z2793,Z3881⟩,⟨⟨Z1114,Z5275,Z1114,Z1114⟩,⟨Z2175,(R Z6542 u92 92),Z2175,Z2175⟩,(R u45 Z3115 45),(R Z4530 u93 93)⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z4803,(R u76 (R u68 Z176 68) 76),(R u76 (R u68 Z176 68) 76)⟩,⟨(R (R Z1569 u78 78) u93 93),Z5471,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R (R (R Z7634 u24 24) u30 30) u88 88),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3454⟩,⟨⟨Z353,(R Z5080 u78 78),Z353,Z353⟩,⟨(R u68 Z1876 68),(R Z5731 u93 93),(R u68 Z1876 68),(R u68 Z1876 68)⟩,(R u49 Z2682 49),Z3710⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5181 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2051,Z5852,Z2051,Z2051⟩,Z2840,(R (R Z4146 u78 78) u93 93)⟩,⟨⟨(R Z1147 u88 88),Z5302,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u43 Z2222 43),(R (R Z6978 u24 24) u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u128 Z3185 128),Z4575⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4855 u93 93),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5502,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2516 113),(R (R Z7669 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3517⟩,⟨⟨(R u1 Z417 1),(R Z5100 u78 78),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1953,Z5754,Z1953,Z1953⟩,Z2734,Z3763⟩,⟨⟨Z930,(R Z5211 u93 93),Z930,Z930⟩,⟨Z2067,Z6088,Z2067,Z2067⟩,(R u128 Z2883 128),(R Z4212 u93 93)⟩,⟨⟨Z1254,Z5325,Z1254,Z1254⟩,⟨(R u45 Z2312 45),(R (R Z7193 u30 30) u74 74),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3235 u64 64),Z4668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4758 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1338,Z5404,Z1338,Z1338⟩,⟨(R u45 Z2333 45),(R (R Z7423 u24 24) u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u128 (R u124 Z3308 124) 128)⟩,⟨⟨Z272,Z4883,Z272,Z272⟩,⟨Z1775,Z5616,Z1775,Z1775⟩,⟨Z2574,(R Z7769 u30 30),Z2574,Z2574⟩,Z3618⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z5147 u78 78) u93 93),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1983,Z5778,Z1983,Z1983⟩,Z2778,Z3854⟩,⟨⟨(R u68 Z1031 68),(R Z5261 u93 93),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z2097,(R (R Z6468 u24 24) u88 88),Z2097,Z2097⟩,(R u124 Z2987 124),Z4350⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4779,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R (R Z1436 u12 12) u27 27) u60 60),(R Z5457 u93 93),(R (R (R Z1436 u12 12) u27 27) u60 60),(R (R (R Z1436 u12 12) u27 27) u60 60)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7457 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3385⟩,⟨⟨Z318,(R Z5064 u78 78),Z318,Z318⟩,⟨Z1837,(R Z5711 u93 93),Z1837,Z1837⟩,(R u124 Z2659 124),Z3672⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z5166 u78 78),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z2018,Z5823,Z2018,Z2018⟩,(R Z2811 u23 23),Z3885⟩,⟨⟨Z1128,Z5284,Z1128,Z1128⟩,⟨Z2180,(R (R Z6889 u24 24) u88 88),Z2180,Z2180⟩,(R u109 Z3139 109),(R Z4548 u93 93)⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),(R Z4827 u93 93),(R u76 (R u68 Z181 68) 76),(R u76 (R u68 Z181 68) 76)⟩,⟨Z1575,Z5480,Z1575,Z1575⟩,⟨(R u49 Z2497 49),(R (R (R Z7647 u24 24) u88 88) u92 92),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3460⟩,⟨⟨(R (R (R Z378 u4 4) u16 16) u24 24),(R Z5084 u78 78),(R (R (R Z378 u4 4) u16 16) u24 24),(R (R (R Z378 u4 4) u16 16) u24 24)⟩,⟨Z1890,(R Z5737 u93 93),Z1890,Z1890⟩,(R u49 Z2694 49),Z3722⟩,⟨⟨Z904,(R Z5186 u78 78),Z904,Z904⟩,⟨Z2055,Z5858,Z2055,Z2055⟩,Z2852,(R Z4160 u78 78)⟩,⟨⟨(R u87 Z1188 87),Z5308,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u107 Z2232 107),(R Z6994 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u128 Z3195 128),Z4587⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4860,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u128 Z1655 128),(R Z5598 u93 93),(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R u49 Z2523 49),(R (R Z7676 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3531⟩,⟨⟨Z477,(R Z5118 u78 78),Z477,Z477⟩,⟨Z1962,Z5759,Z1962,Z1962⟩,Z2750,Z3774⟩,⟨⟨Z934,Z5216,Z934,Z934⟩,⟨Z2073,(R Z6210 u74 74),Z2073,Z2073⟩,(R u113 Z2924 113),Z4232⟩,⟨⟨Z1290,(R Z5363 u93 93),Z1290,Z1290⟩,⟨(R u109 Z2316 109),(R (R (R (R Z7228 u24 24) u74 74) u88 88) u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u128 Z3241 128),Z4692⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4762 u78 78),Z35,Z35⟩,⟨(R (R Z1354 u74 74) u92 92),Z5417,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u45 Z2337 45),(R (R Z7428 u24 24) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3319⟩,⟨⟨Z289,Z4892,Z289,Z289⟩,⟨Z1781,Z5636,Z1781,Z1781⟩,⟨(R u49 Z2587 49),(R Z7782 u30 30),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3641⟩,⟨⟨(R Z746 u16 16),(R Z5151 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1987,Z5784,Z1987,Z1987⟩,Z2782,Z3873⟩,⟨⟨(R Z1065 u23 23),(R Z5266 u93 93),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2101,(R (R Z6474 u24 24) u88 88),Z2101,Z2101⟩,Z2997,Z4432⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4784,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1490 u30 30),(R Z5462 u93 93),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7503 u24 24) u30 30) u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3394⟩,⟨⟨Z335,(R Z5068 u78 78),Z335,Z335⟩,⟨(R Z1861 u4 4),(R Z5716 u93 93),(R Z1861 u4 4),(R Z1861 u4 4)⟩,(R u124 Z2665 124),Z3682⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z5171 u78 78),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z2041,Z5828,Z2041,Z2041⟩,(R u87 Z2822 87),(R Z4006 u93 93)⟩,⟨⟨Z1138,Z5290,Z1138,Z1138⟩,⟨(R (R Z2205 u74 74) u108 108),(R Z6937 u30 30),(R (R Z2205 u74 74) u108 108),(R (R Z2205 u74 74) u108 108)⟩,Z3158,Z4557⟩⟩,⟨⟨⟨(R u68 Z186 68),Z4836,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u91 (R u87 Z1603 87) 91),Z5487,(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u113 Z2507 113),(R (R (R Z7655 u24 24) u30 30) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3467⟩,⟨⟨(R u80 (R u68 Z384 68) 80),(R (R Z5091 u78 78) u93 93),(R u80 (R u68 Z384 68) 80),(R u80 (R u68 Z384 68) 80)⟩,⟨Z1913,(R Z5742 u93 93),Z1913,Z1913⟩,(R u113 Z2713 113),Z3738⟩,⟨⟨Z920,Z5193,Z920,Z920⟩,⟨Z2059,Z5865,Z2059,Z2059⟩,(R (R Z2866 u24 24) u64 64),(R Z4170 u78 78)⟩,⟨⟨(R u87 Z1192 87),(R Z5316 u93 93),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u43 Z2244 43),(R Z7005 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u128 Z3199 128),Z4616⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4864,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5602 u93 93),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2531 49),(R (R Z7688 u30 30) u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3564⟩,⟨⟨(R u43 Z530 43),(R Z5122 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1967,Z5763,Z1967,Z1967⟩,Z2759,Z3813⟩,⟨⟨(R u91 (R u87 Z967 87) 91),Z5221,(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z2079,(R (R Z6353 u24 24) u88 88),Z2079,Z2079⟩,Z2946,Z4248⟩,⟨⟨Z1310,(R Z5368 u93 93),Z1310,Z1310⟩,⟨(R u109 Z2321 109),(R Z7246 u74 74),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u128 (R u124 Z3295 124) 128),Z4706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4719,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1321,Z5377,Z1321,Z1321⟩,⟨(R u109 Z2326 109),(R (R Z7259 u30 30) u74 74),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u128 (R u124 Z3301 124) 128)⟩,⟨⟨Z261,Z4872,Z261,Z261⟩,⟨Z1742,Z5608,Z1742,Z1742⟩,⟨(R u113 Z2552 113),(R (R Z7735 u30 30) u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3595⟩,⟨⟨(R u109 Z657 109),(R (R Z5139 u78 78) u93 93),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1973,Z5769,Z1973,Z1973⟩,Z2770,Z3824⟩,⟨⟨Z989,Z5242,Z989,Z989⟩,⟨Z2085,(R (R Z6452 u24 24) u88 88),Z2085,Z2085⟩,(R u124 Z2975 124),Z4284⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4769,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z1397 91),Z5438,(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u109 Z2358 109),(R Z7435 u30 30),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3327⟩,⟨⟨(R Z298 u78 78),Z4900,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u43 Z1793 43),Z5645,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2613 113),(R Z7791 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3658⟩,⟨⟨(R u80 Z752 80),(R Z5158 u78 78),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1992,Z5792,Z1992,Z1992⟩,Z2787,Z3878⟩,⟨⟨Z1101,Z5271,Z1101,Z1101⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6488 u24 24) u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3105,(R Z4516 u93 93)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4797,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1563,Z5467,Z1563,Z1563⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7599 u30 30),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3418⟩,⟨⟨(R u87 Z345 87),(R (R Z5077 u78 78) u93 93),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1869,(R Z5726 u93 93),Z1869,Z1869⟩,(R u124 Z2674 124),Z3696⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5177 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2048,Z5839,Z2048,Z2048⟩,(R u87 Z2832 87),(R Z4126 u78 78)⟩,⟨⟨(R Z1143 u88 88),Z5298,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u43 Z2217 43),(R (R Z6974 u24 24) u88 88),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R (R Z3182 u30 30) u64 64),Z4572⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4852 u93 93),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1618 87),Z5498,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2512 113),(R (R Z7663 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3498⟩,⟨⟨(R u80 Z394 80),(R Z5096 u78 78),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1943,(R Z5749 u93 93),Z1943,Z1943⟩,(R u113 Z2725 113),Z3760⟩,⟨⟨Z927,Z5206,Z927,Z927⟩,⟨Z2064,(R Z6068 u30 30),Z2064,Z2064⟩,(R u128 Z2874 128),Z4192⟩,⟨⟨(R (R u87 Z1197 87) u88 88),Z5321,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u45 Z2309 45),(R (R (R Z7190 u24 24) u74 74) u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3211,Z4648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4753 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1328 u30 30),Z5389,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u45 Z2330 45),(R (R Z7399 u24 24) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u128 Z3305 128)⟩,⟨⟨Z267,Z4879,Z267,Z267⟩,⟨Z1769,Z5612,Z1769,Z1769⟩,⟨(R u113 Z2556 113),(R Z7750 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3615⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z5143 u78 78) u93 93),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1980,Z5774,Z1980,Z1980⟩,Z2775,Z3829⟩,⟨⟨Z1004,(R Z5258 u93 93),Z1004,Z1004⟩,⟨Z2090,(R (R (R Z6460 u24 24) u30 30) u88 88),Z2090,Z2090⟩,(R u124 Z2984 124),Z4329⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4775,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R u91 (R Z1411 u75 75) 91) u92 92) u123 123),(R Z5454 u93 93),(R (R (R u91 (R Z1411 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1411 u75 75) 91) u92 92) u123 123)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7451 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3375⟩,⟨⟨Z305,(R Z5060 u78 78),Z305,Z305⟩,⟨(R u107 Z1827 107),(R Z5708 u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2628,Z3668⟩,⟨⟨(R Z776 u75 75),(R Z5163 u78 78),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z2006,Z5810,Z2006,Z2006⟩,Z2795,Z3882⟩,⟨⟨(R (R Z1121 u24 24) u30 30),Z5276,(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z2176,(R Z6562 u92 92),Z2176,Z2176⟩,(R u45 Z3121 45),(R Z4532 u93 93)⟩⟩,⟨⟨⟨(R u68 Z177 68),Z4807,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨(R (R Z1570 u78 78) u93 93),Z5472,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u49 Z2490 49),(R (R (R (R Z7643 u24 24) u30 30) u88 88) u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3455⟩,⟨⟨Z357,(R Z5081 u78 78),Z357,Z357⟩,⟨(R u68 Z1879 68),(R Z5732 u93 93),(R u68 Z1879 68),(R u68 Z1879 68)⟩,(R u49 Z2687 49),Z3712⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5182 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2052,Z5853,Z2052,Z2052⟩,Z2841,(R (R Z4148 u78 78) u93 93)⟩,⟨⟨(R u87 Z1185 87),Z5303,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u43 Z2223 43),(R (R Z6979 u24 24) u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u128 Z3186 128),Z4582⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4857 u93 93),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),Z5504,(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2517 113),(R (R Z7673 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3521⟩,⟨⟨(R u65 Z449 65),(R Z5101 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1955,Z5755,Z1955,Z1955⟩,Z2745,Z3764⟩,⟨⟨Z931,Z5212,Z931,Z931⟩,⟨Z2068,(R (R Z6124 u24 24) u88 88),Z2068,Z2068⟩,(R Z2889 u88 88),Z4216⟩,⟨⟨(R Z1278 u27 27),Z5326,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u109 Z2313 109),(R Z7196 u74 74),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3236 u64 64),Z4672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4759 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1340,Z5407,Z1340,Z1340⟩,⟨(R u45 Z2334 45),(R (R (R Z7424 u24 24) u88 88) u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨Z276,Z4888,Z276,Z276⟩,⟨Z1778,Z5624,Z1778,Z1778⟩,⟨(R u49 Z2576 49),(R Z7770 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3619⟩,⟨⟨(R Z696 u30 30),(R Z5148 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1984,Z5779,Z1984,Z1984⟩,Z2779,Z3861⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R Z5262 u93 93),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2098,(R (R Z6469 u24 24) u88 88),Z2098,Z2098⟩,(R u124 Z2988 124),Z4366⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4780,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1477,(R Z5458 u93 93),Z1477,Z1477⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7459 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3390⟩,⟨⟨(R Z323 u23 23),(R Z5065 u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1849,(R Z5712 u93 93),Z1849,Z1849⟩,Z2661,Z3675⟩,⟨⟨(R u80 Z812 80),(R Z5167 u78 78),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z2020,Z5824,Z2020,Z2020⟩,(R Z2812 u23 23),Z3886⟩,⟨⟨Z1129,Z5286,Z1129,Z1129⟩,⟨(R Z2202 u108 108),(R (R (R Z6905 u24 24) u74 74) u88 88),(R Z2202 u108 108),(R Z2202 u108 108)⟩,(R u109 Z3143 109),(R Z4549 u93 93)⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z4828,(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨Z1576,Z5482,Z1576,Z1576⟩,⟨(R u49 Z2498 49),(R (R (R Z7652 u24 24) u30 30) u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3462⟩,⟨⟨(R (R (R Z379 u4 4) u16 16) u24 24),(R Z5086 u78 78),(R (R (R Z379 u4 4) u16 16) u24 24),(R (R (R Z379 u4 4) u16 16) u24 24)⟩,⟨(R u45 Z1892 45),(R Z5738 u93 93),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u49 Z2700 49),Z3724⟩,⟨⟨Z905,(R Z5188 u78 78),Z905,Z905⟩,⟨Z2056,Z5859,Z2056,Z2056⟩,(R Z2861 u64 64),(R Z4164 u78 78)⟩,⟨⟨(R u87 Z1189 87),Z5309,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u107 Z2235 107),(R Z6995 u92 92),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u128 Z3196 128),Z4588⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4861,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u128 (R u80 Z1661 80) 128),(R Z5599 u93 93),(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u49 Z2525 49),(R (R Z7678 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3553⟩,⟨⟨Z478,(R Z5119 u78 78),Z478,Z478⟩,⟨Z1964,Z5760,Z1964,Z1964⟩,Z2754,Z3793⟩,⟨⟨Z936,Z5217,Z936,Z936⟩,⟨Z2076,(R (R Z6301 u24 24) u88 88),Z2076,Z2076⟩,(R u113 Z2928 113),Z4234⟩,⟨⟨(R Z1305 u93 93),(R Z5365 u93 93),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u109 Z2317 109),(R (R (R (R Z7229 u24 24) u30 30) u74 74) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3263 u123 123),Z4696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4763 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1355 u92 92),(R Z5432 u93 93),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2338 45),(R (R Z7429 u24 24) u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3321⟩,⟨⟨Z292,Z4893,Z292,Z292⟩,⟨Z1782,Z5637,Z1782,Z1782⟩,⟨(R u49 Z2588 49),(R Z7783 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3652⟩,⟨⟨(R Z747 u16 16),(R Z5152 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1988,Z5785,Z1988,Z1988⟩,Z2783,Z3874⟩,⟨⟨(R u87 Z1071 87),(R Z5267 u93 93),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6476 u24 24) u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u43 Z3011 43),Z4444⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4788 u93 93),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1491 u30 30),(R Z5463 u93 93),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨Z2435,(R (R Z7507 u24 24) u88 88),Z2435,Z2435⟩,Z3395⟩,⟨⟨(R u87 Z336 87),(R Z5069 u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R Z1862 u4 4),(R Z5719 u93 93),(R Z1862 u4 4),(R Z1862 u4 4)⟩,(R u124 Z2668 124),Z3684⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R Z5172 u78 78),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z2043,Z5830,Z2043,Z2043⟩,(R u87 Z2823 87),(R Z4007 u93 93)⟩,⟨⟨Z1139,Z5291,Z1139,Z1139⟩,⟨(R u43 Z2210 43),(R (R Z6947 u24 24) u88 88),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3163,Z4564⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),Z4837,(R u76 (R u68 Z187 68) 76),(R u76 (R u68 Z187 68) 76)⟩,⟨(R u91 Z1605 91),Z5492,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u113 Z2508 113),(R (R (R Z7656 u24 24) u30 30) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3488⟩,⟨⟨(R u68 Z386 68),(R Z5092 u78 78),(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u109 Z1918 109),(R Z5743 u93 93),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2714 113),Z3739⟩,⟨⟨Z922,(R Z5197 u93 93),Z922,Z922⟩,⟨Z2060,Z5868,Z2060,Z2060⟩,(R u128 Z2868 128),(R Z4172 u78 78)⟩,⟨⟨(R u87 Z1193 87),Z5317,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u43 Z2247 43),Z7023,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u128 Z3200 128),Z4624⟩⟩,⟨⟨⟨Z244,Z4866,Z244,Z244⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5603 u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2532 49),(R Z7695 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3566⟩,⟨⟨Z618,(R Z5123 u78 78),Z618,Z618⟩,⟨Z1968,Z5764,Z1968,Z1968⟩,Z2763,Z3817⟩,⟨⟨(R u87 Z969 87),(R Z5236 u93 93),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z2080,(R (R Z6356 u24 24) u88 88),Z2080,Z2080⟩,Z2952,Z4252⟩,⟨⟨Z1311,(R Z5369 u93 93),Z1311,Z1311⟩,⟨(R u109 Z2322 109),(R (R (R Z7248 u30 30) u74 74) u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 (R u124 Z3296 124) 128),Z4707⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28281 ok28281)
