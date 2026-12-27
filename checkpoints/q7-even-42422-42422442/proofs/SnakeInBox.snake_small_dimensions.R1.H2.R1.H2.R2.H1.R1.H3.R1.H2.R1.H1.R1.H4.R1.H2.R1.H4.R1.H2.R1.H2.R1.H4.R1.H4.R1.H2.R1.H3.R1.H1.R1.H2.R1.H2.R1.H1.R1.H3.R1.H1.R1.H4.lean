import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s21156 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7822131139562495524888) (lf 57349) (lf 57349)) (node (lf 59927477723179) (lf 1153055654153191432) (lf 59927477723179) (lf 59927477723179)) (node (lf 100948774286038799349235726) (lf 130855843250256) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16577880247)) (node (node (lf 10268844169) (lf 12214255662) (lf 10268844169) (lf 10268844169)) (node (lf 3825623077) (lf 846773490995822604) (lf 3825623077) (lf 3825623077)) (node (lf 103367511432038938879508502) (lf 8707800041680603316260) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3359007)) (node (node (lf 12013723795) (lf 113263388508236) (lf 12013723795) (lf 12013723795)) (node (lf 4362575917) (lf 9932963860) (lf 4362575917) (lf 4362575917)) (node (lf 1827023) (lf 7674728333653995716650) (lf 1827023) (lf 1827023)) (lf 3309929)) (node (node (lf 105014031999119) (lf 666607512983797768) (lf 105014031999119) (lf 105014031999119)) (node (lf 117111747322053) (lf 96768163708966) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906726059) (lf 1098976173398753330) (lf 15906726059) (lf 15906726059)) (lf 100066497347638))) (node (node (node (lf 1597579) (lf 7822284261949826400280) (lf 1597579) (lf 1597579)) (node (lf 130304812884139) (lf 11006148620) (lf 130304812884139) (lf 130304812884139)) (node (lf 53331750412365) (lf 6567806592340562624548) (lf 53331750412365) (lf 53331750412365)) (lf 2056315)) (node (node (lf 42334217707533) (lf 1144037459110920238) (lf 42334217707533) (lf 42334217707533)) (node (lf 7852236837) (lf 101162049536012) (lf 7852236837) (lf 7852236837)) (node (lf 5973385289) (lf 9002803832771928522790) (lf 5973385289) (lf 5973385289)) (lf 3195179)) (node (node (lf 3691241495) (lf 116011630624780) (lf 3691241495) (lf 3691241495)) (node (lf 69823216705591) (lf 7010528441314304147476) (lf 69823216705591) (lf 69823216705591)) (node (lf 1925349) (lf 9002812845468741419056) (lf 1925349) (lf 1925349)) (lf 3408255)) (node (node (lf 11611185285) (lf 93467615510536) (lf 11611185285) (lf 11611185285)) (node (lf 13490512007) (lf 17181261866) (lf 13490512007) (lf 13490512007)) (node (lf 15906480301) (lf 1153052358839484472) (lf 15906480301) (lf 15906480301)) (lf 13087801408))) (node (node (node (lf 13221568645) (lf 10603577374) (lf 13221568645) (lf 13221568645)) (node (lf 61026184060967) (lf 765702099425329164) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027432137) (lf 7674638258362913259556) (lf 14027432137) (lf 14027432137)) (lf 9445881521099733975230)) (node (node (lf 113810124972175) (lf 1008911876090232890) (lf 113810124972175) (lf 113810124972175)) (node (lf 135802505322663) (lf 1062963868517138444) (lf 135802505322663) (lf 135802505322663)) (node (lf 778267) (lf 1153051258119880742) (lf 778267) (lf 778267)) (lf 3350935)) (node (node (lf 10330573028832560988168) (lf 14966718512) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1144019871287656606) (lf 7010564470111323176980) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7852597349) (lf 8707746005082144538672) (lf 7852597349) (lf 7852597349)) (lf 878296495538143256)) (node (node (lf 12416589991) (lf 6936723444023752441864) (lf 12416589991) (lf 12416589991)) (node (lf 7969930299079227113608) (lf 114361155321906) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 17248936113) (lf 1153052359107919932) (lf 17248936113) (lf 17248936113)) (lf 14228676692))) (node (node (node (lf 1122313) (lf 113260301500446) (lf 1122313) (lf 1122313)) (node (lf 11879686289) (lf 91266444738572) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726248130400632852) (lf 1153022670682914852) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3211529)) (node (node (lf 26939175837705) (lf 7600977398250670227520) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416639129) (lf 17181032462) (lf 12416639129) (lf 12416639129)) (node (lf 2056347) (lf 8707664936990316838954) (lf 2056347) (lf 2056347)) (lf 3359063)) (node (node (lf 10671579275) (lf 1098994319367241776) (lf 10671579275) (lf 10671579275)) (node (lf 106115557171377) (lf 1153051256911921172) (lf 106115557171377) (lf 106115557171377)) (node (lf 7449927719) (lf 8781496953679609561138) (lf 7449927719) (lf 7449927719)) (lf 864780749256523806)) (node (node (lf 90068884532266470469812234) (lf 8781451894593591590920) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535388872717) (lf 12617318460) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577880243) (lf 140753326932072) (lf 16577880243) (lf 16577880243)) (lf 9371765723749927010320)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864774695634190360) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926672416805) (lf 9932275724) (lf 59926672416805) (lf 59926672416805)) (node (lf 131405666967755) (lf 16375513192) (lf 131405666967755) (lf 131405666967755)) (lf 17249001717)) (node (node (lf 7379382255801213173892) (lf 116553870164014) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4094058517) (lf 96764002959372) (lf 4094058517) (lf 4094058517)) (node (lf 2023641) (lf 140748495061028) (lf 2023641) (lf 2023641)) (lf 3522847)) (node (node (lf 46730922074131) (lf 116562057658446) (lf 46730922074131) (lf 46730922074131)) (node (lf 35738356244535) (lf 17181081620) (lf 35738356244535) (lf 35738356244535)) (node (lf 12986944728738600517712) (lf 936842187961401386) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3244397)) (node (node (lf 999903581552427150) (lf 846751500762972168) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 125908377247941) (lf 17181229094) (lf 125908377247941) (lf 125908377247941)) (node (lf 16846250155) (lf 1153055656971763762) (lf 16846250155) (lf 16846250155)) (lf 12215148598))) (node (node (node (lf 1089541) (lf 109961363914776) (lf 1089541) (lf 1089541)) (node (lf 130304812884133) (lf 11945787404) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750395977) (lf 7231889378995314442276) (lf 53331750395977) (lf 53331750395977)) (lf 139654823035114)) (node (node (lf 9887797121270329483274) (lf 12214288438) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1499191) (lf 882808885621522444) (lf 1499191) (lf 1499191)) (node (lf 5973286937) (lf 8781451911086266007590) (lf 5973286937) (lf 5973286937)) (lf 3178801)) (node (node (lf 12282175639) (lf 17181597708) (lf 12282175639) (lf 12282175639)) (node (lf 34638307647519) (lf 9002776801278559600660) (lf 34638307647519) (lf 34638307647519)) (node (lf 1925351) (lf 8707691961886615994416) (lf 1925351) (lf 1925351)) (lf 878285499884830736)) (node (node (lf 10846928735012479320070) (lf 103363220307976) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8486430125394151096454) (lf 104465416306736) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826438094895) (lf 9002866895261339729980) (lf 69826438094895) (lf 69826438094895)) (lf 954873085252239432))) (node (node (node (lf 1006706695) (lf 100066161770526) (lf 1006706695) (lf 1006706695)) (node (lf 61026049810471) (lf 846766893925957644) (lf 61026049810471) (lf 61026049810471)) (node (lf 15101206673) (lf 9002803831672416895012) (lf 15101206673) (lf 15101206673)) (lf 17249067233)) (node (node (lf 7600770206283894702214) (lf 13690830906) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9076626847213796245654) (lf 130849266532364) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810643) (lf 6789194546121779052586) (lf 1810643) (lf 1810643)) (lf 3522881)) (node (node (lf 828746454143238280) (lf 14966816828) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35738356260913) (lf 7010591491709087449108) (lf 35738356260913) (lf 35738356260913)) (node (lf 7315693605) (lf 1062946276331290672) (lf 7315693605) (lf 7315693605)) (lf 900827138058944536)) (node (node (lf 12416491657) (lf 7231889363602151653384) (lf 12416491657) (lf 12416491657)) (node (lf 972891882211803272) (lf 103366441533496) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 15906513073) (lf 1153051259730493502) (lf 15906513073) (lf 15906513073)) (lf 1144037463741677664))) (node (node (node (lf 9740205143287027277830) (lf 11543101484) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12953460881) (lf 801734195516096524) (lf 12953460881) (lf 12953460881)) (node (lf 134704470204565) (lf 9002857874867945439268) (lf 134704470204565) (lf 134704470204565)) (lf 3195149)) (node (node (lf 10035389090457605750796) (lf 7822347334334842257472) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1515673) (lf 801718805977251854) (lf 1515673) (lf 1515673)) (node (lf 6510321741) (lf 6936804527508742930474) (lf 6510321741) (lf 6510321741)) (lf 3408225)) (node (node (lf 14765211796) (lf 1098994319501459506) (lf 14765211796) (lf 14765211796)) (node (lf 1153027620231119024) (lf 97867541135396) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15503777959) (lf 8707718984583891894322) (lf 15503777959) (lf 15503777959)) (lf 1008913529518686238)) (node (node (lf 1053936882281627786) (lf 7674692286165279014920) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130306155323595) (lf 107764890763326) (lf 130306155323595) (lf 130306155323595)) (node (lf 7852679253) (lf 1153052362329145452) (lf 7852679253) (lf 7852679253)) (lf 7600923328666862616592)))) (node (node (node (node (lf 1335429) (lf 100065759117336) (lf 1335429) (lf 1335429)) (node (lf 33538124849165) (lf 801722100888010764) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405532717199) (lf 134156391448686) (lf 131405532717199) (lf 131405532717199)) (lf 16443449529)) (node (node (lf 2885804043) (lf 927847081589604398) (lf 2885804043) (lf 2885804043)) (node (lf 7852154901) (lf 828760191729549324) (lf 7852154901) (lf 7852154901)) (node (lf 1728663) (lf 1153055656032239652) (lf 1728663) (lf 1728663)) (lf 3309861)) (node (node (lf 10268876933) (lf 139652204838996) (lf 10268876933) (lf 10268876933)) (node (lf 35738356211759) (lf 7010501419716539875348) (lf 35738356211759) (lf 35738356211759)) (node (lf 1585320401457315920) (lf 1153055656434892842) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3482023)) (node (node (lf 352291) (lf 78074452492296) (lf 352291) (lf 352291)) (node (lf 8412634141899923931268) (lf 103365502009386) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13429720636300764741676) (lf 882806689014251576) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 1597498))) (node (node (node (lf 1409392645) (lf 113259898847256) (lf 1409392645) (lf 1409392645)) (node (lf 1062952877965025450) (lf 13153894412) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 12396576851988690042896) (lf 8781415881189735350308) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 14093884496544365527102)) (node (node (lf 25840603766799) (lf 9371810780636921724982) (lf 25840603766799) (lf 25840603766799)) (node (lf 93694038668630720082395158) (lf 140750105313292) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1843417) (lf 7231970444888118886438) (lf 1843417) (lf 1843417)) (lf 3375413)) (node (node (lf 12282224791) (lf 1004407180440879124) (lf 12282224791) (lf 12282224791)) (node (lf 106115691372703) (lf 7010555462912068419604) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990891) (lf 7231970450385677025328) (lf 1990891) (lf 1990891)) (lf 878307490117713936)) (node (node (lf 12282290311) (lf 9127657480) (lf 12282290311) (lf 12282290311)) (node (lf 57729259970569) (lf 129754184122416) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114718439) (lf 8781532987974186729532) (lf 17114718439) (lf 17114718439)) (lf 1144024269602144328))) (node (node (node (lf 10134560903) (lf 954849988058759198) (lf 10134560903) (lf 10134560903)) (node (lf 35737416605713) (lf 90166933094412) (lf 35737416605713) (lf 35737416605713)) (node (lf 679955) (lf 7010564478907416199204) (lf 679955) (lf 679955)) (lf 2105537)) (node (node (lf 927828394254614662) (lf 15033172026) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4362543159) (lf 140753863868428) (lf 4362543159) (lf 4362543159)) (node (lf 1827019) (lf 792726999885283370) (lf 1827019) (lf 1827019)) (lf 3342661)) (node (node (lf 972878684850667656) (lf 950360687451242532) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1441187619047702576) (lf 9002857866071852417044) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906676933) (lf 9003083061446384140336) (lf 15906676933) (lf 15906676933)) (lf 10939990040)) (node (node (lf 101166882275464) (lf 6567833598545164107784) (lf 101166882275464) (lf 101166882275464)) (node (lf 13758980235) (lf 12348883000) (lf 13758980235) (lf 13758980235)) (node (lf 130857723101360) (lf 1062957271447568452) (lf 130857723101360) (lf 130857723101360)) (lf 7084234350616960499728))) (node (node (node (lf 110510650499207) (lf 109962706092076) (lf 110510650499207) (lf 110510650499207)) (node (lf 7718002739) (lf 882798990016725004) (lf 7718002739) (lf 7718002739)) (node (lf 9003002017000365523092) (lf 8781505953182282924068) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3375377)) (node (node (lf 96766755192968) (lf 116561118134336) (lf 96766755192968) (lf 96766755192968)) (node (lf 34638576115755) (lf 1153051256509267982) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832804045) (lf 1153022671085568042) (lf 14832804045) (lf 14832804045)) (lf 3514795)) (node (node (lf 14765490324) (lf 140752455188542) (lf 14765490324) (lf 14765490324)) (node (lf 1614019) (lf 107763145932836) (lf 1614019) (lf 1614019)) (node (lf 1621353597059760200) (lf 882803390479368242) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 11544059948)) (node (node (lf 26941055131685) (lf 8707745983091911983112) (lf 26941055131685) (lf 26941055131685)) (node (lf 990906280989769924) (lf 130854635290686) (lf 990906280989769924) (lf 990906280989769924)) (lf 2023543) (lf 113259361976336)))) (node (node (node (node (lf 1335431) (lf 954846689523875864) (lf 1335431) (lf 1335431)) (node (lf 103915728511147) (lf 81370839941132) (lf 103915728511147) (lf 103915728511147)) (node (lf 8781650092566125297806) (lf 7674593222366639472676) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1153056760913395896)) (node (node (lf 11476885643) (lf 13690830894) (lf 11476885643) (lf 11476885643)) (node (lf 3825508373) (lf 1062947375842476044) (lf 3825508373) (lf 3825508373)) (node (lf 1630359) (lf 6567833615037838524454) (lf 1630359) (lf 1630359)) (lf 3227943)) (node (node (lf 954846693886673028) (lf 116008409006092) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823350956079) (lf 6494001592850987663380) (lf 69823350956079) (lf 69823350956079)) (node (lf 876645) (lf 7231925414389403238448) (lf 876645) (lf 876645)) (lf 3219847)) (node (node (lf 1400995) (lf 7674512142180183867400) (lf 1400995) (lf 1400995)) (node (lf 5302198343) (lf 11409358890) (lf 5302198343) (lf 5302198343)) (node (lf 15906726061) (lf 1153035866164822072) (lf 15906726061) (lf 15906726061)) (lf 1008913531800387648))) (node (node (node (lf 4630683653) (lf 94568603549726) (lf 4630683653) (lf 4630683653)) (node (lf 34637904994347) (lf 15972810764) (lf 34637904994347) (lf 34637904994347)) (node (lf 14027448521) (lf 6789194542823244169252) (lf 14027448521) (lf 14027448521)) (lf 141304358887615)) (node (node (lf 87420906365067) (lf 116560447045686) (lf 87420906365067) (lf 87420906365067)) (node (lf 101717107957927) (lf 1062957271447273484) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777817) (lf 1153029267886997542) (lf 1777817) (lf 1777817)) (lf 3506487)) (node (node (lf 31337759285257) (lf 1062965520469164052) (lf 31337759285257) (lf 31337759285257)) (node (lf 105565935550622) (lf 9002803822876323872788) (lf 105565935550622) (lf 105565935550622)) (node (lf 1990819) (lf 1153024870511509552) (lf 1990819) (lf 1990819)) (lf 10939924496)) (node (node (lf 1035927981061849222) (lf 6493992579054663139336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455614601) (lf 101167015591986) (lf 114912455614601) (lf 114912455614601)) (node (lf 17248936173) (lf 1153035866433257532) (lf 17248936173) (lf 17248936173)) (lf 13691805772))) (node (node (node (lf 11208351879) (lf 105563719991326) (lf 11208351879) (lf 11208351879)) (node (lf 11879686289) (lf 140748494503948) (lf 11879686289) (lf 11879686289)) (node (lf 1728659) (lf 6936804524210208047140) (lf 1728659) (lf 1728659)) (lf 3252619)) (node (node (lf 44531361898509) (lf 7600959383852160712768) (lf 44531361898509) (lf 44531361898509)) (node (lf 106115288719513) (lf 103363622961166) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056403) (lf 6789203553321033809962) (lf 2056403) (lf 2056403)) (lf 3211601)) (node (node (lf 1302683) (lf 1004407181917274154) (lf 1302683) (lf 1302683)) (node (lf 141300197744829) (lf 1153025968144105492) (lf 141300197744829) (lf 141300197744829)) (node (lf 15369543845) (lf 9002839868166017318962) (lf 15369543845) (lf 15369543845)) (lf 878296495940796446)) (node (node (lf 58827026571307) (lf 1153018270757289992) (lf 58827026571307) (lf 58827026571307)) (node (lf 8634004080183119200394) (lf 17181376568) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7852679219) (lf 1062963868517335120) (lf 7852679219) (lf 7852679219)) (lf 94567664025616))) (node (node (node (lf 84122371432581) (lf 123156845821996) (lf 84122371432581) (lf 84122371432581)) (node (lf 1089971177395601554) (lf 1098971775351734284) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 778263) (lf 882795693897973796) (lf 778263) (lf 778263)) (lf 3375385)) (node (node (lf 3422724115) (lf 139650862661696) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550600218) (lf 97866467393556) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 8707709972986590625834) (lf 778319) (lf 778319)) (lf 3309923)) (node (node (lf 10551960982613777399822) (lf 140751649931332) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 46734412161093) (lf 130852890460196) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315742763) (lf 8781587025672157134898) (lf 7315742763) (lf 7315742763)) (lf 10939220014)) (node (node (lf 33538124898341) (lf 1062924286098735112) (lf 33538124898341) (lf 33538124898341)) (node (lf 1062970472298815684) (lf 129755526299716) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 2089207) (lf 139647641436176))))) (node (node (node (node (node (lf 90117) (lf 86871619387416) (lf 90117) (lf 90117)) (node (lf 59926403964941) (lf 9529573388) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644900102929465358) (lf 134154378182736) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17114783975)) (node (node (lf 110511187435657) (lf 1144014369366392878) (lf 110511187435657) (lf 110511187435657)) (node (lf 3825623061) (lf 855780690384781324) (lf 3825623061) (lf 3825623061)) (node (lf 1777875) (lf 8781587017975575740452) (lf 1777875) (lf 1777875)) (lf 3408159)) (node (node (lf 12013756563) (lf 116561923440716) (lf 12013756563) (lf 12013756563)) (node (lf 12953559213) (lf 129752305074196) (lf 12953559213) (lf 12953559213)) (node (lf 2089183) (lf 882798992432857130) (lf 2089183) (lf 2089183)) (lf 3342697)) (node (node (lf 999886538786652302) (lf 9126903816) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 125907840344261) (lf 104464745218086) (lf 125907840344261) (lf 125907840344261)) (node (lf 16846282987) (lf 140749434585138) (lf 16846282987) (lf 16846282987)) (lf 878307492667850806))) (node (node (node (lf 1335443) (lf 8265006119719660945432) (lf 1335443) (lf 1335443)) (node (lf 103915728511141) (lf 11140382732) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535523155985) (lf 6789167521225479897124) (lf 44535523155985) (lf 44535523155985)) (lf 8523833403)) (node (node (lf 9887652990688889487364) (lf 17046683694) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7852236821) (lf 1062950674377408524) (lf 7852236821) (lf 7852236821)) (node (lf 5973385241) (lf 1153018272770555942) (lf 5973385241) (lf 5973385241)) (lf 3244331)) (node (node (lf 10268893331) (lf 116012436029452) (lf 10268893331) (lf 10268893331)) (node (lf 34638576082975) (lf 7231889370199221420052) (lf 34638576082975) (lf 34638576082975)) (node (lf 1990885) (lf 1153019372953288752) (lf 1990885) (lf 1990885)) (lf 3441023)) (node (node (lf 15369347237) (lf 96766150443016) (lf 15369347237) (lf 15369347237)) (node (lf 15503843527) (lf 97868346441776) (lf 15503843527) (lf 15503843527)) (node (lf 130307497500845) (lf 1153055657374416952) (lf 130307497500845) (lf 130307497500845)) (lf 1144021520621748288))) (node (node (node (lf 11074183301) (lf 1144001175226794014) (lf 11074183301) (lf 11074183301)) (node (lf 61026184060943) (lf 792723697592205324) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912724066449) (lf 792723701350400036) (lf 114912724066449) (lf 114912724066449)) (lf 9445881521099197104318)) (node (node (lf 113810124955787) (lf 12885426234) (lf 113810124955787) (lf 113810124955787)) (node (lf 7010591510958326464662) (lf 1098992666072973324) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1007691) (lf 9003083055948826001446) (lf 1007691) (lf 1007691)) (lf 3375425)) (node (node (lf 10330573028832560971784) (lf 14966734898) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 139650796011678) (lf 9002812830075578630164) (lf 139650796011678) (lf 139650796011678)) (node (lf 7047258181) (lf 1153029268558086192) (lf 7047258181) (lf 7047258181)) (lf 107212584632344)) (node (node (lf 12416508041) (lf 1153012773199069192) (lf 12416508041) (lf 12416508041)) (node (lf 936859236700815496) (lf 129754318340146) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040730801) (lf 7674728344649111994430) (lf 16040730801) (lf 16040730801)) (lf 1144030866671910996))) (node (node (node (lf 40133852274697) (lf 116558836432926) (lf 40133852274697) (lf 40133852274697)) (node (lf 12953460881) (lf 1098969576328445964) (lf 12953460881) (lf 12953460881)) (node (lf 134704738771141) (lf 7010609514903689986084) (lf 134704738771141) (lf 134704738771141)) (lf 3293449)) (node (node (lf 44531361882121) (lf 8265060184905422045248) (lf 44531361882121) (lf 44531361882121)) (node (lf 12953526425) (lf 8781397854696597929998) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956932425629850) (lf 8781451913285289263146) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3473751)) (node (node (lf 12684845205) (lf 950360688390766642) (lf 12684845205) (lf 12684845205)) (node (lf 141300197728433) (lf 1153055654958497812) (lf 141300197728433) (lf 141300197728433)) (node (lf 16577847527) (lf 9002857882564526833714) (lf 16577847527) (lf 16577847527)) (lf 878307491057238046)) (node (node (lf 129204227498123) (lf 1153019370268934152) (lf 129204227498123) (lf 129204227498123)) (node (lf 59928820162573) (lf 129754989428796) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846315699) (lf 1099009158747635816) (lf 16846315699) (lf 16846315699)) (lf 9664151568)))) (node (node (node (node (lf 1106053) (lf 918817891967942680) (lf 1106053) (lf 1106053)) (node (lf 33538393350157) (lf 738671705165299724) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912858267791) (lf 2097256) (lf 114912858267791) (lf 114912858267791)) (lf 17249001657)) (node (node (lf 1138699) (lf 123151745237038) (lf 1138699) (lf 1138699)) (node (lf 7852236851) (lf 1062946276330831884) (lf 7852236851) (lf 7852236851)) (node (lf 1777815) (lf 1153051257985663012) (lf 1777815) (lf 1777815)) (lf 3178789)) (node (node (lf 5704458261) (lf 123159127523406) (lf 5704458261) (lf 5704458261)) (node (lf 35738356244527) (lf 6567779561946705330196) (lf 35738356244527) (lf 35738356244527)) (node (lf 12986944728738600517712) (lf 1098971775352242218) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3309933)) (node (node (lf 8191210140077751713934) (lf 1062924286097981448) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111747289221) (lf 96768432144426) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772246187) (lf 7010609525898806263864) (lf 15772246187) (lf 15772246187)) (lf 13087719478))) (node (node (node (lf 872488965) (lf 7600977376260437671960) (lf 872488965) (lf 872488965)) (node (lf 846773498580123812) (lf 12348489740) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 44535388905489) (lf 7674611236765148987428) (lf 44535388905489) (lf 44535388905489)) (lf 2089087)) (node (node (lf 9887797121270128132100) (lf 1144014369366425654) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 34638441930803) (lf 936852081955274764) (lf 34638441930803) (lf 34638441930803)) (node (lf 14564368585) (lf 1153019372282200102) (lf 14564368585) (lf 14564368585)) (lf 3211569)) (node (node (lf 10671546515) (lf 14966439950) (lf 10671546515) (lf 10671546515)) (node (lf 69823216672815) (lf 1153014973027663892) (lf 69823216672815) (lf 69823216672815)) (node (lf 1990887) (lf 8781478938181588418608) (lf 1990887) (lf 1990887)) (lf 878288798419763216)) (node (node (lf 10847144912193109418018) (lf 104462731952136) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1646665) (lf 107763951239216) (lf 1646665) (lf 1646665)) (node (lf 13503584176538450182190) (lf 1153025970828460092) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 1008916280780783688))) (node (node (node (lf 2617319431) (lf 9371765731446508404766) (lf 2617319431) (lf 2617319431)) (node (lf 61027123585063) (lf 855774093314916364) (lf 61027123585063) (lf 61027123585063)) (node (lf 8265082710607389065360) (lf 1153018272636338212) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 17249067201)) (node (node (lf 927820697673220230) (lf 13825065018) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 9076653869361651826838) (lf 134148204068876) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810635) (lf 6936768498711723900970) (lf 1810635) (lf 1810635)) (lf 3547567)) (node (node (lf 972861642219094152) (lf 14966833214) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35738356228145) (lf 9002839851673342902292) (lf 35738356228145) (lf 35738356228145)) (node (lf 7852564517) (lf 1098975073887125552) (lf 7852564517) (lf 7852564517)) (lf 918841536568459288)) (node (node (lf 12416589961) (lf 7674611221371986198536) (lf 12416589961) (lf 12416589961)) (node (lf 5302231115) (lf 104465953177656) (lf 5302231115) (lf 5302231115)) (node (lf 17248690353) (lf 1153055657777070142) (lf 17248690353) (lf 17248690353)) (lf 17046986878))) (node (node (node (lf 9740205143287027277828) (lf 100067101294636) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1466419) (lf 828755793682972684) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406084) (lf 1153024869706203172) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3244301)) (node (node (lf 10035389090457605750792) (lf 8265069192104676802624) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 34638710399027) (lf 8781451897892126474254) (lf 34638710399027) (lf 34638710399027)) (node (lf 6241820749) (lf 828755796904312874) (lf 6241820749) (lf 6241820749)) (lf 3440993)) (node (node (lf 120958896783508) (lf 1062965522885083192) (lf 120958896783508) (lf 120958896783508)) (node (lf 1153027620096901296) (lf 101166076067876) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1108016365720617126) (lf 9002866889763781591090) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 10940039198)) (node (node (lf 1053936882281627786) (lf 846751503716155400) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 121510062301381) (lf 114361960628286) (lf 121510062301381) (lf 121510062301381)) (node (lf 16443662549) (lf 1153055660864077932) (lf 16443662549) (lf 16443662549)) (lf 105562780467216)))) (node (node (node (node (lf 1597573) (lf 864774695634288664) (lf 1597573) (lf 1597573)) (node (lf 59927477723173) (lf 828743699054886924) (lf 59927477723173) (lf 59927477723173)) (node (lf 131405532684431) (lf 17181868148) (lf 131405532684431) (lf 131405532684431)) (lf 17248755897)) (node (node (lf 10403045515) (lf 1008911876090232878) (lf 10403045515) (lf 10403045515)) (node (lf 4094107685) (lf 882803388063301644) (lf 4094107685) (lf 4094107685)) (node (lf 1827015) (lf 6567806593440074252326) (lf 1827015) (lf 1827015)) (lf 3326245)) (node (node (lf 14295441557) (lf 139653010145376) (lf 14295441557) (lf 14295441557)) (node (lf 35738356211743) (lf 7231862348601457147924) (lf 35738356211743) (lf 35738356211743)) (node (lf 1013431976714764496) (lf 6789203556619568693296) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3252619)) (node (node (lf 417827) (lf 6936615357632695353352) (lf 417827) (lf 417827)) (node (lf 8412670170696942895236) (lf 104465013653546) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13429720636300764741676) (lf 1153029269094957112) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 900827140743299136))) (node (node (node (lf 2483134469) (lf 116558433779736) (lf 2483134469) (lf 2483134469)) (node (lf 1062952877763674276) (lf 13959299084) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114912858317001) (lf 9002776810074652622884) (lf 114912858317001) (lf 114912858317001)) (lf 14093884494345342271550)) (node (node (lf 43432789811215) (lf 109963377180726) (lf 43432789811215) (lf 43432789811215)) (node (lf 93696104730989123407855654) (lf 104460584468492) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272217) (lf 846767996390572070) (lf 15101272217) (lf 15101272217)) (lf 3506485)) (node (node (lf 12282159239) (lf 950367283447365652) (lf 12282159239) (lf 12282159239)) (node (lf 140200686117047) (lf 7231916391796985692180) (lf 140200686117047) (lf 140200686117047)) (node (lf 1925315) (lf 7674692308155511570480) (lf 1925315) (lf 1925315)) (lf 900827137522073616)) (node (node (lf 15503646887) (lf 129751499767816) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874249) (lf 130853695766576) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911055) (lf 1153029269363392572) (lf 16040911055) (lf 16040911055)) (lf 927853686511222860))) (node (node (node (lf 11208302727) (lf 10603675678) (lf 11208302727) (lf 11208302727)) (node (lf 1369129474381430828) (lf 1062939679260966924) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1745107) (lf 8781451909986754379812) (lf 1745107) (lf 1745107)) (lf 17248821441)) (node (node (lf 1187857) (lf 1144037459110920250) (lf 1187857) (lf 1187857)) (node (lf 3825655833) (lf 8707529813608332689422) (lf 3825655833) (lf 3825655833)) (node (lf 2056415) (lf 8707655929791062081578) (lf 2056415) (lf 2056415)) (lf 3293511)) (node (node (lf 972878684850651272) (lf 1004407181514620964) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1441187619047669808) (lf 1153024868632461332) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906676901) (lf 1153055656837546032) (lf 15906676901) (lf 15906676901)) (lf 13087473688)) (node (node (lf 101166882259080) (lf 6936768480020026228744) (lf 101166882259080) (lf 101166882259080)) (node (lf 15772278987) (lf 129754720993336) (lf 15772278987) (lf 15772278987)) (node (lf 140753461969072) (lf 140750642544708) (lf 140753461969072) (lf 140753461969072)) (lf 83572547584016))) (node (node (node (lf 10268778631) (lf 112161729380396) (lf 10268778631) (lf 10268778631)) (node (lf 63225610002451) (lf 936842186350477324) (lf 63225610002451) (lf 63225610002451)) (node (lf 729159) (lf 9002866882067200196644) (lf 729159) (lf 729159)) (lf 3457297)) (node (node (lf 936845489248256136) (lf 9371900858127027437632) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 94902964506261946789871642) (lf 90169885884436) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1810645) (lf 7231970447087142141994) (lf 1810645) (lf 1810645)) (lf 3539297)) (node (node (lf 1302559) (lf 950373883738456132) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 114360215797796) (lf 1630403) (lf 1630403)) (node (lf 197919140266056) (lf 8707746006181656166450) (lf 197919140266056) (lf 197919140266056)) (lf 13087637548)) (node (node (lf 33538393350187) (lf 1153029265873731592) (lf 33538393350187) (lf 33538393350187)) (node (lf 1062963875027697860) (lf 134153170223166) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 7986896951) (lf 116557896908816)))) (node (node (node (node (lf 1597575) (lf 10201022488) (lf 1597575) (lf 1597575)) (node (lf 130304007577771) (lf 1062930883167813644) (lf 130304007577771) (lf 130304007577771)) (node (lf 8781650092016033906830) (lf 8781397866791225835556) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 135256306548920)) (node (node (lf 13624500363) (lf 13825065006) (lf 13624500363) (lf 13624500363)) (node (lf 7852204069) (lf 1071954575231434764) (lf 7852204069) (lf 7852204069)) (node (lf 2023575) (lf 7010555472807673069606) (lf 2023575) (lf 2023575)) (lf 3309863)) (node (node (lf 1237015) (lf 116010422517772) (lf 1237015) (lf 1237015)) (node (lf 69823350956063) (lf 6494019607249497178132) (lf 69823350956063) (lf 69823350956063)) (node (lf 876647) (lf 801737497674924080) (lf 876647) (lf 876647)) (lf 3416479)) (node (node (lf 1466531) (lf 8707529810309797806088) (lf 1466531) (lf 1466531)) (node (lf 98531217785703672605851654) (lf 129753781469226) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307900154029) (lf 1071957873766760504) (lf 130307900154029) (lf 130307900154029)) (lf 12885426211))) (node (node (node (lf 4630814725) (lf 819741997224280094) (lf 4630814725) (lf 4630814725)) (node (lf 26941189349391) (lf 16375513100) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858284177) (lf 6936768495413189017636) (lf 114912858284177) (lf 114912858284177)) (lf 140204578824383)) (node (node (lf 113809185431691) (lf 123157516910646) (lf 113809185431691) (lf 113809185431691)) (node (lf 105015777091751) (lf 1071964470836232204) (lf 105015777091751) (lf 105015777091751)) (node (lf 761931) (lf 1153035864956862502) (lf 761931) (lf 761931)) (lf 3359035)) (node (node (lf 10330428896601853558792) (lf 14966620196) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 139650863194294) (lf 1153018271562596372) (lf 139650863194294) (lf 139650863194294)) (node (lf 8929278100447367282850) (lf 855780693203468336) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 13087408144)) (node (node (lf 11879637157) (lf 7231862342004387381256) (lf 11879637157) (lf 11879637157)) (node (lf 114912455598217) (lf 103366038880306) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960209) (lf 1071960072790016060) (lf 16040960209) (lf 16040960209)) (lf 1144026468625399884))) (node (node (node (lf 13355835527) (lf 9371810767442782191646) (lf 13355835527) (lf 13355835527)) (node (lf 1450157) (lf 792724797103849484) (lf 1450157) (lf 1450157)) (node (lf 1744981) (lf 7010591500505180471332) (lf 1744981) (lf 1744981)) (lf 3293443)) (node (node (lf 26939175854089) (lf 7822320312737077985344) (lf 26939175854089) (lf 26939175854089)) (node (lf 12953526455) (lf 104463134605326) (lf 12953526455) (lf 12953526455)) (node (lf 1728667) (lf 6936777505910978658346) (lf 1728667) (lf 1728667)) (lf 3375445)) (node (node (lf 1269907) (lf 950360688256548912) (lf 1269907) (lf 1269907)) (node (lf 106115691389105) (lf 8707745989688981749780) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892455) (lf 1153022671622438962) (lf 1892455) (lf 1892455)) (lf 107212987285534)) (node (node (lf 90067113590792198824411146) (lf 7231925392399170682888) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 104466221613116) (lf 1679437) (lf 1679437)) (node (lf 16577896691) (lf 1098992666073170000) (lf 16577896691) (lf 16577896691)) (lf 864770297587679248))) (node (node (node (lf 9731907717) (lf 139649520484396) (lf 9731907717) (lf 9731907717)) (node (lf 133052920774802) (lf 140748897206284) (lf 133052920774802) (lf 133052920774802)) (node (lf 974919) (lf 8781532974780047196196) (lf 974919) (lf 974919)) (lf 3408153)) (node (node (lf 82814444134824463330082835) (lf 116561655005256) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1548349) (lf 101165002326036) (lf 1548349) (lf 1548349)) (node (lf 1040479) (lf 1153024870108856362) (lf 1040479) (lf 1040479)) (lf 3178857)) (node (node (lf 10551960982613777367054) (lf 1062965524495695952) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681079912863791333380) (lf 134151425392676) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449960491) (lf 1153035865762168882) (lf 7449960491) (lf 7449960491)) (lf 107215269134382)) (node (node (lf 24741897609229) (lf 140746616012808) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 17181474884) (lf 1695823) (lf 1695823)) (lf 2023655) (lf 7084261376612771282968))))) (node (node (node (node (node (lf 90119) (lf 94568200896536) (lf 90119) (lf 90119)) (node (lf 33538393350181) (lf 801718802353078284) (lf 33538393350181) (lf 33538393350181)) (node (lf 100949364644900102929432590) (lf 17181573200) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 17114783927)) (node (node (lf 13490069641) (lf 105557411708974) (lf 13490069641) (lf 13490069641)) (node (lf 7852204083) (lf 882802288551657484) (lf 7852204083) (lf 7852204083)) (node (lf 1827033) (lf 1153035864822644772) (lf 1827033) (lf 1827033)) (lf 3473695)) (node (node (lf 7748434236364146507923) (lf 123158993305676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12886450348) (lf 130851816718356) (lf 12886450348) (lf 12886450348)) (node (lf 1826975) (lf 8707746001783609655338) (lf 1826975) (lf 1826975)) (lf 3178861)) (node (node (lf 999903581552459926) (lf 792708304429219848) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125908377215173) (lf 114360350015526) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040943819) (lf 1153051258925187122) (lf 16040943819) (lf 16040943819)) (lf 900827140072210486))) (node (node (node (lf 1597587) (lf 105563317338136) (lf 1597587) (lf 1597587)) (node (lf 130304007577765) (lf 11408850956) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750412361) (lf 6936741473815424745508) (lf 53331750412361) (lf 53331750412361)) (lf 17114816755)) (node (node (lf 9887797105876965343236) (lf 864791188308705334) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7852040213) (lf 1098979471933243404) (lf 7852040213) (lf 7852040213)) (node (lf 6510288969) (lf 6936777503711955402790) (lf 6510288969) (lf 6510288969)) (lf 3309867)) (node (node (lf 10671562903) (lf 129756532932620) (lf 10671562903) (lf 10671562903)) (node (lf 69823216705583) (lf 765693307493105684) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876163) (lf 6936804530807277813808) (lf 1876163) (lf 1876163)) (lf 3473791)) (node (node (lf 1026915284114751620) (lf 97865662087176) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893165191) (lf 101166881374256) (lf 13893165191) (lf 13893165191)) (node (lf 1067481769849749676) (lf 7674701321951836094524) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 918844288233209928))) (node (node (node (lf 13221666949) (lf 819741997492781086) (lf 13221666949) (lf 13221666949)) (node (lf 34637770743847) (lf 801730896981164044) (lf 34637770743847) (lf 34637770743847)) (node (lf 14027432081) (lf 8707655926492527198244) (lf 14027432081) (lf 14027432081)) (lf 9445881518900173848766)) (node (node (lf 113810124955783) (lf 1144019866924613690) (lf 113810124955783) (lf 113810124955783)) (node (lf 9076653869361651925158) (lf 140751447654412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 614427) (lf 1153055656166457382) (lf 614427) (lf 614427)) (lf 3440961)) (node (node (lf 84122774184073) (lf 14966784056) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581121) (lf 1153019371074240532) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 8707800048277673082928) (lf 7047258149) (lf 7047258149)) (lf 878301993096364056)) (node (node (lf 12416589989) (lf 6567806576947399835656) (lf 12416589989) (lf 12416589989)) (node (lf 972888033719779464) (lf 134152364916786) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 17248919761) (lf 8781532989073698357310) (lf 17248919761) (lf 17248919761)) (lf 15033720928))) (node (node (node (lf 9740205138888510980100) (lf 123155906297886) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1581233) (lf 140748628738060) (lf 1581233) (lf 1581233)) (node (lf 119311307415701) (lf 7674692301558441803812) (lf 119311307415701) (lf 119311307415701)) (lf 3326217)) (node (node (lf 44533509398541) (lf 112163071557696) (lf 44533509398541) (lf 44533509398541)) (node (lf 1581241) (lf 8781415869095107444750) (lf 1581241) (lf 1581241)) (node (lf 1810525) (lf 9002812842170206535722) (lf 1810525) (lf 1810525)) (lf 3318163)) (node (node (lf 14832607381) (lf 950367285460631602) (lf 14832607381) (lf 14832607381)) (node (lf 141300197695665) (lf 93469494558756) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040911047) (lf 1153024870645727282) (lf 16040911047) (lf 16040911047)) (lf 900827138461597726)) (node (node (lf 94569476931722) (lf 1153022668803866632) (lf 94569476931722) (lf 94569476931722)) (node (lf 59929625468997) (lf 134153036005436) (lf 59929625468997) (lf 59929625468997)) (node (lf 9224480056519836713138) (lf 140753461166184) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1143993478645497872)))) (node (node (node (node (lf 1138821) (lf 1008889885857529880) (lf 1138821) (lf 1138821)) (node (lf 59927477755949) (lf 765693303332175884) (lf 59927477755949) (lf 59927477755949)) (node (lf 131405666967695) (lf 134156257230956) (lf 131405666967695) (lf 131405666967695)) (lf 17248985305)) (node (node (lf 1006739467) (lf 475182) (lf 1006739467) (lf 1006739467)) (node (lf 3422855189) (lf 1098975073886666764) (lf 3422855189) (lf 3422855189)) (node (lf 1728711) (lf 9003083054849314373668) (lf 1728711) (lf 1728711)) (lf 3195173)) (node (node (lf 10268876947) (lf 139651802185806) (lf 10268876947) (lf 10268876947)) (node (lf 35738356244511) (lf 6789140490831622602772) (lf 35738356244511) (lf 35738356244511)) (node (lf 1585320401457348696) (lf 140748897714218) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3342701)) (node (node (lf 303139) (lf 1098953083653816328) (lf 303139) (lf 303139)) (node (lf 8412670172896167502018) (lf 97867943788586) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1941613) (lf 1153024871048380472) (lf 1941613) (lf 1941613)) (lf 1144021519950659638))) (node (node (node (lf 2483101701) (lf 112160387203096) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488486564) (lf 12616957964) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750395921) (lf 765702103586127908) (lf 53331750395921) (lf 53331750395921)) (lf 14093884496544902529118)) (node (node (lf 9887797121270329483268) (lf 7822284278442500816950) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 31339772796967) (lf 103361072824332) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777877) (lf 6936804525309719674918) (lf 1777877) (lf 1777877)) (lf 3244337)) (node (node (lf 12282159251) (lf 1004407180038225934) (lf 12282159251) (lf 12282159251)) (node (lf 69823216672799) (lf 6567833605142233874452) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892547) (lf 9002839867066505691184) (lf 1892547) (lf 1892547)) (lf 107212047761424)) (node (node (lf 10847144907794593103878) (lf 107761266884616) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874309) (lf 114361021104176) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114718443) (lf 7674728343549600366652) (lf 17114718443) (lf 17114718443)) (lf 13423108168))) (node (node (node (lf 2617368583) (lf 864777994169171998) (lf 2617368583) (lf 2617368583)) (node (lf 1450033) (lf 882795691481792524) (lf 1450033) (lf 1450033)) (node (lf 696403) (lf 6789203550022498926628) (lf 696403) (lf 696403)) (lf 17249067201)) (node (node (lf 927828394321764490) (lf 14227767354) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 9076653868811560468630) (lf 17180721164) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056413) (lf 7231916403891613597738) (lf 2056413) (lf 2056413)) (lf 3195205)) (node (node (lf 972878684850667668) (lf 2097375) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35738222010417) (lf 1153022669609173012) (lf 35738222010417) (lf 35738222010417)) (node (lf 6778560549) (lf 140749300367408) (lf 6778560549) (lf 6778560549)) (lf 954870333587488792)) (node (node (lf 101166882275492) (lf 765686710423339016) (lf 101166882275492) (lf 101166882275492)) (node (lf 13893214411) (lf 107764488110136) (lf 13893214411) (lf 13893214411)) (node (lf 140753462198480) (lf 8707800059272789360708) (lf 140753462198480) (lf 140753462198480)) (lf 17047249022))) (node (node (node (lf 84122371432583) (lf 11543199788) (lf 84122371432583) (lf 84122371432583)) (node (lf 3959873587) (lf 846770192460890124) (lf 3959873587) (lf 3959873587)) (node (lf 8117540287063797563540) (lf 7231979450987862016036) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3293453)) (node (node (lf 10035389090457605734408) (lf 113262583201856) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 34638710399019) (lf 8781478919489890746382) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101305037) (lf 8707691958588081111082) (lf 15101305037) (lf 15101305037)) (lf 3473761)) (node (node (lf 14765490330) (lf 1098994319904112696) (lf 14765490330) (lf 14765490330)) (node (lf 565315) (lf 103365099356196) (lf 565315) (lf 565315)) (node (lf 197919140266084) (lf 1153025970157371442) (lf 197919140266084) (lf 197919140266084)) (lf 13087522846)) (node (node (lf 128654337392778) (lf 8781496930589865377800) (lf 128654337392778) (lf 128654337392778)) (node (lf 130306155323589) (lf 12751536190) (lf 130306155323589) (lf 130306155323589)) (lf 16443547861) (lf 9371810759746200797200)))) (node (node (node (node (lf 1138823) (lf 900803493190123544) (lf 1138823) (lf 1138823)) (node (lf 59926403915789) (lf 882786895388639244) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092566125297862) (lf 6272640672762163413028) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 140753999134936)) (node (node (lf 11476787339) (lf 12885426222) (lf 11476787339) (lf 11476787339)) (node (lf 4094107669) (lf 936846584397053964) (lf 4094107669) (lf 4094107669)) (node (lf 2023647) (lf 9002776811174164250662) (lf 2023647) (lf 2023647)) (lf 3162407)) (node (node (lf 117108257235077) (lf 1004384089891045384) (lf 117108257235077) (lf 117108257235077)) (node (lf 69823350956087) (lf 9002749779680795328532) (lf 69823350956087) (lf 69823350956087)) (node (lf 1153045214564942040) (lf 6936777509209513541680) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3449251)) (node (node (lf 1351843) (lf 6272559592575707807752) (lf 1351843) (lf 1351843)) (node (lf 8412670172895966150788) (lf 107763548586026) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1639370194458083372) (lf 936849884542795832) (lf 1639370194458083372) (lf 1639370194458083372)) (lf 918841539252813888))) (node (node (node (lf 4630618117) (lf 123155503644696) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877965025444) (lf 851980) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14027448525) (lf 1153014974101405732) (lf 14027448525) (lf 14027448525)) (lf 115457101795695841518534718)) (node (node (lf 43433863553039) (lf 112162400469046) (lf 43433863553039) (lf 43433863553039)) (node (lf 93696104730989123407855638) (lf 1071961172301299724) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777865) (lf 1153024869840420902) (lf 1777865) (lf 1777865)) (lf 3359031)) (node (node (lf 6715326495144419672198) (lf 1004410478975811604) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 140200686117023) (lf 792714905257377812) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925283) (lf 846773493948710960) (lf 1925283) (lf 1925283)) (lf 918841536031588368)) (node (node (lf 15503515783) (lf 130851011411976) (lf 15503515783) (lf 15503515783)) (node (lf 114912455614661) (lf 134152230699056) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114718415) (lf 936852083566051388) (lf 17114718415) (lf 17114718415)) (lf 1008918479804039244))) (node (node (node (lf 13355786375) (lf 1144001175226892318) (lf 13355786375) (lf 13355786375)) (node (lf 1369121227842879504) (lf 1071946878649925644) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1728707) (lf 9002812838871671652388) (lf 1728707) (lf 1728707)) (lf 3162371)) (node (node (lf 9346855575561) (lf 17046683706) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737953558553) (lf 96766553096206) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826971) (lf 9002803834970951778346) (lf 1826971) (lf 1826971)) (lf 3359055)) (node (node (lf 1269787) (lf 1098994318561935396) (lf 1269787) (lf 1269787)) (node (lf 106115691421881) (lf 7674701299961603538964) (lf 106115691421881) (lf 106115691421881)) (node (lf 16443547845) (lf 6936804531906789441586) (lf 16443547845) (lf 16443547845)) (lf 1144003925751349272)) (node (node (lf 32438747504683) (lf 7674638242969750470664) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893197963) (lf 130854232637496) (lf 13893197963) (lf 13893197963)) (node (lf 140753327751344) (lf 1153051260133146692) (lf 140753327751344) (lf 140753327751344)) (lf 7084261372214724771856))) (node (node (node (lf 110511187370119) (lf 113261241024556) (lf 110511187370119) (lf 110511187370119)) (node (lf 100067571941522) (lf 93465468026892) (lf 100067571941522) (lf 100067571941522)) (node (lf 974937) (lf 1153025969217847332) (lf 974937) (lf 974937)) (lf 3522833)) (node (node (lf 114361021636750) (lf 123158187999296) (lf 114361021636750) (lf 114361021636750)) (node (lf 94905178124558541550665770) (lf 93468420816916) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810637) (lf 7674692304856976687146) (lf 1810637) (lf 1810637)) (lf 3162467)) (node (node (lf 10551960965571011592206) (lf 1062965523690389572) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1663171) (lf 11006705700) (lf 1663171) (lf 1663171)) (node (lf 197919140249672) (lf 1153029268692303922) (lf 197919140249672) (lf 197919140249672)) (lf 100066497314862)) (node (node (lf 26941055131661) (lf 8707800026287440527368) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062970472298815690) (lf 17181425726) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 8523800631) (lf 123154966773776)))) (node (node (node (node (lf 1204363) (lf 7527136356769936703512) (lf 1204363) (lf 1204363)) (node (lf 103915460059301) (lf 1098959680723648524) (lf 103915460059301) (lf 103915460059301)) (node (lf 1712209) (lf 1153012775078117412) (lf 1712209) (lf 1712209)) (lf 140753998905528)) (node (node (lf 909820593553129611) (lf 14227767342) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 7852204053) (lf 1098976173398310924) (lf 7852204053) (lf 7852204053)) (node (lf 9076798002143725928598) (lf 8707655927592038826022) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3326247)) (node (node (lf 2080579607) (lf 116010825220108) (lf 2080579607) (lf 2080579607)) (node (lf 34638576148527) (lf 6567806583544469602324) (lf 34638576148527) (lf 34638576148527)) (node (lf 106994141370981130044981282) (lf 8707664940288851722288) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359103)) (node (node (lf 1351717) (lf 1153002877594271752) (lf 1351717) (lf 1351717)) (node (lf 13893181639) (lf 130853293113386) (lf 13893181639) (lf 13893181639)) (node (lf 15906676941) (lf 140749837238328) (lf 15906676941) (lf 15906676941)) (lf 12886237248))) (node (node (node (lf 10000343173) (lf 86865311285278) (lf 10000343173) (lf 10000343173)) (node (lf 61026184060971) (lf 2097164) (lf 61026184060971) (lf 61026184060971)) (node (lf 15101206735) (lf 7010555471708161441828) (lf 15101206735) (lf 15101206735)) (lf 140204310388927)) (node (node (lf 87420906365063) (lf 139650191573046) (lf 87420906365063) (lf 87420906365063)) (node (lf 105015642841255) (lf 1098986069003108364) (lf 105015642841255) (lf 105015642841255)) (node (lf 1007709) (lf 1098969576328986662) (lf 1007709) (lf 1007709)) (lf 3391803)) (node (node (lf 10330573011789929414664) (lf 14161362986) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1144019871287656606) (lf 6789203541226405904404) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1876069) (lf 9002866888664269963312) (lf 1876069) (lf 1876069)) (lf 1144021517400522768)) (node (node (lf 12416508069) (lf 738665112659066888) (lf 12416508069) (lf 12416508069)) (node (lf 119310502109321) (lf 104465550524466) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040960177) (lf 140750105673788) (lf 16040960177) (lf 16040960177)) (lf 13826023502))) (node (node (node (lf 11208417415) (lf 109961766567966) (lf 11208417415) (lf 11208417415)) (node (lf 106114751766673) (lf 801731996492808204) (lf 106114751766673) (lf 106114751766673)) (node (lf 102762974726248130400632900) (lf 8781478931584518651940) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3350935)) (node (node (lf 44531361898505) (lf 8265042170506912530496) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416639129) (lf 114358739402766) (lf 12416639129) (lf 12416639129)) (node (lf 2056395) (lf 7231925411090868355114) (lf 2056395) (lf 2056395)) (lf 3391829)) (node (node (lf 1269899) (lf 1004407182319927344) (lf 1269899) (lf 1269899)) (node (lf 141300197744825) (lf 1062930883168501780) (lf 141300197744825) (lf 141300197744825)) (node (lf 7449944167) (lf 7010609522600271380530) (lf 7449944167) (lf 7449944167)) (lf 819744752982736926)) (node (node (lf 90068884532267570048622626) (lf 801715507442368520) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 59928551710789) (lf 107764756545596) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846332147) (lf 140751447851088) (lf 16846332147) (lf 16846332147)) (lf 9664053264))) (node (node (node (lf 10268778629) (lf 100059450884142) (lf 10268778629) (lf 10268778629)) (node (lf 1089971177395601554) (lf 801737494051029004) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 581655) (lf 1153029267752779812) (lf 581655) (lf 581655)) (lf 3424537)) (node (node (lf 10134659219) (lf 123158724870216) (lf 10134659219) (lf 10134659219)) (node (lf 4362575931) (lf 104463537258516) (lf 4362575931) (lf 4362575931)) (node (lf 778271) (lf 8707718980185845383210) (lf 778271) (lf 778271)) (lf 3211625)) (node (node (lf 86441664369572064459407374) (lf 1099008065611399276) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 97926681115941660810297348) (lf 17181212708) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040960235) (lf 1062947375842918450) (lf 16040960235) (lf 16040960235)) (lf 123158389325870)) (node (node (lf 59926403964965) (lf 1153051256106614792) (lf 59926403964965) (lf 59926403964965)) (node (lf 61028331806791) (lf 13959495760) (lf 61028331806791) (lf 61028331806791)) (lf 2023607) (lf 7379409281792660979736))))) (node (node (node (node (node (lf 548871) (lf 819738698689396760) (lf 548871) (lf 548871)) (node (lf 26941055082509) (lf 846754799297871884) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644899552838074382) (lf 15838576744) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16577781943)) (node (node (lf 13490135177) (lf 112155286781998) (lf 13490135177) (lf 13490135177)) (node (lf 4094058533) (lf 936845484885409804) (lf 4094058533) (lf 4094058533)) (node (lf 1777863) (lf 1071946878650482724) (lf 1777863) (lf 1777863)) (lf 3490079)) (node (node (lf 1220629) (lf 139651667968076) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 134150351650836) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 1153029268155433002) (lf 1843297) (lf 1843297)) (lf 3195245)) (node (node (lf 999903581552459918) (lf 801715503818178568) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 117111478853765) (lf 129753513033766) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040943787) (lf 1153052358436831282) (lf 16040943787) (lf 16040943787)) (lf 1008913531129298998))) (node (node (node (lf 7158066364012550996100) (lf 9371810764144247308312) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304812916909) (lf 11811553292) (lf 130304812916909) (lf 130304812916909)) (node (lf 53331750412305) (lf 7010528450110397169700) (lf 53331750412305) (lf 53331750412305)) (lf 17114816747)) (node (node (lf 81000834017446539126980612) (lf 900819985864540214) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11363716799950966112276) (lf 140749836845068) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 6510288921) (lf 801732000116785190) (lf 6510288921) (lf 6510288921)) (lf 3326251)) (node (node (lf 10268893319) (lf 134154579509260) (lf 10268893319) (lf 10268893319)) (node (lf 69823216705567) (lf 8707628896098669903892) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876131) (lf 828759095439196208) (lf 1876131) (lf 1876131)) (lf 3506559)) (node (node (lf 1368103) (lf 101164197019656) (lf 1368103) (lf 1368103)) (node (lf 15503777927) (lf 103365904662576) (lf 15503777927) (lf 15503777927)) (node (lf 1957999) (lf 8707718990081450033212) (lf 1957999) (lf 1957999)) (lf 927851487487967304))) (node (node (node (lf 13221798021) (lf 7084369466302363254814) (lf 13221798021) (lf 13221798021)) (node (lf 25841409253391) (lf 828752495148040204) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027399313) (lf 8781442902787499622436) (lf 14027399313) (lf 14027399313)) (lf 2105599)) (node (node (lf 711647915559436422) (lf 13422362682) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9076653869361651925142) (lf 129749620686860) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007643) (lf 6567833617236861780010) (lf 1007643) (lf 1007643)) (lf 3506497)) (node (node (lf 101715094446217) (lf 14161510460) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738356260921) (lf 6936804515414115024916) (lf 35738356260921) (lf 35738356260921)) (node (lf 7315693637) (lf 1153035865627951152) (lf 7315693637) (lf 7315693637)) (lf 878307490654584856)) (node (node (lf 11879620745) (lf 6936741458422261956616) (lf 11879620745) (lf 11879620745)) (node (lf 972891882211819656) (lf 17181327410) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 17248919729) (lf 9002947961154144174142) (lf 17248919729) (lf 17248919729)) (lf 15033983072))) (node (node (node (lf 9740205143286557491204) (lf 139648580960286) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1450129) (lf 792726996127137804) (lf 1450129) (lf 1450129)) (node (lf 134704738771093) (lf 8707709969688055742500) (lf 134704738771093) (lf 134704738771093)) (lf 3178765)) (node (node (lf 44533509398537) (lf 9371864829330008408128) (lf 44533509398537) (lf 44533509398537)) (node (lf 12953526425) (lf 8781442890692871716878) (lf 12953526425) (lf 12953526425)) (node (lf 6510321749) (lf 1153019372550635562) (lf 6510321749) (lf 6510321749)) (lf 3375457)) (node (node (lf 12617728148) (lf 1062965522482430002) (lf 12617728148) (lf 12617728148)) (node (lf 869299194305118384) (lf 96768029491236) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040911015) (lf 7674701316454277955634) (lf 16040911015) (lf 16040911015)) (lf 918841536971112478)) (node (node (lf 128654404575394) (lf 7231970428395444469768) (lf 128654404575394) (lf 128654404575394)) (node (lf 59928551661581) (lf 17181409340) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007157) (lf 140753863868520) (lf 2007157) (lf 2007157)) (lf 7379562399781945344016)))) (node (node (node (node (lf 1204357) (lf 10200924184) (lf 1204357) (lf 1204357)) (node (lf 59926672416781) (lf 792714901499052044) (lf 59926672416781) (lf 59926672416781)) (node (lf 113813078204559) (lf 17181802604) (lf 113813078204559) (lf 113813078204559)) (lf 17248985273)) (node (node (lf 2885787659) (lf 139646432919598) (lf 2885787659) (lf 2885787659)) (node (lf 7852154917) (lf 140749299908620) (lf 7852154917) (lf 7852154917)) (node (lf 2023635) (lf 1153052357497307172) (lf 2023635) (lf 2023635)) (lf 3227941)) (node (node (lf 14295408787) (lf 123159530176596) (lf 14295408787) (lf 14295408787)) (node (lf 69823350956091) (lf 6936714443421567451156) (lf 69823350956091) (lf 69823350956091)) (node (lf 1585320401457348688) (lf 1153051258388316202) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3342703)) (node (node (lf 319523) (lf 140746615259144) (lf 319523) (lf 319523)) (node (lf 7822338331541218279556) (lf 101166478721066) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1639370194860933164) (lf 1153025970560024632) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 1335354))) (node (node (node (lf 4630585349) (lf 9371864807339775852568) (lf 4630585349) (lf 4630585349)) (node (lf 1062946280693907620) (lf 12751192076) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53331750363153) (lf 8707628904894762926116) (lf 53331750363153) (lf 53331750363153)) (lf 14093884496544902398014)) (node (node (lf 1171471) (lf 105565330604086) (lf 1171471) (lf 1171471)) (node (lf 34638307680295) (lf 1062952873400696844) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368537) (lf 1153022670817132582) (lf 14564368537) (lf 14564368537)) (lf 3326257)) (node (node (lf 10671546503) (lf 950356288330924052) (lf 10671546503) (lf 10671546503)) (node (lf 69823216607263) (lf 6789194534027151147028) (lf 69823216607263) (lf 69823216607263)) (node (lf 1892515) (lf 1153022671488221232) (lf 1892515) (lf 1892515)) (lf 878301992559493136)) (node (node (lf 10847144912192639614982) (lf 114358336749576) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120437257) (lf 11812012080) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943823) (lf 882808888037507132) (lf 16040943823) (lf 16040943823)) (lf 13423370312))) (node (node (node (lf 9597689991) (lf 918821190502924318) (lf 9597689991) (lf 9597689991)) (node (lf 35737416622097) (lf 936838887815544844) (lf 35737416622097) (lf 35737416622097)) (node (lf 942163) (lf 6936777502612443775012) (lf 942163) (lf 942163)) (lf 2105569)) (node (node (lf 927828394321764486) (lf 1144030862041055290) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1515577) (lf 140753326931980) (lf 1515577) (lf 1515577)) (node (lf 1810587) (lf 7674638261661448142890) (lf 1810587) (lf 1810587)) (lf 3227973)) (node (node (lf 7969822186296669536392) (lf 950357388916310052) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1441187619047702584) (lf 7010609506107596963860) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443613413) (lf 1153051258790969392) (lf 16443613413) (lf 16443613413)) (lf 1008913529116033048)) (node (node (lf 96768164659336) (lf 1153014972222357512) (lf 96768164659336) (lf 96768164659336)) (node (lf 15772262603) (lf 114361557975096) (lf 15772262603) (lf 15772262603)) (node (lf 140753462198448) (lf 1153035866970128452) (lf 140753462198448) (lf 140753462198448)) (lf 684626311284719632))) (node (node (node (lf 9731907719) (lf 105564659515436) (lf 9731907719) (lf 9731907719)) (node (lf 7717969971) (lf 855777391849848844) (lf 7717969971) (lf 7717969971)) (node (lf 9003002018649834406036) (lf 7674701308757696561188) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3326221)) (node (node (lf 114908697059465) (lf 9371873836529263165504) (lf 114908697059465) (lf 114908697059465)) (node (lf 33539064487979) (lf 8781505941087655018510) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843421) (lf 9002839863767970807850) (lf 1843421) (lf 1843421)) (lf 3490145)) (node (node (lf 120958896783508) (lf 122608298033214) (lf 120958896783508) (lf 120958896783508)) (node (lf 581699) (lf 104464611000356) (lf 581699) (lf 581699)) (node (lf 1621353597059760200) (lf 7674728338052042227762) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 1144021518340046878)) (node (node (lf 1417261) (lf 1153024867827154952) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 129755123646526) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 134706416615636) (lf 112159850332176)))) (node (node (node (node (lf 1204359) (lf 918817891968040984) (lf 1204359) (lf 1204359)) (node (lf 59927477723149) (lf 936830091722391564) (lf 59927477723149) (lf 59927477723149)) (node (lf 8191291231262545068174) (lf 6494001601647080685604) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 140753999134904)) (node (node (lf 13624270987) (lf 1144019866924613678) (lf 13624270987) (lf 13624270987)) (node (lf 7852236857) (lf 97863514603532) (lf 7852236857) (lf 7852236857)) (node (lf 2023623) (lf 1153014974235623462) (lf 2023623) (lf 2023623)) (lf 3211559)) (node (node (lf 14295408773) (lf 1004400582565707784) (lf 14295408773) (lf 14295408773)) (node (lf 35738356146207) (lf 1153011674492731412) (lf 35738356146207) (lf 35738356146207)) (node (lf 843877) (lf 7010564485504485965872) (lf 843877) (lf 843877)) (lf 3187075)) (node (node (lf 1368227) (lf 6493920521460625080328) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 114360618450986) (lf 1630279) (lf 1630279)) (node (lf 15906726093) (lf 8781587028970692018232) (lf 15906726093) (lf 15906726093)) (lf 954870336271843392))) (node (node (node (lf 2483200005) (lf 139648178307096) (lf 2483200005) (lf 2483200005)) (node (lf 26941189349415) (lf 15838576652) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912858316945) (lf 6567833613938326896676) (lf 114912858316945) (lf 114912858316945)) (lf 141304358985919)) (node (node (lf 43433863667727) (lf 113261912113206) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015777091763) (lf 107759119400972) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564270233) (lf 882796793409601574) (lf 14564270233) (lf 14564270233)) (lf 3424567)) (node (node (lf 1253401) (lf 122605479460884) (lf 1253401) (lf 1253401)) (node (lf 140200551833759) (lf 8707655917696434176020) (lf 140200551833759) (lf 140200551833759)) (node (lf 1990851) (lf 8707709976285125509168) (lf 1990851) (lf 1990851)) (lf 1008913528579162128)) (node (node (lf 127005875298439) (lf 17180983304) (lf 127005875298439) (lf 127005875298439)) (node (lf 110514274869385) (lf 17181311024) (lf 110514274869385) (lf 110514274869385)) (node (lf 1144045712696983758) (lf 8707800054874742849596) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 13691543628))) (node (node (node (lf 10134610055) (lf 7600923336363444011038) (lf 10134610055) (lf 10134610055)) (node (lf 1369129474381414416) (lf 1098968476816801804) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1990867) (lf 1153019372147982372) (lf 1990867) (lf 1990867)) (lf 3195139)) (node (node (lf 26939175854093) (lf 7527172407557188288576) (lf 26939175854093) (lf 26939175854093)) (node (lf 4362543129) (lf 97866064740366) (lf 4362543129) (lf 4362543129)) (node (lf 1728715) (lf 1153018273038991402) (lf 1728715) (lf 1728715)) (lf 3457359)) (node (node (lf 3959676955) (lf 1004407181648838694) (lf 3959676955) (lf 3959676955)) (node (lf 106115691421873) (lf 9002866873271107174420) (lf 106115691421873) (lf 106115691421873)) (node (lf 16443547813) (lf 7010591508201761865778) (lf 16443547813) (lf 16443547813)) (lf 1144021517937393688)) (node (node (lf 25841543503883) (lf 8707655911099364409352) (lf 25841543503883) (lf 25841543503883)) (node (lf 15772246155) (lf 134152767569976) (lf 15772246155) (lf 15772246155)) (node (lf 1990771) (lf 1153052359644790852) (lf 1990771) (lf 1990771)) (lf 86871082516496))) (node (node (node (lf 13490004103) (lf 116559775957036) (lf 13490004103) (lf 13490004103)) (node (lf 133053122240674) (lf 1062942977795899404) (lf 133053122240674) (lf 133053122240674)) (node (lf 729111) (lf 7674728330355460833316) (lf 729111) (lf 729111)) (lf 3358995)) (node (node (lf 114361021636744) (lf 9371954901322555981888) (lf 114361021636744) (lf 114361021636744)) (node (lf 94905178124558541550665754) (lf 96766955749396) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 794719) (lf 846770195413827626) (lf 794719) (lf 794719)) (lf 3195235)) (node (node (lf 10551960982613777399830) (lf 1098994320709419076) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1613893) (lf 129753378816036) (lf 1613893) (lf 1613893)) (node (lf 7449976939) (lf 936846586007912498) (lf 7449976939) (lf 7449976939)) (lf 107214597963822)) (node (node (lf 59926672416811) (lf 1153035862943596552) (lf 59926672416811) (lf 59926672416811)) (node (lf 1062970472097464516) (lf 114362363281476) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 2023667) (lf 9371954874934276915216)))) (node (node (node (node (lf 1335435) (lf 7600923333064909127704) (lf 1335435) (lf 1335435)) (node (lf 130303739125925) (lf 140747420631052) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523156041) (lf 6494019616045590200356) (lf 44535523156041) (lf 44535523156041)) (lf 140753864687800)) (node (node (lf 42332338626571) (lf 15033172014) (lf 42332338626571) (lf 42332338626571)) (node (lf 4093943829) (lf 140749434142732) (lf 4093943829) (lf 4093943829)) (node (lf 6510288981) (lf 8781442903887011250214) (lf 6510288981) (lf 6510288981)) (lf 3162411)) (node (node (lf 3691192343) (lf 122608297689100) (lf 3691192343) (lf 3691192343)) (node (lf 34638576148511) (lf 6789167512429386874900) (lf 34638576148511) (lf 34638576148511)) (node (lf 1892581) (lf 8781451916583824146480) (lf 1892581) (lf 1892581)) (lf 3383707)) (node (node (lf 10773348923200854310916) (lf 91268592222216) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503794375) (lf 134151828045866) (lf 15503794375) (lf 15503794375)) (node (lf 15906676909) (lf 1153051259327840312) (lf 15906676909) (lf 15906676909)) (lf 12885450816))) (node (node (node (lf 11074084997) (lf 864777994169073694) (lf 11074084997) (lf 11074084997)) (node (lf 26941189316623) (lf 747687700647411724) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027448465) (lf 7231916400593078714404) (lf 14027448465) (lf 14027448465)) (lf 9445881521099734106334)) (node (node (lf 113809185431687) (lf 954868679756480570) (lf 113809185431687) (lf 113809185431687)) (node (lf 105015642742935) (lf 140750642249740) (lf 105015642742935) (lf 105015642742935)) (node (lf 761883) (lf 140748629278758) (lf 761883) (lf 761883)) (lf 3506491)) (node (node (lf 10330573028832560988180) (lf 14161412144) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 139650863194270) (lf 6936777493816350752788) (lf 139650863194270) (lf 139650863194270)) (node (lf 7315726437) (lf 1153025970023153712) (lf 7315726437) (lf 7315726437)) (lf 878288798956634136)) (node (node (lf 11208532105) (lf 1153011673687425032) (lf 11208532105) (lf 11208532105)) (node (lf 972891882211819716) (lf 107764085456946) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 17248936145) (lf 1153051259596275772) (lf 17248936145) (lf 17248936145)) (lf 14228414548))) (node (node (node (lf 13356032135) (lf 112160789856286) (lf 13356032135) (lf 13356032135)) (node (lf 12953460909) (lf 882796790993436684) (lf 12953460909) (lf 12953460909)) (node (lf 102762089264516544363790356) (lf 9002839860469435924516) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3178761)) (node (node (lf 44533509398543) (lf 109964048269376) (lf 44533509398543) (lf 44533509398543)) (node (lf 1515703) (lf 130851414065166) (lf 1515703) (lf 1515703)) (node (lf 1663131) (lf 801734199140040746) (lf 1663131) (lf 1663131)) (lf 3490133)) (node (node (lf 10671579283) (lf 1071979318672736304) (lf 10671579283) (lf 10671579283)) (node (lf 141300197744817) (lf 140747421319188) (lf 141300197744817) (lf 141300197744817)) (node (lf 7047274535) (lf 8707709977384637136946) (lf 7047274535) (lf 7047274535)) (lf 878301993499017246)) (node (node (lf 90068884478223274941366282) (lf 8707664918298619166728) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928820162629) (lf 114361826410556) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443662515) (lf 1153051260938453072) (lf 16443662515) (lf 16443662515)) (lf 100065222246416))) (node (node (node (lf 13490004101) (lf 864791188308672558) (lf 13490004101) (lf 13490004101)) (node (lf 4094107699) (lf 828759092217905164) (lf 4094107699) (lf 4094107699)) (node (lf 974871) (lf 936838889426518052) (lf 974871) (lf 974871)) (lf 3490073)) (node (node (lf 12013707411) (lf 139651399532616) (lf 12013707411) (lf 12013707411)) (node (lf 4094124077) (lf 114359142055956) (lf 4094124077) (lf 4094124077)) (node (lf 1843423) (lf 9002866885365735079978) (lf 1843423) (lf 1843423)) (lf 3228009)) (node (node (lf 105014032031887) (lf 140753327775852) (lf 105014032031887) (lf 105014032031887)) (node (lf 97926681115943859833552900) (lf 93469628776486) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906726091) (lf 1071954575231877170) (lf 15906726091) (lf 15906726091)) (lf 1597486)) (node (node (lf 33538124898317) (lf 1153052355618258952) (lf 33538124898317) (lf 33538124898317)) (node (lf 100949364644900102929465414) (lf 129756331606096) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 17114783987) (lf 7526983234382605828120))))))
set_option maxRecDepth 524288 in
private def p21156 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14140c346418a061902322c5030c893b6e2ff8eda83d706640f5418b8a0a062a789c04107e137de2828df69e23042c09f4f0f873e1272786c4f502d13c2e00b81189d3b140c19b8e9c9e1313cc08b81689e0f14041ce849c9d7f053424d861a8e13141475f46cf8e121b3a05ec0b9017a009a286c4f70a193c1627e811d02ed3c0e74083529e033b9c09d4eff824a020c0a5471d8e3e13ec38e862e9dfb188c27d83210bea18ba747ce8f1c9311dc23a8e069c5f17f4170861c88bf113422f465b8bf21862004c0090dca196a344c4fd0d1137d60cc8e2e8de3047409f46df89fa0cb46fa46cb8de21b7a33ac6cb0ce91b5638f86d482870664724413b828611dc09d4efb827e3be633e86c488d7114c2354e7d88a639f2742c4fd1d093bde186811d1d070d3c7418e989daf13f412780b11dae0d42703c4fb1c0d3a8e27d8ea2858b0f3427142c38586126c1624e079c0e05da77ac113025212bc0a64ef39d060d4a778ce8106a13bbe0418e149ddb385c0b44e3b80f201b4013471b88a638ea35ec71b0d791ad638f86b49d5713cc75546e18e3e1b842404eeb8bfe180c29d4ecd9d720d4a71cc4531c713a9e2638ea68d931b2c3644eaf8d8619e41a7813f05f63aba761c7250daf1c4436b4ea580c6050238ac1591d851bbe031813c8d031b0c363871f0de21a043778ecd02ed1a26752811d0de605dc36586888d6f1c5435b4ee9827e3b9e375867d8e2a19f2772c5fb0bee14ea742ce8502ed3b8e36186c70e3e1bc434086ef02ee12fc2864ea1862a3a847584e819d021c7276fc11f063e3b7a770c503066a37da762cec50d013b7e25384f702ae382c0bb4edd8c4e189429d4edb88ae18942f2446f88a611ba235c38108d53b6627a8437079a0fc276bc6c70d0e05e276acbcb069a2ea2769c45308d53b4637886ee9d9f03fc13a4e0b9c1604fa766c4770a193b2e2d685b10a753b2625c814c9d8f0b4c15a4e8f89f63a3a762c71f0dcd3b0e282833102620612747c50d0dce1c7c340871d1d1d3b0603c8e169d1712e47454e23825e388a75fc1610172060a36ec2d70db93a46251844d1d213af66fc8ebb869e3ae637786f10d8d1b7622684a3023a042c09f86790cf61c7c38d86810dba05dc25f84609d6f12d430e465389fe12c43294eb58dce3ace38f871c9d6313ec2fa83150c5d3abe083816a9d5b1b9c6fc4eab822605aa754c141052a04f2753c4fb0bea0cb43174ea5894e1432751c62f1d431c7438f86c3069d3a7e088810d004d3a760988df69d3713fc27785149d27128c22684e71d253a6627e830d02ae05da749c10b1d25194e27786530a293a5e25c82e71d193a56226849f1d2711847098df89d23118409f86dd0e3619ea747c17708fe18ba746c12502993a2e094814c9d13114c2f68e190a753a1e168834e8d0f1bc43434e85869e3a0e3408e818e3e1b0a0cfc03b033d39fe25584f308d939f6278838108d91c4e2fd87128cff1bc433f4e4f9c9e1a3273dc09909c539e62c081e69cef126c0a74e33833638ca02bc057093939d6048824703bd39ce2fe8e71896a186a737c1191cdb13cc0b64e6b812a07a21bfc36d07ce0dfa734c69f0d15399e0cd85df04f1399606980a29cc71a543454e618742009a13ec19b0a5214c40dc801704f9397e0cd8015003a06e4295827c8b1f15dc2c74e1d89561272389c5690939187e0228e1c8c2f185c244861e8dff1c4c37f4e5d87560f6c72046698e3219a2715c6a30cb238aa32ac6550011195e32b80089cb715742b64e598b12138a384c7130e1137c60ca8df09caf13741fa4e558aee15742c7851d0e0a1c5c37a439586e20e52729c05f093938b62bc8191011e0f9c7164e518cd2393e38c86aa9c5b38b40ef470d806a023c2c9c3e70b25197632e870c8d2b1c5c34a46998b7227da32cc6590d31104e1b9805b082615941d44e4d82ca138a165c6950e2e1aa20dbc53b004e06dc29d80270c0e04cc1654e4b8d5209520d2c1950aae177c0d2800f04f1076e04781f503b51a8638c86a09c9316040f44e47832a00340d24e45832a0692721c69f0ccd39061b880470ab20e4271fc371008e15641c9469f8e2e1a7a1fcc5fd0592122c30d43f387f2132c1f94e3d9c2e05ba2c9c5930e1702ac385866d8dca19b271dc4ab1c7313cc2374e378cd61c4c3674e35811e080c055468f8e261a3a0f5c58b013607aa719c0ff1c63177c13d4e2f8b0e07a2716c5910d3e1c5c3824e2b8322013412381ac819f1c7c34040cd819a00540674e298336056c13d4e278096157c0d6448582ba026c2714093890a120c049809709c5389604a858103d9388e05e8e1e9c4313fc258864f0a29387e0ac81828793058401343c38792121c1e14e1d86e211a42aa83949c3706542ac81a49c3316142c184e29c2f056c0ae80269c2b12dc0a84e138dd215d638d86dc8ae715d428b85729c23058404e447988fe11e43174e0f8bc609ea706c58703d9382e340871f0cf1382617084b902a1381e31781538d0e1bc4393414982a6122c0a44e05813207aa36cc6cd0e321b62701c5790b1d062e095815f03153806168830904da0ad26ffc087078937f613682fd054d37ee1898df49bf313dc24f84e70a1937de0ac81849beb04840bb450989d213dc21684a70a1137ce29a85211be3010c0d24def81fe09e26f6c18d033d) (ReplayFast.packedGroup 6 0x129c2865007818203d2802c56f20071b8c34950018372073a7ffc6230e393e6e245849907893c6e7cd8f1a817f0e9405f84169fcf02147f34ffd9d8a3c62797c4e71e5d3fee22380f69e23057c7884ff9825637da7fbc81104da206a7fac56f00ca3fce33187009fe30f2c2014f27825e3c9a7f7c06302751b2e03083c088c3056c1ec84e2854f118436582a69fdb2a340fd8cd49fd71a3c3354fe98456389411a4fe7888e0f0a7f0cfe11fd23f9c665821114cd3fa60f88207040a29b27f3c1f903f62a027f0cfe11876290c0ff8c1e9fc33f84520820b18493f960f88209040a33e27f1c1f903fa34da7f0c1f503e629227efc1f1040e29e27eec0fd02693c2e0058f0a9fb7010c7ecc5571c893f5e006801d0231382e08e8e0b1e093f5602283949fa712f42864eb58c663ad42854fd189ce11827e3c19103e2067a5f2c1f9040a335a5ddcbbb17c91c7638e850a97772eec1458fc69f9f3ba42844fc9823e04fa5f2cbe51f922f127e6c0ff02313f2e1bc845e9bdf177c6f74fc9850e2dea7e3c2a116d12eee5dd828f16d93f1627a816c8d971b2c359467f8cfe04fa7e1c2530d431a843554fc1940626440708ad49f7f0e7421c83c69f7b0c4c0908e7f8df20d3a70ac08705ba04a470a4387870e045c73f4fbb8cba16427dccf5510d93ede16d85fd1f451c7638e86e69f6b3d642024fb3896a0efa7d8c095004d3aa609e8ea902820a0c17b4faf82163eb6169813e9f5737e47d4cea70dcd3e9e21a84189f4b0dd42714fa38ca23ada7d0c32f1f253e7e273850a9f3b16d420a4f9b9d8a37e27ccc1530c653e5e05880ea9f2b0ca47c9c0b102f53e4676e863e9f1f37e418f81570dce033c78d4e91864605e236fc11d02160b4c09f8e910cf212fc06786de9d1f055c19386231d1d3e362a7857d0a75196e325865a9f1738dc1bd4f4f82ae3d3a7c4c551072105860b080c303053d5e1d4849c9c9f048472741759eae05d27c3c55507193e161e883f69f073b442864f81825205427bfc12702953d8603981271ec13df622283f48bcb17dc2f24f7b89be0fd27bcc55507253dde05981789eeb0e647164f7389720ba430e4f2b89ce127c21483791e553cbe79784609ee30e4c2a883f49edf01640dc4f6d8c8e17e430e4f6b8df615b27b4c2e91ecf02040a44f65824a1c247118e9e9ec717e431f4f6189720ba40a74f5f8ab20e527aec1251c3d3d6e24d81509eb31b5c3764f5788fa10027aac31f02ae3c6a7a9c0c3018a3a7a7a8c5f704ed3d3e1938f049e9b13bc7104f4b818a387a7a4c5fd0c393d1e25585ed070a3b4a727c1571c9d3d1602780889e871b5c3424f4182163a4279fc3cf0a7518b6261862c9e7b131c27d4ea7819e3acc75386de9e7714ec2d7c3d30b5e105279cc5770a7e15bc2c886e58dca1bf279bc03d01113cd604a8df48823386420883d89e67047c16981409e630f441f8470f8732100233bc56d0cee1bf2289c4b10a2504ce099870e9c27384c22e4eed89ea3bb2797c5750dd214320d3c1a7039d3cb62028ec30c613cae22f85750dd2142a794c15902d13c9e09580269e4b129c27c4f238aaa0e42289c4ef0a25393e311831f1c0d095e6f68e4f04ad3c8626284009e3f15146f64f1182560412771c56703713afe3078c049d2b00243694e89823a3c4273cce790281386e0238e1a9cf319f437584f89ceb1b9c27c4e2d87960ffa6fec04507211c7e2fe861a8e330e741df4717807a0104236471180aa12721c4c3891da51c3e09680268e0f12e475f47038bd63a2237cc4f71dc51a0627b86808dbb139c74a44fd89fa1b7237bc2031c591bd61688dfc833f15340cf458f8a7e163a317c1991cf114460c78e7486ff151c1bf41db8322076a0bcc4fd02f106a60c781a889f313dc28841ad831e06b20d5c18f0355077e0c881de83c306440f041dd832207721bdc36d06f50df61b6837c880313e42004461889a118222ec44d08b9143e27b850e89f713ec317417d89fa05f20bac4fd02e905ee27e817a8c6313ec318462d89f618b231ac4fb0c69101e27c8406880b13e420243ff89f20ffa201c4f9080519de38c86768caf1c6432b46cd8e321b32346c7190d191b9638c87068ce71c4433940fb8e3e03ea35dc71f0d751b06360870e8dc71b0438146d18d821b421cdc6e50735198e37286628a3b1c5c28e46558e2e195228ec6f50a391b4e37c851c8cef1bdc28e44818dc612021cdc6d3073503ee33b80fa9e3b157c0d7c18f035d3c6e090817789fa05da78cc4a70a1713dc285446b895613c42354f1782b23c5609281848c6713ec3194dfb89fa37ea717c4b91c5d3bfe25b8efe9d170b847454ecf83363b3a73fc4531cfd39ae0cc8e6a9ce70b7c7394e238a0a388a70fc5051c3d38960cc8e249c63066c7184e0f8336383a706c1991c190e361b8838c87270dc41c945e588ae1792702c1991c09041622c81048373065c0dc41e58332079228ac4ff0a29144e27f851288e3114c238446d88a611b21ecc37507b10e3e1b8838e87230dc41c844178a02105a1d4c373075107b60cc81ec83cf06640f341e9833207a220cc5010831105628084148837140420d463f8a0618fa321c5030c8509ee0cd827a84f3066c13c4275833609d213bc19b04ed37be0cd8dee9c1304a470441898a0a06220c1c505030506162828184830f)) (q (ReplayFast.packedGroup 6 0x11c287ac3cb084216a41ff8632a053108481450f38aa63912878c2690c9a0da27c9c0cf1f2543be67d8cd7040a30d238dc71b072211c2811c4f309c53876280839d1c3906c60d8802686df0dbc811509b8646426a876c5990a75412e82585cea1d7179c70950e99eca3bfa7e7c11f1f9d439e0608e1e9fab15447ea4e1388520de4709850aa1cb014c0dc4fcb895e3f2a17cc2ff03aa0be2871c4e920113ffe1938ffea1c33b9c804508f898e05e277bc313061a22aa425d08f10962152779c0b1062e3bcc0bd4da79e8610026b4c2fd1ded357e18d8e85098e3a8a67ec10f022e009a177cc451efa334a176c15d02d90bae1758cfd1ad20bbc6d342eb85da33e41758ce085db0bc41768d5ea1bf0dcc22a849c88c3007422c8460a1bb413c2578f231f95436e568828f153d34166c98d9f07ce2a9a666cccd041e07d46824ccd9a82080c66650d98246041286bc4cd09c205a2862c19b032e0b22860c27b0591212e186884a80d71c8435e82f680d301a4000806a9fe318cc7618ff0a12704a404082dd02a11d763ae875f004d422e3b5876d004d01d6093807502953f2e0898e3889d713ac7e5484b86120c3c42544118996104276bc3171dad41a617290c09fc70cbc84948c5918a422a626c1f518993e562c090689efb07c47f1445182423e521cdc4f51ef903ee22880fa86df0dbc1cd4ed58a063b5217ac55505e905160288144a0c30f548304f31812a07920cfc4f51e6106360c6819e86ff00d41bf464385ee1afc35e86870e424312301c6030bfe3b7476586429c3b114c70e50d589c6104604b84109dab11541b984b90bf212721a4ced5068e0d245d250bba1763d9a869c65106d542fe18190bea1770dc4827865321a2041c3e087c70f723cac85d87aea1a30dc41ba84f5088a0fc2867c5c501ed407e256901ea09f13cc82750cd8c52138a865c08101e1196e17384b90cb5432622183f0969735645a582811629431e273871ca177111c85d50c582ae430e19384fb89f605de23f8176a18309940e850bf84ba0daa85ec26506d506760ce903f04264122858d051045937fe25b837106e637fa7bbc60521611ece1938f768f4f1ecc21084290f4d1ece3d984250f49413e257904ea1770dc41b98083096e0f02551c43f217529ae53f8aa303ee29aa85dc37506e63e727d9c37106e63eca85cc4ad216f13cc23650b5895a11b2859c4b908aa0dcc2fe90b182521272857c2e71d912b5e0598ad6a15b2be41478af2a1571e541bc87968f871eec3d883790f8542a605d83d5082d429e3238f62a14b10e438c42f588d20e4a179c2f5098e0bca259c4ef09651a2625e84c70d11428e1f68e40a14321ec2d488749c4f02d4430418f831e389a84fd0030ad93a061a98e810c65427615d8340a137055c782509983ea4012495c0b312551bde2a386f6a12f15e40ef48c58a0a420c462832f064a2132462c5030a0a216c19188c4a123225447c85a911d9420e841909091230cbc46247db912202cc3ed50958aee1642849c31b065a21fa848c5030a0a4244447831b107942462818505061a0c3c4214e4f8bea393a847c31b062a0c3c422508da11a1a424a4c94912820d344a2508d8cda028a845c5030a0a221441f8327112d422619f82c6a10f0c7c46250858a4207b2841c5030a0a0c6418b830b10a906be02581aea103034c066507f809e034283ec57b03bd41ee2ae856ea0f311a47ea50778ac206b22cdc59b0a7541d62af81aca0e702547064f9f893e3e7a838c56f20df1b8c34e506d812a016406844b389661452159c4b90c390ac6159847f056105160a28fdca0d700d41bd8e37014941a62a9821f0b49086e2c0821b1cd539462ae8e50a00b023c11f4e518a8a4014350c0331bd90b2e1dd8e40847f15ec11e82550d42077a026c04d047d029e12a8e51014d08fe2af823f04aa0b2c0d650678a2e146c2c84c4d811e08dc0ef4b3da0ce2cf414f8c4ca0cf0a241438b0ca0cb16a4318506396122df414c8bd88b6716cc1d18414a0c3030c708505f8a9e185282ec4a5084a142a82dc4a509f1395629f8e549d8b11cc23e850b1d8a05da82cc131066206221ffc7250e4e1b5c76883ff08e6142a82bc11320ab13cc0b45053950230ec10a8d36a0a308d40f3504f822611b2826c2450ef1412e2da844b0ba941168228c6aa07f412c81f8a6d03fa292281fc203207d412e5578c6703f633e2824d04903fe0844617504994ee07e45294037806e00ec0198a14a08f19d43795045956207ec67d5043944a07e4510504198ca2aac1038d32a07f0854612503d83ea2a4281dcd231a5e0a1414182811aa62cec7ed8c4aa073312c52c820f191540de1788ba0a06b0a045be50338b0e079a818c5531be135666ac903118aa0a74585503185360a645a14d599ab22cf41528c4ca05f100c816c4bb0a1540ae32186450c063b72814c4e90a15409e06280c3004d409606d8ae0a0471c042b750218086011c236501f89e63b4a80ec5b5087e174a7d4cfa90a19406e13b85e30bc2190280cc713037139f62558e7c8aff15fc1ec501793460ec45d550158476090c5ce417189e6045c0b8501382b205b205ecff9017939b670b8e6c817b02f41e4cff90312061c09783c8a0233bac322500f89e63ca2806c15d02b601ee03d806f004d059e0b384cf02e1402e22180f6a013) (q (ReplayFast.packedGroup 6 0xe1e2548ea480e3110c1c38e7d0702067c087807119f9369e05b831702f23b146d3503797ea40dc5e34b4d856e09d25a2cb4505320a346ad4b45969a0a045a2518d96120a345e34b5396a6463458b828918ad463614f828716892d4e6358b53051a35928c5c9ef076236ca8c4c017003a032a823d04701d13b860928ee0a30f177c13b417d82ae048418f817ca2ff13d41e684352249384627984530a0a056471190131e1a33f418180b907a2384438c84e2a2c3012401580d500c93b0e04a81ec94933b0c52450538b1207a27d2c50502b23e92589c11102cd101636a8eb30809282e16c8ef4807342d42f74037806e2c4c505803914992c4e018803516252c36586829118bd061e0ac81869d873b0c8298205040e2aba829cec3151608448294ec3842608541048a8094933b0c5248a43042e414a524c20d14913b0e6228a530416319a740c7131ead1c662c481e68d37177488385ee886710cc38c462d89d210b428744c588a6115c2f740eb885e03aa202c405080611ec316447d8b520c641278e8082f705ec0bc847d08fe131426384071d8618d234bc427230611cc32bc6e71cd9027e1b686970d361b3432b866306f6027c0325151805614fc1f3910387620dea85ec27504ee005c29581b8a1070b9485e45158962192428a502f8bf2191c7b94fd185ae0d3a790c5811cd511e618d84789def04a42fe82e1218939260ab86231c9213e223cceb3019e11e2736c17b02f211dc8a844738d0a40bc36b84730809397e18d842709773c8437384ba871317b425683889ad30b5c6b4484b9dee212a208c4df082113ae24f8fd088bb127c22e44a1894213aa462d0831189162e2c5910284fb0af472f827d03d939860b88e6c8dbf128c36f47b3864e055c05984270f663b1420046cb894a458209ec381070e39f4255819f020e043c73086cb0279458621780b3230d43e62ef85ee9e870cbc7a150c382ae3acc06786232185423e20e83f49f4304848b04f43819e423c7d044bb8166109c8bf84f9097e12ec23981791e8643e2847c0b1211d45a616883529e5f127c14a82971e5d3a9e7539168a30f0e64200518580820e4c2aa861aa307109c790447982f205ec2638478a30310bc82d517f884e143c79086e6a10f168422083f49fc73f8c84388b09abf0b446af517d873e0efa8bdc2d705a622ba8bcc4a51f7b0b447de4ee99dd213e2773cee720b545de73e83a882ef033c75986310c66131c0bb51758aae17ba8b9c31b0d861b1c37c8eb31da245c67e98478a2df0b44750516d85be186a7d0ceb3019e0cbc23c8fa09493083c524516b8bf618728b4c6e70a1d459e0858ee8a2cb153c2f751638c8e17e430a5009894e0b547de4fa98cf219f406786eb1f511a1e76886871f53402425f8f049c0f129c08e832d0bea3ea434484bf1c0d45862fa8e06a2bf0cbc8324f218daa033c059817b02f211f4790515d823a05ea75cceb909f1229619188a4a2b716841fa83cf2206096c1184fa588aa3e928acce9110d11f9e3f3842711b1455e21784250fd118fe2e2863ea2ab0bfc4614243848605ea22ec4e708b93e9e1e68fa6858b1404162446d871611b28a9c0b70fe139e621780631cf140b636686fc9d23055c74840eb80c603aa200c685019e1b5c373902d0801454625f850a82eb0f2c0598174a29f1b9c78c502f8d0a033c36b86e7205d3e761e684351f393a460588e90a29b10fc7ce514b89be05a28a4c3a3093943d627490f49db73b6c7654f5b89123d6a805c08504b2402a301c6030c81451e2a8839485eb011417a5145842a2ec2791ce0b0de212fc870446f88da3c8c23748199f061b1a40bc819102d450e07880f7087603428a0ceb91bf144fe0cd819705993bde18d8ef6868f0d1c1a58ba6a27b0d245ed513b8b42098411a51398aa2153c76951379cd603d289ac33321e144ce04091329c0b1604702513384ce03da789c4f509be3c4c70b513189be05b2664c58d14d6080c1078cc880af016c02b50a9888a03da7b8cf7107e110de21b90a8a25f226c05987dca01b1114806512d888a03d2895c3cd086e0fd2806c2671e1a403407b5129810a03da7bac41f1ee93dfe1c0904e9e6f3c2c79b43c185fa23420add057095e044c827815d02b60e2c0138e3b1efd01c61c084ab1cc201c41e04f97849e3e5a893c305224b16841fa5123862e0c4c4405121888e1752209c4130939400612c9000a23f413c86e81130082052288ec6071e1d053e38b814ea23715441c6511782520b740a74075896e044c1c38075209e0dc488b5119867219027fdc2611ff5445e70b9056a22b162c1ec5113819e37ea730c3731cc144460838e389de73bcc44648978646225a887c1f118d53bce1278ef2a21b1b5420350cf9c1a440c0ae84e28d670964115467f8cfe1aca62cc5210b3e07b41174b4784c2433a59ecb3d18b235541468b46a19f433c11750cd8a6e14cc1ba90cc87ab0dd41ea8e9ea217106c2df84169ad70a346b54ffb81063fea7afc0471ebd18fe2dd863e90330de440c510980c626da883c5210a4618a2882c0ff04f5440e04d81ec8e3706540cc822a88e311c438d510181fe0b1a87fc043023140964db9025176d43f6244848b058d06c62458489059243140d850fb8bba18a287cc0b3080143de5e98b03027226ca872c1cd21ca074a238c54f0aa2) (ReplayFast.packedGroup 6 0xac2368c107021621dc365c4ad1c7119ee77886308cbf0b5c74444a989521bba32bd0211fb119567298e808be702cc36591830cad15c62fd85f70baa3e342e9451d84ca3dcc30b85fb1fb6439226cc4ad1e91130635a8e00894309ec1634481805e3f22227c01b004a04d486f4403895a18721eec4d91ec50dbe01e8118808b01141c741c190f60cdc41c41a585ca21bc16f886b023e1dc43b982cf10da0c1417e826d06de458c2f381c1034a21da1b7c159094e12d4256887110ee042c762867b1f8a15d4250887283830b7c2f685eb1d9609dc7b18d610e32336c124823d194a070468a427382163be20d2c4e71e81012602483b100ca3fcc2b941098a860eb48c9837a81d3197c0d28203144203a40d282030a7a28c207dc29d16f503a607481a5040628d2074c1a5040607dc32f80e9076203ea074c1a50406197c074802f1442042410181c71305042610181f7144d03a632f81a503ee080c0748a271442157c13940e9834a080c0fb8a2701d20694101810904e706ec51141098cbe06941018a2081d303a433281a5040607dc32f80fb930603ec51340e98a8e0694101857903ee064432f81d7048e092407489830ade1bf4366837b07b6474407dc1c7144103a62a3836d009615c437d86fd0e021a5428e86550d9a198c0d7844f18aa3f241be806700ca047c13985f307ba128c08480e90ce219cc36a80fb080613041b784808ae3151c2b846658abe0ec42a39071031d14f60f78e1a834b197c5b281ef034a386c5ca41a58b1a197c5b286650da207144d08377034a2e7c5bf853d14492e1e0258f1c96ff477457a46d18b1a471a332c58d238e197c0e38b648cbf07f410a8a24834b07bc7ed8fd90052011c01f91c12386479c0dd81c50cca2e6c5818bf923b2301c87b8b870322023c1b6855f0096019c32f86950caa06bc07c82a9034a2f0a332c20315ea2e545cc8b8f16fe0ec48a8813900961b443328066a38328248e08a371462260c0dd81c50a8e28d45118a2b0762157c025813900ce1994371856ea3af475c5168a25040228da8f4c379135937962af8de4a3cf26cc10189a09c5344147148168a3cb125c30a51e3a3c62d941088b90a3c707fc0fd8b6ca3bf14c42f7453d83de37c429e855323bd47860f7903102cd477e01581bb23be080c6038bf923b22e1c2af804b0ae21bf438086cd0cc60dec0508064a3bf2e6c5cc8b9516fe45441d8855f2325477614e8b8ea3b7155c0f784ad1c8a13cc81051d9980e0ec45fc51d7a3ae2e6c0ff8be2a3af085c1018b90a3ab475451281f11441475610381f516c9474e0f98a24a3a3471c5c58a2703de07ec5b385531be22bdc01885a523a22ed42988e45001e0a4414e8ba3174a0b7c13c51d18a623f642f78047007e116c5d589a3175e150c1d8837d205b40b42b951cf8a621692231cdf11fb217bc01c8463204147361d58088a3972dcc2e28b7ca3931bfc35151c7a38647028e2cbb5053a2e928e1d1c3041e080c5c551c3973607d45d851c1944e28dc0fb8a24a37f02048d951678946047c16a91671bf146f67b28166a377093c4d14177863605da8dcc4b5232f17f416f861c9df33be42504eed9e4e127203cc06d00f213d42228eed232e3dc28d9c4b92365432e13190ca9e5b16a479651b78c4618c28dac5a91d733ae47cf51b385d205428d8c24f06a146be0ac8f0ca35b11548664ef98db61b547ba413b9df204ea8d5c32f02f146a601f8148a34f0c6487a51a5a282412617e9048a347042c70545858b0a0f621ffc4e908420ffa8d0c1231d91467e27a81591eca05a203ac15b00ea437231ac3250b52188c31a5131896a0f1a881c4f522620fda837c19b032e0b0a7e4c543220515862b0857b04923f226f2c1ad20de15b2680c9ff1bca0ec46eb49cb9a020ec44e54c77876231da3d1ced50f453d2e0938f4a8e0f3cac08387069e033c042864e7b83d6160473d81e8a33b006400f80caa3370bf442951998af2023c0558e4303bd465e1e88e9ea24704940c1506b812e032a422ca2701aa268a41dd12320d62114185883aa0d70c24188883c9c6f38dc0554f7d876241aa7bbc5031eed1d860ac87630ec2385a598c1270e212c6658d8b31165a21f458c4c6798ce2d9a710c203183d319e5c581fb144d21fe442883f063e21fa43ec2f1048a0abc43e44fd863613f2276c4ed1c4112ce32784b2987730ec7f28f7d199530ee61d8c6703ee30928cac11302cd464e81685709cc700b40d78e631bd946462a482150d41463e09482c6a2e7147c2f7861a8c87188c0ab83270c8501ae311832104da01ac77e43ff8b520f2c1ff9064a27b20641a84f8388ea3e0a7e8c4a70a1a1bcc3648fd0a0930c3c1a7451589de145279ec64909653a0e17e8e829d73101437346818d8645cc3408eb31d4311d479e4e4986763c5a715c1311bed358e16a8ea098d3392486186e68b3b0b5c2538eb9069d0d262ce853a868f44f41a483471791144671585108c8b17e43224c5587be0ebc1bd4b51851a0a445bd41e1811e15e40f04b438b420fca58acb151ac62d44150828716852c5658a8c5518d20a446274c5585120a8c62a4b1596162c3c1458b1496a3358c59f828f16a1358e152829f051a358a06cc0d9144d40fe81f9049042e0804520469d8d3a1a9c7e4c1ad000a077a762c2d51f913a962da8eeb1f21)))) (q (q (ReplayFast.packedGroup 6 0x1cbc3de8427060e0b9c0098533004a0084296801b0ca240bc6ff82650f0a17cc3ae8e97210643942db851d0452173a0c4c64909661ef400980250042006c32987870e5e109c8178dff03121e343c2875d064e17ca329c2e70a6e0094329467f8ca23dca329c1290bfa12820c4c021003604940c4464989621dc43d0450f85322ee227fc013004a008400d908a896712c432987a0896319fc3a984b10a1e13fc859878a8963143c32484b30cfe12c479e8e4f0f9912c615484b109fe113c2fc8e4f0ead143e28787c68c93143c33f87690e9e12c4282845509de056474d864921991da628290b310de0d1472444b38a1e1da433f84b30e7d143e28788710ed921ce1688ebc90e321c443987cd1daa046c74c80cf0dce37e41b8904f0f8121ce186886d18d121c633f87528a1f19fc287886f0ea5143e282867f0a6614dc3e687530c5242cc3c58efd0e4e3b4428784e51f49143e436850e90df049476a486d8f7a109420e8fb30f5d1dce2238fb28cff1ef433f85330a6e35a43b98623061e1db43148fa509de13d43e387b907fe1dfa3b9c7cd0cff19fc6b4876c8cff19fc74e878a87df0dc41ba84f507dd19fe18482d50a2a19fc3e382fd1d7919fe3e0867f004a14dc2fc84ad0ee609e42818371068a0dd422a8159203e13cc271860f0c6e45ec3c5826d0612355a33fc5030bf212b486f811b0ee621b408384ad06e20d1474d901f0bce45ec3e3878b0dea129c33f486d86e242da435c4ad0bfa437a434c2d7234906260658188907335645a58283051a317a402c0cb1c3d06760ce903e8fb317f43b9c5050262437a3b8c2e721751c96823850a8e0f228418588d28df3167c87646ef8aae43e235bc57918991a0e08f8fac8cb7035c4c1464f8c9e1944841464f911a0d54328833106062204136864f101e147474b464f91020b4c5dc91870c2d193682e83991f690c8e253834f0d861b143638eb30cfa3b448b8813e8563099c2ea41a79dfa1c8c35b8175864217d40ba41a58e4a1b5c7ba413d8bfa0b7c15840798cb601e4402813d034a21ba09ec86d034e21ac09e887b0e2a20e4326832310d119360d3886b0666193209ec1a710d61c5441c815700f2201408e84a70ee23a3c8618f4f0c460c9c27484e70cf21b9c341887310ee13e435e841d027a3aa4438806100c61f6413180f6834f1bbc7a688790c9e20e403c880505a6069a377c64f10720c7c436465b9e9a21e2327c64f0cb621ec19588688cb7196c437864f060e061c154864b203621b479890368c9f196c43786ef0c9e21ea377c3350c9b19345fa465b80f20694402464f90d201e440285f5065621b477e81c18e461adc0bac11f04da3b1a03cc64f107201e4437886d038221ac7a6887902ea37e43738eb31dfa3b8443d407982ea3d3443c80790fb237e437986c9038221ac436830910d2093c8b441c18c9e20e478b82e1097205d47a688791bf21b9c759864f107204943b98771060e0704436862310d2419470f8e8d1ea621d2327c86d02ea3d3443c80790fb237e437786e682eb21b47a6887900f21f6432d88390df221cc31686e70daa033c21684e910ee193c43884af08a6055c7478f5502ea21ec4358875073a3dda37cc8770c9e3dfc43846ef819e456232dc17d10ed193e03c87d91e9a21e48c086e7019e05f441c864f14163ee4435464f895e05f441c886f05d23d3443c81130dce033c2528f610c9e3aac17d8ef51f7a21aa327c7730ee2055470b8dfb00fa445c435417d89e6044c79440798c9e21bc0be886b0cb601e42f3817d10d604a4327886f05b23d3443c86f90dd215d437784ea8df33d346fc88788ddf041c76440798c9e21bc0be886b00f2196e505887680f3193c437817d10d60b647a688790df221c403c870710e501e622d817d10d61be43b9877100f238220becf4d10f21be443884a50dde20e4327886f0ee61dc417389a110ee139c512887310da05f432d887b0bea3ffc20e826900f203da0bec64f10de3d3443c86f910e20b9c3b88773134221dc512887309ce179c0be86db0dce117482e83771db221d20bec64f10de21b43778839019e05f405790ca944b139c25290eb0e0d26860ad911e8df3193c43782e70c9e21bc0418f5b1f451bbe327886f024a1dcc3b88f65215d1b460bb8eac8c9f0d147a68879060a1dc43b9864f237a20e2327c64f070e21aa327c86d02ae0c341a287730ee23c6c43b8075060a05c21c3c4b9212506961a28f4d10f20b5c1c386470c9e069c41c886910da0c1417e81a51b19193e436830b10d10e1e434887b05ae0e1c43583150bea047c7a68879094e193c3ec824f1cf211f41a9887110ea1b1425a8fbf0cfa0184799464f90f63d3443c82d7070e21ac7038839023e056418a85f50c9e1ae621f8267200d193e43d84a710ea428487a863310e63acc27a8eae870f21a443d8f4d10f20c641c381a710710e1e2fe8f4d10f204c4436887b0632129c8d282fd0c46412443b8ea30d8611fc75986312142439c70e87d91cf221c2158c4b10c9e18720d3c4a71e46042c43b84f3023a3ea40a08061020e1b442568657034e0ac443786b90fb20e1c4388e7d10e618b43738f9310d11ae613181d28563129c08e8fa90282018437c8353049a074a0d3c4a71e4604747d4814100c21a1c35c86f905ca0b7c437886b069e0d4c144824d034e) (q (ReplayFast.packedGroup 6 0x1a5c452831d06522132452c8a5108d25ee4bd89911a420a04624499185360a1461b497b9a5a30e41478d1292eb177c33f4973891e386477245718ca2185c13285710c3919a6172861681bb03744d78add01b62eb206ec0dd01be039c4c840dd9346037456a4661975a26bc0708a32814b198433480a49257131430a40e981d228dc5cd81fb16ed234e256849c9143154c1148df090ff36ac67d8245196921e66d588791ac921ee31286271d96404243cc2f119f521de630828318ad21d625688748eb70dcc06486530eb616d420d48758bda1852219c381086521c677b878890df0a64628414b9c76052a436c31111191db6311830f069e3a8c7c186c68d831b043b6897a90d7136c26481689073088431747bd81ca09523b0ce69212d1b061f087608a37146c62645ab8af61ecc2ae86a70d8216aa3d9c23d20f91e9e22b845322e91e8e02091468f2f15143c9c55f0add05be26d84c902dd1e46833856c8db3115c22c827a88630dec36c84308f1b07cc557478783de07dc6f88a0c8f0b1e143c38a6704022a023c3c2170406332a3c2ca8b19a607fc69b477d999229ac0fa8cec8ef7332469447778eee081c10781f5185d1dde3b88a5303e229da3b8c1f704122902055c6fb0dfa1a543348f1d000202aa3b6c3e712e51da62a784c48ec30f8c4ba475d88a6408a3adc01b0042031a23cc4790dcd18f624b863d08291d663ac8abf1b9e0f8c6ea440f8a02123420784e28eb31d646ef83e1159d1d661ef83e715891d3600b801d018d1d1e1d58f888e8b17f42fc83408e870af485e4741a3aa319a39ec2df04ed1cc689780b122a51cbe064843d887a144a396c1071e551cae1d889f48e5304948d946e58a7e15742c786e50add1a0618d86808d2f20ec43f423b840e1a82059c0b30d2d01c611d807084bb13a412e46cf89d21f1a33fc2b704ed104626b84108ce30884702409b813644521c4c4f10711194e55180c8836f41bc0db464b8b0e433a324c4a71f9d18d62538f228b2b129c3784403880617ba29bc6710ce6033c3768e6c872b13d4279839486ff150c1f3837f0d9e1652081c1031c6114b6104820f144111b6278846c8a1f14848ef450b833200340108095079112ce5098a1d050a2842258c28d0a1d128610e8fda88e70eac1d44179816e0c5c0bc44558b520c64319444f884213a423a847b0a163d647164401a0b605dc3734247894a3dd436a8246866b16ec2dc8ac501ae351a199c4b507890c8e05b85a9065e11cc0bd40c981921e4218fc0b723550b6e173836885b30b6489a41c1861e0c8a0c4c1f5147904d62228b42819312c43d081890382032418f813501a6004c00d80890a5a0b6c0dc906885b70b942fc8537004a0ccc2504135819217e432581350916187209ac1c10312006c064802505b604d419a80d30036008431a431f819217e41728fa284bb127c70941758ea6018c3d740c989661f1c012853704f61ef4258818903821f3406983710a66008400d87a10c521d4c253817509ca12fc2738fa50f82032427f90b5064e02cc4958ad7020e1924705827f15b105d6253842700260094010801b1e321ecc373908b0d6a1c540ba878a838309740e081890966115439487370e7a129c28185f908020b3c16d872f0ca61cac2278157063e12b48d187f28ca7008400d8652880309740e084550e7a12cc0c487290f7a008400d84010e56194e19a86358196061a200c7370bf2192c2538eb70e5a1ccc84d80b707330e64212840088ab09740e087cd0c96115417290be88ab1154172864b04d20daa22ac5250312004c29b802504f6391422a82e521e111562fc8503002614dc0128525066a0ccc1aa844f095a04642f7827990723564142828f1619097625887a084770dc41ba84f5219107060c484b309621ef431181c10f321d1c39884a704761d8c12e87830bea0c843b187990c56004c00d876108aa1e543b987a704f11156282845509ea4332198c33b1bed09763cc862302621f6425a8793073210946fb8e1f060e02bc796877a848f1b9c814423b831212c40e087470966091c3cc41c18382097411d875b0e2a1dda11dc1a7047509e6274871c84bb08ec0e084b30efa091e1938157094e3c1406786e710da13e211dc1c103121d0a0e0c62b031212cc3de85330a5a0c942d485b70e7607043a783310a0a08ec057824702621f6443584b50e9a1d242128eb8848f16a429b80250a5a006c13c87450372091c0ea874104ba18d41368ca88c6b08dc68f82e5055a34aa123c533004207b4123423b8a6600840f68537004a14b400d905904f21d140dc86350476091e1368ce284770754123823b0e82097464f463595de2b943298ae306b608dc57343318a5a14cc2db80210f7a006c0688330838318ac29685330b6e00843de801b038203442d481c1066314cc01081ed173a2b7c0ea80b7202a1d6412e8bb2838316a419281c106622fc20e0c78b064a17d40e086348ca72bac57682ad15c512ee0709098831312ec0c4464986ea115428ec1631c9912ee1b8904f05ce14dc29286510bde185a0c4c1890c9212cc25887bd06e21e64398842709761d8c09287a30c4617d4190904f0f2e127c86344bb8f32109c18f84ba8313192425c84b10f7a008400d81890e621e0c85987d90ec6032449541898c9212cc0c4851d0be717f433f451d8f0e) (ReplayFast.packedGroup 6 0x427c26848d388a6234a632cdb718ca08545554da387ce368a71dc55f0ad938de2828eec9c5b3c9c70f40ad8ac616da054c00f1c61000e0548003015938863138edd202206cc19c406580560192244c4870912281e2b58f90932703944d740db81b6262406b899281b7036c0708a068807185c7b185f90c4a100a70ec6591c09384e24386149c171a7c2b04e05848241da1c8c3ab07213806801907a9bff034c0634dfb8a323132026c0d7009902962bc82371f761a72046c02b011a02948b04de5846e06b2016c02d211a13426efc69f0f651e5e11b85450abe1e5c37d86fd0d2a1a340d680011bd936a611b855f0ade1b8c34e4da7806a03941f08f8b0159368e01a8e3706f5362e0f790f29ac714fc1f38f7c908f3f8c423883f0656216a6b0c3ab089520062af8e628cbf128c32f47e98d2a392a3edd18b1b7916262c48ec28fab1f543ed80b1016e1fa23eac7d510ae02d441f47fd8ffe20041bc87fc98cf319c41b4d5b8b1639626acc53f1bc9355e464832710bd34de2c4862896db2e7c5da81f51475081e1038b6c87eb2f8c1fa8b6c9a5b148c8e74d2b865e0c7c2d48f989a530cb47d04d259e862252690c651232d069619281a48c0310e43008e1c9a2b16a421180b51fe1097e12f90d286bb0d741af8d2499f30324060878c99ef07d45164ced801a0f447b84b9d82f202dc5ce868499c7191c2e64b9589162e52668c53f21291d860fe87608ee3083c3b844d1805a3c7a11dc545047510462688410999716c42d685b5019214ea04fc02b013d33262959172866b16f419a4707a1a240321bfc20f06fd11de23b870688c7155c23148458aba3ce232dcfc1108a036c32d4b999732228c18588d48c03125c3008f3a973b1b5c1e545ff8bfe446233dc0b50b520c641278bc3173a19ec361847b09864432656cf1102950e662528398993f140430391488e1f408411743cb87961c3a0a5c1250e12052a20dc37306ea106a648c38107e5233e467831098d309640784c679ad22352631cbf316de0a3c5de4c6185ae16525d1cba3176a0a3c5b34c5f819210fc53b4c5b895a17b430d4c55888a4492387c41f0e1d31168c4818a987716d48534c399d7618b25ccc319173130be2fe8c07895a45b2467c8cf061e22225fcc2d717cb3a8c1a7847f08ea3bea0d2c5a9034a4192227c5a9089e469a5cac49b0c29105e20b80c89157110c8be48838bf617dc37c4311862222ac185888286230c445ca43f5842a28b2062c1250a0a058406283f5004d2f0e18c91b0973b3bc422a4b9b9e5623fa034c5731fe601a2598c2df03a5222e25a90a48b370b7c30b44778632222a16ac319110105462fe918e824f049c036815085830b5416043f588ee2cc21c1c59b07e60fd41c18f3e97330c3c446488b861e222a5cac309111d2dfe18c8315100d1d6e0d981cc8b470f2c2108da68b37168c2cd4123802e048c7ab46b18d620ce430141098aba042237ac2d110210e6605b839902f11ac61ba875a89833b747b142af9aaa32b41578d8a88ef136c0c142a784da1bd415386b108ee11d42604b4f896a1852062c161018a009a467c30b0632233a5a5c5a10ba12d26311867a968b049c0a8487b8c2e17dc2f7460390f6180a5a1c7191ec52ce618591b0965f11141308b3901ee051c2d0844504c204d477f8b2e967316840928445026a09847778b2f965e03d483985d0965f38fc1174b2d81c22e921a4c597069120662ab861a8e47161c2b285b68837106c06442c1862a129c1a788191ac505062538eb105aa0b0408f87230e4e19f4768814101ce13e240cc4bd10310b0675882d51e050afe15f82c10ca9103e02d848d09c6103c8354b298852416a146cb4918b60a346ab4b1f894e3c0258ec26701e91a5e34b8d5b18ae0a6c6c442e385c63d9a584cc13054a2c2234bc69718c20a3c6d14b178096157c7fa4049805e01223c6c3750f192c366688a8903fe34d2577c1f5041633da576d0ef15da443c69c4aed97ca07cc6254a7786e60dd420a80c885df30ec1778a7703e608346174a77988a080460f42ef98763f9410982ee94db0dcc1ba80c9087e205e40b84149077121c8f248179e6a07ac20b4815902e20523c6c373107603223c2c78514da29dc0fa878c94ef29b467c820b14ed29b6106820f03ee29b241dc43f082d14b641d852d16ee081c51b483b96ce451451347778eee20ea575c03f1fb2185a573c1f5165a2ce41428b2e95cb083c6634ae395c62c7c677829119b12b8e5718b2905063392571c29d050a2c7256fc29d154d2b6656c81f504062cda56cca0f03ee286a3becdf10a4644120f3c1e703ca1484723477b8efa1dea32bc6571da52b5e0f8820714f52a8e5518c4a907720ec56b82151c412b5e52181fd14cd2abe52b81f518651d860478761232121de5a28877162d2a8e66b81fb151d2a066a78215151d253e142894e94d7296462581f51869256e107895a94631b64518486f94d621bc5a04a6b85020a0c5884a53a07633c40fa8aa69463040c2714209849a40e41048207159d28962fc8eb6943b3a3c27387f29427362c6318a1305360a646d48e33169d284e6c58c6305023572508c5f90c81283605a8f2c941709a485449f5817a26860ac8f08932312b438f48a58dce18b2327c64f1e2920ee3bb8c4519a607ec545469785020a14648431d9076))) (q (ReplayFast.packedGroup 6 0xdcc39787ab0f32018c215843507de29dc3bf85bd237510ae0ba872f0f6a1cbc1b9873302ea07a431887ab0e5a004c00d808922121e64031842b08f2172c8dd877e88f329dc4fb85c10efe093c4ea437382ea032421e873682eb1cec0ba872d0026006c31880890e661f343d78647221105d63968013003618c404480c906e610d439d87af02ea29dc1f7842f0d310dce23c873306e20dcc25684ff0e761ee43ec90b90f16041c16943738a0e18c439984f906e61fca27cc4f90e66129c77c850d0dd619f431887a10f4a3a6448147a18f821ccc3968013003618c404483710e4e018c8f447278f5e18c60648371111513e60f487a088f31ccc0f487a10837129c18d86870d121c9c31885a714ee106c20e80af08f213e23c2c49f09ce0bf489e47338e5a1d4a1b9c10b0e6507a6132825f0a6600841b981e906eb097c03c80130a4a39143bb437384be0324280853306e60084292801b0b4a13d47ce8375018e05648d6472d8a4a1cb41b8904f05ce12e4328887a8e5b1e1479e8371209e12e406483730f8e1f048528f9d18761ebc3dc872d21ad1e163e68371209e1e140648501216610f43e38013004a008400d908b0f163eac3e0478586e2413c0648501216604946fb877f060e1cec7a687c70f42093c3c582d106a645043e042b3897239dc15942318f0a08c403c4735908e2fd21bac0c9086a0dd2399c7350fe61cdc795873284672e4467b8ba6833b08cc0ce80788d771aec41e888f0636221235dc6bb062e224235dc855063221320bdc30904da0d3c36186c70d763b440bd850c80eb05c403a4e3989e61c0c71c4f1b8c8e2f9a78ac6eb0cfa3c4608f8fae9e1f0c6c7814f0986860c6c1a74649a31a2df2169c2d30c913c0e16b86349e033cbc1a94e9985ae042c7f74e75893e139c28686eb0cfa197a25ec2d11d050bde31182fd22dd05ee25f84bd05ed054e8af815302f5101621384a7080a39d21dece231cc10ede1db83bd0939181e303852b220a0b223f3c7e71d310f662948c9f07b12dde5bb8213042228da5bbca21042e2dda778cef115f506260c48ba09dff0a3c5b54e81944e28b41028a209c370a6c6094115895e04526d1c20319ad195e70d8656842b478c8218e80829f2df460782151479045608a814e969711145a5438389e20e0a5cdc90717362442585c08522852abe59e8aaf052a09fc5854d298a8e368a690c4bd1a510cae2568d2086070cac68a425f86060b9412f4efb954643926adcd5b03d909de13b91870bc2186243dc87b0c392d160398b449923110464845fb896a17ea77cc4e909ce240a58fc10b163d3bde46888bb1226069c41a4ad78a42068c56b43ed87da08d26c6d0e10b2922967a188a491572da41418b6a88d7083c6994383870211ac45584430bd60e0a1aec35d1b193bc614d8af29ddb2f641428bc684c309848904cc98bce186a3f3d1570fcd052e4728f2b11bd0306060814a855b40d45e3412397b22f1c1568b8881830494282815f1e22060c13b80c10a56178409145fb8bf63c3a59fc9b7176e038451e4ad78b3e42c2392c42d0e49023606a808c8f2f07c43cb4141862a0502495c48f12551dc61078770955f0a4c59f4a538a7e41ea1aec35906b922ae25a88aa8c7b17dc31e415185c205424b9c1ef14a50a9e17e82a68b4713a42d1457185ca15c2091c459024524ae241892a8f0f12544b947718f0e1dc2551c5fb1991103e249840e8be73f7c55745ab847a16aa1a8c31b06a113ee21288e086870c6c27d42db84d217cc328834305b52a0621f9006841307bc535862f04122a0481c4a6b95462b5c5354327861e0c9a403c42723691a061908325100d0d461a884fb8d861a040678eb3097e12f427d4ea99c3e3aa40c34b438c8e40cc5a14eeb866e3c5a392c4e901421c92770c42f085a235a76acba106c62e2a769c1f51a1d3b260e5861c92ff2a3c7648d4e92f33e1c30b492992f225fc1f389289d9727cc4c783e713f93b261f38d429d8f188c5f24ec58bfa04a417082c89d771f5c6b487e2908f212c4234b49861e2d2275bc1c9037e0b22758c12905ba05320d2c1a512053abe01e8fcc9d5b45ec41241a58c460692755cf271bed269e4d3882496a32d445e282a516d12d566e38b55054a31ba596cba9145e03844d549a79186069c45748ad834e22b241fc9a7165a28aa193c327107d3aa6098833a9abf04842fa8d5e8c0307bc1824385870a180241fc325107d2eae4d18bab07622eba74dcf430d862f0a6d7c85710b616a441f49e99b5e27a246cc51f11b13a6620f88e291b314a42d2441f883e10a421088d89d2f121c24b905e969f17e45a74dad83320cec1e44101820209d24f4cdb513d20ec46d648dd83ea2aaa31ec4ad0bd6185220bc15906790dd61b98375082d0e8e20a863d07463e4220fc8dd083e23aa503ceeb140d384e709856a9d13153c30b4e81a3c628b273ec215156123de19288f69cf307bc0f44e6d8abe00140d640db81b62e9a388c3b1205a1202028c0510e2135660258d589cc7012c0324e598a5207b272bc9a9145a038c5ef4e53895a12d471f4e4f899a395a726c4cf1ef5392e27a912a99a31564023825b1c891c2e3858cd09b5f392c6d783b313cd392e1d683af13d52c3e59f8c4f05062c3a59fc28105322cfa723c55f0a8a15b480186a09b6f1cc442044d18a8a) (q (ReplayFast.packedGroup 6 0x83451b463181f638c41f7435b86b6308461982851845180e34a8e0a8a4f11142568526885700442154013802627d203ac01300e917ce0098e38877b004c1de438380260e0a2f8c0131959170600990268183004c060438580260e122b8c013140d0e8e00983a28a9f004c6d6453b80263882244c013091114e6009902a8a6b004c71b4533802638b2260c0130981031600980c48a5f004c4414527802615c2292c0131db50d2600983488a47004c77244ff80261e1a27cc0130c0512f600986f880f7004c03d44b38026467a258c0131e4d11e600990e8887b004c752442b802638420adc01302b50f260098f1286d7004c67e4133802604ca1b3c0131cc102f600980bc86b3004c1e4430980263d92175c0131d3d0b9e009870285c7004c76e42d9802638f213cc0131c2d098e009853a804f004c01341b180222284383409385ce0b8c088809304d206c2049c263012601b4078805903a1024e134809304be09e403c862f0e81024e009826905c6004474f811104be01e486580950eee024c6f841b186ce0dac12f835921e637cc17582308127004c291851f01023d9c0868269220a0c2416c8f810362441c865823102ca024a184c08104d207447b790ca842731941848213042e293a20dcd491a6a085c544435986b2097c03c8fe1149216042e2913688030ce418e8c6287eb0c9c44b885a86eb1c4c16440fb86ea0fd414c80fa87eb2f5c1528b6a87df0fbc25888aa87df2be457d828115e50dd67788b0686e7153c87c437181ca42621b2c36512a225b4147896286cb0d944a7895486cb0a0414d896886c72f6470d8b7c86bb12e430d422d96da2b8c116835c86c30d84552828f15210d86140829b153906260c48bb686bf004c75541fb86c6093412f8079147a2df40fd8ed4845b0a74148822c86bb2b9c259435b86b633bc1408ce486b70a6c1478cd886af004c8b586f8866f097c3a0807886530ca46358a59042e322a194c3291cfa36fa194c2130651026604c8fc486530844567430999020844560430596ee0fd2181c303060a0a0c3b88b1a860b2b94534430395b207dc101828314f90bfe3bd82ef05060aaa178c531217217ba177cd1d153207d467042eb9cd6432a16dcb6105063612166c28315310aae56c8b2684f322848d490f2845b40f468941f18be63fb462441b78bf217f419d40198026388c3848cfc802300443ce80190f1d03a607487410b8e048e5d08b7d03f628f200cc12305f607c429c85350a5e00640db8751094e35a416b817b0ed61e242828159045a04c45cc86290f963af43118be50eda3a8c3df810709d217c43ae87b711a60f348bb41b78246004418282fb03e204dc13c876b059a06dc08381130f7e0aac3db8f2b0f5a3fec39c8c3905a221c2155cf5d165e45fc8ce41b7a01e06da13cc30d055506de09182fb03e214e40ca8527033617bc3df82db04f1048e29c81950a4e066c091878f05d61dac6b481b70ea10bae3c78123020e0bf4175878910e217f411681310ea244fc3e582d7060e3b1a175c2fd03360b441368d651aaa191c3e581a705d21d420dbc1130bde2eea091c195033606dc09142db859e3af2166c30706120c2c18782cd1e2e1d52166c22d0ee90aae1558870855f2df45e3828f18250aae09084bc845b18140cb819b066e04c41664123832a066c0918b3c83fb17240ce41f19e9a1f120dbcb530c1e2c52091c19503362abc58740238332065438d8328803f08b4177807880231944008825f00f206640ca8a6a8023004c0f885390a6a008c008801f0a4e0d5c1b081b70f1207c41b081970336048a0f8c25f00f206640cd81f105fe06541ad82ab05b60bc443c8c4f03fa171c17542ab8026066c29c8535032a008c008801f032e149c181877906ba0d9450981b70f020aac157435d8332065c43f41f183e20d6e0cc819504be0ca67f0807883e3097c03c835f03e20bfe17f878e83e3097c03c8199032a066c6358d6519f62bb414081f106b60d72181c1990336065c6ae8cdb209a3292178c2db04be01e417f819505e2284c1b28daa85b7097c03c82ff033206540cd8cdb184a0a04674836510f107a62fa830282eb1b1433e86c31d66033c7828ea10de1049e00981991f61032600984b9024e05247608168804b3bf439086bd0642097c03c82ff04da0094179815503aa193a012c2ff00d5008612c807880370c544394013819210f4010801b0e4e004c0ba877f0f1a02bc67c90d1004a1e643b18795065e1b3c2148ffd22b900960ba90d10a66149412f826914da16941ba402182ea194c3e6401b802605d43298cf900361d3c16d879880371c9c00980c902ea1dfc3298cf9087e14041b890d10ea642cc82782db06821e0c3ca90ab0852370c1948762802705d462f85a70ca633e43b9837100261eac3b287b108361b443a4904f0f51004e1a280c902ea1dfc3298cf90ee614041b8801300361d5c3b790b321a2413c18b83410f862fa200dc01302ea1f1c0108c5f0b4e33e4868801a8043004c06481750efe0c643e384a518be169c67c85010d9e10a42008eb50e7e17d4859875e80370dc43a58767209e1b44481401383d21f1c0ba8cf900260094010801b0836422a0f4c1750efe1e34057865319f21f243b790d1062e45743dd80cf0d9e10a48a741758192004c00d872d03d21ccc318808902ea) (ReplayFast.packedGroup 6 0x84162882d0706056c1308829093204cc1cc843710610b1618d8d6905f6055c76b87d300da0c8c2d1826b871620c2130c6050a06234c25684f308a60e0c1c4815b10520e644188c9f074a0b8c13c82c482ab40bc0364151906622740948ed7237e1fca036c06d114602cc18d815705f63b5c0aa406d863605cc1a2833f01660c8c17d8e8f06863c2432184e91ad20a14135806d04c22ce40a8880e84c305443e9415598ce0e1c3fc40b382e60d1418d83390646055c186815500220edc30088810c8e191427c85a70b6a167c45b8399016622cc13087de876f0c8c18d815502e60bec44088bd1d1e3c243218e9b09d20a1403687de87370dac237438b8c8e4072191c38b1e9a20d4191831b1e9a04a48df815705f61fd476b8348871735a418d434f9e9a1fd21a4cf4d113d0cb601f88190e050c6e196902f06350cb646a82fb05f20cb41a187e317862232196c31b070e0554454432382aa3d3445d431b90360be418d831711190c6e17d84a7023a0b5c73f415586460c6c168812106260aa417d90091f7a3af4742834f08ea055436186b5056a3fdc82b88cc86470b4409083131d050c6e168812106263a0c17ccf4d11a10bbe6628c1d051e32aa158c555230a13141db42a7888e44a2134c2f11cf102762fc864710ea004466584c109f2004c256845302b214147a6900f022e07c404e90610bf6112a0f8c11708a60dac299805b0a6906de32a86070751027609884b103020cec04e8ccb09ba429a0d8c49b036e37da0adc11708d902fe29f87928137331c177820314f9024e29188d280f3150c1d88b1680333d3447a40138022004c0ac84f300e2388c35c850502d200641b5848b093604c40c0815b00f2024c008801309e605640b480190302388c1b586b900e22684245849b0262056c03c809d0a0a1d7412f80210a9e088431b863b0b9d01e6008836b09e6137404d83d7017e097c0d880791eda0cea0d8c25f0c7e0cea05fc6570c0202fc134877682b7004400984f302b205a400c8181163902fe89c85a481271d7438c809c80e305647118011088a13d4786807108560dac1e8912680e3056478680110966111435c85051fae01c407b803d017a0464258845901260fcc1cd83cf0ba2175431c85b70a3e158c1db83928127056478680110966111403880f7007a3f5c2d08d8b02861d02038c2690c020082036c0bf00220bec0f884f50636056c0b4809300da149c1a4406d888a0044036810700e206c436e8862836306c436e883283633a4c4788f0f122101c60088071088a06c4401885910c2217416b8425179e3afc60141b180e2041c0d882a7106220a42128323101d0a9e17c88ed11be10941918894836320dc47c890d11fe31842128ee6812707c427a80bf02b605a4083831b00220bec04981b1054e0cb4038838b22f636342ca82b1097e19e447c911311790e2e412881122f220a2158ce0705f222ba153c80310b2219c1608848836307c4222801104d2149c3288fd70562097c0d8814314d5056e27a844509be05748938269141641fc896409389ea1114008809302b60a9c083816909be449a153c2fb065a2164424886305a2139c1538852865b13dc1c588f911da22bc47885f5065a0484226849f09d61b6c2ba8eb30dc21ba431983fd1f3d0e2e36e88b91abe244218dc1f1088a44cc18d406d82b613d40948e0905c23a2c777806d19da0baa18dcf4d106a3d34432891303e202fc18d890f0dbe22ec1a484fd11e90d2627a844504d2282c7db912d009e33b4068431b9e9a244c00882fb05f2149c47a42f9823a0c6c16b8e85069e05540ba810720a902fe05f86b903e3217c4838f4d120a0bec0f888e504be024c41688c91aae1a2434381570d7e0be444c41f186860c6c1a782d705a220b41c388b4817f0e2c21f83cd09ea449c21f83cd0b660044725834908ae1d4476c853d017e13d428082690c5e03dc0f883c90d36138a1c5c3cd09e21dbc229843f017e14040088e4b1db2165c1c5853d04f2180431784e304d243ec0f8478182b23f123bfc4592312102c29a477d82263a2a12cc4b906ba1c7c7a8407984b201e2359c6b300f107be0f78d2c86af0d5c03c4779969601e21c1c38300f1195e0f786568eeb421c03c477395ae01e23b8cfe900f11dbe62a807887db0fb403c426184c201e212fc25f00f11dae0f788d88ecf07bc5a1470f8e1e01e2297c52f00f11d960f788168ec707bc3be41e783de079a3afc1ef15d51d5e0f78e7a828707bc0a144bd897a01e23aac1ef1e4104d609a807888c707bc231475383de414a38cc1ef0e311d468bf80788e9f44ec03c474b83de3f623a4d15b00f11cfe80580788e77316403c4737968e01e2399d00100f11cbe0f790308c5f07bc317472d83de3cd2393c1ef1be91c6e0f78fda8e1307bc73541eb83de07aa383c1ef1be508a61148078844b089403c41a1834201e2381c1ef1c89089e11380788447088c03c4221844201e210fc21f00f1087610e80788433086403c41e383c601e20f2c1ef03c916662cc807884b7096c03c45a18b4201e22d2c1ef0b4908d611a8078845f08bc03c41a3834601e22cfc59f00f108ae11580788df304c488e425998d209640e4822e8de3093c78091b08da3004417546cf8de644f43648f008847108c68a847b14191a66291861a8ca70834563464f944e))))) (q (q (q (ReplayFast.packedGroup 6 0x4412f833b017a054413583ad18d9051e01683270b3e16841108229044e073c174803b013a15cc1d58dfd203e3cda04ec6e30d5e027460d8c311906295411b87bc813b027460c8c1506e228fa04ec6e30d5e1bec34f86950ac2090452087bd185500ee6248c1f182e311c2a0855f0c063daa016c229044e00ec0e782bb05d200ec15d802d013a0c9c049854505be06e42ad84d10ada1bf434686a10635024e2cf85990022017c02e8f0b036a12f42f284d3012500ee15d81c305760c9c0a3803d00760274110834105de0a3c1b0823b0abe391c54d8a690af61e5c28883ab1e8a281211dcca9192608ec52e43618b7232ac01685b9070e436a177c09d06820c9c016859f0b4208841b085b905de2b441c3ce4701390bbe016822905dd0d861b08c9514c6330c11dc08f09ee08ea1b0c54506c206343508abd14f237f41d5879686c3157c84f4341805a02742a28221044e0d041c3828f19aa2a346a8836119410e1e2a28c991a3e29f466383618c061a2c3504341805a08a411385b9085500ee01d802d0452089c5d1430d8a0a1be201dc30d005a00ec86d431b931a0a3c4c3403b864e0c3404e80d3057600b42d082210452089c008825f0b8a16e439b831b01ea013c323803b1faa004c1b5833f04d6022c537823f156900ee2a281c3087a12cc72d803b15750c3604e80d3005a151411080330d421a4433680a3011e2e341478b9e857700b404e8545044208a41b0835b00661a8404786910cda3994114802d044e0c9c008852f0c360d7473884ad1e6e074a016c09d064e168430f802d0b8a16e430782bb0a8a063434986e30ae615b41d6855d070d0aee5df8281179900b61a083270b42187c04e8545044e00b418686930dc61664113856d0ab6157415d841112be14042db42bb802212f42f585dd057616842818c3b1ee60ff2016c4f106820c9c2d0861f013a151411084fd1bae16ec1c58d07157e373c0e1808f01ca00b44f944fd9a0e2afc04786a109ef39a43d944f1813a15140c686930dc6396c0c686930dc60d0419385a10c3e02742b983b1075a13c42dd838b038627da278cd8713fe0a040e18da08823004425e85eb057608a41138f731e16104459881b8868308a411381cd064e08a404e8227039e051c11085a10c3e10f42a2860f05be0d04208443d8a8a1bec37e86950d1a06343508ded061a297c53880010abe3792208c7690b42089c008856d0ae6156c1d584bd0bba17ac79b851d07fa10fc07a84110ba50d0612f85050a060d04462891f1c8e255a1fec76922ca3f5c2ee857f0a390fce1f98338861b06343508a84813b0274186828f07fa376c2e28de687fb0274186828f1596089c6a582211a16039484c8de30b72379a186c09d0442089c6c08a971a36337c2a58033011e37b4345869f0f6635fc2dc8d82813b0c9c2d08221044e187c04e83fd05022a5c6b88d1b19be0c34047818d0b761a2c6ef8d7e87fb349c6c88aa119d6063404783830d16365434f85bb0f66366a186cd77152e35c41c18d1a85770044297409d8ed20c34008825f07fa027402f805d036a12f42ed861109390276186859f0b420884113825f0576027416f801106720fd204ece9d037214ac2b391650c1e02742e942bb861a089c27b84f105763b8c30785d3083a10f227bc59921f513c612f830d07fa1da4193801109e237dc0c3851d0262025c0dc836b0a564592278c25f04d62fb21fec5050a064274462896e87170ff41c58d7a87fb0ff41408a9f070635d21fecd9307062a9a186c227061a346c14782811a96349c113860f1a990c3621e83270b420c346538a61051e32f430f8383196d0c3621e83270b3e168411084f101ca0e0c186823704aa1ab4354868f0d3e0ff2186ccdf051e0c321c1c0e507c20e0c0c644f1864e16841108a9714ea0a3c565861f156e3f1c3458603159216e4566443d981617145fe43f38c8e004429785a10442089c12f83f30a5616c42e9809d22ca384a1f9c16502c600442cf852f07e614142d08599097a0b8c260843d0c7a147486a84610afe3d74006811889d72dc424dc3ad093512ce2a28ded0d261b8c2b685730abe0eb452f449b8a86369a185c30b1d5110de07080a287eb191c27c432784520c9c1f7860f0c910c9e1148436861702e403d426b8d760fd4193830b00da210a130c26b04c111d6462897088e3423411d446d8c1e10da226c22902b510de5a890ad160d10ae6258d53051e348a1fecdfb0d410fce24187690c290f5e88282ae87a3231419f8970879f0b5c37a43cd89723a321b2c6d906c90f265eb8eff17710ede2f0910487333c5478c438b850236621c3cd97050235e21c1cfeb000500e62ef803886af211c19e8b54868b167c00890f90bbe12b41ab41dd89e609d4767800f08e1076e0ed81dd0af629520a8c847067a0542191c08f0b550c6e561828f15290c3668190791a150b16423833d1b9631d41478d6c84d709ac639829118a109ae1528d6a84c32d04588828f16ad05e66e58c75054a2d620adcb0916f905565d68a3301ae2b720a8cdc718de0a3c6b340b39fae1cea036c15506360c8c0598df90dce033c27382fb061a127c89e824d1ad201b40ab880f1dae05e413587d281670c6c6b480b302ae0bec0a8815b0efa203a0adc345063618046b4806d01660c8c0ab801105f63b5c0aa87d3095a) (q (ReplayFast.packedGroup 6 0x24141803900d204e404681ef01f235f46b980e100590236004853d0136476c3779175050600e403483db047a07d411d822880d3347468c81ef07b61c4468d4039a3b61bbc3a5803f13a200a42ab84c501361d2c01f86ef22ea277c48b89870bba07d44e2800b8ce2002c271402980121d2c01f8029001a14f438d8557099600e4231816903de0f6c1f4818f050601a44d789d113ba276c4c3810903ea278439389c480d30a0c1ed813900d2346c3888d1880d30f6c11e81f501c208a43aa80691ae235dc57483af011901a63888069076635ba11eca970e222a4a114ccdf0e2233720c7c74b007e1c6c29e81690996118c0f783e907b600340c785d30e4e064c0eb81d90e222c8c0fa8a1483b326540fa898083af2c940fa8a1883272cd44cb87111665063e328860082d3132c2ab871b0a7a00e404d8009059e07ac17f40f9859a286a04dc23b0b1a002438d855706061c6c2ef853d0135027e54f8283143d00263a5800d0a7a1c6c2ab82f11cf21c6c29e809b0bbe08f43078008813742e48ba400982d209a40eb809b1b4605a429e81d7199a0db40c9823d037a1d2c01f80290e360aac66989d7193a352407c808f0762012c2af85430452002404f826f031e0764369426984d2083c769426994f607dc5674259947a303c1078bb684771d2c006823a847b1d2c00681690ef608ee29e871b0aae09a20dcc91d12b625aa005c74b007e002c0dc41698e9600fc0058169037313d430081ef0ed641a48b2832b037105a611d871b02d108ee29e84cf09be040c11d867108c607bc1f885c50c0208f41728368847b0d544b9423b8e9600340f291c684531d2c01f853d03ae275c6a08c9d1a92012c78e85430762027a0ebc74b007e261438d8a0f0052003429e8a8506da2a2c2a3823b0a62175c2ef8a7d03260a0c07c8a7f037a2a2452d82290096157c73c8a670af2075c74a423b88c613cc8ba4229839214f44c28665150905ee17e817a844f17f41ae422182c604c40c1858b0b1214720eec4090b09076e39680f483231d5407a4179a39238ea001c3e301ca000c335866f0dfe19743c8415182f205445bd817985360a045e24151850a2da20a3cbdf146608445b9412d90de0a3206bce671bde4682068c93b128a0a044a1409d848a1d82048c2ad17b101962818e191ec500de6b68b590506363a016c3b100d1001e032809d0b32001c01b85df0022167c01683f50c5212f41b984ad0ed216841108229044e097c27991871c6209ac00b801d025a0f6464f8a3101a224b44ac8931123e254c4b7895d0122035c0188470813b001c719803681270b7c3ad4037800e00dc1748258807723144a54037800e167c2cc8229044e004401b81d30d3212b475780fa806f097c03280110b3e00b41fa826b000e16841108229044e0b7c76790bd03ba073c3d18037028e00ec0a8809306ae17140bc4093813a024a0a8c229005a097c03280110b3e0fd4135800705be3b3c2dc8178813b039484c809c828f2c8467f82a5184d02766e2838318e1024e55984b3149501960168065000d00ee01d8d3a80cb37dc098810080772a0c61e8e47193500b60168647000e00ec15b867f0bbe3b3c226403b800e00b401d822906c6191c016403b8c8e0d12016c00704be08a4113833b056e0af40e64007807618ac1148221005a001c0a3803b045200b400383270b3e168400885bb0a4a187c5108b7309d62dd201dc03b00ca159c2dc8229005a001c2dd85990b6e0fec19385a101261a5c30f8c8914b2321463e80e5075a00d42a1815080cb024c01683270b420884114806514820d6c618861f185200d40c885c518560274616419184520884032802d1869019601682290322323c114802d0322295419385a118a6024c62e8285191a187c00382210b8a320c0328c86832306440498007005a0c9c2d08229047a15ec11d8a47148a0a145288a570aba187c526836d0a8619dc2b682710df61a7c0ed423b800e00b41148371239505461f084308127001c01d802d064e088411480930c1e070c17482df0476159c0a88c348477004425e81b90c7a3c2a0a8ca59137e323c04780e1047d024e003802d0b3e08841148011012618ac292814796ca2dd4510832316f1024e04983270452097c2cd8b9502c60cec0c282c48127001c01d802d064e167c2d08221045217142dc81c305d20b7c04981b90ab615a48988dfd028e31fc5288c2d06e2321a0a3c14700ca30ac64184bb135d051e52b8a55149a291452085410bb215ec1b681930ced019624d80e51852401463d4007807600b419385a1044208a41138a43183e30dc0c88c4b0b8a16e46208c43188e15742bd814702a231242a085d9038626e41d980e30cee15b400387010cc601920a8c22704521684193802d1486312c2e28c41188616e4623860f028f25ec30f8c3f006a02761f08108807708a40168b7500760044297809d02620b7c164409d805a08a404e864716f90276114825f067e09ac5b7403b844e08a42cf8011013a00ec24581cd0c26051c2928488828f08a412f833105890276193859f0022097c04e814707e613e20a3c09d005a0884114825f0676307461a8c5710fa31d204ec229044e183c0e6403b802214bc01683270b3e16842cc82210452089c34c861522c617142dc8147039e00ec01e8085013a37f42b9802d0452) (ReplayFast.packedGroup 6 0x46c441886b9004902ce0648221003618042298365098a02cc2648f2884f70b5c13d8018844318040038505073208841174399826218040038159045e387c82a8ec30a1e03ea1bdc1a103ad09ee74988f0818312b42b285f280db1f7c0bd87e280370dec060845b04f6191c1cc810700da3d3400d83870bce1b7443243999d16006a1bec6f30d922f0c420401b80da219c0368f4d05f6219400d884884f70df40ec827a86fb191c78b8e8b067509ee7ae80c907460e1c704850f1c663b0c76281bf03ad0326300825a818301b432380c110c6219c7e5811309e6183c06487d704f63a2c424427b80da3d3443282fb05a20c541be8c390d8e217c7688f7f23022172060c6470972004406083a302fa3d7409281590a0a12e41c382e10bfa3824745850f0d360ac430081651d86001c207849d04f61e9c117437b9e9a23d41cc88590792191c47c83d90fd60f7c46f837b1d1622ba1bdcfab06f623c42168f7f11c90f7e47c8f4d11ea10bc82d8d250dcd0f667b483c9873221647a688f5020e044c47886dd0bce0e1c4578f8f11850e6625c8011018205f43f588f107463a2c775839911f10e8e78b864706750e667ae80af1e9a23d4008810d0222170444a880711d90e2e16b81c082f7129c0bd438785c2089a148cd3d0522345a1c2c477112623dc4604383917e23cc456882086fb0bec743437b9d4e12fc690412d908e0cf4096414d8b8214ca080c14d025204021b9c2750a620dc600e81ec86db121411741af806a151c2c940bf805610da033c4f507ed00be29f855f009600bc1d880bf0df61bf438086950d9a198c0d7837b06fa019c08f83e51e810da6279864a86c3102c1dc844a86b7139c24f839910490c964048813064a209a1acc09503ad0d5e25c82e922d50bfe17f8a8686ab332c2e74153865e054a153cb13054d0d3e0888e8a868b184c20985d08427172c2e38212842332141088ac486830c048aa40ed885a03b433986ed0c590cde2738b1e865b00943f6432b9e9a00943fb40a187621bf438086cd0cc612040508e628643072430e431b91be0bce17e88c6846b0bf440d401f803e08d20eac6d7080d007e2c3857d003d069e26d805104f101ae094826921b9009617d831b0fc600940ab806b0fbd009618d87df0fae1f8c136832105f63bf439086bd05e60cac0ea81a706361f3c31580251c910cae18d862b04be392412f87e3034e0bdc3e8431b8fc60cdc03687d70c460cdc187832d0fe60d3c434832b069e004430087d3000e12e41708e091eba0c6c746804f015e1f743f8816505d60ffc2d480970fde423c75c432da01e041c089832d0fa50cde3f5832b869e1f8c38a87d706562872196c2fb17f10c9e2c385ce864717f417084b91bf21ba42ba8cc908b90c6e0988f4b1d160584175430388a6116487f427b88a6135c26483f7120609ec2e5892884f71b04490892507be248a0dcc2371ab105be0b784531ebe14f426b84c90ee905be18d832306aa00fc0b7874b1b1607240dc83450682246414e892682df0c8c1d5845708b205bc3d38007043a24f413d8327066e0c0c196416f864605ba1aac483091a0f121a2c1b912720a744be43418b1a083c0dc892f053a258219bc919124e0a4448d432d927225f41488966864f25dc499829112c90c8e2468483078a11642298043010e046218dc48d0906071c1e24303811e34a20f7c1ef0c5e097a116c0a1105907be12f826503de037c0b381ef84ca097c0f783030aa622840048703001e0b9413d822c8607099419b428f94ea0a3c55642ff9a660844620415182a20f22178ccf511ba34ca140c9bd03f22732119c28104650bbe17584b916890b367fc85c106b1036606c87310fad0b164fc89eb040227320f2cfc502ba079215dc04302cd0ab63a984e28557059c7e2803d04f10a9e27a819683fb07f40cd42a58b02154c2d2428f83e62a22146c2150eae0c12140c2810416474a140cb8b03fe289a138c5a9080905a661d84dd0c8e16d46718169082909be61d84dd0c8e16d421f914d19c605a674b816884d3114c2558c9f070a429209dc13b06a501963138064847b072419640c98022032211dc25b0ee508d6828801e80f300bc03c422b84ce0a9a114c4a31e21081e010877883ef07243af41d98c02001a0ebc777045d066e7f0822a832f09e40b641938336177c13140c188f20c2474681251bee17c415b80c0831f065c29d40a583ee02920b4c3a30a71055688d8f5f0269054e05b85a902a504e6187862305ae042c17e8be4826b292411a4109802205648918fd70a6503e67f085c70339036606980d91b6d037e118872f1fc103663988e26813704d471f874e811b0eb41d989c903f226ea034c04f024d01260aa80491406039456a404981be036201cc1a1046900b60168e810416081a016ce81174e08445b340298286087a005cac1041a2a1a004c71b0aae1d2c29e803f0136131401491db22ea177401680390012266c48a800b03b100e659b81ef07b6064a004c02d23b645d429886ef01360024167853d0e3600e41ed81ef01f20bfc5ad8b5d01c21c240248ad2807300b404d853d0e3600e45ad871116b900e601691db22ea17740148557098a14f438d80390e2224d450a81f500162c8a01cc02d23b645d42ee80290aae131438d81d7126e002a016c71b0a7a026c8ed86ef22ea))) (q (ReplayFast.packedGroup 6 0x180400d8003004a0324003821d0032003c02991c500be0a745e88bd3179615045158b8f047215e404786f7212e2f34353869f0cba1aa42c8825507b60f8c41f82cb179d014e57b8b0315fa282457a805315f5017e5da8c0d173e2f5c51d8bf300a708e4047834b1f86425a007c01b004a0874064805300be0a745d28a2b17a22e3c047800f0c5618e42d58bd480bf000c012821d01922c0457b8a0915ea023c007862b0c7216ac582400f801e0cfa029c019004a0874064800f176a30245cf8a3b011e0cfc31586390b56304200cc647004a068c00d8003001e0cfc1358afd17960a0c5de801921f1006e0ec8025039206f40384003804a006c02180031f9a3b3c71983b7180d000e001802500a6128445080c9001e191c19f826b17da2ea45178b9317062fbc01dc53f02f21ada001c02500a6155c021801b060603240078011037e000c069865b00b203343a680c70a02046404b84670a3a017c17181b30075017e19f826b1659000e012871b09422284064800f00be191c1358bed175228bc5c98bef0a7e42640018bf10b7e2faa02fc00f0125014e0128053037a003c02f80938c8e0cfa02fc00f00be43f438f4053804a22840298025039201c6064800f0c02087416f831d06722fb45d48b9317062fbc0dc89aa80a7003c029805f863a0ce45de8bf3050a2f2a029c2df07f1009602982df0c1e00940078ecf080100ee0da833900763f7480c4053804a180400380c9001e006c00881cd03a6014c01e805f0c1a38cc11780d10126051405484530e2601c2054c01b0192180401281d3007a017c003822f0126183477d409383a607340298011012601c47eb850f03d901c62f585ed06d6078c131405f82a23b3c4c88fcc804b01c402f802505be0dcc39e4025804a03ec318850f06e101c63008007019208ba02fc46d07dd00961f780fb0033040c82a4013979e2dcc14c8afe801f180401280d30026006400d80710c1e191c0ac82cf0a0a00447a6800704b60cec0078275030a061c08d8491093204bc02f800d03420dec065858b03da162428e85af04c210741c280b5018202a202fc33b02b20614097818704ea034c008811906be0b3409391af06b23d7c0e481bd1f362cb4072844b0182017a007c6130c16141400e800f08b204ac622818b0efe3c1c1a240e586762c6414880c1816a042c4678382804b006400d80710c8e0b3c0088601000e096c19d8025030e3fe405e8e23061602e40d0837b1cb21cca009c019003601c430986470c1e1b2c008860b03e2041c08b801302b20b3c28280111e9a180419d8025000e096c0c28187059a142c0eb811b012e07243ae8b2d070a02d4054841d1c9e069205ac32516fe0c42054c4a71dd102267858fd7100901c616f801880bf017c4cc80e51301017e07380e1142d009619687d3065600943f2817b0fc1006600d86471e9a0224060801900be04c40ac82fb030a0c1c41a88251d7a20ca02fc601000e3d3425680130e3e1f4c2f5814b0bd617f4282813111a613cc256845302b2004470f8e2906ea0b9c03840198c8e03040448019016a1804256871f0bd6001c0a581310bfa1414469805f08a602a464881b7201d02a630084ad0e3e17ac003814b026217f428288d300be004c279845302b2004417d80a9061a0b9c11082c7060e096c2e8841d0772167441f832c844312b438f84f30bd638a20d2c427085a2402054c453036e0ea423780a906e9052e2fe8c5b0a0a04c446984f3095a114c00381590022327c13183d309c634dc134825b0e1d02d606081311e9a191c2fe85050032234c256871f0bd6017c3008007002613cc044815900220cac70f840f21f614a42c1807101860dac807407180be0ea4648825b0ba20d8441f405f802e017c86040198c8e01c47a68019121e3d34489813911a101c63008007018204c4044864705f6052c0388df7060e02d477c8fd111e1052e30080070c8e0304098808902b20bec0c2830717a22f4c05a87f311e2244444e88cd0b3a30e41278b49085e211205acbd117a637e47498ebd0dce17a43cf88f90f363acc72a80b48183191c06088f90036269c060c0890c8e006c0608837117a3d34489817b11a903060608f4d1dee0bec160814b004a01c435c88b5116e113c440414b85f60b040a588b910d222a20a5c2fb058212b416a859d1872109c21788b5116e10cc45940c190220bdc40d4089803602241e78eac8113191c00d8e2b060e088447c801b0c8e38ac1838221104a191c715801b060e088444a86471c56006c18382210032022400980710d7208ac060810b0295030645f88db034a23a2044c01b0c8e38ac18385fd0c02088400c84a701820cb40448e71185e09ec14e80b311da1d4477c8ee10a1a1bac33e871d08fe12a446f40c18c46230a05ad1b7118502ce05a82708113006c3238e2b060e02cc2fe860104460684110832d03460874003813102b2141400885e70c1a131413d849d04d20d9485c80c10ba20ed415f81d100a202221b2c505026217f430081a3098a12741cb85eb09e6056488284691c3e0b2420781bf0caa18841e1841d141a23b2134c4f302621d441349061074a0e6a110c6011e9a0b5c1b280130fa620d441b82fb101e206c33d8623106208843a8862d10590d964198f4d106a20dc407881b0c4637e4110c2fb0dce1bcc75986c920ca) (q (ReplayFast.packedGroup 6 0x397455f4123813e06f406841038762343207ec08f212e4664352897f0cda02fa072c223000e00ec01b80031a2228045688d531bd602fc333869f0d6e06f466240d18c02001c04f809d0076000c6098c0f136e2df43248549230e0aa415c8b891002302a04fc601013d028e0fa8d52813f000c83180d1013a088c003803b006e000c04f8b631a2228046a98ad11bce37ac141808f017e362433380e50d3e331484b87430472372a04fc003013e1bbc26c9186813f000c04f80a30076000c081899c814703f4111812d000e048c29f80e1014504b60018b3b0506348a091c00305b5028e01b800302460a0c0518b2a824700dc00180a319cd03f600180fd16bd028e047802b014603ee337865d1c050276300809c816b000c0558b3b03ea03ea055c037000633c414e829b050a2cac61a876319cd027601b8003174200ec00189b7013a179c00180ab016a001c0018c0f147a2edc5c4811b8af202fc7218c4c8157001c00180ab0446048c08d8a3c824702740018d9f053a0a145b08d851d9e03fc1db82bd1c1e38ac6e4864104d502ae04e85e70155046e04780030236425c352866d017e2eda08dc003176e0274001823902361d0c5fa411b80063bb204ec03b006e000c3008007013a088c4db8ba1181e28f45db80bf0cce1a7c35b81bd171102fe04780be82332a3c6a78d3f011e091484b4117809606a45c382371a99027630080070bce00dc001815b16fa2e841578c0f1d9e28f415c82b7171202745fa41038076000c4f2828313c503f60018d9d0506360a072c53f0af208dc2af869d0dc638ea01dc03b0123000c51e404d806e000c53580e4807700dc01d804d000e08bc0e5803b000603f4048406580ca0bd207ec0fd0bbe00ec882800320c503f601b804d000e00ec11781cb007602ae0018362809b000c01d8037024500ee01b80031742071c0018bb7023208dc0fa8007011e071c0e480fd00063d3401d8de1009a157c578811b03be1ecc28c8de901560f6c081875901de103422583ab0ade1bec37186950d5e045a08dc6a30d3e1964354811783560b4412940ab8156094c08b86ac81570b440558e3a8207001c0e3800307b60b2c2ea403b823208dc0fa81c7039203f40df800300761adc35186a70d3e196432e86a904a60b440d585170206419a08cc1bf00062e22081c57904060f6c1f18e4105960eac6ee8cbb1b52351a01dc003037e040c6a18dd3007632e208bc6ff1c75040e10185790a8e1c3207ec037000634bc67881f5000e08bc6ce8d9f0a7e15e40df8caf0abe36a405283ab07b6390468240fb80062b7c50f40a9853a34ba036c2d700d900de07e821d000600dc08180a91fae07b4298850f07ad02a6081816502c6162c07e825f0006114c256810f01520edc71891050c32178c5a6847509c502a607e821d00060abc2f585ed01fa001c10c825f01f602a2081c0fd000e086400185cf1c1a007407e821d0006056c7188648820326fc0708a5881fb03f4132860081fb20e40f3852c8113000c12c40658006019425a86152372097c0d8810080cb01940b284b5006e001c001850f011200f408c894d08b203f412d85d5077210e4220849d08c217e487d408980ca143c00191b9006e3c2c7eb8165096a001c12f8011020607b412d81d706f645d418181190bba03f4783808916161cfc282846081130224080c3390201040e24b85230aaa0cca032c16502c6097c008800308a602a431e8f470bf228940328b4f04c611a41cf83330386332c2b5410180060c745fa40fb8022000c1aa40d781ae000c2fc88750c7a004466580070006173a06bc25f015103460018bd88153096c00180a90a0a0f42054c003095a465c19d80a902b21cd2054c0070006173c06b80110c7a17b427984ad05ce13fc2b3916b01a20b3c82a84690151039600381d681af001c00185cf0baa13cc256863d08a6004430a86cb092a058c70c84ff0c52068c1c4875d06da0772068c25b09e612b400384530022072438b805104f23864314836903ad03261938230818f0bb41b58166818331dc4d740b584460d8a056c003181d02a62f38003181e302c5fd89b7005e2e2201bc00305d2185c05482e90292000c01b81f701520ba425c8eb101ae21da01bc0a905d212e4746800304be02b41908e2f0bf20cf401b40ad816a02b417480a90006177c43b40b584be0ba425c80a91d1a000c7648e2f0bf2461c09640ad800e02a47b0801100fa09e4001835705d212e405690d9004e08bc0f182630bda38bc77d40ad81520ba425c8100815302b408980031ee617dc001835705d202d48ba80a8816b17f487240ad85d2044c0b18165000612e40608ec9091e12542fc80b5015a441c27140ad82260444060808700060ba430b8f7902ca004417784b91d9202d47448f850a4217e40408b451e9a0f5422580ad0b99030617480031eb63dca05ac00310f500de17484b9000602a42ab8037022621ea01bc003097209dc78b8037038e0aca054c2e90006185a01bc00904be0c740018036812f23b447288f5048e237a049c1eb055901c6105898a80bf083410b898480a7333c0ff8a8680530a3c5778b0c804b099412f80030466000c12f8265003600b40f784f502da0574014401b80362f8c5d8820b146d006e00d82170c9d006e5d3820f1459006627a83f0801f076c2e840038ca2) (ReplayFast.packedGroup 6 0x212c0ad40a3804a0cea048c02511bd023e2738319093e37e412786ce80db061c1f38130807f00fc09a4067997e0ec465c405d816a038407d405b80ce0f0200fc02500ba16d4323801f0bf2187430a9197205e028c00885150a06031c0ed84f91256332c19c85eb011e0364048805b02aa1fac3e9806d0781016e0c0849d00b603340654155814a07340e485bb01b9036600f86470bf21854008805d018e076c66585eb0b5a40bc0f680cd9fae0272048c01f0c8e17e430a9197012207da063c0a30c8e033202ec01f0c8e17e430a80a30022429c1ee85cf0c4a417c8b2805d018d03363b38188818f133406340a3804a191c12d83410111026e48288fd106a243c139890a803f026c00f86470a2a0f04044409b803e12d425684870c8e026c7ce80a28137026c00f84b5095a191c01b80a28137007c25a84ad0c8e026c27081b301470224033c2fd00ce233204dc09b0c8e007c256808905fa233204dc647003e12d425680a301120c0404d80cd01b22b82051c64714220c1c00f84b5097212b427380671fa23af41678979031620543fe8157105220b44078b9d1061019e012831b05fa08bc464402f804a23d200fc025003e4554047401f805e007c033809789ea0782033c025002200bc00f8169096a14543f38154805f009428a84ad096a0044137809b00ce167c2cc80970b7600bc0aa4097804a00443238487214e15c42668205031d019e25a8021095a026c32385cf004a00441378515096a169c04b401f8c8e019c30880a3003e170c8538625046d028e2cf85bb0805019e00884870c8e185c12d801f0b3e16ec2cc84f90ae206f43a180a2803f12d432385150b9e412c00f8e5300ce162c0e64237895a076c2f74155804a191c0aa84b5095a446c11b415582aa12d4323851504b6412a0aac025096a12b401081550c8e08de0728dcf063607741bc88e483bb00944784091802224ac133901d0bf240bc04881dd046d024601280110bde14ac0488e23013a08ac10183a91fae14d2064c52f0192148a11bc0250d6102ae01288ae801f003c0e6400b801602ac01d4233804a4242118c107013908be12e82a31e5501762fc850300ba1302001c00313d107f600181fc8037000c00d40c980060322063c003018d05c600181708053000c014401f8006007a109c0030425088e00190448443000c178421d800646520cbc003032d086600182aa842b000c14641478006051a016c003005900e600180388137000c04d420f80060b120aac00302a9037e00180de83cb000c0f242058006404a101c003057507ee00191e081f3000c07c41f780061aca0f8c003054d07be00187da83cf000c17641e180061d220efc003083501d600180748047000c01141dd80060ef20edc00304750766001877083af000c1f641d38006395a06dc00301b5073600182308373000c8f141b78006440a09ac003026906d600183468367000c7e241b1800625220d6c00306cd06ae0018e6e8353000c16c41a580062ab20cec0031965066e0018aa88317000c6d941878006279a0c2c00319e505fe0018d3082f7000c5ee4179800632c20b6c0031b6105ae00189ec82cf000c6dd4165800637020b1c003033905760018da482b7000c5ed41518006251a0a5c00302d90526001816a828b000c6da4143800634d2098c003131104be0018a2c825b000c4e0412380062e9a08dc003135104660018bc8822f000c4e940fd8006271a07dc003156103960018db881af000c6de40d1800632d205fc00313dd02d60018d388133082c107803a804b009405f81ef04be02d40018099028502fe05f80030652097a05fc0030576097c3a58668816b000c8f08214815b017c4eb400b8006002c2358aaa8017085c00540ab9a8a082c56040a9800636d468481f918fd029e0018bde814b000c0cd40a380062eea04fc003046501761d3849d00ba15aa04ec00302cd024631285fe811f000c78d408980062f9a032c09502fe356a026c241014e09540028e1d0d5900ee0018be2806f000c3c040318006410400182ff040a082c527402f883e235c27d88e28057000c5f0400980060c12003d1d7000700dc003802b000e0b94003825f0006099400440038006099400340038122001c12f803700060224397802f01463442017c091000e097c00180ab016a07d4054402b83f60132003c003147a18040158007013a00dc0018c13174201940478579035e2fea015c1d90159001e01d80370006180400380d10446048c052802b13fa343c6a78cc1017e08dc025866b0cce196434f851b035900ae0528123013a027c30080d101ca088c00382cf006e000c06b8031005600bc66b897f194603ec71a402f806e000c070802f192e32fc65c808f1ac500be0038037000603f4683802f1a1903f6015823701f900c6003803b006e000c4e7899d13b2270c76582370062466206bc1a101ca155c111803b006e000c06b89cf133a27644e189fb0af208dc018853f233236a41ed839081af088c00180d7176d03ee001803719ae001c33586670cb21a7c08b811903c209b44ba8d2281af00dc00180d7197e046c68640d781c2039401b80030a7e035c64b80fb017d035e01581a104462c5c1d580d71ef10296091860101a2088c003809f059e027401d80370006263c53d8acf151e29942bc8acd0a7e157c0178da9014a)))) (q (q (ReplayFast.packedGroup 6 0x2fe4d1866101c6289a05ec9cb075a0ecc4e440b99a12340c1d789cc80bf017c00140b58422039200cc00703d60062054c00301520f0c04889cb03f20302056cddd0762373a050c0a1000502666f089fd07623752046cd091bb208040a24079800601e404683af18f207e4681408d8502000a03cc08d0005019e0018067041e01e41d782011a0501ee1808002808b011403d809902fd01c60ef80990ca6069202fc0ad00be01c203dc0450132085c6a04045950a2ae4106819a801f007c007404384120a9412c400f84ce0274022804304560244540800f02b2052c27984e51e9a0424057823303c20364017404584be099c0ce400f84ce008c04e804501ee003c0528135032202141848159029613cc7a6803701a6008c04881730169003e04e802301ea02e407b807b01fe00f405e84b1001e1cbc2978eb7017d003e04e802302b23d3407b808501220c240a584f3006e05cc069800f016b026c05a4045808a098202dc19d01e1011604e81591e9a00dc1d5826700460c240a584f3008a05cc06980d700b602d400d809a816b02d441a405b8756016c06340d782b2052c279809d007a03bc08440bf8472054202ed0250eaa087c06b80fb050e017405f40fb93c6348c0708a9e81af040462540d1896e0242050c9cb04021cac6e6407993f20ebc6e8406787660eb44f88201139100ee0ac809d007a06aa014c067138500260ca84f50406065a001c0030c5e0022001c12f000606e2004c0090007001c014803b0b92000a01dc007000600a42e185cb007601e408d81ef0316035c07d80d102ca02845294079837600a2025c3c5012100a600d862f014a045c03c90a300f202443178029009604b41d880fc80f3045c223807881fb04c40fa80fc825b066c0fa8184822f000c317813a80f3070400d80db00db1d5404f404d88820242015c11b00560ec40bd404b822e05b40a1403583a6171401d85bf0b9604d412180350382046c09180e1025d00d60698445088e3904048812d02ce012c08b8131030e01b401a804c8097012c122814300f205fa122c2410fd23812121c1d30b8a172c00d41d3848603dc0e9424384ce074e0e981c083df001c0f7423b803e2352024c0f5009207020dac4c90295067609a8e25014903c6078865b038105e6069823b036a0b0c122824315b505b61d8817e82d7029c0bd83ad0055059e0b5816d0762059a096c12d02f20ec40ce40038786000c0484261888e024203bc077012108560ac84f3029507067a687f504d61f7c0e082650fa5070610a8ebb02b2085416b8f4d0fea007c3fc87e304c21db40e084e9020e3c343f7426b803e1fe410a82f70fc509a67668f2484cb12e416e87391c2a3bd47458b4501221fcc08381f11e561fba131c39d0121098617e87e2823f047c37386eb0d6a19f415a82890d050096012835a84bf00947544253804a3ab2123c0251b5d091601287d48487009418e423b804a1d1211cc025066108de01288b0845300944734227804a238210ac0250fd5081e01288ee840b009440f41fb804a215a0fbc02511d5078601288ec83b7009447241d5804a20720d9c025104906c60128822831f00944134181804a23e20bbc025067d05d6012889482df00944044169804a21620abc0250ff50546012833c827f0094461413b8a7a029209cc45302de38fa003c0070a7a052c26d84d509c2085208ec0250681001e01284f509de132c08e8139000e16f42e481fb0b8e1064044830111ea23944768421028d001e08e84f3013a001c00487070e36071c0e28e791fae3d6c1ae4139827204ec10187030a421c24003413b801204e608e81fb043603a208ec01b03f600b205ac107016a3cac3f988330612218a05ac7ef105a0c2442f409b85ae04dc00f809b0fe6243c488889d0632047405a8862823b244435c80371212113c481409b803e04ec08e81390136223208ec10b12261fe473a8867006e08ac5cd409b82160b5c18c813f0fea026c432865f023a05d433c8353019e090c0bb409b8d7200dc115890b0b52026a09fc3190272042c25182d709ce39d46fc86e70dd21bac75985750cfa117c09f847f08aa18cc2d387e306ee081c7f380911e56240435c885e8277007c0a982d702a2042c09d4151921e244444e80b30632093c48483530ea21b1c4818ed10a1104ee00f815305ae054409d89130dba37e419b85e70dd6018c33e8091045239cc45e413b849e128c18c813b06a6018403186c50d8e024433e8ed1096a3efc09f8df908fe11f4485415182a60b5c44f815122ce1b7403188810bce0556739809082a720cc4078835011e20da0a8c89d101e0cdc44f4083810602420a4c3c30121021e043809081b3109432640cd82a6131c05b8153063e34ac261868508f60752063c1ef0b8a000a048c01f0121030e7a580c305d6027205ac2310c69024647f80b5049a02447a688fd018e13cc1798351118e21740ac817d029220a4083838a818f231c0488f4d11fa02d4126830f0f0a23ea05ac02501220bcc31580b5019a036406388fb09e6056c20b814a81b3024418a830f114d033616f80b501220bcc08c82d71051031e0488f4d11fa0bcc27380911fa220a205ac02501220bcc008862b097202d474582e10bfa04a47c0834f022604340d88151093a01445518227075238c40629088816b024431580a31e2e) (q (ReplayFast.packedGroup 6 0x15442cc85c5072201047619024808f020c2e4805b0012011c0b1405b8b92020c004816300b613cc03440838012096c0eb40698a42079c0f6405b872205c409d4047825a04ec0069084802f025402780ca8013005c2cc822500123d7c2ac8047072203bc1ca8139032a06b40a5807709aa039c078401780d200840e6805b032a011c2ac839500123d7c00b83910106049c072805902f60362041c05b00d20084078406999a201a200bc017021e06a2034c00100b700247af8559008e0e440ca8077035900de03780f68013002402d809d1e1603f42ac80470262096c004801700b600dc2d081cd00d206ac726800102e500de232825b0ea2002400b805b008e06540d580f1006e050c03781bf03920edc0bc4065815600bc76f816880b7016c2ac804700ca065410e8f5f026207c40438b45038a000202dc0470ab2065403a80211ebe04c402d4079829202f405c406784b6068c09a406581a212bc098405b810603ec07b405780ce02840464005815201e40a44001820a02fc000805b000a031406080e117622e0449f8941003606840d180f1039a025407f8b3f03a22ebc6ac824b1752019408480cb0c16015a032c93f1282405c1c883eb086a019484040e181c228dc51182411ab228d2082c105017d046e11a81b2820b171459f40ff800a2cfc30981d0818b02fc2dd80c481cf148c02b40c581e241cc0e64005817e2cfc2e280f100b2016c0de8001017e008c0e6801b012a068c0d08027019637fc21a81091ff204ac0af8391175609f40628104800303c400089a30236260c10581d8800303fc4db89b3039a268c08d8983041606840d180bf136216fc07380c1133e047422d82410236082c372858f06fe1c144d68695072241d41ed8001000a1c2a08ec5770482046c10586e50b1e04c438289ad0d2a39b40d740ff817e17144db40e781e2025408d8023037a016441f80cb1bfe09fc166827d1349031641f80f101c204bc0e88059024e03fc13f8a28817f00cc06280bf01ce03da075c48b0932045a06cc0910292073c0778f5e81ab021407b40a781063822019cc0500662dcc05382a10526300c3078bce806700cc5cb80a701aa07fc51940d584b603ac05381c9179e0a5c14a827f18062bfc7198bc0806728cc0198add0092059406a89af038e00cc024814704b500ce51980a700662eb410d8bff042e096a019d073049a03ac0368a33014e300408f8b73026a00cc08e8bf7031a153434686ab01b2095412b8241069a2e140e18bce81b3093403680eb023e04f4600804f01b1047e10f85d081b30934075806d026a047c08e80d8827b09340758121807a027208fcb73014e034c08f80950092072c1498bce823f2dcc0538199053e0bac57f411d81d62dcc519806d0aa201042d083911ca22ff2075c66101ed01b600d806d009103665b98c0517ee16e40c6854d17fa380460040c59306268c4c980f6817f02fc07b4093827e024c7a688d1018a069c0c840b38996452a049c0930242232400f84ed11a21d4406280b311a9024e090801f1192001c27a811f05be17f407580dd009a045c0cf81490932123424980e500fe431413c8093023a08f406c40eb823e04f406288d123021bcc33a842f027e235412880eb015e054419a8fa70167232c059888c82a3001c0db4121827e3d34468842d018a007c5cc888d05ae061208fc8a9027e3d3408f40c585f2069440d8121002212e409482e10bfa054428281591eba05f41e6804f069e043455180c5010e11cc0da849c82a3206c0a88120838300440f84151802201840a88073010e01f48c0842f04f21bcc33a81c103a604fc0a8884f1f2e221a0e9c07303e107060a891810de619d421781b9027e054482b88511f2e22220dcc25d0bce0e1a0d2c507034a04fa090c81b0a0e048409f4167820e059a0d3c01f173104ce0138133220106460c882311e05069608f88a882cf12e488b415b82ce144a0a8c081027e3d34090c11f1c1222a208fc11f001e214c09088d11036381c11d41218552047c0a8809d1d9e041c008807511a20b4446686dd05160ba45dc411f823e056c0be812110a5056e0ad8037023e23440928151119a2324117819d810e46ca0adc1512336048609082d11de5047e468881b023e08ea0a8c19d02a205f440d801f11a20b0446a415190a60c4c00f82a902a2056a0cec2d1119a23444368ebc833704241318116832f038c08b4191801e214a0a0c0dd04c6024208fc3150bea0b4425382c10282047c7e9418b9e961b420c3c2510e490616127826881a7034c8e6417f81a63582065c0d3019503de07b81c081eb03d40e040fb81f6070207cc0f9038105ee13081c0810b02140e04083810607020b9c445038105b621f81c082cf11240e0402180420702037c06f038102ee05d81c0801f003c0e0416584ce07020a2c2e905dd050e26a81a682770eac1c6413187560e4a096c3ab071d02461e38090822f0efc048410988720242080c3bb012103f61c0809081f7110c04840f988760242079c3b901210216042809080ff01fc04840ef89560242072c3a10121038e1cf809081bb12d4048407580ea070206cc0f9044500d60448119039206f401a40ad815a27da040c081038103362d480cc818303045d940d781ba03cc0e040c7839a049c07840c1936a038451c40538442014c10581f314e5) (ReplayFast.packedGroup 6 0x3ac0c1401d80060072005c0030046002c0048135003b06b43d140078006001c015800e800b000c003800f003a0014015c42d085e021c416401d838e03a40f5801d042602d200ec003000e003c216842f084e021c41582630ec90036000800d0056010c00e85c5007d00ae2e581c7005500760068001003a0424009800f0086171409a81c900660f3405980d300aa013c88540338006000400680430b8a04d4165800f003a0424009871b203e009c78580d2804f04940b0818a801b000400e801304b6008c006812500fa02740b0810d02990036009801d0212000412d8505001a006600d8018804b0044315800f02a606ca00dc023001e114c82784f3095a407c38b80250bda18240644001801e006c12d80008037004c394801a803b004c00e8027024a006c0098027024a04ac01d402b8b92053a013c0031e9a003c0bf819d003a001c0d9822d005500760018f4d001e05fc06e800d004e067400e848d08b2114c435836f0095009e00680dd0026126409581250076012a00ec003003a096c0118f4d001e05fc01980dd002218ac0098505004e00dc04a81cd0a5e171424e91971076399c04980a3206d00de009819d04b6008c06e8505001e00dc0e6806703c6148c08d849d01e6036a01bc25b0046037400785990a5e171401b83212049009e001825b00463d34007817f004e032c01c807f0b8a409200ec00300263d34007817f006600740ac800f0196060a01bc25b004603740078135014a167c29785c5093a20ec07180f303260172019c0dd00ee0394026800d012100ae001801b00c20944076882c803701ec0d940198366003c7a680110c56054a008c011003e0602008c007001e004400f80190c5a1bcc36480131e2e0c1c0be89110de2228a008c0930006003c003882d101e18b437986c902362ce2003c0071e9a20d2003c01f1e9a244c00980111e9a3c5c1838f5d001e006c003834911763a2c049834f021a188c2e084231215006e7a68007002600447a68f5d001e0d240f480c31215006600189068027006401980030026007c00d800f0056217c433837d0c59004e00f801b00560c0443388410006003c015801b10be18b437986c9085a093c047831906a6218c1678012803700ac01e8003003e00ac10e801b1222241c24f8fbd117a0e1c19185e706f21b7404381668037000c015821d001e397c1a18f0917860b4444e8899113622040dc801a80673d344328019005600cc01b803d85fa024a01bcf4d0056003c74d889e8067007c7a68912805700ac016cf4d005d00ae01581748027413c089800d0012004a015c00f02d200ac020862d114a1b9c0678451003e08da015c00302d20044094802b09e600b400f82e104520454066806b044d00b60b4800f0c5a1b9c0678e91012500ae00f800f005622940c0402b8006003c4818df9003e1b9c7a18228803712e4084801a8053000c27481da8033000c7a6800f003e00640d88157031e0754452816e80333d3441a801f003200ac019810920b61b9c01688030066042440784a5001e093c0588029030e096c5db402d8006007c007882f0ffe3d0c405402b8006003c216882c80530c5c00780b1006614dc2e58f9700c2000200dc12904c6140400581410bfa0b8438f88d3056100560ec81350b8a0122007c15b000605940118015001e006c07b80d5006e02040d6804702d6026c419882d045e20d200dc16500d9003e00d8165004600ac0d6803d02da003c00f8029002900ae006809302f6005403782fd005500560ad809d020e0054007802d0126094c03281b28087000c0218188808b000c3a34015802a000c0b2802300ea0274040811101be03dc021817b0b8a04b4022401582ca008c04e803d002a051201ec165010203dc006817b01e20274086811100460bac0638127011617142dd805f1a0208fc02c402d807a05d200dc00302ca006c04f8f95005900f600181db003e02740b2802302ca014c07b816500ae014c2fe800f007a0b7c03780f5017605dc099405780a6056c007816500ae07dc0fd8207065e016c214803280b7029c10290e30dce033c8ae8085015e035a02bc05302b600bc210803280a7056c017817b02da003c59486e70daa07841e58f75016e091a020c00303b500c6795810b036500a604d8019900620c441b80cd101d002e06e819a800f000c48240058006014c0188f950015000e034805b0006006400281c700060064074400580e2016c02084ed000e000c0a4800500f2015c0dd85bd0b8e02b40148d01085e0924884880c80e3016c02084ed000e000c00c8071000a01e40a481bb00ae16f42e380ad005234042178249113d01c603981c080d3000c04b404d81ca012a001c003001a16840db400380b617242e5814f00b6001c02685cb0b92071c0018099042e2b344c783b1157d017e6838103139d011602f8045076201c202dc09d03ca037a020c173008101666a189d907623532020c1650081014606e81968083008c07b80370431009602880d2801b0034004825b0269008601781dd004a02aa006c00d0212003408080210b921714004902503fa02540658059039d008600680f90202002400780410042029483680f08083003408080090042073a006c041004200240eb8135014a15442c08391001a07b2023c0090276167c09a4041808e020c004813503fa))) (q (ReplayFast.packedGroup 3 0x416b825b05fa022401a8014800b003c128800105ae0c0403d81190396048a000c001001a001412d80130a0a001c00480a5026a002c09080450031002e7ae82e900e601f41e6810d024d0026003800d000a096c011801302b2141400481c90036002c7ae84b900e60f340a28095024a06d45518027039a11cc297849c80173d34006800500261414003825b0012006c0124007800e0034002825b002218ac06e8077010e002c00b8009034607240df80eb022e014424b861b003a073439185d0803b004431585990326024c164811b0d02028c0ae401780260034002825b00ee002c0118159001e029409a8017003a) (q (ReplayFast.packedGroup 2 0x7c0b48181114a05d2000c0010012000c2f38e93000a08540ee4009800a00b2001c0051e9a00bc00084a7001e0014014850d0006002403186eb0cfa3ccc0554009800e000c0008005026e00c461781dc800f0014020400382aa000c0078001000a04dc7a681db015610b406e82d322220082002c0050126) (ReplayFast.packedGroup 0 0xe003c0008009000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21156 : (runProg 6 (evenMask 217) (s21156,get4 s21156 0) p21156).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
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
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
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
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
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
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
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
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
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
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h62 h64 h70 h78 h80 h84 h87 h90 h93 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s21156 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4931,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1104,(R Z6883 u64 64),Z1104,Z1104⟩,⟨Z2018,(R (R Z7385 u16 16) u80 80),Z2018,Z2018⟩,(R u107 Z3041 107)⟩,⟨⟨(R u84 Z184 84),(R (R (R Z5530 u62 62) u87 87) u126 126),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u26 Z1309 26),(R Z6973 u70 70),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u43 Z2225 43),Z7475,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3460⟩,⟨⟨(R u65 Z446 65),(R (R Z5821 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1530 26),(R (R (R Z7183 u16 16) u80 80) u116 116),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7612,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3799⟩,⟨⟨Z767,(R Z6714 u70 70),Z767,Z767⟩,⟨Z1768,(R (R Z7308 u16 16) u80 80),Z1768,Z1768⟩,⟨(R u113 Z2714 113),(R Z7725 u116 116),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z4470 u93 93)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5015,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1130,(R (R (R Z6917 u16 16) u70 70) u80 80),Z1130,Z1130⟩,⟨Z2051,Z7412,Z2051,Z2051⟩,Z3105⟩,⟨⟨Z263,(R Z5580 u87 87),Z263,Z263⟩,⟨(R u26 Z1325 26),(R (R Z6996 u70 70) u116 116),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2244 43),Z7510,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3519⟩,⟨⟨(R u43 Z531 43),(R Z6074 u70 70),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1585,Z7219,Z1585,Z1585⟩,⟨(R u113 Z2507 113),Z7641,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3882⟩,⟨⟨(R u84 Z921 84),(R (R Z6766 u16 16) u80 80),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u107 Z1819 107),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u120 Z2776 120),(R Z7767 u64 64),(R u120 Z2776 120),(R u120 Z2776 120)⟩,(R (R Z4584 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5233 u62 62) u87 87) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1155,(R Z6933 u70 70),Z1155,Z1155⟩,⟨(R u120 Z2087 120),Z7428,(R u120 Z2087 120),(R u120 Z2087 120)⟩,Z3260⟩,⟨⟨Z335,(R Z5712 u93 93),Z335,Z335⟩,⟨Z1404,(R Z7023 u70 70),Z1404,Z1404⟩,⟨(R u45 Z2305 45),(R Z7563 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3613⟩,⟨⟨(R Z590 u16 16),(R (R Z6248 u16 16) u80 80),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1623 u87 87),Z7240,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2524 49),Z7669,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z4064⟩,⟨⟨(R u84 Z1020 84),Z6797,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1885,(R (R Z7347 u16 16) u80 80),Z1885,Z1885⟩,⟨(R u120 Z2875 120),(R Z7795 u64 64),(R u120 Z2875 120),(R u120 Z2875 120)⟩,(R (R Z4688 u62 62) u126 126)⟩⟩,⟨⟨⟨Z141,(R (R Z5296 u62 62) u126 126),Z141,Z141⟩,⟨(R u120 Z1243 120),(R (R Z6954 u70 70) u116 116),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2178,(R Z7452 u64 64),Z2178,Z2178⟩,Z3352⟩,⟨⟨Z365,Z5761,Z365,Z365⟩,⟨(R u124 Z1449 124),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2327 109),Z7584,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3716⟩,⟨⟨(R u109 Z659 109),Z6486,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1662,(R Z7289 u64 64),Z1662,Z1662⟩,⟨(R u49 Z2588 49),Z7702,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z4214⟩,⟨⟨Z1067,Z6836,Z1067,Z1067⟩,⟨Z1956,(R (R (R Z7365 u16 16) u80 80) u116 116),Z1956,Z1956⟩,⟨(R u113 Z2934 113),(R (R Z7845 u64 64) u116 116),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4969 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1108,(R (R (R Z6901 u16 16) u70 70) u80 80),Z1108,Z1108⟩,⟨Z2025,(R (R (R Z7390 u16 16) u80 80) u116 116),Z2025,Z2025⟩,(R u124 Z3079 124)⟩,⟨⟨Z189,(R (R Z5536 u87 87) u93 93),Z189,Z189⟩,⟨(R u26 Z1313 26),(R (R Z6977 u70 70) u116 116),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u107 Z2229 107),(R (R Z7482 u64 64) u116 116),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3467⟩,⟨⟨Z463,(R (R Z5841 u62 62) u126 126),Z463,Z463⟩,⟨Z1573,(R (R (R Z7187 u16 16) u64 64) u80 80),Z1573,Z1573⟩,⟨(R Z2456 u64 64),(R Z7618 u116 116),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3813⟩,⟨⟨(R Z775 u80 80),(R Z6722 u70 70),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1774,(R (R (R Z7319 u16 16) u64 64) u80 80),Z1774,Z1774⟩,⟨(R u113 Z2725 113),(R Z7732 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩,(R (R Z4506 u62 62) u126 126)⟩⟩,⟨⟨⟨Z35,(R (R Z5027 u62 62) u126 126),Z35,Z35⟩,⟨Z1139,(R (R (R Z6921 u16 16) u70 70) u80 80),Z1139,Z1139⟩,⟨Z2060,Z7416,Z2060,Z2060⟩,(R (R Z3153 u93 93) u126 126)⟩,⟨⟨(R Z271 u14 14),(R (R (R Z5661 u62 62) u93 93) u126 126),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1360,(R Z7002 u70 70),Z1360,Z1360⟩,⟨(R u43 Z2251 43),Z7519,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3545⟩,⟨⟨(R u107 Z548 107),(R (R Z6098 u64 64) u70 70),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1589,Z7225,Z1589,Z1589⟩,⟨(R u113 Z2511 113),Z7648,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3976⟩,⟨⟨(R Z957 u20 20),(R (R Z6770 u16 16) u80 80),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1833,(R (R Z7335 u16 16) u80 80),Z1833,Z1833⟩,⟨Z2807,Z7774,Z2807,Z2807⟩,Z4600⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5256 u62 62) u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1161,(R Z6937 u70 70),Z1161,Z1161⟩,⟨(R u120 Z2095 120),Z7432,(R u120 Z2095 120),(R u120 Z2095 120)⟩,(R u124 Z3296 124)⟩,⟨⟨Z348,(R (R (R Z5730 u62 62) u93 93) u126 126),Z348,Z348⟩,⟨Z1410,(R (R Z7028 u70 70) u116 116),Z1410,Z1410⟩,⟨(R u109 Z2314 109),Z7568,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3619⟩,⟨⟨(R Z612 u80 80),(R (R Z6260 u16 16) u80 80),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1627,Z7249,Z1627,Z1627⟩,⟨(R u49 Z2529 49),(R Z7678 u116 116),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z4088⟩,⟨⟨(R u84 Z1029 84),Z6811,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1889 u116 116),(R (R Z7353 u16 16) u80 80),(R Z1889 u116 116),(R Z1889 u116 116)⟩,⟨(R u120 Z2882 120),(R Z7814 u64 64),(R u120 Z2882 120),(R u120 Z2882 120)⟩,Z4708⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z5429 u62 62) u87 87) u126 126),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u120 Z1247 120),(R Z6960 u70 70),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z2201,Z7459,Z2201,Z2201⟩,Z3373⟩,⟨⟨(R Z377 u16 16),Z5768,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u124 (R u84 Z1459 84) 124),(R Z7123 u116 116),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u45 Z2331 45),Z7588,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3759⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z6526,(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R Z1676 u80 80),(R (R Z7296 u16 16) u80 80),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2617 113),Z7708,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4236⟩,⟨⟨(R Z1091 u87 87),Z6850,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1972,(R (R Z7370 u16 16) u80 80),Z1972,Z1972⟩,⟨(R u26 Z2956 26),(R Z7850 u64 64),(R u26 Z2956 26),(R u26 Z2956 26)⟩,Z4861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5000 u62 62) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1112,(R Z6906 u70 70),Z1112,Z1112⟩,⟨Z2038,(R (R Z7395 u16 16) u80 80),Z2038,Z2038⟩,(R u124 Z3094 124)⟩,⟨⟨(R u1 Z206 1),(R Z5544 u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1317 26),(R Z6982 u70 70),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2234 107),(R Z7488 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3495⟩,⟨⟨(R u78 Z496 78),(R (R Z5862 u62 62) u126 126),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1577,Z7194,Z1577,Z1577⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7632 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3830⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z6732 u16 16) u80 80),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1780,(R (R Z7323 u16 16) u80 80),Z1780,Z1780⟩,⟨(R Z2757 u56 56),(R Z7749 u116 116),(R Z2757 u56 56),(R Z2757 u56 56)⟩,(R (R (R Z4548 u62 62) u93 93) u126 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5040 u62 62) u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1145 u70 70),(R (R (R Z6925 u16 16) u70 70) u80 80),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R Z2072 u56 56),Z7420,(R Z2072 u56 56),(R Z2072 u56 56)⟩,(R Z3235 u64 64)⟩,⟨⟨Z308,Z5671,Z308,Z308⟩,⟨Z1381,(R (R Z7008 u64 64) u70 70),Z1381,Z1381⟩,⟨(R u124 (R u107 Z2274 107) 124),Z7532,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,Z3563⟩,⟨⟨(R u107 Z557 107),Z6204,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1604,Z7230,Z1604,Z1604⟩,⟨(R u113 Z2515 113),Z7653,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z4012⟩,⟨⟨(R u84 Z970 84),(R (R (R Z6774 u16 16) u80 80) u116 116),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1853,(R (R Z7339 u16 16) u80 80),Z1853,Z1853⟩,⟨(R u120 Z2818 120),Z7779,(R u120 Z2818 120),(R u120 Z2818 120)⟩,Z4620⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5262 u93 93),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1215,(R (R Z6941 u70 70) u116 116),Z1215,Z1215⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7436,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u124 (R u120 Z3308 120) 124)⟩,⟨⟨(R Z352 u87 87),(R (R (R Z5745 u62 62) u93 93) u126 126),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u26 Z1414 26),(R (R Z7036 u64 64) u70 70),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u109 Z2319 109),(R Z7573 u116 116),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3641⟩,⟨⟨(R Z616 u80 80),Z6310,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1649 u16 16) u64 64),Z7263,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2554 113),Z7685,(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R (R Z4114 u62 62) u126 126)⟩,⟨⟨(R (R u84 Z1040 84) u116 116),Z6818,(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨(R u109 Z1925 109),(R (R (R Z7357 u16 16) u80 80) u116 116),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 (R Z2889 u116 116) 120),(R Z7823 u116 116),(R u120 (R Z2889 u116 116) 120),(R u120 (R Z2889 u116 116) 120)⟩,Z4741⟩⟩,⟨⟨⟨Z174,(R (R Z5479 u62 62) u126 126),Z174,Z174⟩,⟨(R u26 Z1261 26),(R Z6964 u70 70),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2206,Z7465,Z2206,Z2206⟩,Z3392⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R (R Z5777 u62 62) u126 126),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨Z1477,(R Z7169 u64 64),Z1477,Z1477⟩,⟨(R u109 Z2360 109),(R Z7596 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3763⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R Z6628 u64 64),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7300 u16 16) u80 80),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z7713 u116 116),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,(R (R Z4362 u62 62) u126 126)⟩,⟨⟨Z1096,Z6865,Z1096,Z1096⟩,⟨(R Z1991 u70 70),(R (R Z7374 u16 16) u80 80),(R Z1991 u70 70),(R Z1991 u70 70)⟩,Z2999,(R (R Z4887 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5006 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1123,(R (R Z6912 u70 70) u116 116),Z1123,Z1123⟩,⟨Z2046,Z7405,Z2046,Z2046⟩,(R u124 Z3101 124)⟩,⟨⟨(R u65 Z237 65),(R (R (R Z5564 u62 62) u87 87) u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1321 26),(R Z6988 u70 70),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u107 Z2239 107),Z7501,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3501⟩,⟨⟨(R Z509 u90 90),(R Z6034 u70 70),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1581,Z7203,Z1581,Z1581⟩,⟨(R u49 Z2491 49),Z7636,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3868⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6758,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1789 43),(R (R (R Z7327 u16 16) u80 80) u116 116),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u120 Z2764 120),(R Z7758 u64 64),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z4572⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5220 u62 62) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1150,(R (R (R Z6929 u16 16) u70 70) u80 80),Z1150,Z1150⟩,⟨(R u120 Z2081 120),Z7424,(R u120 Z2081 120),(R u120 Z2081 120)⟩,Z3246⟩,⟨⟨Z328,(R (R Z5696 u62 62) u126 126),Z328,Z328⟩,⟨Z1388,(R Z7018 u70 70),Z1388,Z1388⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z7551 u64 64),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3578⟩,⟨⟨Z579,Z6218,Z579,Z579⟩,⟨(R (R Z1619 u87 87) u93 93),Z7236,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2519 113),(R Z7659 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R (R Z4042 u62 62) u126 126)⟩,⟨⟨(R Z988 u87 87),Z6781,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1870,(R (R Z7343 u16 16) u80 80),Z1870,Z1870⟩,⟨(R u120 Z2868 120),(R Z7786 u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩,(R (R Z4644 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5275 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1239 84),(R (R Z6945 u64 64) u70 70),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7444,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3322⟩,⟨⟨Z357,Z5754,Z357,Z357⟩,⟨Z1445,(R (R Z7059 u16 16) u80 80),Z1445,Z1445⟩,⟨(R u109 Z2323 109),Z7578,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3690⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z6420,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1655,(R Z7271 u64 64),Z1655,Z1655⟩,⟨(R u113 Z2558 113),Z7695,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z4196⟩,⟨⟨Z1046,(R Z6828 u64 64),Z1046,Z1046⟩,⟨Z1939,(R (R (R Z7361 u16 16) u64 64) u80 80),Z1939,Z1939⟩,⟨(R u49 Z2902 49),(R Z7833 u116 116),(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R (R Z4811 u62 62) u126 126)⟩⟩,⟨⟨⟨Z178,(R (R Z5501 u62 62) u126 126),Z178,Z178⟩,⟨(R Z1304 u90 90),(R Z6969 u70 70),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2221 43),(R Z7469 u116 116),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3432⟩,⟨⟨(R u1 Z414 1),(R (R Z5788 u62 62) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1490,(R (R Z7177 u16 16) u80 80),Z1490,Z1490⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7601,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3773⟩,⟨⟨(R Z748 u16 16),(R Z6650 u64 64),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1742,(R (R Z7304 u16 16) u80 80),Z1742,Z1742⟩,⟨(R u49 Z2688 49),Z7720,(R u49 Z2688 49),(R u49 Z2688 49)⟩,(R (R Z4378 u87 87) u93 93)⟩,⟨⟨Z1100,(R Z6874 u116 116),Z1100,Z1100⟩,⟨(R Z1995 u70 70),(R (R Z7379 u16 16) u80 80),(R Z1995 u70 70),(R Z1995 u70 70)⟩,(R u124 (R u107 Z3031 107) 124),(R (R Z4903 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4935 u62 62) u126 126),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1105,(R (R (R Z6885 u16 16) u70 70) u80 80),Z1105,Z1105⟩,⟨Z2020,(R (R Z7386 u16 16) u80 80),Z2020,Z2020⟩,(R u107 Z3042 107)⟩,⟨⟨Z185,(R Z5531 u87 87),Z185,Z185⟩,⟨(R u26 Z1310 26),(R Z6974 u70 70),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u107 Z2226 107),Z7476,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3462⟩,⟨⟨(R u65 Z449 65),(R (R Z5826 u62 62) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u78 Z1559 78),(R (R Z7184 u16 16) u80 80),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7613 u116 116),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3800⟩,⟨⟨(R Z772 u80 80),(R (R (R Z6715 u16 16) u70 70) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1769,(R (R Z7312 u16 16) u80 80),Z1769,Z1769⟩,⟨(R u113 Z2718 113),(R (R Z7726 u64 64) u116 116),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z4476⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5016,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1132,(R (R (R Z6918 u16 16) u70 70) u80 80),Z1132,Z1132⟩,⟨Z2053,Z7413,Z2053,Z2053⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z268 u14 14),(R (R (R Z5586 u62 62) u87 87) u126 126),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u26 Z1326 26),(R Z6997 u70 70),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2246 43),(R Z7511 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3521⟩,⟨⟨(R u107 Z542 107),(R Z6078 u70 70),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1586,Z7220,Z1586,Z1586⟩,⟨(R u113 Z2508 113),(R Z7642 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3883⟩,⟨⟨(R u84 Z922 84),(R (R Z6767 u16 16) u80 80),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u107 Z1827 107),(R (R Z7332 u16 16) u80 80),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2779,(R Z7768 u64 64),Z2779,Z2779⟩,Z4588⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5234 u87 87),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1158,(R Z6934 u70 70),Z1158,Z1158⟩,⟨Z2088,(R Z7429 u116 116),Z2088,Z2088⟩,Z3261⟩,⟨⟨Z341,(R (R (R Z5715 u62 62) u93 93) u126 126),Z341,Z341⟩,⟨Z1407,(R Z7025 u70 70),Z1407,Z1407⟩,⟨(R u45 Z2309 45),Z7564,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3614⟩,⟨⟨(R Z591 u16 16),(R (R Z6252 u16 16) u80 80),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1624 u87 87) u93 93),Z7246,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u49 Z2525 49),(R Z7672 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z4068 u87 87)⟩,⟨⟨(R u84 Z1023 84),(R Z6805 u64 64),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1886 u116 116),(R (R Z7349 u16 16) u80 80),(R Z1886 u116 116),(R Z1886 u116 116)⟩,⟨(R u120 Z2876 120),Z7797,(R u120 Z2876 120),(R u120 Z2876 120)⟩,Z4692⟩⟩,⟨⟨⟨Z159,(R (R Z5301 u62 62) u126 126),Z159,Z159⟩,⟨(R u84 Z1244 84),(R Z6957 u70 70),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2195,Z7453,Z2195,Z2195⟩,Z3357⟩,⟨⟨Z366,Z5763,Z366,Z366⟩,⟨(R u84 Z1456 84),Z7092,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2328 109),Z7585,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3721⟩,⟨⟨(R u78 Z703 78),Z6494,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1666,(R Z7292 u64 64),Z1666,Z1666⟩,⟨(R u113 Z2612 113),Z7703,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4216⟩,⟨⟨Z1078,(R Z6838 u64 64),Z1078,Z1078⟩,⟨Z1959,(R (R Z7366 u16 16) u80 80),Z1959,Z1959⟩,⟨(R u113 Z2937 113),(R Z7846 u116 116),(R u113 Z2937 113),(R u113 Z2937 113)⟩,(R (R (R Z4857 u62 62) u93 93) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4971 u87 87),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1109,(R Z6902 u70 70),Z1109,Z1109⟩,⟨Z2029,(R (R (R (R Z7391 u16 16) u64 64) u80 80) u116 116),Z2029,Z2029⟩,(R u124 Z3085 124)⟩,⟨⟨Z194,(R (R Z5537 u87 87) u93 93),Z194,Z194⟩,⟨(R u26 Z1314 26),(R Z6978 u70 70),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u107 Z2230 107),(R Z7485 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3488⟩,⟨⟨(R u26 Z475 26),(R (R Z5845 u62 62) u126 126),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1574,Z7191,Z1574,Z1574⟩,⟨(R Z2457 u16 16),(R Z7625 u116 116),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3816⟩,⟨⟨Z776,(R Z6727 u70 70),Z776,Z776⟩,⟨Z1775,(R (R Z7320 u16 16) u80 80),Z1775,Z1775⟩,⟨(R u113 Z2726 113),Z7733,(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R (R Z4508 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5029,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1142 u70 70),(R (R (R Z6922 u16 16) u70 70) u80 80),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z2062,Z7417,Z2062,Z2062⟩,Z3211⟩,⟨⟨(R Z272 u14 14),(R Z5662 u93 93),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1361,(R Z7003 u70 70),Z1361,Z1361⟩,⟨(R u107 Z2270 107),(R Z7521 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3546⟩,⟨⟨(R u107 Z551 107),(R (R Z6108 u16 16) u80 80),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1590,(R Z7226 u64 64),Z1590,Z1590⟩,⟨(R u113 Z2512 113),Z7649,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3984⟩,⟨⟨(R Z958 u20 20),(R (R Z6771 u16 16) u80 80),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1837,(R (R Z7336 u16 16) u80 80),Z1837,Z1837⟩,⟨(R Z2809 u56 56),(R Z7775 u64 64),(R Z2809 u56 56),(R Z2809 u56 56)⟩,Z4604⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5257,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1166,(R Z6938 u70 70),Z1166,Z1166⟩,⟨Z2097,(R Z7433 u64 64),Z2097,Z2097⟩,(R u124 Z3297 124)⟩,⟨⟨(R Z349 u87 87),(R (R (R Z5736 u62 62) u93 93) u126 126),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1411,(R (R Z7029 u70 70) u116 116),Z1411,Z1411⟩,⟨(R u109 Z2315 109),Z7569,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3620⟩,⟨⟨(R Z613 u80 80),(R (R Z6264 u16 16) u80 80),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1630,Z7255,Z1630,Z1630⟩,⟨(R u49 Z2531 49),(R Z7680 u116 116),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z4092⟩,⟨⟨(R u84 Z1032 84),Z6812,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u45 Z1892 45),(R (R Z7354 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2886 120),(R Z7817 u64 64),(R u120 Z2886 120),(R u120 Z2886 120)⟩,(R (R Z4730 u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z5452 u62 62) u126 126),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1254,(R Z6961 u70 70),Z1254,Z1254⟩,⟨Z2202,(R Z7460 u64 64),Z2202,Z2202⟩,Z3375⟩,⟨⟨(R Z378 u16 16),Z5769,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1467,Z7125,Z1467,Z1467⟩,⟨(R u45 Z2334 45),(R Z7592 u116 116),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3760⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z6554,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R Z1677 u80 80),(R (R Z7297 u16 16) u80 80),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R Z2626 u116 116),Z7710,(R Z2626 u116 116),(R Z2626 u116 116)⟩,(R (R Z4246 u62 62) u126 126)⟩,⟨⟨(R Z1093 u93 93),(R Z6851 u116 116),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1980,(R (R Z7371 u16 16) u80 80),Z1980,Z1980⟩,⟨(R u124 Z2975 124),(R Z7851 u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩,(R (R Z4866 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5002 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1113,(R Z6907 u70 70),Z1113,Z1113⟩,⟨Z2041,(R (R (R Z7397 u16 16) u64 64) u80 80),Z2041,Z2041⟩,(R u124 Z3097 124)⟩,⟨⟨(R u65 Z231 65),(R Z5546 u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u26 Z1318 26),(R Z6985 u70 70),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u107 Z2235 107),Z7490,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3496⟩,⟨⟨(R u78 Z498 78),(R (R Z5868 u62 62) u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1578,Z7195,Z1578,Z1578⟩,⟨(R Z2483 u80 80),Z7633,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3854⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6739,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1781,(R (R Z7324 u16 16) u80 80),Z1781,Z1781⟩,⟨(R Z2759 u62 62),(R Z7753 u64 64),(R Z2759 u62 62),(R Z2759 u62 62)⟩,Z4556⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5045 u62 62) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1146 u70 70),(R (R (R Z6926 u16 16) u70 70) u80 80),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2076,Z7421,Z2076,Z2076⟩,(R Z3236 u64 64)⟩,⟨⟨Z309,(R (R Z5678 u62 62) u126 126),Z309,Z309⟩,⟨Z1382,(R (R Z7011 u70 70) u116 116),Z1382,Z1382⟩,⟨(R u107 Z2275 107),(R Z7534 u116 116),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3569⟩,⟨⟨(R u107 Z558 107),Z6206,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1605,Z7231,Z1605,Z1605⟩,⟨(R u113 Z2516 113),Z7654,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z4016⟩,⟨⟨(R u84 Z971 84),(R (R Z6775 u16 16) u80 80),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1856,(R (R Z7340 u16 16) u80 80),Z1856,Z1856⟩,⟨(R u120 Z2819 120),(R Z7781 u64 64),(R u120 Z2819 120),(R u120 Z2819 120)⟩,Z4624⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5266 u62 62) u93 93) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z6942 u70 70),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7441,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u124 Z3309 124)⟩,⟨⟨Z353,(R Z5746 u93 93),Z353,Z353⟩,⟨(R u26 Z1416 26),Z7049,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u109 Z2320 109),Z7574,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3649⟩,⟨⟨(R Z617 u80 80),Z6320,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z7264 u64 64),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2555 113),(R Z7687 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R (R Z4116 u62 62) u126 126)⟩,⟨⟨(R (R u84 Z1041 84) u116 116),Z6820,(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨(R u109 Z1930 109),(R (R Z7358 u16 16) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 (R Z2891 u116 116) 120),(R (R Z7826 u64 64) u116 116),(R u120 (R Z2891 u116 116) 120),(R u120 (R Z2891 u116 116) 120)⟩,(R (R Z4749 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z5486 u62 62) u126 126),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1270,(R Z6965 u70 70),Z1270,Z1270⟩,⟨(R u43 Z2212 43),Z7466,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3395⟩,⟨⟨(R Z402 u70 70),Z5778,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1487,(R (R Z7173 u16 16) u80 80),Z1487,Z1487⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7598,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3764⟩,⟨⟨Z724,Z6630,Z724,Z724⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7301 u16 16) u80 80),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z7714,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,(R (R Z4364 u62 62) u126 126)⟩,⟨⟨Z1097,(R Z6868 u64 64),Z1097,Z1097⟩,⟨(R Z1992 u70 70),(R (R Z7375 u16 16) u80 80),(R Z1992 u70 70),(R Z1992 u70 70)⟩,(R u43 Z3015 43),(R (R Z4892 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5010 u62 62) u93 93) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1125,(R Z6913 u70 70),Z1125,Z1125⟩,⟨Z2048,Z7408,Z2048,Z2048⟩,(R u124 (R Z3102 u116 116) 124)⟩,⟨⟨(R u65 Z239 65),(R (R (R Z5570 u62 62) u87 87) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1322 26),(R Z6989 u70 70),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u107 Z2240 107),Z7504,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3505⟩,⟨⟨Z512,(R Z6058 u70 70),Z512,Z512⟩,⟨Z1582,Z7215,Z1582,Z1582⟩,⟨(R u49 Z2495 49),(R Z7638 u116 116),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3875⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6760,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1807,(R (R Z7328 u16 16) u80 80),Z1807,Z1807⟩,⟨Z2770,(R Z7760 u116 116),Z2770,Z2770⟩,(R (R Z4581 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5223 u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1151,(R (R (R Z6930 u16 16) u70 70) u80 80),Z1151,Z1151⟩,⟨Z2082,Z7425,Z2082,Z2082⟩,Z3252⟩,⟨⟨Z330,(R (R Z5700 u62 62) u126 126),Z330,Z330⟩,⟨Z1391,(R Z7019 u70 70),Z1391,Z1391⟩,⟨(R u45 Z2299 45),(R Z7556 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3589⟩,⟨⟨(R Z586 u16 16),(R (R Z6236 u16 16) u80 80),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1620 u87 87) u93 93),(R Z7237 u64 64),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2521 113),(R Z7662 u116 116),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R (R Z4044 u62 62) u126 126)⟩,⟨⟨(R u84 Z1016 84),Z6786,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1876,(R (R Z7344 u16 16) u80 80),Z1876,Z1876⟩,⟨(R u120 Z2869 120),(R Z7788 u116 116),(R u120 Z2869 120),(R u120 Z2869 120)⟩,Z4648⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5276,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u120 (R u84 Z1240 84) 120),(R Z6947 u70 70),(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨Z2155,Z7445,Z2155,Z2155⟩,Z3325⟩,⟨⟨Z359,Z5755,Z359,Z359⟩,⟨(R u124 Z1446 124),(R (R Z7060 u16 16) u80 80),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2324 109),Z7579,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3707⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z6454,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1656,Z7274,Z1656,Z1656⟩,⟨Z2575,(R Z7696 u64 64),Z2575,Z2575⟩,(R Z4200 u87 87)⟩,⟨⟨Z1063,Z6832,Z1063,Z1063⟩,⟨Z1943,(R (R Z7362 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u113 Z2921 113),(R Z7835 u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4816 u87 87)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z5508 u62 62) u126 126),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R Z1305 u90 90) u93 93),(R (R Z6970 u64 64) u70 70),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u43 Z2222 43),Z7471,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3433⟩,⟨⟨Z429,(R (R Z5805 u62 62) u126 126),Z429,Z429⟩,⟨Z1519,(R (R Z7178 u16 16) u80 80),Z1519,Z1519⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7604 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3793⟩,⟨⟨(R Z749 u16 16),Z6658,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1754,(R (R Z7305 u16 16) u80 80),Z1754,Z1754⟩,⟨(R u49 Z2694 49),(R Z7722 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,(R Z4384 u87 87)⟩,⟨⟨Z1101,(R (R Z6877 u64 64) u116 116),Z1101,Z1101⟩,⟨Z1996,(R (R (R Z7382 u16 16) u64 64) u80 80),Z1996,Z1996⟩,(R u124 (R u107 Z3033 107) 124),Z4927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4964 u62 62) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1106,(R Z6890 u70 70),Z1106,Z1106⟩,⟨Z2021,(R (R (R Z7387 u16 16) u64 64) u80 80),Z2021,Z2021⟩,(R u107 Z3044 107)⟩,⟨⟨(R u84 Z186 84),(R (R Z5532 u87 87) u93 93),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u26 Z1311 26),(R Z6975 u70 70),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u107 Z2227 107),(R Z7478 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3464⟩,⟨⟨Z455,(R (R Z5830 u62 62) u126 126),Z455,Z455⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R Z7185 u16 16) u80 80),(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7614,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3810⟩,⟨⟨(R Z773 u80 80),(R Z6719 u70 70),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1771,(R (R Z7314 u16 16) u80 80),Z1771,Z1771⟩,⟨(R u113 Z2719 113),(R Z7729 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4480⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5019 u62 62) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1134,(R (R (R Z6919 u16 16) u70 70) u80 80),Z1134,Z1134⟩,⟨Z2054,Z7414,Z2054,Z2054⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z269 u14 14),(R Z5653 u93 93),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u26 Z1327 26),(R Z6999 u70 70),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2247 43),Z7513,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3524⟩,⟨⟨(R u107 Z545 107),(R Z6086 u70 70),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1587,(R Z7222 u116 116),Z1587,Z1587⟩,⟨(R u113 Z2509 113),Z7643,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3884⟩,⟨⟨(R Z934 u90 90),(R (R Z6768 u16 16) u80 80),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u107 Z1828 107),(R (R Z7333 u16 16) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2785 u126 126),Z7770,(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z4592⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5247 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1159,(R Z6935 u70 70),Z1159,Z1159⟩,⟨(R u120 Z2091 120),Z7430,(R u120 Z2091 120),(R u120 Z2091 120)⟩,Z3262⟩,⟨⟨Z344,(R Z5716 u93 93),Z344,Z344⟩,⟨Z1408,(R (R Z7026 u64 64) u70 70),Z1408,Z1408⟩,⟨(R u45 Z2310 45),(R Z7566 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3616⟩,⟨⟨Z593,(R (R Z6256 u16 16) u80 80),Z593,Z593⟩,⟨Z1625,(R Z7247 u64 64),Z1625,Z1625⟩,⟨(R u49 Z2526 49),Z7674,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z4076⟩,⟨⟨(R u84 Z1026 84),Z6807,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1887 u116 116),(R (R Z7351 u16 16) u80 80),(R Z1887 u116 116),(R Z1887 u116 116)⟩,⟨(R u120 Z2880 120),Z7800,(R u120 Z2880 120),(R u120 Z2880 120)⟩,(R (R Z4702 u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5305 u62 62) u126 126),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u120 (R u84 Z1245 84) 120),(R (R Z6958 u64 64) u70 70),(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,⟨Z2196,Z7455,Z2196,Z2196⟩,Z3359⟩,⟨⟨Z369,(R (R Z5766 u62 62) u126 126),Z369,Z369⟩,⟨(R u124 (R u84 Z1457 84) 124),Z7104,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨Z2329,Z7586,Z2329,Z2329⟩,Z3756⟩,⟨⟨(R u78 Z716 78),Z6506,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1669,(R (R Z7294 u16 16) u80 80),Z1669,Z1669⟩,⟨(R u113 Z2613 113),(R Z7704 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4220⟩,⟨⟨(R (R Z1089 u87 87) u93 93),(R Z6847 u64 64),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1960,(R (R Z7368 u16 16) u80 80),Z1960,Z1960⟩,⟨Z2942,(R (R Z7847 u64 64) u116 116),Z2942,Z2942⟩,(R Z4858 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4974 u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1110,(R Z6904 u70 70),Z1110,Z1110⟩,⟨Z2032,(R (R Z7393 u16 16) u80 80),Z2032,Z2032⟩,(R u124 Z3090 124)⟩,⟨⟨(R u1 Z195 1),(R (R (R (R Z5540 u62 62) u87 87) u93 93) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 Z1315 26),(R Z6980 u70 70),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2232 107),Z7486,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3489⟩,⟨⟨(R u78 Z486 78),(R (R Z5852 u62 62) u126 126),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1575,Z7192,Z1575,Z1575⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7626 u64 64) u116 116),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3817⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6729 u70 70),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1778,(R (R Z7321 u16 16) u80 80),Z1778,Z1778⟩,⟨Z2734,(R Z7740 u64 64),Z2734,Z2734⟩,Z4512⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5034 u62 62) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1143,(R (R (R Z6923 u16 16) u70 70) u80 80),Z1143,Z1143⟩,⟨Z2064,(R Z7418 u116 116),Z2064,Z2064⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z273 u14 14),Z5666,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1362,(R (R Z7004 u70 70) u116 116),Z1362,Z1362⟩,⟨(R u124 (R u107 Z2271 107) 124),Z7522,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3547⟩,⟨⟨(R u107 Z554 107),Z6140,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1591,Z7227,Z1591,Z1591⟩,⟨(R u113 Z2513 113),Z7650,(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3996 u87 87)⟩,⟨⟨(R Z959 u20 20),(R (R Z6772 u16 16) u80 80),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1849,(R (R Z7337 u16 16) u80 80),Z1849,Z1849⟩,⟨(R u120 Z2815 120),Z7776,(R u120 Z2815 120),(R u120 Z2815 120)⟩,(R (R Z4614 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5258 u93 93),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1201,(R Z6939 u70 70),Z1201,Z1201⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7434,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u120 Z3299 120)⟩,⟨⟨(R Z350 u87 87),(R (R (R Z5741 u62 62) u93 93) u126 126),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1412,(R (R (R Z7030 u64 64) u70 70) u116 116),Z1412,Z1412⟩,⟨(R u109 Z2316 109),Z7571,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3633⟩,⟨⟨(R Z614 u80 80),(R (R (R Z6292 u16 16) u64 64) u80 80),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1636,(R Z7256 u64 64),Z1636,Z1636⟩,⟨(R u49 Z2532 49),(R (R Z7681 u64 64) u116 116),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z4100⟩,⟨⟨(R (R u84 Z1037 84) u116 116),(R Z6813 u116 116),(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨(R u109 Z1918 109),(R (R Z7355 u16 16) u80 80),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 (R Z2887 u116 116) 120),Z7819,(R u120 (R Z2887 u116 116) 120),(R u120 (R Z2887 u116 116) 120)⟩,(R (R Z4732 u62 62) u126 126)⟩⟩,⟨⟨⟨Z172,(R (R (R Z5462 u62 62) u93 93) u126 126),Z172,Z172⟩,⟨(R u26 Z1255 26),(R Z6962 u70 70),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2203,Z7461,Z2203,Z2203⟩,Z3378⟩,⟨⟨(R Z379 u16 16),(R (R Z5772 u62 62) u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1468,Z7134,Z1468,Z1468⟩,⟨(R u109 Z2357 109),Z7593,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3761⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),Z6562,(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7298 u16 16) u80 80),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z7711 u64 64),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,(R (R Z4248 u62 62) u126 126)⟩,⟨⟨(R (R Z1094 u87 87) u93 93),Z6853,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1981,(R (R (R Z7372 u16 16) u80 80) u116 116),Z1981,Z1981⟩,(R u124 Z2986 124),Z4867⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5003 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1114,(R Z6910 u70 70),Z1114,Z1114⟩,⟨Z2043,Z7398,Z2043,Z2043⟩,(R u124 (R Z3099 u116 116) 124)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5549 u62 62) u87 87) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1319 26),(R Z6986 u70 70),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u107 Z2236 107),Z7499,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3498⟩,⟨⟨Z500,Z5964,Z500,Z500⟩,⟨Z1579,Z7200,Z1579,Z1579⟩,⟨(R Z2484 u80 80),Z7634,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3861⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6751,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1782,(R (R Z7325 u16 16) u80 80),Z1782,Z1782⟩,⟨(R (R Z2760 u56 56) u62 62),(R Z7754 u116 116),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩,Z4560⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5049 u62 62) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1147 u70 70),(R (R (R (R Z6927 u16 16) u70 70) u80 80) u116 116),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u120 Z2078 120),(R Z7422 u64 64),(R u120 Z2078 120),(R u120 Z2078 120)⟩,Z3237⟩,⟨⟨Z310,(R (R Z5685 u62 62) u126 126),Z310,Z310⟩,⟨Z1383,(R Z7013 u70 70),Z1383,Z1383⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z7538 u64 64),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3572⟩,⟨⟨Z559,Z6208,Z559,Z559⟩,⟨Z1608,(R Z7233 u116 116),Z1608,Z1608⟩,⟨(R u113 Z2517 113),(R Z7655 u116 116),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z4020⟩,⟨⟨(R u84 Z972 84),(R (R Z6776 u16 16) u80 80),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1864,(R (R Z7341 u16 16) u80 80),Z1864,Z1864⟩,⟨(R u120 Z2821 120),(R Z7782 u116 116),(R u120 Z2821 120),(R u120 Z2821 120)⟩,Z4632⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5267 u93 93),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1224 u20 20) u56 56),(R Z6943 u70 70),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7442,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3317⟩,⟨⟨Z354,(R (R (R Z5752 u62 62) u93 93) u126 126),Z354,Z354⟩,⟨Z1419,(R (R Z7056 u16 16) u80 80),Z1419,Z1419⟩,⟨(R u109 Z2321 109),Z7576,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3680⟩,⟨⟨Z618,Z6342,Z618,Z618⟩,⟨Z1652,Z7266,Z1652,Z1652⟩,⟨(R u113 Z2556 113),Z7688,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z4118⟩,⟨⟨Z1044,Z6823,Z1044,Z1044⟩,⟨(R u109 Z1931 109),(R (R Z7359 u16 16) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 (R Z2892 u116 116) 120),(R Z7829 u64 64),(R u120 (R Z2892 u116 116) 120),(R u120 (R Z2892 u116 116) 120)⟩,Z4774⟩⟩,⟨⟨⟨Z176,(R (R Z5492 u62 62) u126 126),Z176,Z176⟩,⟨(R (R Z1301 u90 90) u93 93),(R (R Z6966 u70 70) u116 116),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u43 Z2213 43),(R Z7467 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3399⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R (R Z5781 u62 62) u126 126),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨Z1488,(R (R Z7175 u16 16) u80 80),Z1488,Z1488⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7599,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3765⟩,⟨⟨(R Z746 u16 16),Z6638,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z7302 u16 16) u80 80) u116 116),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z7717 u64 64),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,(R Z4374 u87 87)⟩,⟨⟨Z1098,Z6870,Z1098,Z1098⟩,⟨(R Z1993 u70 70),(R (R (R Z7376 u16 16) u64 64) u80 80),(R Z1993 u70 70),(R Z1993 u70 70)⟩,(R u43 Z3018 43),(R (R Z4896 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5013,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1126,(R Z6915 u70 70),Z1126,Z1126⟩,⟨Z2049,(R Z7410 u64 64),Z2049,Z2049⟩,(R u124 (R Z3103 u116 116) 124)⟩,⟨⟨(R Z244 u70 70),(R (R (R Z5575 u62 62) u87 87) u126 126),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u26 Z1323 26),(R Z6990 u70 70),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u107 Z2241 107),Z7508,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3506⟩,⟨⟨(R u43 Z519 43),(R Z6062 u70 70),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1583,Z7216,Z1583,Z1583⟩,⟨(R u49 Z2505 49),Z7639,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3880⟩,⟨⟨Z883,(R Z6763 u64 64),Z883,Z883⟩,⟨(R u107 Z1815 107),(R (R Z7329 u16 16) u80 80),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u120 Z2772 120),(R (R Z7762 u64 64) u116 116),(R u120 Z2772 120),(R u120 Z2772 120)⟩,(R (R Z4582 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5224 u87 87) u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1152,(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),Z1152,Z1152⟩,⟨(R u120 Z2083 120),Z7426,(R u120 Z2083 120),(R u120 Z2083 120)⟩,Z3255⟩,⟨⟨Z331,(R (R Z5707 u62 62) u126 126),Z331,Z331⟩,⟨Z1397,(R Z7020 u70 70),Z1397,Z1397⟩,⟨(R u45 Z2300 45),(R Z7559 u116 116),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3591⟩,⟨⟨(R Z587 u16 16),(R (R Z6242 u16 16) u80 80),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1621 u93 93),Z7238,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨Z2522,Z7665,Z2522,Z2522⟩,Z4048⟩,⟨⟨(R u84 Z1017 84),(R Z6788 u116 116),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1878,(R (R Z7345 u16 16) u80 80),Z1878,Z1878⟩,⟨(R u120 Z2870 120),(R (R Z7790 u64 64) u116 116),(R u120 Z2870 120),(R u120 Z2870 120)⟩,(R (R Z4668 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5283 u62 62) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1241,(R Z6948 u70 70),Z1241,Z1241⟩,⟨Z2176,Z7450,Z2176,Z2176⟩,Z3328⟩,⟨⟨Z360,Z5756,Z360,Z360⟩,⟨(R u84 Z1447 84),(R (R Z7062 u16 16) u80 80),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2325 109),Z7581,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3708⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z6464,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1658,(R Z7283 u116 116),Z1658,Z1658⟩,⟨(R u49 Z2576 49),Z7697,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z4206⟩,⟨⟨Z1064,(R Z6834 u116 116),Z1064,Z1064⟩,⟨Z1949,(R (R Z7363 u16 16) u80 80),Z1949,Z1949⟩,⟨(R u113 Z2924 113),(R (R Z7836 u64 64) u116 116),(R u113 Z2924 113),(R u113 Z2924 113)⟩,(R (R (R Z4824 u62 62) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z5521 u87 87) u93 93),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1306 u93 93),(R Z6971 u70 70),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2223 43),(R Z7473 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3434⟩,⟨⟨(R u65 Z434 65),(R (R Z5809 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1520 26),(R (R Z7180 u16 16) u80 80),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7608,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3794⟩,⟨⟨Z750,Z6694,Z750,Z750⟩,⟨Z1755,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1755,Z1755⟩,⟨(R u113 Z2708 113),(R Z7723 u116 116),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4404 u87 87)⟩,⟨⟨Z1102,(R Z6880 u64 64),Z1102,Z1102⟩,⟨Z2002,(R (R (R Z7383 u16 16) u80 80) u116 116),Z2002,Z2002⟩,(R u124 (R u107 Z3035 107) 124),Z4928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4967 u87 87),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1107,(R Z6892 u70 70),Z1107,Z1107⟩,⟨Z2022,(R (R (R Z7388 u16 16) u80 80) u116 116),Z2022,Z2022⟩,(R u107 Z3045 107)⟩,⟨⟨(R u84 Z187 84),(R (R Z5534 u87 87) u93 93),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u26 Z1312 26),(R Z6976 u70 70),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u107 Z2228 107),(R Z7480 u116 116),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3465⟩,⟨⟨Z459,(R (R Z5837 u62 62) u126 126),Z459,Z459⟩,⟨Z1572,(R (R Z7186 u16 16) u80 80),Z1572,Z1572⟩,⟨Z2435,(R Z7617 u64 64),Z2435,Z2435⟩,Z3811⟩,⟨⟨(R Z774 u80 80),(R Z6720 u70 70),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1772,(R (R Z7316 u16 16) u80 80),Z1772,Z1772⟩,⟨(R u113 Z2720 113),(R Z7731 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4496⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5020,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1136,(R (R (R Z6920 u16 16) u70 70) u80 80),Z1136,Z1136⟩,⟨Z2058,Z7415,Z2058,Z2058⟩,(R u109 Z3145 109)⟩,⟨⟨Z270,(R Z5654 u93 93),Z270,Z270⟩,⟨(R u26 Z1330 26),(R (R Z7000 u64 64) u70 70),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u43 Z2249 43),(R Z7517 u116 116),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3525⟩,⟨⟨(R u107 Z547 107),(R Z6094 u70 70),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1588,Z7223,Z1588,Z1588⟩,⟨(R u113 Z2510 113),(R Z7647 u116 116),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3885⟩,⟨⟨Z936,(R (R Z6769 u16 16) u80 80),Z936,Z936⟩,⟨(R u107 Z1830 107),(R (R Z7334 u16 16) u80 80),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2787,Z7772,Z2787,Z2787⟩,Z4596⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5248,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1160,(R Z6936 u70 70),Z1160,Z1160⟩,⟨(R u120 Z2094 120),Z7431,(R u120 Z2094 120),(R u120 Z2094 120)⟩,(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨(R Z347 u87 87),(R (R (R Z5723 u62 62) u93 93) u126 126),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1409,(R (R Z7027 u70 70) u116 116),Z1409,Z1409⟩,⟨(R u45 Z2311 45),Z7567,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3618⟩,⟨⟨Z605,(R (R Z6258 u16 16) u80 80),Z605,Z605⟩,⟨Z1626,Z7248,Z1626,Z1626⟩,⟨(R u49 Z2528 49),(R Z7677 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z4084⟩,⟨⟨(R u84 Z1027 84),Z6809,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1888 u116 116),(R (R (R Z7352 u16 16) u64 64) u80 80),(R Z1888 u116 116),(R Z1888 u116 116)⟩,⟨(R u120 Z2881 120),Z7806,(R u120 Z2881 120),(R u120 Z2881 120)⟩,(R (R Z4704 u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5312 u62 62) u126 126),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u120 (R u84 Z1246 84) 120),(R Z6959 u70 70),(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,⟨Z2197,Z7457,Z2197,Z2197⟩,Z3372⟩,⟨⟨Z372,Z5767,Z372,Z372⟩,⟨(R u124 Z1458 124),Z7115,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2330 45),(R Z7587 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3758⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z6518,(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨(R Z1672 u80 80),(R (R Z7295 u16 16) u80 80),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u113 Z2614 113),Z7706,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4224⟩,⟨⟨(R (R Z1090 u87 87) u93 93),Z6849,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1962,(R (R (R Z7369 u16 16) u64 64) u80 80),Z1962,Z1962⟩,⟨Z2946,(R (R Z7848 u64 64) u116 116),Z2946,Z2946⟩,Z4859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4977 u62 62) u87 87) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1111,(R Z6905 u70 70),Z1111,Z1111⟩,⟨Z2035,(R (R (R Z7394 u16 16) u64 64) u80 80),Z2035,Z2035⟩,(R u124 Z3091 124)⟩,⟨⟨(R u1 Z200 1),(R (R Z5541 u87 87) u93 93),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1316 26),(R (R Z6981 u64 64) u70 70),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2233 107),(R Z7487 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3491⟩,⟨⟨(R u78 Z492 78),(R (R Z5855 u62 62) u126 126),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1576,Z7193,Z1576,Z1576⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7629 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3825⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6730 u64 64) u70 70),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1779,(R (R Z7322 u16 16) u80 80),Z1779,Z1779⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z7747 u64 64),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩,(R (R (R Z4546 u62 62) u93 93) u126 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5035,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1144 u70 70),(R (R (R Z6924 u16 16) u70 70) u80 80),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z2067,Z7419,Z2067,Z2067⟩,(R Z3234 u64 64)⟩,⟨⟨Z300,(R (R Z5670 u62 62) u126 126),Z300,Z300⟩,⟨Z1371,(R Z7005 u70 70),Z1371,Z1371⟩,⟨(R u107 Z2272 107),(R Z7530 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3551⟩,⟨⟨(R u107 Z556 107),Z6186,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1592,Z7228,Z1592,Z1592⟩,⟨(R u113 Z2514 113),(R Z7651 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z4004⟩,⟨⟨(R Z960 u20 20),(R (R Z6773 u16 16) u80 80),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1850,(R (R (R Z7338 u16 16) u80 80) u116 116),Z1850,Z1850⟩,⟨(R u120 Z2816 120),(R Z7777 u116 116),(R u120 Z2816 120),(R u120 Z2816 120)⟩,(R (R Z4616 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5260 u93 93),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1209,(R Z6940 u70 70),Z1209,Z1209⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7435,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨(R Z351 u87 87),(R Z5742 u93 93),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1413,(R (R Z7033 u64 64) u70 70),Z1413,Z1413⟩,⟨(R u109 Z2317 109),Z7572,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3635⟩,⟨⟨Z615,Z6306,Z615,Z615⟩,⟨(R (R Z1648 u16 16) u64 64),Z7257,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),(R Z7684 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z4104⟩,⟨⟨(R (R u84 Z1038 84) u116 116),(R Z6817 u64 64),(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨(R u109 Z1924 109),(R (R Z7356 u16 16) u80 80),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 (R Z2888 u116 116) 120),(R Z7822 u64 64),(R u120 (R Z2888 u116 116) 120),(R u120 (R Z2888 u116 116) 120)⟩,(R Z4737 u87 87)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z5471 u62 62) u126 126),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u26 Z1258 26),(R Z6963 u70 70),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2204,Z7462,Z2204,Z2204⟩,Z3380⟩,⟨⟨Z386,Z5773,Z386,Z386⟩,⟨Z1471,Z7149,Z1471,Z1471⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7595,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3762⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R Z6612 u116 116),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z7299 u16 16) u80 80),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2651 u20 20) u56 56),Z7712,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z4252⟩,⟨⟨Z1095,(R Z6855 u64 64),Z1095,Z1095⟩,⟨Z1990,(R (R Z7373 u16 16) u80 80),Z1990,Z1990⟩,(R (R Z2997 u90 90) u126 126),(R (R Z4881 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5004 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1115,(R Z6911 u70 70),Z1115,Z1115⟩,⟨Z2044,Z7399,Z2044,Z2044⟩,(R u124 (R Z3100 u116 116) 124)⟩,⟨⟨(R u65 Z233 65),(R Z5550 u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1320 26),(R (R Z6987 u70 70) u116 116),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u107 Z2238 107),(R Z7500 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3500⟩,⟨⟨(R u78 Z503 78),Z5988,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1580,(R Z7201 u64 64),Z1580,Z1580⟩,⟨(R u49 Z2490 49),Z7635,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3866⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6752,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1784,(R (R Z7326 u16 16) u80 80),Z1784,Z1784⟩,⟨(R u120 Z2763 120),Z7756,(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z4568⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5056 u62 62) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1149,(R (R (R Z6928 u16 16) u70 70) u80 80),Z1149,Z1149⟩,⟨Z2079,Z7423,Z2079,Z2079⟩,Z3241⟩,⟨⟨Z320,(R (R Z5691 u62 62) u126 126),Z320,Z320⟩,⟨Z1387,(R (R Z7017 u70 70) u116 116),Z1387,Z1387⟩,⟨(R u107 Z2277 107),(R Z7547 u116 116),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3575⟩,⟨⟨Z565,(R Z6216 u116 116),Z565,Z565⟩,⟨Z1617,Z7234,Z1617,Z1617⟩,⟨(R u113 Z2518 113),Z7656,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z4032⟩,⟨⟨Z982,(R (R (R Z6778 u16 16) u64 64) u80 80),Z982,Z982⟩,⟨Z1867,(R (R (R Z7342 u16 16) u64 64) u80 80),Z1867,Z1867⟩,⟨(R Z2839 u87 87),Z7783,(R Z2839 u87 87),(R Z2839 u87 87)⟩,(R (R Z4642 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5270,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1227 u20 20) u56 56),(R Z6944 u70 70),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7443 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3319⟩,⟨⟨Z356,Z5753,Z356,Z356⟩,⟨(R u26 Z1425 26),(R (R Z7057 u16 16) u80 80),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u109 Z2322 109),(R Z7577 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3684⟩,⟨⟨(R u45 Z634 45),Z6372,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1653,Z7270,Z1653,Z1653⟩,⟨(R u113 Z2557 113),Z7689,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4120⟩,⟨⟨Z1045,Z6825,Z1045,Z1045⟩,⟨(R u109 Z1936 109),(R (R Z7360 u16 16) u80 80),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2893,(R Z7831 u64 64),Z2893,Z2893⟩,(R (R Z4782 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z5497 u62 62) u126 126),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R Z1302 u90 90) u93 93),(R Z6967 u70 70),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u43 Z2214 43),Z7468,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3401⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z5782,(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1489,(R (R Z7176 u16 16) u80 80),Z1489,Z1489⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7600 u116 116),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3767⟩,⟨⟨(R Z747 u16 16),Z6646,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1731,(R (R Z7303 u16 16) u80 80),Z1731,Z1731⟩,⟨(R u49 Z2682 49),(R Z7718 u116 116),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z4376 u87 87)⟩,⟨⟨Z1099,(R Z6873 u64 64),Z1099,Z1099⟩,⟨(R Z1994 u70 70),(R (R Z7377 u16 16) u80 80),(R Z1994 u70 70),(R Z1994 u70 70)⟩,(R u124 (R u107 Z3028 107) 124),Z4897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5014,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1128,(R (R Z6916 u64 64) u70 70),Z1128,Z1128⟩,⟨Z2050,Z7411,Z2050,Z2050⟩,(R u124 (R Z3104 u116 116) 124)⟩,⟨⟨Z251,(R (R (R Z5579 u62 62) u87 87) u126 126),Z251,Z251⟩,⟨(R u26 Z1324 26),(R (R Z6991 u64 64) u70 70),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2243 43),Z7509,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3517⟩,⟨⟨(R u43 Z522 43),(R Z6072 u70 70),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1584,Z7217,Z1584,Z1584⟩,⟨(R u113 Z2506 113),Z7640,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3881⟩,⟨⟨(R Z906 u20 20),(R (R Z6765 u16 16) u80 80),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u107 Z1818 107),(R (R Z7330 u16 16) u80 80),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u120 Z2773 120),(R Z7765 u64 64),(R u120 Z2773 120),(R u120 Z2773 120)⟩,(R (R Z4583 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5225 u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1154,(R Z6932 u70 70),Z1154,Z1154⟩,⟨(R u120 Z2085 120),Z7427,(R u120 Z2085 120),(R u120 Z2085 120)⟩,Z3258⟩,⟨⟨Z333,(R Z5711 u93 93),Z333,Z333⟩,⟨Z1403,(R (R Z7021 u64 64) u70 70),Z1403,Z1403⟩,⟨(R u45 Z2301 45),(R (R Z7560 u64 64) u116 116),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3595⟩,⟨⟨(R Z588 u16 16),(R (R Z6246 u16 16) u80 80),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1622 u87 87) u93 93),Z7239,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u49 Z2523 49),(R Z7666 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z4056⟩,⟨⟨(R u84 Z1018 84),(R Z6792 u64 64),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1884 u116 116),(R (R Z7346 u16 16) u80 80),(R Z1884 u116 116),(R Z1884 u116 116)⟩,⟨(R u120 Z2874 120),(R Z7793 u64 64),(R u120 Z2874 120),(R u120 Z2874 120)⟩,(R (R Z4686 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5290 u62 62) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u120 Z1242 120),(R Z6952 u70 70),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2177,Z7451,Z2177,Z2177⟩,Z3351⟩,⟨⟨Z363,(R (R Z5759 u62 62) u126 126),Z363,Z363⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R Z7065 u16 16) u80 80),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2326 109),(R Z7583 u116 116),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3713⟩,⟨⟨(R u109 Z657 109),Z6484,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1660,(R (R Z7286 u64 64) u116 116),Z1660,Z1660⟩,⟨(R u49 Z2579 49),Z7701,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z4208⟩,⟨⟨Z1065,Z6835,Z1065,Z1065⟩,⟨Z1955,(R (R Z7364 u16 16) u80 80),Z1955,Z1955⟩,⟨(R u113 Z2928 113),(R Z7839 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R (R Z4847 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5522 u87 87),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u26 Z1308 26),(R Z6972 u70 70),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u43 Z2224 43),(R Z7474 u116 116),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3437⟩,⟨⟨(R u65 Z440 65),(R (R Z5816 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1524 26),(R (R Z7182 u16 16) u80 80),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7610,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3795⟩,⟨⟨Z764,(R Z6698 u64 64),Z764,Z764⟩,⟨Z1756,(R (R Z7307 u16 16) u80 80),Z1756,Z1756⟩,⟨(R u113 Z2713 113),(R Z7724 u116 116),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R (R (R Z4416 u62 62) u87 87) u126 126)⟩,⟨⟨Z1103,(R Z6882 u64 64),Z1103,Z1103⟩,⟨Z2017,(R (R Z7384 u16 16) u80 80),Z2017,Z2017⟩,(R u107 Z3037 107),Z4929⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21156 ok21156)
