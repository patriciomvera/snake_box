import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s23143 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 954846689523761176) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 25841409253391) (lf 1008908577555300398) (lf 25841409253391) (lf 25841409253391)) (node (lf 1108004269683425430) (lf 1098981672567603260) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3522833)) (node (node (lf 9463480452) (lf 12482723868) (lf 9463480452) (lf 9463480452)) (node (lf 34638710399027) (lf 7379535399074901999670) (lf 34638710399027) (lf 34638710399027)) (node (lf 1925315) (lf 846766900637040676) (lf 1925315) (lf 1925315)) (lf 3424597)) (node (node (lf 972865490711134344) (lf 819741998700740638) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 106115624304800) (lf 950362887279837232) (lf 106115624304800) (lf 106115624304800)) (node (lf 7315742763) (lf 765703199876530214) (lf 7315742763) (lf 7315742763)) (lf 109964249595932)) (node (node (lf 31338833174565) (lf 131948911902764) (lf 31338833174565) (lf 31338833174565)) (node (lf 1071971074416656526) (lf 936830095749414932) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1675405039932162148) (lf 1044938474622779448) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 13826023502))) (node (node (node (lf 1089541) (lf 131951596797976) (lf 1089541) (lf 1089541)) (node (lf 7583703087) (lf 1117005965339246638) (lf 7583703087) (lf 7583703087)) (node (lf 16711950553) (lf 6493992582353198022670) (lf 16711950553) (lf 16711950553)) (lf 3473695)) (node (node (lf 3288457225) (lf 105558217064476) (lf 3288457225) (lf 3288457225)) (node (lf 105015911211163) (lf 7379562422871689527354) (lf 105015911211163) (lf 105015911211163)) (node (lf 15638241445) (lf 882798996190953514) (lf 15638241445) (lf 15638241445)) (lf 3162467)) (node (node (lf 1279072875734867988) (lf 7822320294045380313118) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 1630279) (lf 738678308946083848) (lf 1630279) (lf 1630279)) (node (lf 13503521126143666995278) (lf 8560136018197622521894) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 878307491057238046)) (node (node (lf 57728186064937) (lf 954863182198259756) (lf 57728186064937) (lf 57728186064937)) (node (lf 62128917192781) (lf 747687707492532260) (lf 62128917192781) (lf 62128917192781)) (lf 2023667) (lf 1116999922186387510))) (node (node (node (lf 2617319431) (lf 900806791724777500) (lf 2617319431) (lf 2617319431)) (node (lf 63225610002451) (lf 109963645616186) (lf 63225610002451) (lf 63225610002451)) (node (lf 1810525) (lf 8560090969007209201678) (lf 1810525) (lf 1810525)) (lf 3178813)) (node (node (lf 46731190509587) (lf 10603560990) (lf 46731190509587) (lf 46731190509587)) (node (lf 35738356244527) (lf 1116998268757835840) (lf 35738356244527) (lf 35738356244527)) (node (lf 15503777959) (lf 1071960076145508412) (lf 15503777959) (lf 15503777959)) (lf 3187075)) (node (node (lf 123705863954585) (lf 92364077383720) (lf 123705863954585) (lf 123705863954585)) (node (lf 114912455598217) (lf 8560036922513145774088) (lf 114912455598217) (lf 114912455598217)) (node (lf 7584210993) (lf 7010609518202224869418) (lf 7584210993) (lf 7584210993)) (lf 1335340)) (node (node (lf 1044928033423917192) (lf 1117002666804314156) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 131956429430984) (lf 93467884060714) (lf 131956429430984) (lf 131956429430984)) (lf 16443482301) (lf 927851487487967304))) (node (node (node (lf 900803497552822404) (lf 113254932512796) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 105015642841239) (lf 123158724870216) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709622460577) (lf 846764700808478740) (lf 123709622460577) (lf 123709622460577)) (lf 3424585)) (node (node (lf 10671546503) (lf 954849988058660894) (lf 10671546503) (lf 10671546503)) (node (lf 12819325087) (lf 1117005965339246668) (lf 12819325087) (lf 12819325087)) (node (lf 132506789388489) (lf 7674638258362913259556) (lf 132506789388489) (lf 132506789388489)) (lf 107212584878104)) (node (node (lf 1351717) (lf 900812289551695912) (lf 1351717) (lf 1351717)) (node (lf 12249124497688531386436) (lf 7674728314962298044424) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132507057856721) (lf 1062946276330897456) (lf 132507057856721) (lf 132507057856721)) (lf 107215269134382)) (node (node (lf 59926672416811) (lf 12214255662) (lf 59926672416811) (lf 59926672416811)) (node (lf 9002984002601856041108) (lf 1071953477733564464) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 211114286514240) (lf 83565836730392)))) (node (node (node (node (lf 1335429) (lf 10200924184) (lf 1335429) (lf 1335429)) (node (lf 61026049810447) (lf 927847081589604398) (lf 61026049810447) (lf 61026049810447)) (node (lf 5973385241) (lf 1062977064804384872) (lf 5973385241) (lf 5973385241)) (lf 3424537)) (node (node (lf 1171471) (lf 13825064988) (lf 1171471) (lf 1171471)) (node (lf 33539064487963) (lf 9150422830154240180278) (lf 33539064487963) (lf 33539064487963)) (node (lf 8929278100447367282850) (lf 1071946882005975076) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424599)) (node (node (lf 3959660571) (lf 9150404802561591132190) (lf 3959660571) (lf 3959660571)) (node (lf 581699) (lf 765688911594078216) (lf 581699) (lf 581699)) (node (lf 15906726059) (lf 792724797640802342) (lf 15906726059) (lf 15906726059)) (lf 116561319460892)) (node (node (lf 26940786663433) (lf 12885426220) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535523156041) (lf 93469226926122) (lf 44535523156041) (lf 44535523156041)) (node (lf 16712114405) (lf 8560145037491505184828) (lf 16712114405) (lf 16712114405)) (lf 16107462768))) (node (node (node (lf 4630683653) (lf 9150422813661565763608) (lf 4630683653) (lf 4630683653)) (node (lf 4362477609) (lf 1080987063388209198) (lf 4362477609) (lf 4362477609)) (node (lf 16711884953) (lf 7010510423617259749390) (lf 16711884953) (lf 16711884953)) (lf 3162407)) (node (node (lf 149538950201352) (lf 1080969471201902620) (lf 149538950201352) (lf 149538950201352)) (node (lf 846779546229620890) (lf 1080966172667117626) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 16443547845) (lf 96767761121328) (lf 16443547845) (lf 16443547845)) (lf 3309929)) (node (node (lf 10551960982613777399822) (lf 1008893184392658974) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 98531217785703672605851654) (lf 87970057486344) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194347) (lf 792726996664057898) (lf 16175194347) (lf 16175194347)) (lf 954870333990141982)) (node (node (lf 92919941079177) (lf 900822184887795756) (lf 92919941079177) (lf 92919941079177)) (node (lf 6510223433) (lf 90169349177380) (lf 6510223433) (lf 6510223433)) (lf 8121131113) (lf 954865386523361338))) (node (node (node (lf 11208351879) (lf 1116979577059786780) (lf 11208351879) (lf 11208351879)) (node (lf 1089973376620322978) (lf 123157785346106) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 6241820749) (lf 1044913185855307790) (lf 6241820749) (lf 6241820749)) (lf 3440961)) (node (node (lf 83572884127876) (lf 900806791724892190) (lf 83572884127876) (lf 83572884127876)) (node (lf 35738356146207) (lf 8855446067257749012544) (lf 35738356146207) (lf 35738356146207)) (node (lf 62129453998121) (lf 6936723459416915230756) (lf 62129453998121) (lf 62129453998121)) (lf 3342721)) (node (node (lf 123156108132504) (lf 1116985074618056744) (lf 123156108132504) (lf 123156108132504)) (node (lf 7969930299079227113608) (lf 6936768480020026228744) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7584194641) (lf 8781496949281563050026) (lf 7584194641) (lf 7584194641)) (lf 109962102112300)) (node (node (lf 32438747504683) (lf 131948912148524) (lf 32438747504683) (lf 32438747504683)) (node (lf 1745107) (lf 1044928581434409002) (lf 1745107) (lf 1745107)) (lf 16376365244) (lf 1117002671837872200))) (node (node (node (lf 2885804043) (lf 136347495268380) (lf 2885804043) (lf 2885804043)) (node (lf 35737953558569) (lf 15033172044) (lf 35737953558569) (lf 35737953558569)) (node (lf 843877) (lf 765693304271880212) (lf 843877) (lf 843877)) (lf 3391821)) (node (node (lf 31337759301641) (lf 100066161770526) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362592317) (lf 8855446074954330406990) (lf 4362592317) (lf 4362592317)) (node (lf 136905372803273) (lf 801730897383931940) (lf 136905372803273) (lf 136905372803273)) (lf 1080971123154092056)) (node (node (lf 1026913085091496068) (lf 1116985074618302504) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 61028331806735) (lf 9002947931467330224136) (lf 61028331806735) (lf 61028331806735)) (node (lf 1085498367919587536) (lf 7674692308155511570480) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 131954482479150)) (node (node (lf 33538393350181) (lf 622638) (lf 33538393350181) (lf 33538393350181)) (node (lf 729111) (lf 855781795131015218) (lf 729111) (lf 729111)) (lf 3293443) (lf 7084261376612771282968)))) (node (node (node (node (lf 1335431) (lf 100065759117336) (lf 1335431) (lf 1335431)) (node (lf 91277957943850287122137102) (lf 1116998268757737518) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8120901705) (lf 666610813934665742) (lf 8120901705) (lf 8120901705)) (lf 3391773)) (node (node (lf 5301985295) (lf 16643981340) (lf 5301985295) (lf 5301985295)) (node (lf 105016045559987) (lf 7822320307239519846454) (lf 105016045559987) (lf 105016045559987)) (node (lf 7047258181) (lf 91270202982438) (lf 7047258181) (lf 7047258181)) (lf 3318163)) (node (node (lf 12550660251) (lf 7600896314765679738910) (lf 12550660251) (lf 12550660251)) (node (lf 1613893) (lf 882782501905924104) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 8560081975002093977638) (lf 1941613) (lf 1941613)) (lf 89620801224734)) (node (node (lf 57727112241161) (lf 14227767340) (lf 57727112241161) (lf 57727112241161)) (node (lf 53331750412361) (lf 103364831576124) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023543) (lf 8560226102284798001212) (lf 2023543) (lf 2023543)) (lf 878304194132918326))) (node (node (node (lf 13221568645) (lf 7822347312344609701912) (lf 13221568645) (lf 13221568645)) (node (lf 132504104607913) (lf 105565330604086) (lf 132504104607913) (lf 132504104607913)) (node (lf 778267) (lf 8560054940210190172174) (lf 778267) (lf 778267)) (lf 3195179)) (node (node (lf 3422724115) (lf 116553870311452) (lf 3422724115) (lf 3422724115)) (node (lf 35738222026781) (lf 8265096210403906191418) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274535) (lf 1098975076840013872) (lf 7047274535) (lf 7047274535)) (lf 3342703)) (node (node (lf 105014166282391) (lf 8855364983772758523934) (lf 105014166282391) (lf 105014166282391)) (node (lf 44535120437257) (lf 1098966279136378888) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911055) (lf 8707655929791062081578) (lf 16040911055) (lf 16040911055)) (lf 92369915854888)) (node (node (lf 128104447402121) (lf 1008908577555300396) (lf 128104447402121) (lf 128104447402121)) (node (lf 132505178595529) (lf 1062939681409040420) (lf 132505178595529) (lf 132505178595529)) (lf 1121531563521933528) (lf 1080971125435793466))) (node (node (node (lf 2751668233) (lf 1008898681950502940) (lf 2751668233) (lf 2751668233)) (node (lf 1499191) (lf 12885524544) (lf 1499191) (lf 1499191)) (node (lf 1843421) (lf 8560136005003482988558) (lf 1843421) (lf 1843421)) (lf 3178821)) (node (node (lf 116558434312324) (lf 1008893184392396830) (lf 116558434312324) (lf 116558434312324)) (node (lf 34638307647519) (lf 1080973869248512072) (lf 34638307647519) (lf 34638307647519)) (node (lf 108807751456828358694338600) (lf 6494019616045590200356) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 107212584615960)) (node (node (lf 303139) (lf 11274911784) (lf 303139) (lf 303139)) (node (lf 8560262142083443753096) (lf 846751500763332616) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7583965233) (lf 8707800044979138199594) (lf 7583965233) (lf 7583965233)) (lf 116561319460908)) (node (node (lf 90068884478223274941366282) (lf 1080977167783411756) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1744981) (lf 801737500090843184) (lf 1744981) (lf 1744981)) (lf 2015422) (lf 123158389325900))) (node (node (node (lf 13624254603) (lf 109955994992668) (lf 13624254603) (lf 13624254603)) (node (lf 66524279136297) (lf 131955220676686) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925349) (lf 936830091722686484) (lf 1925349) (lf 1925349)) (lf 3359055)) (node (node (lf 10330573028832560988180) (lf 10603823134) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362575921) (lf 950373879711924232) (lf 4362575921) (lf 4362575921)) (node (lf 9150666052579048063176) (lf 1062939679261130788) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 13086588956)) (node (node (lf 88859811120682653817520134) (lf 9150593959243499175976) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100949364644900102929432590) (lf 78074721271822) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1085498367650955440) (lf 8707718983484380266544) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 13087719478)) (node (node (lf 26941189349415) (lf 16107044910) (lf 26941189349415) (lf 26941189349415)) (node (lf 1777863) (lf 114358605185080) (lf 1777863) (lf 1777863)) (lf 3211529) (lf 756688305382555672)))) (node (node (node (node (lf 1597579) (lf 10201169944) (lf 1597579) (lf 1597579)) (node (lf 62125695688749) (lf 136347495530542) (lf 62125695688749) (lf 62125695688749)) (node (lf 14564368585) (lf 792721504877281294) (lf 14564368585) (lf 14564368585)) (lf 3522845)) (node (node (lf 113259295359110) (lf 864793387331960860) (lf 113259295359110) (lf 113259295359110)) (node (lf 103916399648923) (lf 7822347328837284118582) (lf 103916399648923) (lf 103916399648923)) (node (lf 7852564549) (lf 792727003643379754) (lf 7852564549) (lf 7852564549)) (lf 3473761)) (node (node (lf 1279055281468424212) (lf 7379562407478526738462) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1026937276696404162) (lf 6493893499862860808200) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16175177957) (lf 936839987327336486) (lf 16175177957) (lf 16175177957)) (lf 10940039198)) (node (node (lf 31338833158153) (lf 837769590141796396) (lf 31338833158153) (lf 31338833158153)) (node (lf 7583965263) (lf 127554087387240) (lf 7583965263) (lf 7583965263)) (node (lf 16712130803) (lf 8781713131959281877052) (lf 16712130803) (lf 16712130803)) (lf 954863187500105782))) (node (node (node (lf 11074183301) (lf 86864505847836) (lf 11074183301) (lf 11074183301)) (node (lf 16107700401) (lf 123157516910646) (lf 16107700401) (lf 16107700401)) (node (lf 104576584825608356753915930) (lf 8707655914397899292686) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3162419)) (node (node (lf 12013723795) (lf 1117024657037197340) (lf 12013723795) (lf 12013723795)) (node (lf 12953559227) (lf 900825483691229248) (lf 12953559227) (lf 12953559227)) (node (lf 15638257831) (lf 129753110380600) (lf 15638257831) (lf 15638257831)) (lf 3178869)) (node (node (lf 855771900802187406) (lf 9150666011339979096094) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 99135164195684672269221896) (lf 8560027915313891016712) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129856946225) (lf 846770192461004842) (lf 62129856946225) (lf 62129856946225)) (lf 900827139132686376)) (node (node (lf 128104984289417) (lf 927851479636181036) (lf 128104984289417) (lf 128104984289417)) (node (lf 123159329751240) (lf 846767998806491174) (lf 123159329751240) (lf 123159329751240)) (lf 136905708339416) (lf 1008913531800387648))) (node (node (node (lf 79791760605869319544422404) (lf 100059182366748) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 34638307680295) (lf 131954281152576) (lf 34638307680295) (lf 34638307680295)) (node (lf 778271) (lf 738678309751390228) (lf 778271) (lf 778271)) (lf 3342661)) (node (node (lf 3691241495) (lf 819741997224280094) (lf 3691241495) (lf 3691241495)) (node (lf 12953575607) (lf 9150539933640156676168) (lf 12953575607) (lf 12953575607)) (node (lf 132506789404873) (lf 7674611236765148987428) (lf 132506789404873) (lf 132506789404873)) (lf 878301993096364056)) (node (node (lf 1351843) (lf 8855274917277769089064) (lf 1351843) (lf 1351843)) (node (lf 1053955576127045770) (lf 8560136001704948105224) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507192107185) (lf 846773490995888176) (lf 132507192107185) (lf 132507192107185)) (lf 1335342)) (node (node (lf 1053944578863022218) (lf 1117009263874179116) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 102762974726248130400632852) (lf 882802293383659568) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8121098337) (lf 1080980471888609364))) (node (node (node (lf 11476885643) (lf 123151745138716) (lf 11476885643) (lf 11476885643)) (node (lf 66524816023577) (lf 136353669906516) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925351) (lf 747687708834709540) (lf 1925351) (lf 1925351)) (lf 3490127)) (node (node (lf 88520954912905) (lf 131951999451166) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115691421857) (lf 9395920952) (lf 106115691421857) (lf 106115691421857)) (node (lf 9150666052579047833768) (lf 8707718976887310499876) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 107214597963804)) (node (node (lf 8486322021408760414342) (lf 102258474074156) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405666967695) (lf 87970863480852) (lf 131405666967695) (lf 131405666967695)) (node (lf 1108019665060905138) (lf 8781713125362212110384) (lf 1108019665060905138) (lf 1108019665060905138)) (lf 12886237248)) (node (node (lf 26941189316623) (lf 954863182198259758) (lf 26941189316623) (lf 26941189316623)) (node (lf 2023635) (lf 936852085981970492) (lf 2023635) (lf 2023635)) (lf 3408145) (lf 837753097467297816))))) (node (node (node (node (node (lf 1106053) (lf 1008889885857513496) (lf 1106053) (lf 1106053)) (node (lf 61026049810471) (lf 1080966172666970158) (lf 61026049810471) (lf 61026049810471)) (node (lf 1777753) (lf 1062953975060201534) (lf 1777753) (lf 1777753)) (lf 3358995)) (node (node (lf 1155210) (lf 12885426204) (lf 1155210) (lf 1155210)) (node (lf 34638710399019) (lf 7600896327959819272246) (lf 34638710399019) (lf 34638710399019)) (node (lf 1925283) (lf 882795697656070180) (lf 1925283) (lf 1925283)) (lf 3473749)) (node (node (lf 972865490711117960) (lf 7600878300367170224158) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 106115624206496) (lf 639588122027474952) (lf 106115624206496) (lf 106115624206496)) (node (lf 7449960491) (lf 6936741474914936373286) (lf 7449960491) (lf 7449960491)) (lf 13086851100)) (node (node (lf 22542605918217) (lf 136347495284780) (lf 22542605918217) (lf 22542605918217)) (node (lf 1071971074416623758) (lf 1062930885316018196) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1675405039932047444) (lf 1062952873400696888) (lf 1675405039932047444) (lf 1675405039932047444)) (lf 14228414548))) (node (node (node (lf 1409359877) (lf 136349643374616) (lf 1409359877) (lf 1409359877)) (node (lf 3288703017) (lf 1008922871206674478) (lf 3288703017) (lf 3288703017)) (node (lf 15101272217) (lf 7010501416418004992014) (lf 15101272217) (lf 15101272217)) (lf 3490079)) (node (node (lf 5435940873) (lf 927847081589604380) (lf 5435940873) (lf 5435940873)) (node (lf 855787295844221098) (lf 8855301948771138011194) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 16443613413) (lf 1044928582776586282) (lf 16443613413) (lf 16443613413)) (lf 3309923)) (node (node (lf 1302559) (lf 8855337962174994251806) (lf 1302559) (lf 1302559)) (node (lf 5302198343) (lf 747685508200841224) (lf 5302198343) (lf 5302198343)) (node (lf 13503521126143666995246) (lf 8707709970787567370278) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 900827138461597726)) (node (node (lf 57727649128457) (lf 1008906378532012076) (lf 57727649128457) (lf 57727649128457)) (node (lf 6510223437) (lf 765702106002047012) (lf 6510223437) (lf 6510223437)) (lf 2023655) (lf 878307492936286266))) (node (node (node (lf 2617368583) (lf 86866519113756) (lf 2617368583) (lf 2617368583)) (node (lf 11289920813158002606098) (lf 12482871354) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510321749) (lf 846754799298215950) (lf 6510321749) (lf 6510321749)) (lf 3350935)) (node (node (lf 46731190542357) (lf 819741997224263710) (lf 46731190542357) (lf 46731190542357)) (node (lf 35738356244511) (lf 7822347334334842257472) (lf 35738356244511) (lf 35738356244511)) (node (lf 1908841) (lf 936856485370658884) (lf 1908841) (lf 1908841)) (lf 3219847)) (node (node (lf 123708011454623) (lf 927833887449923624) (lf 123708011454623) (lf 123708011454623)) (node (lf 128107668971721) (lf 6936741458422261956616) (lf 128107668971721) (lf 128107668971721)) (node (lf 7584194665) (lf 7674692304856976687146) (lf 7584194665) (lf 7584194665)) (lf 1597484)) (node (node (lf 1044931881915957384) (lf 113254932774956) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 696403) (lf 846770197829746730) (lf 696403) (lf 696403)) (lf 15906611389) (lf 954873085252239432))) (node (node (node (lf 900812293645844612) (lf 116553870049308) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 135802505322675) (lf 131954818023496) (lf 135802505322675) (lf 135802505322675)) (node (lf 123709823844560) (lf 1062937482922655764) (lf 123709823844560) (lf 123709823844560)) (lf 3457353)) (node (node (lf 12282224791) (lf 1008893184392413214) (lf 12282224791) (lf 12282224791)) (node (lf 12819292319) (lf 1080987063388209228) (lf 12819292319) (lf 12819292319)) (node (lf 132506789388457) (lf 8560081973902582349860) (lf 132506789388457) (lf 132506789388457)) (lf 954852741401444376)) (node (node (lf 10773348921001831055364) (lf 7822320299542938452008) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12249124504285802504266) (lf 8560226073697495678984) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132507057856689) (lf 1098975073886732336) (lf 132507057856689) (lf 132507057856689)) (lf 123156241842222)) (node (node (lf 33538124898341) (lf 12482723886) (lf 33538124898341) (lf 33538124898341)) (node (lf 9003002017000365523092) (lf 1098975075497836592) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162371) (lf 10200776728)))) (node (node (node (node (lf 1597573) (lf 954846689523777560) (lf 1597573) (lf 1597573)) (node (lf 34637770711055) (lf 954868679756480558) (lf 34637770711055) (lf 34637770711055)) (node (lf 6510288969) (lf 1071984264059142248) (lf 6510288969) (lf 6510288969)) (lf 3473689)) (node (node (lf 5301723143) (lf 14227767324) (lf 5301723143) (lf 5301723143)) (node (lf 67624059232307) (lf 7379562420672666271798) (lf 67624059232307) (lf 67624059232307)) (node (lf 1876069) (lf 1098968479770247204) (lf 1876069) (lf 1876069)) (lf 3473751)) (node (node (lf 3959676955) (lf 7084387480700872769566) (lf 3959676955) (lf 3959676955)) (node (lf 1614019) (lf 792710509358350344) (lf 1614019) (lf 1614019)) (node (lf 16040943819) (lf 6936768496512700645414) (lf 16040943819) (lf 16040943819)) (lf 123158389325852)) (node (node (lf 57727649128487) (lf 13422362668) (lf 57727649128487) (lf 57727649128487)) (node (lf 53331750412365) (lf 96767761809456) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712114389) (lf 8707718990081450033212) (lf 16712114389) (lf 16712114389)) (lf 16107724912))) (node (node (node (lf 9463472261) (lf 7822320290746845429784) (lf 9463472261) (lf 9463472261)) (node (lf 62126769446953) (lf 1117015860944044078) (lf 62126769446953) (lf 62126769446953)) (node (lf 761939) (lf 7674593210272011567118) (lf 761939) (lf 761939)) (lf 3211559)) (node (node (lf 149538950479886) (lf 1116998268757737500) (lf 149538950479886) (lf 149538950479886)) (node (lf 855786745484361882) (lf 1116994970222952506) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16443547813) (lf 846773497706807344) (lf 16443547813) (lf 16443547813)) (lf 3342697)) (node (node (lf 10551960982613777367054) (lf 1080950779504328734) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13893181639) (lf 846764700003172360) (lf 13893181639) (lf 13893181639)) (node (lf 16175194343) (lf 6936768498711723900970) (lf 16175194343) (lf 16175194343)) (lf 1008913529518686238)) (node (node (lf 128104447402149) (lf 102259682132012) (lf 128104447402149) (lf 128104447402149)) (node (lf 7583965257) (lf 846766899294863396) (lf 7583965257) (lf 7583965257)) (lf 8121131065) (lf 954870335869190202))) (node (node (node (lf 11208417415) (lf 92362064068636) (lf 11208417415) (lf 11208417415)) (node (lf 1089971177395601554) (lf 131953878499386) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6241820701) (lf 1071934784022183950) (lf 6241820701) (lf 6241820701)) (lf 3473729)) (node (node (lf 954846693886673028) (lf 86866519228446) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638576148527) (lf 9150593972437638709312) (lf 34638576148527) (lf 34638576148527)) (node (lf 66527500509225) (lf 7010510435711887654948) (lf 66527500509225) (lf 66527500509225)) (lf 107212584484888)) (node (node (lf 1008911880453079192) (lf 100066832859176) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8560226109437932765320) (lf 7674638242969750470664) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7584194609) (lf 8560145027595900534826) (lf 7584194609) (lf 7584194609)) (lf 109964249595948)) (node (node (lf 25841543503883) (lf 136347495530540) (lf 25841543503883) (lf 25841543503883)) (node (lf 1728707) (lf 1062942979943923754) (lf 1728707) (lf 1728707)) (lf 15839494332) (lf 113262784528460))) (node (node (node (lf 9597722763) (lf 376860) (lf 9597722763) (lf 9597722763)) (node (lf 35737953558553) (lf 16107044940) (lf 35737953558553) (lf 35737953558553)) (node (lf 942183) (lf 792714902036152340) (lf 942183) (lf 942183)) (lf 3440973)) (node (node (lf 31337759285257) (lf 102265185058846) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362592313) (lf 9150666037728258162766) (lf 4362592313) (lf 4362592313)) (node (lf 136905372803241) (lf 846766893926121508) (lf 136905372803241) (lf 136905372803241)) (lf 89620801110044)) (node (node (lf 125355399856260) (lf 7822347321140702724136) (lf 125355399856260) (lf 125355399856260)) (node (lf 100949364644900102929465414) (lf 87970460827662) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1085498367919587504) (lf 8560136023695180660784) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 136350381572142)) (node (node (lf 59926672416805) (lf 13825065006) (lf 59926672416805) (lf 59926672416805)) (node (lf 581655) (lf 1062947377990434866) (lf 581655) (lf 581655)) (lf 3514795) (lf 7822131139562495524888)))) (node (node (node (node (lf 1597575) (lf 102264782405656) (lf 1597575) (lf 1597575)) (node (lf 26941189365801) (lf 954873077803057198) (lf 26941189365801) (lf 26941189365801)) (node (lf 5973286937) (lf 738678309348737038) (lf 5973286937) (lf 5973286937)) (lf 3440925)) (node (node (lf 43433863667727) (lf 864791188308672540) (lf 43433863667727) (lf 43433863667727)) (node (lf 105016045559979) (lf 8265042165009354391606) (lf 105016045559979) (lf 105016045559979)) (node (lf 7047258149) (lf 846768000148668454) (lf 7047258149) (lf 7047258149)) (lf 3375457)) (node (node (lf 12550627475) (lf 7822257243650597011486) (lf 12550627475) (lf 12550627475)) (node (lf 46734412161093) (lf 936825697434468360) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129722712141) (lf 8707655927592038826022) (lf 62129722712141) (lf 62129722712141)) (lf 107212987269150)) (node (node (lf 31339370061861) (lf 15033172012) (lf 31339370061861) (lf 31339370061861)) (node (lf 5436465225) (lf 104464343203902) (lf 5436465225) (lf 5436465225)) (node (lf 8121147507) (lf 8707800054874742849596) (lf 8121147507) (lf 8121147507)) (lf 878307492667850806))) (node (node (node (lf 10000375941) (lf 8265096191712208519192) (lf 10000375941) (lf 10000375941)) (node (lf 12886352040) (lf 12214435894) (lf 12886352040) (lf 12886352040)) (node (lf 680011) (lf 792711603501269006) (lf 680011) (lf 680011)) (lf 3457327)) (node (node (lf 82814444134824463330082835) (lf 1008919572671741980) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 33539064438813) (lf 8855392020763685584954) (lf 33539064438813) (lf 33539064438813)) (node (lf 7449927719) (lf 103364830920760) (lf 7449927719) (lf 7449927719)) (lf 3375473)) (node (node (lf 105014166282383) (lf 8855392005370522796062) (lf 105014166282383) (lf 105014166282383)) (node (lf 57729259970569) (lf 6125057697579801018376) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080995317913796814) (lf 801734195918815274) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 11275624488)) (node (node (lf 97318121808009) (lf 1080966172666970156) (lf 97318121808009) (lf 97318121808009)) (node (lf 132506252353743) (lf 1071946880663797796) (lf 132506252353743) (lf 132506252353743)) (lf 136905708437736) (lf 900825489529700416))) (node (node (node (lf 4899151881) (lf 1116985074618007580) (lf 4899151881) (lf 4899151881)) (node (lf 34638441930803) (lf 113262583201856) (lf 34638441930803) (lf 34638441930803)) (node (lf 1810645) (lf 8781496933888400261134) (lf 1810645) (lf 1810645)) (lf 3195205)) (node (node (lf 1237015) (lf 1080950779504066590) (lf 1237015) (lf 1237015)) (node (lf 106115691405495) (lf 1117002666804346952) (lf 106115691405495) (lf 106115691405495)) (node (lf 108807751488355205487591464) (lf 765702100364902436) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 107212584632344)) (node (node (lf 319523) (lf 113260972589096) (lf 319523) (lf 319523)) (node (lf 5302231115) (lf 936823494652919816) (lf 5302231115) (lf 5302231115)) (node (lf 111225344864161882050265136) (lf 801737494453698608) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 123158389325868)) (node (node (lf 102266058326154) (lf 1117005965339246636) (lf 102266058326154) (lf 102266058326154)) (node (lf 64327135043605) (lf 96766418944048) (lf 64327135043605) (lf 64327135043605)) (lf 1949886) (lf 131954482479180))) (node (node (node (lf 10403045515) (lf 5100650524) (lf 10403045515) (lf 10403045515)) (node (lf 66524279136281) (lf 136353267253326) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990885) (lf 1062930883168108564) (lf 1990885) (lf 1990885)) (lf 3408207)) (node (node (lf 10330573028832560988168) (lf 113260301500446) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362543153) (lf 10738565203) (lf 4362543153) (lf 4362543153)) (node (lf 9150666052579048063144) (lf 7674692301558441803812) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 1335324)) (node (node (lf 819747502366670982) (lf 9150666016837537234984) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 131405666967755) (lf 846754804666957838) (lf 131405666967755) (lf 131405666967755)) (node (lf 1085497268139327664) (lf 9002866888664269963312) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 12483584058)) (node (node (lf 34637904994347) (lf 16643981358) (lf 34637904994347) (lf 34637904994347)) (node (lf 2023641) (lf 129751768203320) (lf 2023641) (lf 2023641)) (lf 3293449) (lf 7822176175558769311768)))) (node (node (node (node (lf 1335443) (lf 113259898847256) (lf 1335443) (lf 1335443)) (node (lf 35737416622121) (lf 954876376337989678) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711885013) (lf 846764700405825550) (lf 16711885013) (lf 16711885013)) (lf 3359007)) (node (node (lf 113260302033034) (lf 1008908577555300380) (lf 113260302033034) (lf 113260302033034)) (node (lf 103916399583387) (lf 8265069186607118663734) (lf 103916399583387) (lf 103916399583387)) (node (lf 15906709733) (lf 93469226237994) (lf 15906709733) (lf 15906709733)) (lf 3490145)) (node (node (lf 1279072873654468628) (lf 864777994974527518) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 954873085387358340) (lf 6936615357632695353352) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 131957302051044) (lf 1044926379994841126) (lf 131957302051044) (lf 131957302051044)) (lf 13087522846)) (node (node (lf 57728185999397) (lf 900819985864507436) (lf 57728185999397) (lf 57728185999397)) (node (lf 53331750395977) (lf 129753110642796) (lf 53331750395977) (lf 53331750395977)) (lf 2040055) (lf 954870335600754742))) (node (node (node (lf 13221666949) (lf 10603446300) (lf 13221666949) (lf 13221666949)) (node (lf 131954281685160) (lf 131953610063926) (lf 131954281685160) (lf 131954281685160)) (node (lf 1810635) (lf 6936777490517815869454) (lf 1810635) (lf 1810635)) (lf 3359031)) (node (node (lf 12013756563) (lf 92369580261406) (lf 12013756563) (lf 12013756563)) (node (lf 12886450362) (lf 8855337980866691924032) (lf 12886450362) (lf 12886450362)) (node (lf 16577847527) (lf 134151156957240) (lf 16577847527) (lf 16577847527)) (lf 3195253)) (node (node (lf 855771900802154638) (lf 11274649640) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 99135754527527676485877768) (lf 6494001586253917896712) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7584211049) (lf 855777391849963562) (lf 7584211049) (lf 7584211049)) (lf 1008913530189774888)) (node (node (lf 792726454291169416) (lf 954873077803057196) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 131955422773448) (lf 1062940780920668198) (lf 131955422773448) (lf 131955422773448)) (lf 136905574121688) (lf 1080971125838446656))) (node (node (node (lf 92919001325701) (lf 102258474057756) (lf 92919001325701) (lf 92919001325701)) (node (lf 93696104730989123407855638) (lf 136352327729216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843297) (lf 765699907515662356) (lf 1843297) (lf 1843297)) (lf 3293511)) (node (node (lf 10671562903) (lf 837756396002197534) (lf 10671562903) (lf 10671562903)) (node (lf 12953575583) (lf 8855446071655795523656) (lf 12953575583) (lf 12953575583)) (node (lf 136904835915945) (lf 8707628904894762926116) (lf 136904835915945) (lf 136904835915945)) (lf 878304192119652376)) (node (node (lf 1368227) (lf 8265006128515753967656) (lf 1368227) (lf 1368227)) (node (lf 59928551710789) (lf 8707709954294892953608) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507192074449) (lf 855780690384846896) (lf 132507192074449) (lf 132507192074449)) (lf 1597486)) (node (node (lf 1053944578863022218) (lf 1080987063388209196) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 9003002018649834406084) (lf 936845488912203824) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8121098305) (lf 1080987068958376032))) (node (node (node (lf 13624500363) (lf 131948911902748) (lf 13624500363) (lf 13624500363)) (node (lf 66524279021593) (lf 131956428636256) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990887) (lf 765702107344224292) (lf 1990887) (lf 1990887)) (lf 3539279)) (node (node (lf 720660063086346376) (lf 136350046027806) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106115691323553) (lf 116011094343740) (lf 106115691323553) (lf 106115691323553)) (node (lf 9150666052578913616040) (lf 8781505953182282924068) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 107214866432028)) (node (node (lf 1035927981061849222) (lf 113254932529196) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131405532717199) (lf 765693309909024788) (lf 131405532717199) (lf 131405532717199)) (node (lf 2007157) (lf 1044932977064607794) (lf 2007157) (lf 2007157)) (lf 12885450816)) (node (node (lf 61026184060967) (lf 1008906378532012078) (lf 61026184060967) (lf 61026184060967)) (node (lf 2023623) (lf 1044938477039059004) (lf 2023623) (lf 2023623)) (lf 3440913) (lf 900803493190008856))))) (node (node (node (node (node (lf 1138821) (lf 1080947480969183256) (lf 1138821) (lf 1138821)) (node (lf 34637770743823) (lf 1116994970222805038) (lf 34637770743823) (lf 34637770743823)) (node (lf 6510288981) (lf 936856484028481604) (lf 6510288981) (lf 6510288981)) (lf 3375385)) (node (node (lf 9463480452) (lf 13422362652) (lf 9463480452) (lf 9463480452)) (node (lf 67624193466427) (lf 7822257256844736544822) (lf 67624193466427) (lf 67624193466427)) (node (lf 1990851) (lf 936838893184614436) (lf 1990851) (lf 1990851)) (lf 3539285)) (node (node (lf 1269787) (lf 7822239229252087496734) (lf 1269787) (lf 1269787)) (node (lf 106115489988768) (lf 87970326577160) (lf 106115489988768) (lf 106115489988768)) (node (lf 16040960235) (lf 7010528451209908797478) (lf 16040960235) (lf 16040960235)) (lf 113260637044764)) (node (node (lf 57727112241189) (lf 12214255660) (lf 57727112241189) (lf 57727112241189)) (node (lf 1071970524325265550) (lf 90170692042788) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16712114419) (lf 1071960072789655608) (lf 16712114419) (lf 16712114419)) (lf 14228676692))) (node (node (node (lf 2483101701) (lf 8264961083723387158552) (lf 2483101701) (lf 2483101701)) (node (lf 4362477613) (lf 1080980466318344238) (lf 4362477613) (lf 4362477613)) (node (lf 16711885001) (lf 747675607227482126) (lf 16711885001) (lf 16711885001)) (lf 3522847)) (node (node (lf 5436219407) (lf 954868679756480540) (lf 5436219407) (lf 5436219407)) (node (lf 855787295844221082) (lf 7822320309438543102010) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15906676933) (lf 1062942981286101034) (lf 15906676933) (lf 15906676933)) (lf 3178857)) (node (node (lf 10551960965571011592206) (lf 9150485867354883948574) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 6912811079) (lf 765699906710355976) (lf 6912811079) (lf 6912811079)) (node (lf 110620845065368920025317422) (lf 8781496947082539794470) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 107212987531294)) (node (node (lf 57728185999369) (lf 1080963973643681836) (lf 57728185999369) (lf 57728185999369)) (node (lf 7583965261) (lf 792723703766319140) (lf 7583965261) (lf 7583965261)) (lf 2023607) (lf 900827140340645946))) (node (node (node (lf 9597689991) (lf 927828389891653660) (lf 9597689991) (lf 9597689991)) (node (lf 102816619585683) (lf 113262180548666) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510321741) (lf 855761998687174670) (lf 6510321741) (lf 6510321741)) (lf 3375425)) (node (node (lf 46731190509573) (lf 837756396002181150) (lf 46731190509573) (lf 46731190509573)) (node (lf 35738356211759) (lf 8855365002464456196160) (lf 35738356211759) (lf 35738356211759)) (node (lf 66528037642313) (lf 1099005863165591656) (lf 66528037642313) (lf 66528037642313)) (lf 3416479)) (node (node (lf 123708011454617) (lf 1008898681950552104) (lf 123708011454617) (lf 123708011454617)) (node (lf 128107132035209) (lf 7674611221371986198536) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129722695761) (lf 8560136020396645777450) (lf 62129722695761) (lf 62129722695761)) (lf 100066497314860)) (node (node (lf 1044931881915941000) (lf 116553870311468) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 942163) (lf 855777397084504106) (lf 942163) (lf 942163)) (lf 16376496348) (lf 1008916280780783688))) (node (node (node (lf 900812294652502150) (lf 123151745122332) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1107989974220161174) (lf 13825065036) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123709823844512) (lf 747678905762365460) (lf 123709823844512) (lf 123709823844512)) (lf 3539273)) (node (node (lf 6715326495144419672198) (lf 1080950779504082974) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 864796144299327646) (lf 8855392031758801862734) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 136904835899561) (lf 8707655926492527198244) (lf 136904835899561) (lf 136904835899561)) (lf 954870333587488792)) (node (node (lf 92370051022980) (lf 8265042157312772997160) (lf 92370051022980) (lf 92370051022980)) (node (lf 12249124504285802504260) (lf 8707800026287440527368) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 132507057660081) (lf 7010609521500759752752) (lf 132507057660081) (lf 132507057660081)) (lf 123158389325870)) (node (node (lf 59926403964965) (lf 12885426222) (lf 59926403964965) (lf 59926403964965)) (node (lf 729159) (lf 97865930571826) (lf 729159) (lf 729159)) (lf 3187075) (lf 711652306961285144)))) (node (node (node (node (lf 1138823) (lf 1080947480969199640) (lf 1138823) (lf 1138823)) (node (lf 61027123585063) (lf 1008911876090232878) (lf 61027123585063) (lf 61027123585063)) (node (lf 8120967257) (lf 1071986463082397804) (lf 8120967257) (lf 8120967257)) (lf 3522841)) (node (node (lf 3154370575) (lf 15033171996) (lf 3154370575) (lf 3154370575)) (node (lf 34638576115755) (lf 7822284278442500816950) (lf 34638576115755) (lf 34638576115755)) (node (lf 7315726437) (lf 765703206855852070) (lf 7315726437) (lf 7315726437)) (lf 3539287)) (node (node (lf 10671579283) (lf 7379535385880762466334) (lf 10671579283) (lf 10671579283)) (node (lf 1630403) (lf 76974941208584) (lf 1630403) (lf 1630403)) (node (lf 16040943787) (lf 7010555472807673069606) (lf 16040943787) (lf 16040943787)) (lf 131954482479132)) (node (node (lf 31338833174537) (lf 622636) (lf 31338833174537) (lf 31338833174537)) (node (lf 62127843434573) (lf 97867273437234) (lf 62127843434573) (lf 62127843434573)) (node (lf 16443547861) (lf 8781505966376422457404) (lf 16443547861) (lf 16443547861)) (lf 16644333688))) (node (node (node (lf 10000343173) (lf 8265042148516679974936) (lf 10000343173) (lf 10000343173)) (node (lf 7583834161) (lf 1117024657037197358) (lf 7583834161) (lf 7583834161)) (node (lf 761931) (lf 765690005736996878) (lf 761931) (lf 761931)) (lf 3326247)) (node (node (lf 1225023082331226120) (lf 927851479636181020) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 1548349) (lf 7822347331036307374138) (lf 1548349) (lf 1548349)) (node (lf 15369543845) (lf 936845490254381104) (lf 15369543845) (lf 15369543845)) (lf 3162479)) (node (node (lf 86441664369572064459407374) (lf 1116979577060163614) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8486430125394151096454) (lf 882793497022201864) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194319) (lf 7010555475006696325162) (lf 16175194319) (lf 16175194319)) (lf 1080971123556745246)) (node (node (lf 97318121824393) (lf 927843783054671916) (lf 97318121824393) (lf 97318121824393)) (node (lf 7584096337) (lf 936838891842437156) (lf 7584096337) (lf 7584096337)) (lf 66528306077753) (lf 1008908582051905594))) (node (node (node (lf 13356032135) (lf 11274616860) (lf 13356032135) (lf 13356032135)) (node (lf 1089973376418857106) (lf 136351925076026) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6241755165) (lf 7010609502809062080526) (lf 6241755165) (lf 6241755165)) (lf 3506497)) (node (node (lf 116558434312338) (lf 927828389891768350) (lf 116558434312338) (lf 116558434312338)) (node (lf 34638576148511) (lf 9150666030031676768320) (lf 34638576148511) (lf 34638576148511)) (node (lf 108807751488355205487820840) (lf 7674593222366639472676) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 878288798956634136)) (node (node (lf 123158188531870) (lf 102265856147496) (lf 123158188531870) (lf 123158188531870)) (node (lf 8560262138234951729288) (lf 8560081958509419560968) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7584161873) (lf 8707718980185845383210) (lf 7584161873) (lf 7584161873)) (lf 13086851116)) (node (node (lf 58827831894059) (lf 954876376337989676) (lf 58827831894059) (lf 58827831894059)) (node (lf 1990867) (lf 1071950179198681130) (lf 1990867) (lf 1990867)) (lf 16577847487) (lf 116559171977292))) (node (node (node (lf 10403029131) (lf 100059182383132) (lf 10403029131) (lf 10403029131)) (node (lf 66524816023607) (lf 16643981388) (lf 66524816023607) (lf 66524816023607)) (node (lf 106994141370981130044981282) (lf 7010555462912068419604) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457357)) (node (node (lf 10330428896601853558792) (lf 105563719991326) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738222010417) (lf 9150593983432754987092) (lf 35738222010417) (lf 35738222010417)) (node (lf 132506789159081) (lf 855774093315080228) (lf 132506789159081) (lf 132506789159081)) (lf 107212987154460)) (node (node (lf 30239724216359) (lf 8855392010868080934952) (lf 30239724216359) (lf 30239724216359)) (node (lf 100948774286038799349235726) (lf 738668413609869326) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8892402629997261095088) (lf 8707709976285125509168) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 136352529055790)) (node (node (lf 59927477755949) (lf 14227767342) (lf 59927477755949) (lf 59927477755949)) (node (lf 103367511432038938879508502) (lf 103363488743480) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3547567) (lf 8855148807692109463576)))) (node (node (node (node (lf 1204363) (lf 105563317338136) (lf 1204363) (lf 1204363)) (node (lf 35737416622125) (lf 1080973869248479278) (lf 35737416622125) (lf 35737416622125)) (node (lf 8120901657) (lf 747685508603494414) (lf 8120901657) (lf 8120901657)) (lf 3473693)) (node (node (lf 86871016292486) (lf 1008906378532012060) (lf 86871016292486) (lf 86871016292486)) (node (lf 105016045559963) (lf 954863182198439990) (lf 105016045559963) (lf 105016045559963)) (node (lf 7852630117) (lf 855775199403425830) (lf 7852630117) (lf 7852630117)) (lf 3408225)) (node (node (lf 12550627467) (lf 8855274911780210950174) (lf 12550627467) (lf 12550627467)) (node (lf 97926681079912863791333380) (lf 720654014831771656) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129722466349) (lf 6936777503711955402790) (lf 62129722466349) (lf 62129722466349)) (lf 89620801241118)) (node (node (lf 26940786647049) (lf 16107044908) (lf 26940786647049) (lf 26940786647049)) (node (lf 62128917192783) (lf 107762878087236) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147447) (lf 8707908141265799938108) (lf 8121147447) (lf 8121147447)) (lf 900827140072210486))) (node (node (node (lf 11074117765) (lf 8855392002071987912728) (lf 11074117765) (lf 11074117765)) (node (lf 131954281685160) (lf 113261912113206) (lf 131954281685160) (lf 131954281685160)) (node (lf 679963) (lf 6936768483318561112078) (lf 679963) (lf 679963)) (lf 3178801)) (node (node (lf 10403094675) (lf 1080977167783411740) (lf 10403094675) (lf 10403094675)) (node (lf 35738221912093) (lf 9150539925943575281722) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040927463) (lf 104464342564920) (lf 16040927463) (lf 16040927463)) (lf 3457393)) (node (node (lf 105014032031887) (lf 9150539910550412492830) (lf 105014032031887) (lf 105014032031887)) (node (lf 57729796874249) (lf 6493992579054663139336) (lf 57729796874249) (lf 57729796874249)) (node (lf 1974385) (lf 7010564482205951082538) (lf 1974385) (lf 1974385)) (lf 878301994170105896)) (node (node (lf 128104984289445) (lf 1116994970222805036) (lf 128104984289445) (lf 128104984289445)) (node (lf 132506252353737) (lf 1098968478428069924) (lf 132506252353737) (lf 132506252353737)) (lf 136905708437720) (lf 900827140743299136))) (node (node (node (lf 4899282953) (lf 3087368220) (lf 4899282953) (lf 4899282953)) (node (lf 31339772796967) (lf 116561118134336) (lf 31339772796967) (lf 31339772796967)) (node (lf 794719) (lf 8707718964792682594318) (lf 794719) (lf 794719)) (lf 3260741)) (node (node (lf 2080579607) (lf 1116979577059901470) (lf 2080579607) (lf 2080579607)) (node (lf 106115691405471) (lf 7822347338732888768584) (lf 106115691405471) (lf 106115691405471)) (node (lf 108807751488355205353373736) (lf 6936741473815424745508) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 10939990040)) (node (node (lf 352291) (lf 116559507521576) (lf 352291) (lf 352291)) (node (lf 5167996939) (lf 7231970428395444469768) (lf 5167996939) (lf 5167996939)) (node (lf 132507192107241) (lf 6936777509209513541680) (lf 132507192107241) (lf 132507192107241)) (lf 136350381572140)) (node (node (lf 128655344099490) (lf 1008922871206674476) (lf 128655344099490) (lf 128655344099490)) (node (lf 102762974726248130400632900) (lf 846773496364630064) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16510730430) (lf 136352529055820))) (node (node (node (lf 11476787339) (lf 113254932529180) (lf 11476787339) (lf 11476787339)) (node (lf 35737953443865) (lf 123159530176596) (lf 35737953443865) (lf 35737953443865)) (node (lf 1876163) (lf 1098959680723943444) (lf 1876163) (lf 1876163)) (lf 3440975)) (node (node (lf 10330573028832560971784) (lf 116558836432926) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 11806208975238779568176) (lf 116009483730980) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8855486620552901755048) (lf 8560136017098110894116) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 1597468)) (node (node (lf 1035927981128999074) (lf 376876) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 114912858300559) (lf 936826797214531598) (lf 114912858300559) (lf 114912858300559)) (node (lf 16443662515) (lf 7674728336952530599984) (lf 16443662515) (lf 16443662515)) (lf 13087752250)) (node (node (lf 26941189349391) (lf 837769590141796398) (lf 26941189349391) (lf 26941189349391)) (node (lf 1777815) (lf 855787292689154108) (lf 1777815) (lf 1777815)) (lf 3326217) (lf 10200907800)))) (node (node (node (node (lf 1597587) (lf 116558433779736) (lf 1597587) (lf 1597587)) (node (lf 3288719401) (lf 1008919572671741998) (lf 3288719401) (lf 3288719401)) (node (lf 14564368537) (lf 936836692953399310) (lf 14564368537) (lf 14564368537)) (lf 3408159)) (node (node (lf 113260302033030) (lf 1116994970222805020) (lf 113260302033030) (lf 113260302033030)) (node (lf 105015911276715) (lf 8265096208204882935862) (lf 105015911276715) (lf 105015911276715)) (node (lf 16443580645) (lf 846770199171924010) (lf 16443580645) (lf 16443580645)) (lf 3514795)) (node (node (lf 10478164998020038606868) (lf 7600923336363444011038) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1026930679425286276) (lf 7674485120582419595272) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1957999) (lf 7010609516003201613862) (lf 1957999) (lf 1957999)) (lf 819744752982736926)) (node (node (lf 57727112224777) (lf 100060658843692) (lf 57727112224777) (lf 57727112224777)) (node (lf 62127843418185) (lf 130852622270574) (lf 62127843418185) (lf 62127843418185)) (lf 16712130791) (lf 1008913531129298998))) (node (node (node (lf 13221798021) (lf 819741997224149020) (lf 13221798021) (lf 13221798021)) (node (lf 131954281685160) (lf 136351656640566) (lf 131954281685160) (lf 131954281685160)) (node (lf 1810587) (lf 7010564466812788293646) (lf 1810587) (lf 1810587)) (lf 3424567)) (node (node (lf 1220629) (lf 7822176178857304195102) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 927847081589702720) (lf 1564735) (lf 1564735)) (node (lf 16040911015) (lf 1044938478381236284) (lf 16040911015) (lf 16040911015)) (lf 3277173)) (node (node (lf 855771350710796430) (lf 1116985074618040360) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 128107132035271) (lf 6936723444023752441864) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129856913457) (lf 1044928579018096682) (lf 62129856913457) (lf 62129856913457)) (lf 1080971124227833896)) (node (node (lf 1044931881915957412) (lf 1008916274136809516) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 131956429430990) (lf 792727002301202474) (lf 131956429430990) (lf 131956429430990)) (lf 16443613405) (lf 1116999922857476160))) (node (node (node (lf 110512261243017) (lf 109955994976284) (lf 110512261243017) (lf 110512261243017)) (node (lf 93696104730989123407757334) (lf 13422395464) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12986944728738600517712) (lf 792721505279934484) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375433)) (node (node (lf 12282175639) (lf 864777994169073694) (lf 12282175639) (lf 12282175639)) (node (lf 105015911309471) (lf 1008919572671742028) (lf 105015911309471) (lf 105015911309471)) (node (lf 128108608430249) (lf 792723698129174564) (lf 128108608430249) (lf 128108608430249)) (lf 878307490654584856)) (node (node (lf 1400995) (lf 8855301938875533361192) (lf 1400995) (lf 1400995)) (node (lf 59928820162629) (lf 8781496930589865377800) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507192074417) (lf 936845484885475376) (lf 132507192074417) (lf 132507192074417)) (lf 107214597963822)) (node (node (lf 26941055131685) (lf 1117015860944044076) (lf 26941055131685) (lf 26941055131685)) (node (lf 8117540287063797563540) (lf 1044931879969292336) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8120967233) (lf 1117015865977405536))) (node (node (node (lf 9463480452) (lf 136347495284764) (lf 9463480452) (lf 9463480452)) (node (lf 11511308769138242289688) (lf 136354475212896) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1892547) (lf 792723705108496420) (lf 1892547) (lf 1892547)) (lf 3375445)) (node (node (lf 972865490711134356) (lf 6863008537417445982238) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 106115557105825) (lf 950356287928270862) (lf 106115557105825) (lf 106115557105825)) (node (lf 1925227) (lf 7674728330355460833316) (lf 1925227) (lf 1925227)) (lf 105564055535644)) (node (node (lf 1384489) (lf 116553870065708) (lf 1384489) (lf 1384489)) (node (lf 1071971074416656582) (lf 792714907673296916) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 66528306159701) (lf 1062947375842525234) (lf 66528306159701) (lf 66528306159701)) (lf 13087801408)) (node (node (lf 61026184060943) (lf 1116992771199516718) (lf 61026184060943) (lf 61026184060943)) (node (lf 1630359) (lf 1062952875548573756) (lf 1630359) (lf 1630359)) (lf 3457297) (lf 83567984345112))))) (node (node (node (node (node (lf 1204357) (lf 1116976278525018136) (lf 1204357) (lf 1204357)) (node (lf 61027123585067) (lf 105558217064494) (lf 61027123585067) (lf 61027123585067)) (node (lf 5973385289) (lf 1062957273595084868) (lf 5973385289) (lf 5973385289)) (lf 3408153)) (node (node (lf 1155204) (lf 622620) (lf 1155204) (lf 1155204)) (node (lf 33539064487979) (lf 8264979114614571089974) (lf 33539064487979) (lf 33539064487979)) (node (lf 1597603) (lf 1062939682751217700) (lf 1597603) (lf 1597603)) (lf 3359063)) (node (node (lf 2080612379) (lf 8264961087021922041886) (lf 2080612379) (lf 2080612379)) (node (lf 565315) (lf 738667313829806088) (lf 565315) (lf 565315)) (node (lf 15906726091) (lf 8707628905994274553894) (lf 15906726091) (lf 15906726091)) (lf 116559171977244)) (node (node (lf 31339370061863) (lf 12482723884) (lf 31339370061863) (lf 31339370061863)) (node (lf 1712209) (lf 91270203670566) (lf 1712209) (lf 1712209)) (node (lf 16443662549) (lf 1062953972912341048) (lf 16443662549) (lf 16443662549)) (lf 15033983072))) (node (node (node (lf 4630585349) (lf 7822257240352062128152) (lf 4630585349) (lf 4630585349)) (node (lf 7583703085) (lf 1117009263874179118) (lf 7583703085) (lf 7583703085)) (node (lf 14564270233) (lf 6936723447322287325198) (lf 14564270233) (lf 14564270233)) (lf 3326245)) (node (node (lf 5436219401) (lf 1008911876090232860) (lf 5436219401) (lf 5436219401)) (node (lf 855787295844155546) (lf 1008908577555447866) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15906676901) (lf 1098971778305130538) (lf 15906676901) (lf 15906676901)) (lf 3211625)) (node (node (lf 10551960982613777399830) (lf 927828389892030494) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4899528711) (lf 792721504474628104) (lf 4899528711) (lf 4899528711)) (node (lf 13503516619794991923246) (lf 7674728331454972461094) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 954852741804097566)) (node (node (lf 97318121824421) (lf 1116992771199516716) (lf 97318121824421) (lf 97318121824421)) (node (lf 62128917192777) (lf 801730903021076516) (lf 62128917192777) (lf 62128917192777)) (lf 2039929) (lf 107214866579514))) (node (node (node (lf 11208302727) (lf 1080950779503951900) (lf 11208302727) (lf 11208302727)) (node (lf 837769598262853778) (lf 116560715481146) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6510321693) (lf 936826793187803150) (lf 6510321693) (lf 6510321693)) (lf 3408193)) (node (node (lf 117108257235077) (lf 864777994169057310) (lf 117108257235077) (lf 117108257235077)) (node (lf 35738356211743) (lf 8855392024062220468288) (lf 35738356211743) (lf 35738356211743)) (node (lf 66528037642281) (lf 6494001601647080685604) (lf 66528037642281) (lf 66528037642281)) (lf 3383707)) (node (node (lf 105563922088088) (lf 1080956277062221864) (lf 105563922088088) (lf 105563922088088)) (node (lf 8560262142083443769540) (lf 792708304966385672) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129722695729) (lf 8707709972986590625834) (lf 62129722695729) (lf 62129722695729)) (lf 102265520603180)) (node (node (lf 1400875) (lf 123151745384492) (lf 1400875) (lf 1400875)) (node (lf 679955) (lf 936842190377320490) (lf 679955) (lf 679955)) (lf 16376496316) (lf 1080973874818842696))) (node (node (node (lf 900812294652502148) (lf 131948911886364) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1107986125593821334) (lf 14227767372) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709823778976) (lf 6494019607249497178132) (lf 123709823778976) (lf 123709823778976)) (lf 3375437)) (node (node (lf 1253401) (lf 1116979577059917854) (lf 1253401) (lf 1253401)) (node (lf 1581121) (lf 9150539936938691559502) (lf 1581121) (lf 1581121)) (node (lf 128108474212521) (lf 8781442902787499622436) (lf 128108474212521) (lf 128108474212521)) (lf 1008913529116033048)) (node (node (lf 125355601207458) (lf 1080956277062467624) (lf 125355601207458) (lf 125355601207458)) (node (lf 1695823) (lf 8781587002582412951560) (lf 1695823) (lf 1695823)) (node (lf 132506789224625) (lf 7231970450385677025328) (lf 132506789224625) (lf 132506789224625)) (lf 131952334995502)) (node (node (lf 59927477723179) (lf 13422362670) (lf 59927477723179) (lf 59927477723179)) (node (lf 974937) (lf 846774595876257842) (lf 974937) (lf 974937)) (lf 3219847) (lf 86871619387416)))) (node (node (node (node (lf 1204359) (lf 1116976278525034520) (lf 1204359) (lf 1204359)) (node (lf 61026049777679) (lf 1080969471201902638) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510288921) (lf 1099008060846669932) (lf 6510288921) (lf 6510288921)) (lf 3375389)) (node (node (lf 5301854223) (lf 16107044892) (lf 5301854223) (lf 5301854223)) (node (lf 67624193450035) (lf 9150449851752004452406) (lf 67624193450035) (lf 67624193450035)) (node (lf 7852597349) (lf 792724804620124198) (lf 7852597349) (lf 7852597349)) (lf 3359067)) (node (node (lf 10671579275) (lf 837756397210255390) (lf 10671579275) (lf 10671579275)) (node (lf 1663171) (lf 846753704886894600) (lf 1663171) (lf 1663171)) (node (lf 15772246187) (lf 7674638259462424887334) (lf 15772246187) (lf 15772246187)) (lf 136352529055772)) (node (node (lf 57728185999399) (lf 13825065004) (lf 57728185999399) (lf 57728185999399)) (node (lf 5436465229) (lf 10738565176) (lf 5436465229) (lf 5436465229)) (node (lf 1117027414004498644) (lf 8781532987974186729532) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 16644595832))) (node (node (node (lf 11074084997) (lf 1116976278525280280) (lf 11074084997) (lf 11074084997)) (node (lf 91882494649641645491191848) (lf 102266795671606) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 761883) (lf 6936741461720796839950) (lf 761883) (lf 761883)) (lf 3162411)) (node (node (lf 149538950479880) (lf 113254932774940) (lf 149538950479880) (lf 149538950479880)) (node (lf 35738222026797) (lf 8265069188806141919290) (lf 35738222026797) (lf 35738222026797)) (node (lf 7449944167) (lf 1062946279820984368) (lf 7449944167) (lf 7449944167)) (lf 3285391)) (node (node (lf 105014166282395) (lf 7822347315643144585246) (lf 105014166282395) (lf 105014166282395)) (node (lf 1646665) (lf 936836692550746120) (lf 1646665) (lf 1646665)) (node (lf 16040943823) (lf 7674638261661448142890) (lf 16040943823) (lf 16040943823)) (lf 1116982328389730334)) (node (node (lf 128104984289447) (lf 954865381221548076) (lf 128104984289447) (lf 128104984289447)) (node (lf 123709085573321) (lf 1044925282899525668) (lf 123709085573321) (lf 123709085573321)) (lf 8121032761) (lf 1008913531397734458))) (node (node (node (lf 1122313) (lf 864783491727163420) (lf 1122313) (lf 1122313)) (node (lf 8929061901273685835922) (lf 109964048269376) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101305045) (lf 7674692289463813898254) (lf 15101305045) (lf 15101305045)) (lf 3547567)) (node (node (lf 116558232961156) (lf 954849988058644510) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638576082975) (lf 1008916274136842312) (lf 34638576082975) (lf 34638576082975)) (node (lf 108807456308923179341512744) (lf 8560036937906308562980) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 89620398571544)) (node (node (lf 123158188531864) (lf 105564391079976) (lf 123158188531864) (lf 123158188531864)) (node (lf 8560262142083443769480) (lf 7674647250169005228040) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7584161841) (lf 9002866885365735079978) (lf 7584161841) (lf 7584161841)) (lf 116559171977260)) (node (node (lf 90068884532267570048622626) (lf 1008919572671741996) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1728659) (lf 1098971776962953258) (lf 1728659) (lf 1728659)) (lf 2015470) (lf 116561319460940))) (node (node (node (lf 11476770955) (lf 105557411610652) (lf 11476770955) (lf 11476770955)) (node (lf 31339772715033) (lf 116562057658446) (lf 31339772715033) (lf 31339772715033)) (node (lf 1892581) (lf 882786895388934164) (lf 1892581) (lf 1892581)) (lf 3490125)) (node (node (lf 10330573011789929414664) (lf 109961766567966) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362575929) (lf 9150666041026793046100) (lf 4362575929) (lf 4362575929)) (node (lf 136904835670185) (lf 936838887815708708) (lf 136904835670185) (lf 136904835670185)) (lf 10939105308)) (node (node (lf 88859811084653856798556166) (lf 8855446054063609479208) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644900102929465358) (lf 792711609138413582) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1085498367919390896) (lf 8781496952580097933360) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 12215148598)) (node (node (lf 59927477723173) (lf 15033172014) (lf 59927477723173) (lf 59927477723173)) (node (lf 1777875) (lf 104463000387640) (lf 1777875) (lf 1777875)) (lf 3178761) (lf 92369177608216)))) (node (node (node (node (lf 1335435) (lf 109961363914776) (lf 1335435) (lf 1335435)) (node (lf 3288719405) (lf 1117002666804314158) (lf 3288719405) (lf 3288719405)) (node (lf 15101272277) (lf 765699907113009166) (lf 15101272277) (lf 15101272277)) (lf 3490077)) (node (node (lf 927828394254614662) (lf 1116992771199516700) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 103916399648939) (lf 1008906378532192310) (lf 103916399648939) (lf 103916399648939)) (node (lf 7315693637) (lf 1098969579281874982) (lf 7315693637) (lf 7315693637)) (lf 3440993)) (node (node (lf 837756402512576650) (lf 9150422816960100646942) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 97926681115941660810297348) (lf 6051171642093026263048) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175177963) (lf 846767993437749286) (lf 16175177963) (lf 16175177963)) (lf 107212987285534)) (node (node (lf 57727649128485) (lf 16643981356) (lf 57727649128485) (lf 57727649128485)) (node (lf 6510223439) (lf 114359947853904) (lf 6510223439) (lf 6510223439)) (node (lf 7986896951) (lf 8781695117560772362300) (lf 7986896951) (lf 7986896951)) (lf 107214598144054))) (node (node (node (lf 13221601413) (lf 86864371630108) (lf 13221601413) (lf 13221601413)) (node (lf 16107577512) (lf 116560447045686) (lf 16107577512) (lf 16107577512)) (node (lf 614427) (lf 7674638246268285353998) (lf 614427) (lf 614427)) (lf 3211569)) (node (node (lf 12013707411) (lf 1117005965339246620) (lf 12013707411) (lf 12013707411)) (node (lf 1423172670715281452) (lf 8855446063959214129210) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 16577798375) (lf 127554087092280) (lf 16577798375) (lf 16577798375)) (lf 3482023)) (node (node (lf 855771900802187414) (lf 8855446048566051340318) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 99135754527527676485877828) (lf 6936714436824497684488) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7584211053) (lf 8707664936990316838954) (lf 7584211053) (lf 7584211053)) (lf 878307491728326696)) (node (node (lf 128104447385737) (lf 109956263641132) (lf 128104447385737) (lf 128104447385737)) (node (lf 1080987069898670280) (lf 792724803277946918) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 1121531563521933528) (lf 107215269232704))) (node (node (node (lf 40134926082057) (lf 360476) (lf 40134926082057) (lf 40134926082057)) (node (lf 34638441930791) (lf 123158187999296) (lf 34638441930791) (lf 34638441930791)) (node (lf 778319) (lf 7674728318260832927758) (lf 778319) (lf 778319)) (lf 3293509)) (node (node (lf 3691192343) (lf 10603577374) (lf 3691192343) (lf 3691192343)) (node (lf 12953575611) (lf 8855392028460266979400) (lf 12953575611) (lf 12953575611)) (node (lf 136905372803303) (lf 7010528450110397169700) (lf 136905372803303) (lf 136905372803303)) (lf 13087473688)) (node (node (lf 417827) (lf 131952670539816) (lf 417827) (lf 417827)) (node (lf 15772278987) (lf 7674692286165279014920) (lf 15772278987) (lf 15772278987)) (node (lf 132507192107217) (lf 7010564485504485965872) (lf 132507192107217) (lf 132507192107217)) (lf 136352529055788)) (node (node (lf 128654337392778) (lf 1080980466318344236) (lf 128654337392778) (lf 128654337392778)) (node (lf 102762089264516544363790356) (lf 855780695619387440) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16510730430) (lf 1008922877850550356))) (node (node (node (lf 13624270987) (lf 116553870065692) (lf 13624270987) (lf 13624270987)) (node (lf 66524816023593) (lf 131955623329876) (lf 66524816023593) (lf 66524816023593)) (node (lf 1876131) (lf 7674728321559367811092) (lf 1876131) (lf 1876131)) (lf 3457359)) (node (node (lf 88520954929289) (lf 123155906297886) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115691421873) (lf 116010289037360) (lf 106115691421873) (lf 106115691421873)) (node (lf 9150634525732254580904) (lf 8707709969688055742500) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 100066497314844)) (node (node (lf 1035920284480454790) (lf 100059182383148) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 131405666967751) (lf 1062927586781134862) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577880243) (lf 9003056039848619868208) (lf 16577880243) (lf 16577880243)) (lf 12885426211)) (node (node (lf 61026184060971) (lf 927841584031383598) (lf 61026184060971) (lf 61026184060971)) (node (lf 1728711) (lf 882808890453426236) (lf 1728711) (lf 1728711)) (lf 3375377) (lf 819738698689380376)))) (node (node (node (node (lf 7158066364012550996100) (lf 123155503644696) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362477615) (lf 1080977167783411758) (lf 4362477615) (lf 4362477615)) (node (lf 15101272265) (lf 1044923084010487822) (lf 15101272265) (lf 15101272265)) (lf 3440927)) (node (node (lf 927828394254614662) (lf 900825483422728220) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105015911276699) (lf 9150539923744552026166) (lf 105015911276699) (lf 105015911276699)) (node (lf 15638241477) (lf 855777398426681386) (lf 15638241477) (lf 15638241477)) (lf 3539297)) (node (node (lf 1279072875734867994) (lf 9150449838557864919070) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 1026937276495052932) (lf 7674512142180183867400) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129856700463) (lf 7674692302657953431590) (lf 62129856700463) (lf 62129856700463)) (lf 878301993499017246)) (node (node (lf 31339370061833) (lf 927841584031383596) (lf 31339370061833) (lf 31339370061833)) (node (lf 5436448841) (lf 134151157153908) (lf 5436448841) (lf 5436448841)) (lf 16712130743) (lf 1116992774085738550))) (node (node (node (lf 1006706695) (lf 864777994168942620) (lf 1006706695) (lf 1006706695)) (node (lf 1466419) (lf 105565599039546) (lf 1466419) (lf 1466419)) (node (lf 120960373571738) (lf 7674647253467540111374) (lf 120960373571738) (lf 120960373571738)) (lf 3326265)) (node (node (lf 46730922074131) (lf 8855193846986918133790) (lf 46730922074131) (lf 46730922074131)) (node (lf 35738356244535) (lf 1080969471202000960) (lf 35738356244535) (lf 35738356244535)) (node (lf 16577781927) (lf 1062952876890751036) (lf 16577781927) (lf 16577781927)) (lf 3449251)) (node (node (lf 106113677910169) (lf 11274666024) (lf 106113677910169) (lf 106113677910169)) (node (lf 128107132035269) (lf 7674593206973476683784) (lf 128107132035269) (lf 128107132035269)) (node (lf 7584211025) (lf 1062942977796014122) (lf 7584211025) (lf 7584211025)) (lf 10939121708)) (node (node (lf 8560081976655523119240) (lf 1080973869248479276) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1080987069898670280) (lf 801734201555959850) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 16443613373) (lf 109964249628744))) (node (node (node (lf 756688309476966532) (lf 5100634140) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 105015642841255) (lf 116561655005256) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709890896033) (lf 87970862792724) (lf 123709890896033) (lf 123709890896033)) (lf 3408201)) (node (node (lf 10671546515) (lf 86866519244830) (lf 10671546515) (lf 10671546515)) (node (lf 12819325111) (lf 1080977167783411788) (lf 12819325111) (lf 12819325111)) (node (lf 136905372803301) (lf 6936768495413189017636) (lf 136905372803301) (lf 136905372803301)) (lf 900827138058944536)) (node (node (lf 1466531) (lf 9150449844055423057960) (lf 1466531) (lf 1466531)) (node (lf 12249052440094493458500) (lf 7674701293364533772296) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 132507191877809) (lf 1044931877552980016) (lf 132507191877809) (lf 132507191877809)) (lf 105564055535662)) (node (node (lf 33538393350187) (lf 1117024657037197356) (lf 33538393350187) (lf 33538393350187)) (node (lf 9003002018649834406036) (lf 1062946278478807088) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7584096321) (lf 1117024662070427760))) (node (node (node (lf 9463480452) (lf 12214255644) (lf 9463480452) (lf 9463480452)) (node (lf 1531963) (lf 136355548954736) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 90170691354660) (lf 1990891) (lf 1990891)) (lf 3391829)) (node (node (lf 972861642219094152) (lf 7379517371482252951582) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115624304816) (lf 950367283447365652) (lf 106115624304816) (lf 106115624304816)) (node (lf 7449976939) (lf 6494019617145101828134) (lf 7449976939) (lf 7449976939)) (lf 107215269134364)) (node (node (lf 26940786663461) (lf 123151745138732) (lf 26940786663461) (lf 26940786663461)) (node (lf 936862535504150670) (lf 846758103201841172) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 66528306045013) (lf 8781496953679609561138) (lf 66528306045013) (lf 66528306045013)) (lf 1597516)) (node (node (lf 34637770743847) (lf 954865381221548078) (lf 34637770743847) (lf 34637770743847)) (node (lf 2023575) (lf 1071960074803331132) (lf 2023575) (lf 2023575)) (lf 3490065) (lf 927825091356885016))))))
set_option maxRecDepth 524288 in
private def p23143 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x46a738c0e31cdf044409e4e6d887a0a92735c5a505b21742734c3c306260f52733c02b010118ee363863a9ccb108c23246878d8e1a1c1f64e638b42168c2444e61876a107c23146778d6e19da72fc05301e539760298b0c9cb7030c0784dab85c236aa72cc59f0b69395e15c85c89cab014c0774e538a2e1712728c40b07521172727c2d51b5515b61e4856c8c4b193c3124e4d8d7e18f2725c6971c931afc3044e478b3a16642444e458a5a0df2721c2db0ba1388e22a810b08ba1a4c36380d5059e388a712ce250c3515e61e685789c8308246b74e3f87920f7a311c64d0c4604a21edc3c907b538f634e869a9c770424158811c9c73047471bcdf90c0d38d608380d51bb6049a70bcdb701e1019e06a8e1680cb019400180669c6711442e44e0789be381a718c52f1c0538ae2cd85850b1238aa717c0c31c170f0c7054e2d8b361742715c5cf1c5314a429584889c4f10a407e4e258d8e1a4a711c61b024d38162148e049c2710241e18e129c431a6c34e864c9c3f167c70ec42509d216e270dc2dd01c636aa70cc2df16bd385e22c82c30216049a70ac05316091a0635f86809c270f64078867f8cfe1b143034e118b360b5c2e84e0f8cfe1b1430e4e0d884237b2705c3d90d021afc309811c9c1312d42e74e078b36135c24485290b9d381606e80fc9c0716142c484888c471a743114df98d8a18426f6c45108c9379e30d86c70c89377606e85a504c9376e08e8dd18c361b1c3074d9f883616d25b3c40f08b9043e087813696cb01bc6ed44c1898212fc2004b5f8b4a17425a9c48308f2011c0bb4b4f806602125a5c49b09e52d160ae806f03b12cfe2d784cc810f128c2e44083810600140434b1d93122614134893a962712f42868ded02f52bc616589748d7b14240ea46af82be37e232bc4b9035e37f22ddc3f30b9d02de05b824782be091a126c15f049916ce09982e48adb113c1ef44fb80ea075a245c07101090bb63488656850701bc6e841cf8d5e1af42c041cd860e0f4c18b416b89f62d4c2b68b4515e2122c5a58159039e14042818b6516ce129c25e816b000605ec4ba81cd03e6261c5af82d305e6262212fc5b307e616ea0e7c48b1696073c5af856d168a07cc59f41cf839e2d5c5a9848b16960bcc5788b131311073e2458b4b09f62d4c17682ad0ada2d1457881591312073c5a78287130e0a8c1698b1d12e9073e2458b4b16a60bb42b68b4502aa2bc412f8b5f03e60a0c0e7425f89f615b45a28af109162d2c0ac897504be2c760fb81f516ce2c7425e804902f50ade2508b62839f0adc0e744fb8ada122c27d8b3f95e225d2597c5050a35178e2f1800096270be4597456d95e2379c24581591bba2cfc0d58b1303ae14242868d9f0ad92c4e0378b129bbb2bc42458b4b02b237744ba456d8ada2652578c48b169605645788b5703be07b45898b4516ca01bc6f94af189162d2c7018b13006a2bc404285c300e11aee35d86c30d4d366e0ac8d9a9c072d940f08b13168a380601a8dce8c731b0431c45ed8bda1832026c04d080118be32a86af0d790ade31782b6863f0c2c18f4dff82b200d40b24dfd809205da0edc17302ea003423c81da9bf712ac0b3c15902cd377e0ac8dde9bf302dc6f446298d8218a26fbc507087d18d611786290d8218d26fac159095615d40b58007049518c636186308917122c0d38de69bdf069c0ac8df502d211bc2388dee9beb000c002817708f2075a6f3c1591bce05926f9c50903ad37c60ac800502d5190625585e782b2179a317c62f0c812da62558b6382b205aa245c48b16d212ac0ac8b130bcf00d40b5448b967e05642458b63036a12846f3816889172d4c2d6848f031e12c424585e709992c7e185803d095a0c722f3c5e70a862d922f3c535094e146c282853b16cd122e5a985ad091e122c58f86a70bce1aec2c183d107a62d846cec30b007a12b418f46b982b212840b3462f8d8218ba2f2c5090a35122e589803916a605640b581650916128425581a716c62cfc6ce8b4516d216b40be807d096200540358b1d1bb218a42f286b9019e0f442c14d9d82b23674589806f03ad37be0bb8ded801a075a6f5c45307bd37a62ba824c9bcf00d45894de582b200f425681689bc700d40404de18a1e01ec0ec4ddf895615d4126800702d537760fc81fb163a2d9c03a8ddb8a1a075a6ecc155008608040b74dd78bee3756363861a813b12942e2409b8136003404e4aeb9272023c5754dd3808212c40b7493d927a13244e04dd18a12076a331c6b70cc513ee59f8b4b03e22d1227cc4fb08de13e2406c22d043e203259cc18b02fe2ce26e7c06f00f93736286853286a3043c00f434b86a20fc41a54dcb8a1610fa26ac4270201134e362867e88d3135423484d29b93112c1eb8dc7823637163408dc38d7e184a6e0c447023611746dfc6110d8a1a5233cc35306bd17ae2f5867887070cac1c14dbd8a1a076a6ddc459082a035413c812b1b7303cc6dbc61b0d8e1812081c429020103ee08183f501f50a6e14d807903b136d606f810d027936ce24e84f0913736c444d82af10c936c615882b5136136be11683a5015536b622c81071b4936ae08881369b5301741a64da78f1e1e342444da5858e36826d1c82314b609ac51e4da181b2049a6cfcb6716ca14e45a5407180da01c421f4d9d890611c46cdc03902d5) (q (ReplayFast.packedGroup 6 0x30c10d8e3b0cbb3ac417a464f927609744c4863b0d3619744bf893a8c1b14b43fc89a9135e26b402b80c3064626ac07683890626183419c864f0cc919761f985cf0a5a14742018423083a26f44ee89d5139e132c22b8323138e0e241a9831306d6197419b46198c9e1862468c0571137112c06180ed1c6e38ea31dc98904ba24ec4688eb3168e3a9c76086239362226c4ee81090c463ab431d4e7f88a23ada5a3c93b131223444bfceb3127608a41198b468c77200c4bf89a30582165431d48d19312097449d8e811cfe3b0475389b111360424311827713b9188e75389b111a20b0c3118eb89d8317744cb4eab8a2e122273fce65132609744c48ead1276111c2ee89b5134e260c08482b104d239fc754c6470c231b14308811e9d4f11447304e819312097449d869b1d0226f44e089a908a2118c732827702120ac41d988c9137211641618ea69d03262412e893b1d8211442318e650766231c22c81071d0226d44e989cb05863aa2740c10708b20e1c13b84cb1d8616941148e811b4a186c3638eaa9d033a044cf4ec38b9e156c2af82291abd3b0649d825d13121a6c4c9462388b214b44bf89cf0436024c3114ebf8712271a740c08f1d011a6e34d85dd13811a6e75f810905623b0c2d2844708aa3b04326869d0d363942761c4550ba2173c15e852d1d861a4c34d86c70d3a186c3268ec11d5a177446a898313a6024c0944ec38816111c22a85dd08ba0e444e94ec18bba260c4d382691cfd3afe2ee89b49d7b167c2dc4e8180aa3a0275cc5cf0ba616941724ead85c62d7a586c3530716103422a84cb06260c8c19b836d0cbb19c432e463d8156067c05444c987860f5a12ecb0d0246097431e84c909f3051c70644c99d7224ec4c4863d1d662c3412e845102463af475b841f09f23ab44e089df099208d46af4ead9d720974586812308a2262431e8ebd1d6e107c11a84f912763acc7564ebd930224ea75cc93b131218f4586825d08a2048c7308eb707e63ae475dc2c912e93ae64cb87f5131625d42e780570a5a36ec049898e9d6f051c2324eb384ee09d44034e5b88962c760618e128c7b262412e8b0d1cb618f470c8b1c8c7b24ec31e86b3857a38b231ec4510c7a260421184630d660ebc75946b393020e1c228810708b23adc17a82ad0b96262c4ca85110b36386426485cf130a14746d285530d66186a75bc10708b21914363861b1b5a04a40468e1912ed3ad602a80ae8c7b108c29a863d0e821d0c7154eb3820e116475986c70c3604a44bdc08d011e25ea759c5f7131e26340478e829d6337e43234e8d8a0a398a72dc99704ba108c22884631cb608f449d8989130209dc7464eaf927609dc4c084f91d5b176c4df84cb1abd396e1c38b0d131209742288459127639841d98ead1382274c4e58229011e0c8c1a98e5b1d053ab6041825d08a239845868989024624ec1148ead1372023c119809b16dd3ab611480551d561b1c30d8dad1d5a023c740ce81015a198435f85fa9d5b38644cf4eab80aa17dc05744c7898e132c4df4ea98452023c0948dd71d053a9e114808f0c47188c17a4ea5855a0472739c3230675396e1b68e078ce217da1efc44d023509765868107127609744c48e071ce6200c13a80d51d4a186c36386050c1e396c201840913aa0f242c589c7089a0f7a752cdad1c32268a72dce5b01e2275405e8e99883637aa739ce071ce6103c3fa4e739c3209744c48e991ce63a7420d89909ce72c344c48e07020e097449d8e9908b238b415e8e9d084a39cc1348da501b2186c36386051cb61fd2739c45913361fdc02b827501aa39cc0794e079c0e264a705c44b1c153a8e2ef89949d4310a42da4e9f8b162642703c25d131210a474c85df0c7b1d043a189950b3638b42e78e070c7a16c274ec59b0b693a6e18983369d331d043a185df1c56265231ec5550522171a1f3c7510e9e38aa12ec93b161a041c4c483e713ba09dc22c8e1912fe268c164816d1b4a165406c861f1c9a09721f3c9891d320f9c2f4c5df13bd000600086910bd10f9e74c8447161a26240838459127638644d382691b4a0b1c06c861b0c3e1b1c35f86930c7a260c0b6825d0b220f9c2e7845d139614b41c589d29d3317744c44e9781aa03c274ac5550b8d0f7e22985c907be0ab405e811c9b4311641688da09d1f0cac7224e8b9bf217e2586ce8b161a2302463c8d5118e24ec211846304523a3c2ed88d29d1f0e1c73083b31192233402a8e810cca02bc300c64f0c012c3649d89891d1e38340a08b0d1d2709d43fa4df39c9217ea338c6c70ce12c362288e8f1c1a05044c4893b04522c3411e8e8c961b24ec73080651be6020c5864e8f931224ec7478277132d3a4649d82291d193a3e49d8989045208cc746c08317a52d1e49d8065168e37ce02880550ff51ace36386b281eb05746f940ed81ea0fa40764e6588a205047324e8b9d162302703c59b1c5616c42bc8e069d1739f4744c2e11c5918ee06b816d1cfe097431d86449d0f39243244deb879237aa742c397088e11541a98e830bee17f436386b70ce21a641b683e508b93a0e1c780aa9d03132c208805506460e4c19d4e7f84360b1417a4e7d9312265c2ee89929cf7176c4ed46b58d6e1ad26f5c58b1bd52606115821b130139e62048e5a9cef0ec41c14e758d6e18ca739cdb7024d370e22686091b86) (ReplayFast.packedGroup 6 0x174a78ac4a30b1d3c4e28284888d131a2417683149d9f023c76781629e2313bc2dc4f0f886e0d8a76ac04f01d63b52786c08f01513c2e04781249e133c24400840f13a93c26204840510053c1e298852f09113c1671f83db0b8a031c252831c9dfb173c2e8851d057a3bf41b74f03820e049a780c32d080138260478e088d07023c71a437186e21a0c1b24eff889219e434183709dfb19ec31281289df7183c6ea86711daf3b5c09245399d0614e41b14ef99baa04a277bc4a906313bd60478c1c9de702f407f4ef1820e047227bc51909ed0c6e01b831a9ddf0ffc07e4eed86461b1a775c4291dd313ac2dc4ee7809205ea772ce2508b93b8e2cd85ce9dc30fc41fe80fe9dab3b542644edf8cee1a6276dcedb07a93b762648edb89a63b6634a845c9daf0fac1b64ed586220d32769c2ad02413b46166810b168d3b3e21b81249d9b011c0de4ecb9bf2046a764c0d704e639e2763c03706393b1635e81c48d6f392435b4ec387fe04da71cc3b11c713af6275825e9d670c8c0478eb30d6d36966d283d49d67198419d4eb1883e1192757c311017a0f7259ccb3901d93aae17085d09d2b018400780c89d2719dc3104e918b96172421f84a30a0e146a747c43706bd3a0633f80ec9cf70fb4331833a9ce300540644e518ce20dba35bc61f0cea1ada71dce630b9d0dee6e5837b06b138e6195837e81e7035c13980f29c6b0c8c1b645b7894616da042c06b010938be21084629c47035408381249c13046c6fecdd102491a0e33686829bd7105c6f64de989520c726f0c45108cd374e21b836c9b9312f40bd4dc18a22171a145c28b08711afe22680c31cf20c4c35f400180021a226dec49f06390d2e276834a9b4b19fc0774b67889e105c2314b398b560f52589c03d095a2d8a3fcc52d0b9d1b2630685ce8d8f0d4c1b546c5888e2742361c3fb0b711b0601d831c8d7f19fc26446bd805a00c41ee46b788ae1fe2358c4591c691ab62258e2e87870f0c6e4445588aa3702355c40f1c451a8e1d88e8e8d43115472841db82ba076a34ec15d0d791a460ae8b1287b3062459c42438322374a0eac15b03a904a622c812882af055c121416f82a605ba0e8c15503a10c561838314862f0c1c18b436d88ae0db21eac3c307b10dc61e183d4825b1164096412588b20492095c45902550dbe22b837086d7115c1b5416388ae0dba0a8c15102c517fe34e85fe8c2f1a7430b46538d86194a336c6b70cd917f635b85fc8c071afc30146698d8a19a221cc6c7087102ce36380b28c87190c364468f8c861ac2346c6430d551966321865886531a4419445f38d2217ca236c6c108d9178e36085e28d171b04356446d8d4211b2344c6a308d910e6347843887db1a2c1f6465b8d1a0fb2301c68907d90ca632d83288167180c0594b65896205c60a98170968f0364093c459024d2746207845d88aa11724e7c4591b49271e2148ebc89f7057427d49b382b637f24d8c15d16c926b60af8de8935705746de431986160c6214dc15d053505a60ac816882cb05640b2417982b605e20bdc15b02f5074e0ae81d282ef056c0bb417582b605d20b9c15b02e50f8e1e483e287bb0f241ee43e187920f821acc30f06b10c6e185831a863b0c2c18e432d861a0cb24d4c15d03a907660ae81d883af05740eb424f82be093a125c15f049509260af82488207037408142dd85ba39c24c0c5a10af10a0e0ae82828caf056c32b48c782ba378244dc2bd0d9d1fe6092843706d91b46207845501e6392c5b3466f884a18ee27485b08c37168c704460d8b1a161c71444f78a2e398a25bc4b709ed1826195840084ef166c2dc425d8d3a19ba11ec0db1b5508ae71c80ec80af24ec12e898904ee186c11e822b0836108421280568457183411e8e2d046a0af413b898904ba24ec74986090456261c158863a8aa716c42e284c30a22154a304c60913651b3e22c80d5024d18ce22580c31c7508f649d89890c1a09dc759823d1d2117a640280c313ad09de306898904ee10a421185e91cf6277213bc25d04ee166c15d85cf0c3616d42dc85850b1212d44c987410e86122422885050b95186e4c485df0c1a265213bc60d131224ec2f486cf02121b4413b826913be27744d3822b08a237b42d2814108c617442e788c7070e0af428e84591136260c094861b0c421b1c35b85f70c6602b40c682108da3262436782b1021218342f4893b0da208ac3fc84511bda0504463845905860bd432286c70c3604a42ed889b811a260a3fcc5db13b91b464c486cf056218342f4893b13be276c2288ded0282118c4638981047a0e1c1618eaf05ea0ebc32589d10d6e023c2fe80aa8d9f09744c4860d136a176c4d945e98bba17a2304c2b1100a260417a80510c92226c35f89d70c1237ac05e80ec8c4702f407e460d931224ec31187f908523a4c31187f9080610a420d8989084224ec12e842500ae111c1f985cf0a5214ac306810905621b44367897e8cc31afc33043d78786030c71d8dc507ad25fe15d88d08d9f15ec701874f1c5e1b3a468ce9504bd015e4de89b113aa200c02b827511351fe6311859b0b9e16d42c285890e821d0c71446d18da21d44468874a8d37122470185990b61193e28c8eaa8c770aec6ac46239312097449d863b07e6174415e864f083e109c20c8eb30c463acc22385dd100e26d44ec89830562))) (q (ReplayFast.packedGroup 6 0xfcc6f682b907fe174c7358f73060608c47b68c950202094c64d41019eda040469d4c959eea17644e441019eda09542d78c95035a06bc0808f691a953dce7b285d10b4639ac7bb82531ee53dde73585d10b4605d47b28c9504aa32d27bac9ef0392292279bc4531cc6163479b85c49ee732d412c817519212bc615c8af1130d3d4e0c88cc695e3043c73585d11eca26141ff83f306062bc4129825504e209cc64a893b0fea06b40804af195e232d2087ce2d057239ac2e883ff1ee628f40878f529ee739ac71682b91ee63d9264fc2cf193d3dce7b98a3d196a095464a85d7001a3d4a7b9c8fb147a3dc616682d114093dbe0d981649edb14344d44f6b949217645254beb977e2e9c0f28bea9d3f3cf47168e9e9eb70fcc7738f5f1cc6004c7ad407180e23ca403e4f699ece3da41398985039228ba7b4c7f50392204a7b3c9e104e6202274fc997147a293474f89f29ecb39ac15c8f3d01062e3279bc3f31e6e0f6c2528f5e9ec7265c4c98f618bb226527afc01b003a398a7aec4a702cd3b9e004800b1cc5048625e8ee68233046421781209eb7032400f830b07b93d6622985190b1a17127a9c99713e629340e982cb1ea53d5e0b18f55885a11727a9c1c9193d3d4635484ce9e9f15cc1bc856a9e9b00e41f14f4b807200f41ee4f4988fa12042994f4788e214ca2ebc17b0b4612f42eb46c98c1a1b242b74f458b961b242e44f4385460a9408a81d69e83057c0ae82a30ee53cfe31086770c3e116404783230c0610ce219836c9d9718742268eca9e6f0f6c79b8e3e9e7b09242bb85d09e6f00ec0644f35887a0a9a799c39f01513ca6019803707b91b2627b86c886a3126c0df40df81be04ec09c80e106a11b4601a89768ae301ac04c43fd87521b421d8c3b10a5a15c219bc3130646110c19b43f5822204e209bc3f507fa0d32086c47f0b1d037e08680df026d3c9e12485750b91393e06f8e4e93ab092c00a81d688ab101422583a308ba115434a84370cd2134c1b189d507a93c961bc83bc9ccf01bc7334f1586a6058a77fc4511c2d3b0e089824a8c6f035c31b4e178ba216842e48f150b9519ae0618409020e385a232c66b08ca0fcc721466b887a0b6c7618e42866f19e477f866b0cc216a419b4e7b88ae0c8c73d4b1d8896035c58e4f23820e1b3a78dc41500a603ca78bc47f0a353c4e0498f099e5204b21b8c44906260dc270bc0d91c2e2d1a769c1c917893a7e16581c91a69384e1fa84649c1338247288e13177939460ee81e91785384e0f18bd49c132e944eec9dd1745351e0ee81eb03d2351a6d2c1e303ca35b24eec1df1755276e01c8b68939327c452581c9132926d606a8e170d9d1b4602986d0867b0d0c19e8400905b101420484071059269624e8f3492ef129c5b1490981ae03c2264c31309911afe00281d68c6f035448446318766119a117c22f0c6218da137c40d08a908ae4c887f5131209bc42b822b1cd63a9c2288409028625dc4d288c311aa232406b82730d7e232a4d2c0c3089637042bd8e57134a27744c249a5934e26d416685c9055a1ac24bbc1430842269426e8dc0845739ac115426f84de1fd2068ce251e39033606880070199226e1d184548c3309cc461426f90ae3c24137898911363cdc73589930186112c0a4861907d6035c16d85d312ee272428e852d0af6267c1ea83970122394433e46198896030c4ed83d51b4a1a140288619127608c416d8ed305fd276e16d857b1393112c2e9852d13923cf4791845c93930bfc2ac85c6934b1c443898f249137112c4ed8e6b134a226c4ef8ec91c921a5c22e83a31391226e7168f311e660bec469857b113537f621284e9068d226e08380c308960f54356867d055a375444d82fe84df09bc4c84dc785720b5c78b8e5693470014030426f931209bc42b8e6b1345370608384090186112c6e383d493ab15ec6e049a38fea14d4115c1431182102406184510896041c06a89a313ba27544cd80531b4a15ec2d585c9055a08aa4eec0d5020e030c22582731d92384c303857b1bf2047415685c89007114440149d581aa041c20f8463075e046c4ea899e9347035420480c308a2112c4d189a713ba27040298da501de15ec3028e571baa3b444da49dd820e107c23183af1c12274a4eac08f1bf9268e06a81070812030c2258e2d1e660af42bd81271c1e0f52401c4211e2513762bd8e9c84df262413789d51e3614d474f8f3284df26247358f371e12215c13788030bb2201a137c989029227744d180c3089617641d687570eaa269c16d85d11e3a035c13785d307e60fec2d086950d2e3cf449d84d31c920f54077857b00a6171c4e0850509b9277606189930bb2269c06b83ad1e4d268e4d1827313b93cf634b8e490d2a37e4061844b055a0ae408e8109136a3b244cc4f3b86fe373279bcf3713113ce616982fe9e6f3cc40a44f358936171a799ce2d05f2097c2e3849b0b8e166c59785ce9e630b6c7164f2f844202b2796c4ef07813cae28681d69e533a4c1b74f2781e2392c78e4f259c56166c71685cf05f22342791c3a3072e270a018c031063d3c86187843e9e3f08c417f49bf937e14b44dc4f1d88861172789c59b1c5a173c17c8e9d0b72172c2c48585096a3c4a78dc5d913b13c661ff813c9dab0b44046812a89cf0b3c09444dd9daa137427384889e2f172c25185d11d1a) (q (ReplayFast.packedGroup 6 0x12f42ab828c974f0d0458f4b3b86460e441b647cd8f9e1f3400f47478aea092a3a2c02b01091cfe20d84530b160f6a308c38f1e190dc620383708b6f126c2db43e58092175a165c3e507d61174712812683e71424253851a820338b42e885a1020207cc308847518da07cc308848108ea174c462848a83e70574080815f02b207cc59a8ba717d204040ae815f05461d1c735874505961cfa59ac009002e01f2308c1010c220bfa599c4a50952171a19bc39b066d27564ea81970316068c59949d593aa06740c28b3a93ab3d4c59a498f97f62f740f48bae929b14b41dc8572912b176444a493d8bb221e2263c93b098e24f44ef4611992a263c08086110ba20fcc04e8e2d1dfe3d8a308c5d107e6027408089a507f6174c716852d0c2215642af893b0b96171c228894c931f3254041810113aa128c2e48471094e263c79a81f31cd63cf45d3cba7177e078c5f34bad97f2078c5d6498f820217442d085d31cd6263a4eac47103e604042e885a10ba639ac2e585c70956020c5f5898f93aa263a5f5cf351e7a2faa64ac1010ba216842e98e2d1cc61414636c5cb0b8e114c2c74c6997fa2f0c0f28baa98072f2c0f18bb097e306140c58cde968b15545a54b0d97ea300c0f38bc4931f3d0c7b64979894e05a2146c3790a6508fe2028eda83e7040411f845108a607cc2e885a107f60fcc2e98e2d051a14b4308848b0ab215742af893b0b8e163c4a6c4a9068e26444c98997131a25d44c7898b01222c32308c1011e3d0a3611f845103e638b47b142598b5e2fb2068c40501a108fe11f85d3051a09647b6428d847e040415185d10ba6172c28283f31c5a385c04e8f5f07f218441468dbf00320c3c21f8117027e0c02308c1f30e81122e08082fe83e708fc08085d107f20fcc2e98e2d04b207cc70b85cb013a14146768ee70c22122c462c5590a35122e2458e088c23174c08085cb0a0a05740ec8019051913ce0a28dec84a7269427941f39cd6174c080823f04b2094c22881f301060bfc30882311ed518465178a49148625341d182710bb22fc42af8a4a85fb2e240f18b8483e708fc12c81010ba63db404181f305020a1c5e2428d820217441f985d31c5a385c2e5809d1d19096608085d3054a0a8c08a8f2a84a708fc0808e2d0f1e1e341298e6d1b8d094e71688910202174c52682b31eda020c0f9cbc3051a2fd2080ce2d03e604044cb821713e5040612c81f30c22040417e82b90ba20fe41ff83f30ba638b473588c5027e3db474f889104a609546868823024204f45eb843d00e2033453c80c318d923160f9861102020bf473582b91e7a38b44bc88c51aad25e612c861102020bf4129808317ad09660f981011cd60ae479e85d31c5a265c12c82fd1eda3b64526425983e639ac15c8f3d0ba638b45a282591eda25e40418bc098ab030c53c4979851a2932462cf7111f509667ad8d011a7507ce308810105fa39ac15c85d10ba607cc09f8145010609645e988c51eda2f040ee81e1175233b45f948c5918a27245f748c5918a2fbc168897884b33cf412c8bd704a62f4212cc2ad04b2261c42b88c1132604247688447021d096679e85a107f20fcc2e98e2d1eda31544e482590b5e16ac64a8d4b1a9e170424e858f00e22f1262ac21713c509664e48259002e00243ac807d1da5272616682cb11ad09662e9852d013614a42d785ab04b207840e488d70eb627ac27b808f18a9096669a8d4b1a9e095424e8d051cc6004c2eb41f38c220ae42e885a10ba639ac6a981f304e209cc3f788130daa1b5c3fa8f6d1ece08644108e2909c63da416585af1a9507ce6a98101057217442e982e704b2272463481f313c531a640988810ee60fe46998ce90a0a170c6df829b18d134ce4098881130e07ac7b68cd31ee631a60668a47018631a2674cf6d1a7d2d166748d330a1a2d145f24ced8a0a129c7738b6284b3354c08082b90ba20b9c12c89c9939205640ae874119da077469d49c98b420fcc2e98d731a763d6c1158743013a3cdc71485051392152c6c34f5b83ba07846768d870da22fba6b9c5d31a0314345a28bee84b3354c3088e6b05723cf41658d731eb609641468d010bae000c006807d178136fe1f98453013a36fa7adcd3312ea33a60ee81e119d235f43688be49ae73db42e94d538c22040417e8e6b05723cf42e98d531ae63db476c4d739cd6174415c810105fa18446a983f90ba63da47ad8d2d0b560a6c2e08d729eb70b2c7b34d539aa609cc4094d539e7a174c6a98d5b04b234240908c331eb63db46944f5b840a278a04ec4530b1a02741ed4ed99aa6356c1468d289b7f3cdc00c8f5a993f1174633cdbf023d2bc66fc8ed88c2339ac08082fd1c5a28f43088a3b0ba60ae44f08a2f130a072410c8f6d1a5a17641678a39028623a2308ce6b057228bc43f89850ede1dc408082fd055a17442d085d30a5a38a451a89e11eda3d640e48a3708961844474813f1022033410b80c318cd184608482cf012604a4087c6110c39040615c85d31cd62bc40808a2f13c23db40e4810f193e23a2087caf11eca0404735894b0ba6043c2e883f31bda28e42ec8a3b13c2084c2968a3510fe0ffc09d80891d0a28ca14dc8c70a1a0a6c21f4f7388a60fcc0ac8f4b16c611c423a8f369ecb39ac2e883f31bda043c0808a390bb20c0c1188a3a82032bc40878f650ba2) (ReplayFast.packedGroup 6 0x101c2644071879201c2782c4531e093cfe1c98f3e9eab102c1d4808f1ea91b0e1f886c29fdb023c0468a209fd70b1c16489fc99db0e5c7f38cec9f5f023c7d781629fd306bc11d4f5586463d527f3c3971ba53f96049842e92c7014c4b14fe3879e0f341254fe180260064186809506fd3e6e26f825e9ba719c46ea808f025604a41f58dd2826f017409b4f979f2e2052270c08d1f35136627084d8826f109c09b80fe89b313642444fdf845a087c5014f2187963c827eec22501550d56276834680030d540004fdb8ca61a9a7abc08f1d9f3b3c1f5836e9e5f023479744e78216139a7aac6211baa19dc3498f5506d910be2e785d10a3a0af47ab8129085e10dc22e8edf02c53f661cb844508ba1a4c6ea86711fa53f5e217845c9fab169416c85d49fa70d4c76bc08f1dad3f46338869313a13d5e3108dd50cee1a4c7ab44e7811a139a28cc5cb0b9214642c74fcf88a638fc2e480bd055a0ca21c0c3a1070118367ac860d130238a27e6c2b313113f2e06183d49f93002400d80c89f8f3d641bdc37b0ba12ae61d383a115713f160f28c9c9f870c4c3e84fc18c363efe2788db30b8920961368279104927d616389f49f7b1a3c3164fbb807205927dcc0d9058e04aa7dbc26d10fd3ed60f683629f6737b41f985d09f630624682433986460e2419c44a5894a128c1ed4faf8cf618940924db981aa36e4092442d885a047a7c6cf8d025102b610f80ac93eb0b244fa486d85920b1c4364fad809202527d5cf8b0a5a0ecc21d837d07f6173a776c3891dd93be613c89b49b973be43224359887e372c1ac4f9186223e4277dc08f06a63bec08f484b8452212a2f5c5eb0c993ea6136827910213e9e3008684943b28a42968a1c9f4b0b942e84fa387662d9a7d0c0931df93e7e1ec893a9d370e7474d4f87883e3e1a6a8c1c91aa13e7628783588cf30e3c33c4f9b843e02aa341c39f06a61a0a7ccc46f0a6515b620b856c9f2f09cc5184f958bee02b27c9c5f701553e4605e8efe9e53105c79483409f1f13145274f8d9bae02aa7c5c52d076616ec2314f898b4a173a7c3c3af08c513c624d84f09f0b163471f4f8385920b1c4fd4e93871a024c0968e930a3d3e0602280948fe701543f94f7f8aae173a599cb330631094e30d82529bd337cc05645e589461792241c03912ed11de23b84830a350d0620b856d1bd23bfa18ec3410d7a0c7278bc515044e2f7a1b2c4731e2d0d861b0842d06c936f619f8dbc9e17023411080aa9cdb0dd421f4401895639b2131c0d51e150986131826108013df62d285d49ef7128c25283e29ea312ac0b443b18a5a0ec21b8c51106e10c261848f5087631a8c1d8835709c238ea7bcc2d70ba53b3676681c49eef0b6417f4ecd9d9a01824a6c94d0ad53dc6046821701552b1615e810087030e2c562432b87020e1419583c0821b11c40864f6f811a04a27b5c82104e628ea28fc51f1e293da6001800501293d961a9808f024a3a4c1b64d7d9be602ba698cce51b4a34c269fcd831a7e0a1c6be4ef1861a0f2c20048b391660e2c45648b387120e6c4594eef97c60f4c5be4e1387e63bba38fcf5d02ce12ac2e2470982be056c1334707849a099a00fc7070e12007a37bc6f90dee007a38ec71d0e3e007a09cc139027610f47094ed58b4a168412544c98892132269ac15b1a693946226811e847f110c11f4da583ba36924eece5113b90f1e06c8ed481e710540794329888e3bc2059c3c701650c261848328968b12d45a24f63805e3dba7afc07503a53d6e2108e9c9dbb10142218edc9dff105c77f44f3884613ca232c14308c938be2288e2e9007200c706437b8b4238a42e9436b87220c8c1b54077887e01dc1bd4f2f80a63cba59dc35316753d4e1e5830d0852166c2004ccf859a0b3c3ae4bc7882e113c1ed4b4d8e121c0c1b887009683166c5f449d5836605a21ecc9d5169a0f6466781951681135609b84d4975b2eb45e34f4383c62c2279bc231060905860b08c6903de300a722c2a1087d36a66b08d3f03d634a26b0c1dd03ca3582688c42706160c342768da88f97169479b47c1870e37f43e5838b07361f023e5c7cb07221efa671c30f061a39125a6c9d5169a338c0c18d109bfb0c2c1868dfc9a4f110c6338ce88ee3349c2ef84890ee21df279ec42907960c342cf8f3781ba10023b8c30f0796007400c810105ae0b6c08b843f0dea114c2208e6b02020b6c16b82bd0eea1c6c3b887850efe04245a3840507423b92713c0db1c4d049e16d810081a303440934f1d86161cfa786c4251e21197632e86329aeb10a474e4d278f0e122267ec5d90f0d2d866ba8d27031205fc5b08dc719f93bfe22783dc8d5b10243564ee780ea3caa76dc0031db300340404037806e0c7e252831e848701bc07a415382a6090a769c47903ad25e601a89789d3f01bc0e94e8d894239b601a81689c4b12e40ba4e1782161b3a19bc411066d371e25081b71b7f00bc0b44d8788f2146a6b9c4b902f1074628081d09aaf12f40ba4d53809205ca504c08f141134d625c8d349a9f011c0bb4d4b808e05ca69dc047051712e40bb428985120a2a69ac17700261222682c0411a0934ce25e817682e301040b84d0d8086083c682c4b302dd340603a89aa99db1a4c674c4051e3932562678c6d8d1a18b25f5c4bd13652fa621485b8977f142427d428d8a0a)))) (q (q (ReplayFast.packedGroup 6 0x13447ed8b890d4e316c01a81cc892b14448284157930e2c4c63d40b18bde016201fc0b102ad008e4c38c7b007e14444c38c7b182e008c256817d036a328c24681a7191a12c45928333193612ac65384950b5a00e42688b890a8f1a9c0e6c653039912b6011898718f612b435c8ca2895b261c63d8fbb182e2c944c38c7b1bca3284199849598b62c9464d80fb01d6205a011c98718f61444827803502ca261c63d8511209e00d464c8b69194e125460b8b2502fa008c6cd84a1095a328c65083330a8e073417686a9197611a20e6c02706660c5c1e880cf002a2d3a011c98718f6305c5928c5b004600fe58f8ca08047008c0be898718f614448278035039a19642fa8c9b01d600fc1998ca3056f12842f341cd8046261c63d8511209e00d45b48ca7092a073419982b71945305e4c38c7b0a2200bc6e38ca3091a31fc64c904f0a8e2da4653905502fa06a46468c9b096216b426686a50c52400c60b5055805e059263fc9871ec631ea4c3c1e5130d00fe02c803f182f021460b45f198fe079464d44ab9bf6276c2558b690bce008401e802f02fa2de48278b9b172a2c1435c81a7092e2e645c38b8f066612c402080eb00b217c42fa8fc58ca61a3418a8515099d321e5c88b8903ce2e6a640cc7b190e079c6404f4d9e9a07bc7e24f4d994a078c65f4cc5896240aa4eac02f13a931b663684d0997716b464d4cb7996e32ec2d78cc4996f16ac2d48cb6973f020c829905720a23d342df8b9e9e9b020c829905920ae41540178b05007a2e5482884a71b362de41e98f5d02fa3d3411380a7172e29dc2ab8561173a2e6425785a91fb53d362bd85c31e9941665c481dd1709415e5c881df171141564bb9050a0a7020c5c550518106413e5c58b9b03c22e22216c08f020e089405585f70bf23b5c6fc842c9d0f3a1c17a4f11884a167c788504d809202627a6c03d1e99412e0a7814d01b639ba824c44b01860b0c15886b0a08f014c1c980a886df0c8c1c9836e815b013c0565045856a085417a50438b16106c74e504188963f2a794c44f082e39443098e4901de02f435e8f29161d18467e985f70c2140fe0158ed900c1046e22580c3023540f62128e9c9d173a2c08c445582320ab422a503b828637b2661cbc70ada00ec22784171986118a81cc38716cd19e622686789b7b114c21f40c788461144231858b0e7e3a640638cc39b7a097a18dc32f06260e7c5cb831b19851d1e1118eb482270a8c15381130e8d13868188dd709c140de2fe84e09df7041c1c78efaa06b3f4c307503389ce0e8c772503185923dba2ffc5ff0c9940be24f85b0869f10941a74ff789223fda816c11105c20a9a815c16f18da1332703c3531c0e0db2108c21d042140a615e85d080db01b403f415f82be0574155502791de0c4c47a4e6d879a09324fac21f145923f64fa8e6d11fa0b0446c4e6d857e0b1446d49f5858627d209ac1351cd940962288462a04738647b685ce9b4b3bb420584450ce9335666a8d471b4a34aa66accdf19ee078466a502188a6172280fc55d1dc540760418beca03712d428287708d7306d435c4f0986460e4c0478f08a0332fa424e8d74a02f10a478850158ab63b8a809c13301353f6e011848f06660f4c18b8fdb09a139ee0fd85248cb70c8c20a8e7b0cb616bc2f68e5e88b3114422c4e0585ae0402081ce05020600b40674f1386463c4a7e6c0cf01fd3b7e27b85590b9d19d676f845c8c0716dc28d44599f9a38ba096c4590cea19ec3018625025901de17085d10ba60ffc1fc80771cdd3f362cd8f7f1c5617127bdc1031c0a0374214859b1d3a3b8c4e385850b121abc25a848904ce06c45a940f181ae09cc0784ec78842166c2d846bd889e1af41a04c698936097a344c3070d11258e1588fcc8bab166c2ea43e39ef60f8c71f84191d8d160e25c89b2893312642c147f38fe601444b147f38fe620aa317c35d06620c522c1c3d3039a18bc2c14c0398d2300c0f38ba282a3124c0a8415784aa055a484c26b1211397e2098e5ea02311141d189d09f2701142b84ecf811e3b3c7c94e819d0213227e9c6711baa041c7e9500f80ee173a806c42508420f021abc3570709402e0078015013102d605a8116a01333f43ed48b18886111422388b095e314cc2e74329881a111c57883289e3307140de804702f518e617081110ba2174c1ff8ee70279055e314863902e211ac0ab4c8b894205a24c3c08317110a1e1438986975715d41244545891a12c419a8545099d175e2488153062a194c31543eb800a02621f2cc8b17550cee03b8f1881c3175c1f280e1027903a620983eb01d20cea108c16d04213e6e2ce85990912380c7cd50078a5a3b8a802c00d02ed400e02181f902dd322e645900303d22ff2801cbdf191707bc0f58bd497572ec45d281ed1755320e6458c5907a6320a800c4c11e013ffe1738fa91b453b5e3388dd51dad3ff61a9838f0122058c703ce071d053fee22985c49ff302d40644faf85be38b221ac3a31dca0f1a096c435025904ae349812a8a730d4c1c7808f089a041c0928faf0c3a188433485fd0a713fde19983149feb166c775450f8a1e075a7f9c0c313693fc606186b09fdf042c16181289faf0af40944f5781ba167c384412b825604a41f48fd69d9f19c46ea8f568a3f023c6ea86711ba60af42ea851d1d9d0e361c6851e8993) (q (ReplayFast.packedGroup 6 0x16647fc8157091107361268264805b00b474a40b7839a26247358985039a26244c980b712ea049c4608443080a10d44c641cd839a3a8c4c941cd93263b040e6852d0a52264c2ef82e7016e0f442cd8e1d04b60ca42bd85890b0a0aec599824107da2fa42c6823f01861fd22c6c6f10dde38aa1f6c4eb0aba156c49d80571a6a2d8442e831310bd0ca671682bd0b3638740e6852d1326177c05b825f1d42234412084eb0bd625d4156893b043609d41f6425b9c320b9c12d8ff5085224ec2d180570b61096e744825b0af6073429680b713261fd4194823f0f821d0471543298186215a12dc59b1c3a073429689930bbe0b9c12f8ea1048213ac2ae855b029625d449d821b195907364c98ee31d8102de0e680b71322264c12d8e7d12ea264c194885689b3111421a43299c0a049c2298593132e1d041f3810105f20bdc1568453024e38142c984471cd6161c2c68e290d92173c1c383f307fe13644cc88c30d560ca431187f689b3103409388c1074f111c0838ee51b4102de0e68993132202dc4c485dd0bbe1d543ab89df08a617247e38ffb09ee173c3068291057502de4c980b704b73d844cb40b790ae114c72981271c0a164c08082bd0b920be473589751326096c20e8f051c7e02dc4c083a711aa1c4426c8cb6874f041c7e7860f1baa3dba12dc101057a049c73588c1020e096c3678b470fed096e09388c1088e14d430e8dd51bf21a4c7e783f3080610642e787f9048211720e6c9930b363b8c28e825b1b3e3a8474e8801084a26ec1d389d70ff2271412081cd13990e9e2cd825b1b3e3a7421289bb1d4220042ef83a713123cc470288cf12fa26bc43184470d55096e7718e2d057a096c2c485850b16275c3a8874f0bbe3c1c4c4897d139a39ac7988e051342233c4d780d902163a4c4e2465584d6194e06b86518c6618be71b8e788c5708847c645fb87fe18e408882e11cde174c155852d20163b52072c013003a039477845f582f6070a2f9c3e908b917c617a8de71b5917be6858c35040234aa2d8c59b0ff23b8c37786f110ca216442a8e2b02da086c42f85b10cde22cc2ad855d1a1d17ae17380570fc1073622281cc848309044df839b1385178e06b8e5e8baf041c2048ff28b5b162c81045a382ea355c2d185ce8b2f04ec1ff8e428b27006400e81171e4116064d3866b11a9151e7ae8dfb0b8d15166e582f489ab014426a45018286386a26ac10b1b7113462258ff0899f23542ed8317862e25d2256c1071e1112662268efa892f041c4da4495828e37aa236c0531bd2397a235c859118611a608384e08863104479f431788a2118c1c388d31d4e3e2c10f88c911960c5c46643ed85ea388467443e788a63d121e2c3b516cd0d6e10f831781220c561918e068613014c72f821f012237a2183c5eb05e90bb610f80911c0d0ade1c586c484b7162c1f3424184820e4475f4241937a0e2c4db41cf888a11720e6cfd11dd9072e0838f1282af37dc2e24155872233a20a9c3f31d6d02fe28288c480b3283c51485dd1dc628b2010c9870042096a011c4b1031e010c100902a804300845898083172900864c3825b0042008c0418b988047144415b86b9209d00864c3825b00420ccc28890511ec6020c5824021804607844c3802100b231f46ff8b8a80b300840e68023048201646ff81651ec6059c0018b0508de05dc5c3819102a501666ff80bf00b22e4a05fc1ff040e08145c38b9d17d62daa02cc2f704650086011898700b20084013825b02aa073c258817d092e06cc5b48b29017e2cc46ec85ad18d905560be849703c231f45938b69035205546588c8f195216b42588c6d1bb1016601181e1130e016423584b102ae31f45c58c8f006a06a45b48ca903962c9a0abc059096211ac4c381cf0482069c6488b87006a2da40ab8c968483261c12d41cb82ae32c202cc17d092e008c0f089870396016463e8b8b02aa00d405f8b69195232c42d68fdb09a2151c62e40598396016412081a7170e02cc60a4241930e072c02c817d092e008c2808b85182631e402485f10ae2090418a82ed0d5216bc268424186ce304c24b835d0a2a321426783790d4a32243458520839705f40e58023130e376424a8241034e096e0418b848483020c5c341cf839e2c8c0d38b20839f06b40d98c788397125c3158fc50c5901660be805902a6008c0f08987039d055663e8b8b183200bc042405982fa008c28081e102aa261c0e58201040607fc02c81cf817e414c0d98b850e8a304a05fcb21160a2c54059c0350109016624b83070082073c35286a70d5218a423685e30ca617cc0b883c50c5e3fdc18b805901ae09042cb851506b6102405f80ab0bee17f433880b302c610c418483ec839f010424b830709a2133c2a285151fee1a2432886590b2618a42f185f502e2016406b824104e602ac12d8e4d0bf5073601181e103ce261c2888c81190e32ac01a81cd02fa06cc0da81a7165632f464981530402021460d415389620ccc01384970bae054c28a8c94839b14444c384ab190100a6014849882af16b424b8027034a055c18a85150b021aec2344157839e1952011cc9b02ae008c4c38c7b039a05940b38039005e128462d8b2509aa328c0d280eb0fdd12ae6ff8c86839b05f40ab8ca1092e008c197898718f6144424a84ab0d723d8c0d38ca719462c9464685ad0962) (ReplayFast.packedGroup 6 0x1bc62bd8f5a826338b40988e0c8ddf0c2c005801d01923bfa364c41b0b3e3bc235dce191d56039235bc05316211abe0888f208d5711942c946a988423bc2267cf1d0016133a353cf4d19011a262cf867f81c63bc2335c485090e11d4240847d0ee1199622983dc8607041c7658f02821f041c2238303060a0af4156810f0d9d197e5d48bc103ca2fca32cc2b3023d18ae21e85ca8c33357c2d58d768c2316bc6b145f585fe0c140998f808bd310e43078e508b0321c4439831310ed0fae067800307d514665e98ba903ba2f021e1c10908260c4c06183c2899f007406744cb966e062466444c7854a075c23f824a88c3167c230446d8b3e3ba2230c4211dd10d3e1c78610867f199c1b1431781aa14e205fc0530822035475985af017d03b6061844b08220c5c73985af0b5203b433f8fca862f197c33284d30bda2ce2178c58b19850bbe083903507bd00c62108e61076a13a470e844f04be0fec018428788263952115c2e31ef902fe04783930646035435b8e5e816f14147cc8b2e815f0cfc05b8451015e2624279831712ea04047358e0505e202fc143822b1bda0fcc2e78f6d1a7a0bbc6af82f70abe38cc2e584a3165d0bbe0f881f51a3604846244287817e0bc419f80af131204047358e05016e11446f582f91c66172c6c08bab0d3a35ec1438d3c817f0bc4057898902020af405b8e6b09e611941a780bf10d2201c2c0846113b102fe178833f016e1144057898909e60c5c0808465069e16a4230822b1bda3ac41f985cf017e0bdc06682ef0b8a358c63a8f7f0a9e17a443342ef82020bdc15682bd1cd6215c34484cb098a24ec177852b1e322da4001802f0be90bbe1778a3b13ae19ac40240bf816e37b41f985cf08a202bc4c48e330b960c1425180be88c30bc419f80b708a202bc4c484f3062e1194702859302020d3c6f58417013a230417c82fb1c66172c34e846b08c21d041f34461816e105c23084c71d8a3b32235cf4b16d1118605b8975075e2cbc04d897b189630cc0fb8c2c85e30cfc1a789970b5e0bc219fc0b708a202bc4c484f3062e04042328e05069e186c21a82f908c208ac71985cb079215846d9833f1d220f747fc8005016910d630d84511bda3ac41f985cf0ab63efa1ecc57b1b810bc605b8451015e26242798317020239ac232843507660bc417c846104560bec2e583c9013a3a44597851b0b9e11e41fd8f7306ae3c640398f811276168c1ec42f1816e1144057898909e60c5c21a834f08ca39ac17889751bda0fcc2e78379011a307a21ac34f016e02bc4c4846509e639ac178809b12f6307c0578989020239ac05b8e0508a20be471985cb18a21a745d58c31050e310218bc0b716ce08ac23342f191aa18643f242ef91a6235426288c8815f02dc228834f086a0bc405788671d4e3e2c42e886105de399441b808f10be1a0c33d86251f723fbc42c8e1910b50bbe2288f8b10c23a9c42e83930fc209e402982ef1d5a21644ba830981ae0c22177c7e105ce051c41b8fb3011e0af46dd40af869e10d44ca80b708a23a9c7c582ef1cca25d410f80af0ffe1fec19183930122381c3fe40af869e0bc405b82ef1d5a25d42288f8b1d4e09e4057846b00a60c5c4e680c31d02270a18bc97507260c5a235c21f1372266c4dd80911d92182c2fe8e83136d02be1a782f104f202dc1778ead12ea11447c58ea71bd62d9c20b8071070e02bc3a5874913723f1c048813316e102be13c821f00a60c5c4cf80af1be63c6a18bc21f06460244703846d01ae2672177c0b7069e18ac17783171d76133a18bc34f086a18ac353846b016e11447c588cd119e0e4c28c8423062d14663f285eb11950bbe1738451055a0bbc2e580830a32051c75b846707e63dfa28cc451055a172c21184630aca2f4a267c10708d618ac35382e7099e041c05b84511f16051c75b865908ce0fcc191838712f63bf2267c0b708a23e2c17882e70846118c1c386a90576172c28c85a11efd11ae178862b016e11447c582e700ae2d9c20b83870d563864267897512f6026c083846b04da30cc35782c90d511abe15685cb0e821d0c76f46ab8b260aec2e583e70ac215940ad815903791aa670c897512f611ac13685448d4f02dc753898a8d1323243fd84d1137519663ff88cd09a22732315c21f12e9188e2268107021e273a178c435016e11444ef88691f16274c31588d50c46118c1c389cb089a3f4c0478efb0bee0bc4741462b816e11447c589d31d4e27047328ead100e269c4ba839301ae09ac1844623816e0fcc20b84230ba2276440382bd0953175c17784d0886b176c4cb434f886a215a1a3c5050a6500c61a3834f095200c2306c04d200110d63068435016e108402b827709d62652306c435131214d405b8421045a020c7ad859b0b721274717845100ae38b477184ef165e0eec2e58373057608e414a8af7087d17ae061805309923e9c05745b1820e0234315458d80123f241a044d7803a002c0648340886b02dc1738e0d09e600ec11543ed9276004c3a8874d0e9635cc1d1831316c10ca61a283c084cb037413382d30d5d04ae0478f551fce04aa12dc59d09ae16e2126c6011e6509061208d5d1a3205fc6774241848233840c38ccc848306040c98d0e82af08c47758ebd09d616744ed8f188077114c1e4873f0b163a6412f8d9f0616127c01d8fc90b3a))) (q (ReplayFast.packedGroup 6 0x3a9c385416387960c3421387ca81930bb40bc806d00ce0324138816307960c3420f85db06720d243e586e88693412439685a50cfd0ce651d83550dd2035c38841638bb61c32064c2ed00da03242ed87d8819305e4036806700161064185845307ba0074064827f02c609c2176c0670902121423e84751b4d09ee185800b003a114c06483dc84e319ac3ef85dd0fb505e6036878102f209c413d827f08a2058c2c98ead0d96135c19c427b84f60e24191827f08a2058c2c98ead09ae198c17686d284f709fc22881630b261b8475684d70cc509c60bc806d0f021c0415887bf089a3bec3918e650dbe1c0475684d70ea105e603680670f0205e42ee878682f31f743e4840b07221c3c1588109088e327a036c27b00da019c39b87bd0f02006423e80131d5a1e4c0bc8761013209c4048816d1849017e02f834884f71c8408580670f7a1e0413d828f8f7210347ec87b684f7019c3de806d0e6e1e04047827b06aa1b7213dc41504f61352140ceff13b62f1a036c0670f0201b41aa87bd0dba09fc22885931d5a1e4c139801d090a093c37f830f079610fc0828457001600643db807f06a62f9457c8281171e04bc5f74281889a0a3c14085e886ab09fc0b1c4511cca164a036c06d0f76019c67e87bc81e70c2c186816280db09fc079806d0f71058e20f83b506a901b675387b5061e0f2c228843f0f02002c00c80130b2601b473286dd00c21d8404c805301222c0a079c0670f7a1e041cb840d07da03cc68887b508ba1a4c338876101222cec3db40f387da1e041cb830b061a1b744e880f30d26013c02986710f6a13b41a683f30f6e0d4c2e787610a3a02440b143ed888e1bfa079c6dd0f020e5c03387bd13a21a4c34b8e4901e61e4c2d287810a3e3ab4390426589021214243847d08ea1b22131c109088e1b141598c6680cf106c3c380670dae1e0420d874d072e0c2c39f878513a21a546fc86f50212030c1ef877e82c3042c131407d8d26073a033c06700fa04fc2678e2682571cfc06741178ee21c3203ecb41022e09fc095825108360c2c0058481003211d40ec807d0e7e3b8c5b18f491fea13a42ae855b0f0e38241f64157815e058460141178032007413f811702ae35d20e6c2f90201055e18783cb0b8210fa033c0670ef904ae033812b1e7a1e4a095c42908360f2c1868265039a1f2c2408485090e11f423a879d0f821e041cb82bd0016007400c80131a221e54095871d027e055c71341cd84ca3fd420d827f0f8a121400e81cc84cb09fc242801d04ca1f340e6847d00261cd40bc87068f9b0064009813f01b6026409d470788361e743c0800b003a006400980970e3a333c0478397188a30a47f3818d030e3e52132c70708361e04005801d0032004c15e82650f3a0e5c7a983ff01b6387438e812b0f290996214800b08fa004c06e859f1c3e3964031817704ca03fa383c41b04fe1c1a3e2c481090a121c23e84750f811c1e2408485090e11f423a87070f831dc451d4707890a007423e801301ba167c0bb87068eaf3b9478141cd81ba167c0e6433186160cc23a6c7570e16112c3a64757888e110c3a547558b36120423e8af08e93042c08486ec8d931dc43dd441b80ce106c36481550d121c82364c4f30837108403381550efa1bbc20d903b0e51106e3c0815500ce1df420d86c900161bbc00e80cb04fe006470681430dda01fc061838f1702117c2c946c9884240ec366441b82aa019c3be842120761c920aac451024609fc2c940678d92019c13f874e80cf1b240aa806708361b9a364c15500ce1e0436487490d121e1a3a4c6e70dd20adc37786cb0dc21b7c37282b10212394418987398c2a19b433c46c982aa019c36481310dcd1b262408485090e11f423a87710d13050470643318e7e1ca20aac1550662106e18683cb08521f2c2cd82e704fe3e92198c06702aa1b343c0830b06621cfc37284050b363f9436943318f020e543e086e882ab177c033830b01de1ba4365873f0f820ac408486e519d21a546fc8e510dc103be06d8f5280cf019c09880ef01a60fa406b874902aa1e7434486c9084a1f5c3e2844b1f860f5a0aac067026203bc06b874901a612142438475090211f43b881550c6637e434a8ce90f823ab451d41558b363bc420d8ead0f3503be0778f1d0f0903be242848708ea120423e878100ce04c43b884090eaa094434484250e920ac408486ad0c66030c22586510af6184c6fc83d704ea392434a825f01de0cc427587db02aa1f1a198c73b0e720cc46744755890a121c23a848108fa019c09887710e221bd415881090d5a19442bd826b04ea3af439a47118e1a1c4451d41318b3604c435447518f8619543ca46638ea2035c13586628ea31e6c1e187968cc70424158800b003a006400986510f9a394471b8e5e8673002c00e801900261bdc00f87030e02035c13584091cbe014c189860b0cc60ce215bc3b51bf9019e13f82b700ce1d3e228859280cf1204242848708fa11d43b880670e9a4124385406786161cfc0338dd50d261d3c3a587d90f821b123a7c10b0586035482480d10f821c320e7c38b039d0ade3c0830b0e7e1ca413f86ed0b2618cc2288df90e561c9434a82b68e9b0c2c3a646f18de21ab23a6c73f0fad1d2e185800b003a0064009873f003d1d26005801d0032004c37b874385c638b2388c26b0ca1) (q (ReplayFast.packedGroup 6 0x11c699406983ea01a40e840bb853202ec4d641cb83d62e1206fca6d074a29fa065c15d000a006403a80de817f02fc0f58bb717c2083c5b740bf817e344c6bc820f187102fe5dd81fb1819027e04f8cc719ce083c610409f974207ec5d9407d8f321e6c2ef85dd14762a7c7158ee30b362a5428e852d0cde2a641c58da51521019e10f838f1f19007e06581cb003e381437f401f803e041c04f81cb00ce1e0403e828e813f007c065809f1d4e11440e580670f0202fc37f8703057213cc72b838f0b961bbc2bd8511169902fe0578ea7050a1edc3df826109e602fc3704285811e0d4c226838f1fa63bec2fb86671f6a3a0a0e5c09f0196007c091878105ce072c1428289070e03dc057428988a2119c8128423028d0a1675387030e020e241918155020a002c00e801900263d9406c8e190ded072e065801f00ce38642ee870b0f3a1d947c18107139e09b46ea8645208a1d4a04fc09f00ce176c3c5409f80fa032c00f87810dfe1eec70c879301b214e43db407d9c0a032a00fc1cb003e01f404f87af00ce1c6c37d86db08ca1e8c13c830f079611443778ead0f5610fc3c8844b018604147648b1d0c0e15ec6fc8ea51c6501f604f878700fa1c6a137c3ff1d55072e38d81cb01b6006400982e1013239ba0e5c71b013e007c73287ae813f027c38d41618b2a035c343413b88a61aba069d04b07e9027e033801f0032004c2ee81270f4604441708eab07fe026409e406782761c6c3c780670f02027c0e5859b1c5a173c0b086a9057a147415b80d30dfe12b43da41cb839638443c74261871e0e4c3df41cb80ce04ec3a7409f8f1e019c04f813b1e7a05e617384f882ab0c3c1e58451087d027e3c780670f02027c0aa81618eaa1e3a0aac2b70f2e1e541c4859b2052173c354851d0eba034c0e586f8827f041c09440f7856a10b204fc75b002611f40bd80190276027c16382e70f02121400e809301ee093c1728c3d1852095462240f7802611f40bd830f00ce0f2c228843f0f1e38bc70684210b3638b477187550d761aa415082950ab6157c07b8eeb02f1025e0108cae80fb1144357406780ce1e1a036c40b1dda19c403e40678f1e04ec03380130032025c22d801f0f020c2c186813f07721094274834d009e01b41cb81550e4a0cc4222840502c211720aac30b0e7e0e5c0aa8ce902c31a7c30080a882ab1d2c1a787ce827f0c2c39f83971bfa04fc0478c57183a05543d387ab06261e920aac45b1c22053209fc30b0016006439283310e460c4c03f8c0480cf019c22d83bd0026006404b878109021214243847d08ea1dc422d872d0fa605340aa406788b6007c2408485090e11f423a8e1100cd04ee3c78e89019503ce10f8ffc8197007c3ba406d811e03ca033c7710f61017e0618908803f019c3c7806d0f02007c02f840d08b61204242848708fa11d43b8870d024e39ac396876914760e9c1c587d280bf01b402f827f08a21aaa02fd009003f032c00f805f0dce01b413f870b024e0404735872b057a1e742c9827308a6175c3eb40cb80be01b413f8781081a032c09f8127020239ac15e859308a604ec70b861f1baa392434981cf0f2e3b243e7413b824e1034392813b1c96073a09fc109081a1b840e786931baa049c73586cd0da6368436c413b8016007400c8013024e39ac3948ec90e3903b609385928197032c222870281971e04036805f0d960e5c4e886931baa0584130405f803e032c02f87d08197017c036878101962b141cb840d0e06111c22e86931ba61c92065c06d027e006400982ec80bf007c3c080190026017c68880cb0246042c04b80ed081a3f62076c10b0016006403f83530e760e3c0478ed70bee18f45b840cb803e03b4065872a81db03b402f84270016006403f878106a601b422b848507960074186840d088a073c34986951bf204ec130c1270dd904ee13f81091ca22bcc1448439171a0a141278261172503b63c0801f00da04fc3a486ed0e5610340e786951bf23944159871280bf007c03687810032004c1dc80ed027e025c09d87230e560cdc02f87288277002c00c807f071e023c5ba40ed803e0ee43c08019002609bc07683d1003e0ee409d831b0e4504ee03680190026036c04c82db02750bb616d80990b2d03b600f83b901da1e0400c801304df048c04b8155871e3bd2076c781003e0ee402f800b003201fc3eb838b172d017e00f87810616107422983dd017a032c1c7805e8197049c036405f8e921bb4137872a803f01b4279815500da007c23286cc803f017c005801900fe0554036878101da007c0a186ed0e460f0c3778728803f002c00980610616007400c8deb01960bb4380801f0626014c59642ed84f638543e1427b81862de2076c7030e4a1efc0a18053072637ac07687ce82f3002c00c8475010205a47048f9e82db05b41098cfe82c7350c69781e919b103ce04887168193176c51d406d85da05e403680c90bba0ce407981631d4e0424158879d0dce09b415f8d110e7608a417a86471bf239443e8416382c6039c1a4827b1d4e1f5a1a4c2790ca2035c753879c82c7109c20f84190bba0ce43ce88250dce194c3eb40f382c6177419c8ea70b4a1b9c07984190fae4124756872a81e7105413c810906163bc433f80d30e5619441618ef90fae02f4332405f8616002c1868013083e03cc1da805e8673) (ReplayFast.packedGroup 6 0x351c0f78d3084fb09f4057437d86fa3b9c19c837e87c7027c42b42b98572172a1e7c449080d0e6e1cd8ceb1a7207746ac439b873634a40f48cd28737078c0ef8cdc86c3041c06a862f02350d2655a889d069220a214dc39b05310a0e5f18c0103be2f3a13ec5b104fa17045e5827d83da07845e14219813e02ba109c1f91a0507ae04f830480370f246de40098012006c067416d8e2e07aa05fc42904b6380c7cd8ea0813f1c740e682b91cd60bdc0b6886b0392027c05f84671932072c44882190b7e1c4a04fce6b1ebe0fe434e8f6d1d3e074c2358479001a05ec04f40bf90d621fc05f884c82db0bdc38e81cd05720b9c01b816d0b4e3b8c7b68213009b013440442138392326464d8219042609f42f086430c7d05b617b81270e3a073415c828311f605b446b42838e3a00dc0e682b9050613cc37d882310123db40e4846685070a6c17b8e6b0e3a073415c8a3d13c205b60e48282817f168c0b6409f817e027a14dc71d02120bdc0e682b9055a3b4430e8df9079e29f47ba82838e4a119a13dc02f12ed07ae3818cdc838f391c2da410f873a0c4c1b0403785ee00dc0e3829b01ce049c0e682b9021e03344f680c318ba07ac2358c5883d707ac5bc828318c5043e46383c908a63a6429c80b5087d00de01b81cd038e0a6c073803b019a09ec4f64037839a00840e3829b01ce00ec06680370e46318a01bc0e7038e00ec06681cd1c1a049c2df86d1006e0bdc08780c3190631740ee8c5a821f23d40878a748397008465241c78536039c0e589f3038e39ac7b341c7882a0a6c09388d7039a071c010871d055a32e42e185bf1cd60b34268849713da02f41f18b8e83970a6c0e681cb08ce27ca0e5c2f705721a740e682b903950a6e093871d039a0ae40e482f70536189c21a870708ce170c0e54627839a0bdc38e81c901ce0ae4771803b1eda033464c802118b608641098ca50186189c2df8ebd12a91c1e38e81c9039a049c14d82f7057210d4233869d0e0e1712233c021193632942d585bf194d10d653e810f11f50a6e07381cd057211446f58e0d1bda119c37d80cd07de10d414d8ca31936316c2d78c548e4b1a740e5c46b1d3e2e2c0e58b9a8e4727b42cec86b018620220f2c59d03c91c7615c871d024e23aa38ec2b9055a073444081070e46291c6f58a49088e1c72391c10708961c7608f860f1baa1c747358a2e8e3b041c5628b468c2f114c1edcb1307b511ae4d481d308e237c21edc46b07b5079630b8ba503ca2ef238bcda919a6078467843cf888e047a05dc3cf01751c4e75e888e8e0f231c4d481d3021a01e4383471186260e6c76e4707879210fa381cd611a5102ee05d843e8e03029c0508b748df716ec6f646f981aa103c14c469981220e322bbc3ad0746259a1d3c3ad074d09261248bab0aee3a821f5d00b07d518ee0618dc31cf117ce715863a824b17dc2fe8dd50d3217cc09246178b3a2f7a12ec61704ba3a3c72846f7811a024447946ed9d520bd2373c8910562293217bc2f7020104560eb83391352045421f43f99c0a26a219dc3f90675015e02b88568d83114c7c2463b884a166c31d456d978e1b042b644c99b8a1322370c04506f21b7e03a80988dbb11bc6c345798b0a15e236bc6d7141a28a42ed8a2a8db700845cd46d98ec61d7c2ef87668daf1b5c50785dd14591b5e2ec85df14210b364e482cd11d115c604280030ae10b3616682cf13c11b4e0848ddb09cd14e60028e70893f0c3400f85390a5a0e1224ec49f093a0f6a366c00700c51b2e16784d68d93129c34346c594960b044f846bd843e08b44f844c18982012a35dc043096207e481546af8b361aae21086a99eb612742dc469795da050449a468d8402082469246879c1202ba1a8c4a706a119fe66a80ae83232d240c88d6a879f0f3c736466f8852396215bc00d056d19ae099814c8ccb0bcc427466384aa28ea329c18b0ca516ce00689aa85f30be42d943f787920fdc1f78d9d0699194e258900289eb126c2b084f48c7b07ec7d84627911e030c53b461f835a34ea0a8c1510c4e1a3459f45e9896634342ebcfbd0a4917060ef8bfc8b632f7c5de81e717a916762ce8bb103ba2f2a2cec1e103d62e8a2cbc3a9075a2b4229cc0130032025226ac13305f6404c26a814d076608e2203c4071cd1147e1d283ad159d143e1fd85cd06f913e60838f8c89af0e942d844d582660bec144814c81bf224406f8a7f13e616c447d44cf801e005404a41d1835a0742256c21f045a28a221cceef17b110b618c8ef7205d106e7838ee287eb14442e543ed80d60de482643dd8abe3c92078c41501e103b670280ec8787105c35e438b8b4a408a1aac59b203101a60f08068869310248204241861e090203dc07b1f390ce603d850e866f338c00f4331843e085c4c4431b936611e427d42d9883a3c12120cfe1003d01362cd8b410852040416c89e1009a13cc4f7831b13e213ac12d8e1d202a3b8c80f852d02ea24fc4f389eb072209046878d5d1b8e06340b5431b8b36173c08082d913c23cc446b80d90eb21d6c15e859b203210a474e85850b163c1c4f6886b13d610141ca8298809b173c79888d701b238444f1810b057a147402689f11c3a1fe44f38f0913d501361138974809705ec025804c85db167425c8be8856f11e40bd4299888e1d5a147c2b5023d09861f280ae83a3))))) (q (q (q (ReplayFast.packedGroup 6 0x3a2435e8e2d05c628ec15e8ee301de036c214859b05ea1e2452589f102a6042474e8277202e15ec2c2858914c6382c78383a9017a29c41df80fd01fe024409981b9186d086e15f821a848b177c124410382060b7c1228ddc849329ec07482e70492053413182879eae3cf43134263849227bc51c88f704c629a2124cead1472166c74480db1b6212b417382bb0852092411c8d551602356412a84c11a1509d61588a4a84370b14501415384d2255a074c0e908420b9c73f8153101a04c47718f5b0b0a162428e88090daa3c1c40d8ffd1031054e21082e71cfe030c2048e890e86054c51d80d704d6242472d86511c9215ec5018649058a3f7c17a82ad1c65054e3a18e890842166c7718e2f08a214741c3821b02a60ac4517415382a61d0c7448a2e8437030c20480d704d6242458e86510c1615ec35a8fdf0aa5054e08486f081d3086c0748e2d057a12a40a9827481d3030c204859b1d563ab40748a3b01ae09ac48486510c0e2adc6fc8455155103a606184090896177c2568e2d1dc60af41b785310a5e0f7c31981090562184c6fc86ad0cc23924323857b12120bd474e825f084a130c5498287075603a21efc7af0f5a2a1c701826b1212181c7248df90cd2192417a82ad0b8e144455383df074a3c3a1b7cee30a3a030c20484150c660424158860f0c261ab43388e490af624244fd8a9b01223a741b78425152510565008aaf1ffa2a9a1fac47f0a6509d649485df1255086e41085df103d054e71682bd0952030c1738153126e1c4449188e507ea0b9448a8f110c660ac445f8df904ea086c32382f487eb030c3888923084a386451d826b09ba2c720a9ce2d057a12a42ef88f6824b29e42158125060600dc0a987eb1016041c2ee88331f56114475388311d6e20ac04983f30829054e0928457024a09e42158303006e3eac1fa81531c3219dc2288ea71d6e02bc1f990450b9e191428e865b14cd054e1fa8fab006e1cec3028ea702a63e2428e8a670e2e29bc52f80d50e7d19de16282c91209196e6ea86710d3e24bc77689208c0b0b04164891287eb3eac01b88e1143611447538eb714260fcc2e885cf057a147479186210cee0fd2215c42b006e0fa4219c14f04dd10ae53c8125060610ac40584330bba20ca219cfab10623a9c415821f01220c8c1c98e0714cd10ae1818125085610cc09284578bba29d2219cfab1d5a3a9c2198aad150a05845524433843e09e408482b10582100a215c125060627fc21585dd144510ae7d58a1b08ae3ab475389f91426035c2ca80531e360e4c32d8607085637e4341441586463bf41c48a6682c3024422b84151e360e4c19186050ce210cc0b0471d8bfe02aa34cc2b104f23c6c15f8e8682a711440a98fa489af135c533468382120ac408f40d385c2034a201c2f50c8e37e42014303860629da312c2b5015d17860a38eb08807394453343f59dda299a1f4c45100ed0c0e53c85db024b00dc52a407d80fa2a7201bc037111502a67b8808d024900de7028127148e23d401b8a67089a02a405786590c1e375427385e0815303741fa89ed0746113416790330152100c1f4804f1de60c0a2f0ced113f10fd62798a7486c72a940368aac867f027c1804037806e222a18bc44d06a63f4c19f40379c0a00da131c2d109ad00de131846504c61144533873b062e3a9c01b88270fd620ac1cf862510620ecc1fa8630806f0c5c1318363006e3eac556403786c6299c18b82631d4e114401b892f12420ecc318839f07eb073405780830e6900de131831706c600da054c4e7011a18842fe80a8806f3eac50d809b015e020c04682b3006e2dca1b1c31704c63a9c39d8a6706c6244c3128aa486c7299c3a488f4862f098c228831706c6209c4898ab3155a3e1c55285e113fd0d8e53383630fd620d4365880a86c70c5c1318a6708a239ac0808747057a1d047c383f5074a0d8c49a8921120a23840298f1b044235f21b1ce171b6e0d8a1facad70e3a2bba1b1c4d70e4a284c78d89f8862f299c1b1882712260c5c55943638e76098c2288a67071e0d4c22686830c1e199c7288363055a0fd2341c38f1baa19c47e987230d322382312c08f069e126434187f3055a19ec78f86251fad1d2624c82b3015d1d1e22880ed0f06200a3a0c92f15ca135c50d473f87123c4a39dc1070212244a131ce0504c50cae19583bc84c7222c523826310391cd61598bf884c729d453383a304c602ba396c43b0b911cae047832307263bf238eca3b0e3a36dc78d472595b21784513413d86f204f2383c2670e0e003c0bb47239266139c512471d94763b4449946598212196238bcead11e901f603e8a8c8e270b6c0a447078852096c77587068bf717ec755470782ee353c0018fcc8e070e1400f469f81aa0b2478146439c8e387231fca770bbe2952317c69f0c021d1a137c26f1b5501de08880768c4f38647bd45e1875602347978dd71c45170e6048baf03de2fea2e0c07b1c8916d60ae8e090e8116c6441881514a2295c5278a5501861c4229cce030b8d119e134827510210aa621e82a883bb2ed45f181e91801058e0b1846703c60772233c46719e5125e4bb8b690b8d123e24785a90d7507f66a481fd185d11ae5be8b0b01d62f4a233c16303be33820eecd4303ba35a2224c0af086b335421a844903be07b466d444999ca079c668443599aa) (q (ReplayFast.packedGroup 6 0xba610f803105ce1b9c6d182e885d73b7c2b2833685d30bd43238df9088e00c43418a4c84b70af416287a10f3e3f1a114c03113e505e61728fc681e70c341878702818f3e242d280dd083a02741e486091e0e161c16c407d807600c41ea403b94fa00c602b807d080600ec018858b08cd00c621080c708da00c40798625020e299c72884990c2a17f471783b312d60bac56a40f382f2031c018842108da299c22688bd124208a417485f91bf21a0c12d8912818f299c31280c71f563b8c470892f0a3a03ca063c62309323eac54c403b880610bc063803a886f405c1dd403b807610be201807d00ae10bc53b86b309ae27b2217c933045a1c9c39484210b363b8c354851d11c23d6c2c28f07125e3ff45334403a086100c02b8a7514ce401c00f84368807015c821842e858f0b1c2f84389871238d2178c2a31d860a9a03ec05700fa0bc47568e651d1212447448e651c5a0af422a881d148e28dc35e810908051246533844d08a2398452386830c26392440e8a3704d6035c72f8a5e88d3402c6da4467889e3984210856d093a097a230c1411bd50d8e2268a6681df310c1078d8480fb015c744904300fa03bc53a8a670bbe10dc53b407d80fa111c53385df06c61a0c6fc86950d42404441586e50dc617cc41a43638f560d8c559407d85ce38b4171807d057a2ac4230883302120ac4201c26b0805118610f8a2288af024474244558562291a21bd0071dc614743c18a6f0be601b452f4363a00e3b8c28e87a90be60d8a217c2e70c7e29d21bfc37f003d10ae7f68f8c882b0ac424c4409873e17aa203c1070212245a14bc0af0c4a0a3c05d425b9c5e271c2b084510b96159c230825b052e02bc041871f03c9096e214825b01ba167c38343ff8ac2159c13043d7804202ba124c0c304910bae11482e9873e3ad2161c4c90231019e4f8846911f1017e061805f1c6e019a124c4a905d2041c225811d0c26392420486b105d63a5a06fd02711e1019e312811880bf102402f405780ae019c373824907ae037c7d58a7314da126473288fa81bf015c0338a4d07ae092473288fb0586037a033c24907ae08f402b88fb020e0ffc7d58e1914e63fb44f98feb00ce29b21ffc24907ae08f402b88fb1c320f7e51e82c701bd0f5e02b83d714fa23ec08383df07ae015c47d8a7d080a38644f98a3d09b229b21face8b1b5d0f5e02b82e714fa27cc2ef8a7f043e0f5c526810907bf1b9c1df8a6c87af29f4069833d011214b45398e8514d90f562ef8a7e87a314b473b428f820e36b46e8828e847b050411e43bf8746349a074c0e90ba50dbe11689f486930dbc54482c514090bce10f82251305092602b882308120bcc124805705ce112c1df83df08a22d7c2f082bd0692134448b892507ae0c4c49643498492015c1e882ad056238cc48b857b07aa383c1a443df9c320bca1ead0490d3e28121dfcead05e7015c41180571ffe030c12482f30c6e39e472d86070af637e471982ad02310bce02b8a3d00ae030c12484091212181c6fc83e90dce0bca1c9c09106460e4c703424980ae208c17383bf00ae0f540a58e190dce09221eacead077f015c41182e700ae3ffc1e880cd0186053c62f4391808a1b7a1b7c2c1057e27f21b5cc351c8234aa19ec2e10ba50c663a281ba85e7112c17943179d560b841ff8e6e85570b8408882aa85e7046434180c310510a1e45d895112a609a61c783168423124435d40bb9466126451a40578176015c108416d935600147a8405785ce3b8c294852d1fea166c5f485550aba0bcc143815902ba015c399876f04d205b2179c01f1eae02fa143c01f017d09de1438cb2842302ec1088ee3084209dc2ad8e2e850f0bcc65542118176084471682bd09523b8c296859b1c3a20b440f88091036205c0498391085d084605d8e2d0422386417182e702960a1c3f3824987a2033417380c305763182108c0bb04223a24143824906323b8c296801f0daa38aa18cce8905ce25fc77142879dc614b400f82ad05621dcc71588d08493030c744859b1c3a20b4771852d0a3a112c124857b07aa382c33e8685086e042433885ed12122a0c543836b150109262cd8e1d1dc638b41e8825f1d7a137c2ae85550ab6389418c824908ce09ac4a5424981860f440668c5f18d631cc6388c6518de04cc1ae8c1103f227a2108c3d1019a0b9c0a587e70186317c13588e881fb0c3c24f40e98a5a007a05dc59b01d203f412485cf042228ec7ab8f3d138e19bc30d8e31042228ec33789c70c363ebc06e836f020e166c17385cf0d1210a404d833d0a6614142858e2f08a2172c05d826713e23fa414386f715f908461b7859b0b9e147471682bd089636b430e862113e2134c73a808d0422255c80b8f5b14c615ec2038a6a86df1a2447c433d8b3608a410f8947143e405c3958a14849303a407e86890b360b9c71685cf049211442c982e51eae271c337861b1c06141415d85ca85bf15246b44287867a183213ac9a90cfd092612481071c32112c13a90311b5a278213ac61d1bf20a3c05742498d121abc1168f5b0b0a166c2e7851d0e321c6c46b841b048b23cc7fe88f0820711ec1fa40fd81d20b9c124824501fa05340818e2d050e0b92081c2e701fa053420283d1020628ec47c89f109b229aa131c21f11c903f6744827501fa193471e8ce902a70e8c53540fd880a) (ReplayFast.packedGroup 6 0x2f407f85fd015903261c38ea71f56017c08380c9093213844f540c994ca1cac52e40c7807609b4163407d80fa3864033c0c7084640941c3805f0246019c1c3805f00f60ecc057829701ee112c53740c785ce017c091814700f600c4092810708a217846f683f30492208440b86310e56206a02fc05f018e3994228807b007600c406482b10212037c181844b02be2d7c7c482bd04ba14742ed88e512563ff472886ed1262184c2d58f870d020f3c491415f80f600c402f80c90562042406f83030896031c732803b11fa09742ed82291475037e0638e6500f63a9c7d588f301be057c47840c980be031c73284230076236c10a9025070e3a9c7d5890d12220d6c48740c782f20ac40b0807b0062049401d80c916be3ab415e825d018e176c3f640c980f600c4092803b04361954064421b82120ac403d8031024a112c01d880d0bb628ec10d822984da1bb20bcc16102f108562ed891482f300ec2ed8a4a82c301ec018812505ce0584158810902f211447568f890512155c2e2857b0d5a1f9a0bcc2b100760b9c7d482bb203905860bc8fab1d4e058401d41799d5a23aa0b0c81313c628bc5208161148902d62bd837080bf05e401d85db00be399447c8ea71f56235c47788f3072623c202fce19016a00ec2ed80af08a20b9c1f4814705123ecc6f686fb07de08a410a805f147508a67d5855f0b822e7a10ac3e90fd905e611280ae816b01ec01880b50249052e338838c818f09e432e40bb876a0d2a05ac42300f600c453383031d4e39948128921070e0ecc497835b11c101ee01d85db089e05e40a5807b1d4e3e1c5258a6b082a29c203dc417089e01ec2318179017602d43c58789018e0eea05ac123016902ee0bc814b042a0ac405d8a6b0c4628ea05dc123029600ec1738fa31f4a164405d86231b5a036452e843114c9085652587750ee63e8c1f38a4514860ab424c417980fa052c03d82e71cca1c6438d88f9016a05e20a5c03b0bb6052c20b844f08c60e1c11480668297105c2278463070e398470c8625015e3e8c0a5810701ee13844fb862314c9052e31280af1f4608a420b844f007608540a588d9120623fc1ad89008297089400f823d02960af416287151f8d08f611288df124e0b1482280910e3908a6230807b889e0b9c1b485e10076176c114803b04f201ec535844d047a292c15881090d8a1af437643698076176c20b82e71cfe01ec5318229007608f45258ead14761af434c423d889e01da114c07b00fa208203dc2e7092a3ab401d8fa9089e0b9c73086ef00f61634114402d805a0f0a03dc417089e118c7d184950792044421f8083015e185c03d823c85df0e3c1774359888a40ca1a4c4b31cf50d060ac85b4865b0e3c7e943218b3215e218ec03711490c562ee803a8063169c01843098a5614a4296801f09110bce77185290a56401c00f8e02857f01d42fa428f8936406a01fc18d007d09ae1b285c684c7345461d820f1afd0976116826284b70da410785e8816b0f147d58417089e0f2470c87cb1f1214ac1968003001a0d0405a8358842b09b4474407d8bb600ea02bcb13050100ee02b80310076085409284231bda189410a8057006200ec03e8a67153e049422d86230d2d085601d82151f4618947538deb00fa00c41738a3d04b605046d1826a84b700c403e8625147a00c412d4215851e00ec6f5825d028200c410a86e704b7096c536425d80fa00c41738da3042a1b9c01d8417051e2d9c1c3844f04ba0afc1b7814b14d9097612e828f806201f451e426b84ba0424018807d042a0d2401d8b67070e113c20b826b0296394410f8613142e203c72485e284d72b84569882f0612286212ec03100fa08541a4803b16ce0e1c227841710522aac502826b043e052a12dc62311f508f628c85650cbd052e226814b05e9085601d8b67070e01f401882e7042a08f412d8fa305e60e240838feb0855096e03e803107be0e2210acdeb089e01dc0a3414b8c8e19346fc825d1d5e046203ec03b08b600c402b845100fa0c0c0928a271d4e108c2318ded15b20e1c1d9869714ce2b9c7f6821f062901f601d807d1d5a105c01d845105ce3ada03ec03b00fa114420b86c11dfe0374231831d01fd0226046854480fb01f40188e190dcd01f603e82bd16bd01f6018808904b601f41b780bd042a052a12dc76d11ce1dac50c80c70932288210ace190076105c2288463070e0f2401884070b4a1f2c7c4832106ee1bdc1fa892d1dfa2b820a5c031007640e45168939011a13e2044ce65007501f606e803b05ce3e8c00f814a807700c453e803b00fa00c402b8447042a2ad453382b102120e8c72886151bf217f434a86a115b2289c10f845701562b9c04483d0842b00ec03e803105ce1e3c3c6822882bf1ce4728414b8b4a1c2412d403b9c320b9c0af814d0062052c10a841d00fa114c7ac82f300e200ec22380af147a0ad407e8031051e2e2c5c8872f05d60dec14986da82bf085403e813b82220b840af813b1f8d0e2601888fa85d30d4c1c442158062015c53c414b80fa015c0188125042a052c07e82e70f1a096e70c822985760f9a10acead029700ec02b8031024a01f4173822904b60f540a582e901fa00c402b812504b60b9c6d18cb5042a32a43c683e705d60a4c1eb8cb8842b085405743d5806201f402b8125045200ec12d82e70866))) (q (ReplayFast.packedGroup 6 0x10ac22281810312061a0c0cb49031a35620bfc42b02fe342c66481931a2d05fe215817f062a337a0bfc18102fe356203fc19500fe337a225c7710e79111601784419ea2171a219c16702ca11c435f4431841a082c5ff8ee716e510be0ba85d2885708cc041842782ea040220ec03114a110560178f50880f00c44f2425d84ba00c44ae895b0bb2257a201c031129d0fde2e789a5096d0fa625e8d5707d205da1fac2ed00cb16e4212806487df07447ea8d4a87d3003470c89aa87cf0f9c6ca85371b2d0f9e29d85431b310eae1d5851e87bf0f7c6c985431b210f7e2a4854d1b290f0e02486de840b0bec3534185878606146c0818119e908064b080530fe1008e2d78022833306640cdc2fb190d06660cd8198834b12342498cf68337066c61381ff185d066e10582051a0506666268d1d040235020c2c1850785063e0c78cf5166e0694675418f831e06640cd8b58831f36040ce8b50830b063c0c28cea87af2ffc5dc82031785081e10f803b840e135401d435d86ba2ff21eace1f0d860e141dc417585f62e420b9c17302ea003476943d189aa2e4201dc03b1925081e1e882071a4a07fc6a443d19a8236341018d1c87873484664819b1a2d081e10682071a050da65ff820f16e50d765fc835d17ed087e10f8d251a060824613421f843e1a341018c52843f35241078c2e842710045ea41fb896a13ac1e1418397e233120b7ca3b112a225a03fc183169101ae2a18d6a8097012c0fd85c706d219fc4d88260809705840358377111e0e242e382f303f6012c03f8e050a8e09d2025c1fb0a5a172c220806b0a3a05bc702804b04e905be1098573070e087c45388a1115605bc451840d0cea3c5202ec05d02910f267c981c2878b020c13e438982b2057433f42b1896a3a34645827d00160b8a12ec853109e1774428421390fa21bc2ee887880d707ec109813d1c0a09d42a38213027a172c22881fb1c0a09d425a81ab036e01ac12e838904fa1c34171406b84ea0ac413e806b10f624f443e42b19a0226c40fe421383f6156c10981271c0a14b413a809b1b8e0ac21e1c2e30777151c33f42e382ba143429c421383f6156c03f85290a5a0cdc109867f04fa06dc01a80850561084e4d2815d1cc6084c15881b705c509d633f850d04e909761c4806b10f504f609e825c80ff0eec10f884a80d700d44d8807f00d607c21b8c371161d012e0fd852d05fe0c1480983c3060a0bfc16d814903f617347bb852b0ab60f1402e842703860fdc02543c583f6156c4a643c38ae606dc15843bb90de087442743938bea070a0cbc19702fe062c67a41979992065c690438d896a12ec2dc43898a9615441bb8f2d1b250dee2a585511b250dde2a5854f1b2907662868d57200a3ce40ec415f82be306a1bac38b0d21084e04d8eab1a0107c61098c2f03e2309a109c1f504250dc60538bf885630ac45ab80a516350dbe0de84bd1e31032606481c486d319045ea43639dc20522194c125107107ee0fd827981062f5206fc4b301bd07ee13681fb0ad6223a099c075026507ee15a8dc7065207ec04182ff060a07f42c1826d04f10d6e809834b86ce09da194c1fb010607f42c18328869307f400f8b9120260dea194cb0f17722fb40c4866484f309dc1b3901303f909de13c8b0e83f70ad40d5808304da0ca413b81fd04ba0bfc809836710f609e45ae81fb16790ca615a81ab010615bc2768b1f0c56058413683b906ce07f41ba801b04f22d7459e8b5503f6160213ccbff17fa09e45dc41fd961e02860508b728347068c0c48d20830f061c5a8419f833e345a0fbc1fd03ee07d46294315830e33aa171ce6704c10656265819502fe2cf2099c1331f5909de182827711510b1e130823d805608f2160c4bf02f50ad604182608563029c0508c4e852f12cc2eb8d0484f313fc10d426d8a9615046cc425d90f6087c45442499a160284613423d9b9e19fa090cd011c320482116c561065108ae2ab8b2e84530e8c2cb421b8c7a3ef41a44215894e27520bcc3791b9905be43780911145058622885ca827b0884116886e81c7038c11582e30279057e0af808d1411057e48e809111b90496046808f10e900860108cbe819300ac76640c7883a00da056ca510626293a044cabb06262afa03ece9914a9017e06182c2807733041018c9c80630c5401d805f0062041c044807d1b6216942ed8f890ba20af4056813f01921872056c08d011e2872044c07d015900c602f803111ed01f603e82b500be264a03ece1900be01f410f89ee80fb00c402f81250076017c03e8031018e241c0838f830111031e018805f018e23da092c8e3018e27ea018c315006103de28180410966080c06fc16f1f7a148a018c0af01be00c4756805f044a0ad41738239057600ec03e8d588063386402f822505ce037c01882e1022200ec03e80e105c208e46ad8d090c7234a40ff86d681bf17ec756803b00be01f417382bb056a4072056c05f015a27ec10f805f150e0b0408482b1007601f417a86471bf2394454b40ad80be27bc056821f007609b4162805f1b620bd4084805f1b62191c064cdf91ca229a2056c05f149101f61368a3880f7112c1b1406787660a2202fc03b0bb601f4033862500be048c1738289070e2d7c15e85a50192017c03d803106061344225810713e2292c410808d20621b4c21180dd0c42) (q (ReplayFast.packedGroup 6 0x66405781af0316020c5ff85c3095e06941f3817d17da13fc2d784cd0d4a1a2c0d08b731dc6174c16d852106ce2baa0d0c3c306ce14820ccc239031705dc0118175046206644d886911dce3db416e818a833305d41c581770462008c0ba85cf097e05ec0068edb03a60cf40c5c14d172105e60a78b9082ef08dc011817507d205e40118175046615a40b983390636171c0c58177001a074c0eb819907aa04320c5c5c70ad20ce4237847908f607540cc83d50b1d05e60ba80230636159c14581791db606820bcc0230c3e3b6c58741758106008c0ab81a702ea05dc001816482eb055c2378166817f00bc24b40a18b4a168a04ccead010b3b6c0bd4069897a3b6c0bb4059938e0bb40bd402380b22ee402c8d230046342c2a5804b006202840be8099010a06f4700874500d1026605f808480d3342c68181e1184e05fc1178068810b028402c8b3d004606ec01a808500b2008c12440598046020c130827d0142016429a818100d6062c25a81b702f2064a02cc023010609f402c8175057e02620ccc453057102660cc809882eb06640118083014205f40ba41998046020c1308059014206dc18282ff0332064c809836717aa0dc479282768333008c041819900b20984050830505fe404c1b381b717aa0dc42ad827683330284011808304c206dc0c9c1fd17a902fe011819901410226205829a80b3008c02580a100b2020c1308089036e01ac05f408980b2020c0d9802304fa0e240508089030201ac28684b509ca064a044c059010606cc01180a10386012c0188abf04c209f41c484db09de2c7c1ae8b0f076e0d9c02580310f76171c2c582e30a722b1c27e80891ace086c6c741b38046012c01881b314ae06e601885d914b506ce0118190833306dc11e41938ee2121429c4191817e012a06fc17f033d02fe0188a5880b3008c04180a1017e01640be80de82eb05d45ea40df8ad609f42b986e10a6a037a0bacbfb17fa2dcc12c848d0d75037e1308ba717aa2fdc5fd8b7304b2084202cc02300b202fe0118083014213b413081b701de156c29a817d07720d9c13b8d6d169235bc02084ff052e037c10780be82e306dc077c37117a90266011805983860282021c04b006209d418b815e804706e402c80a1004605c4021819917f5010e011819100863b9c7bc8f5e8087028402c802302e22ff405080590132008c0c8817102fa064c0d98bfb091a010c7b680ef16e62fb41058bf502ea0b4c33140ef838201045874043891a12c40218041038203bc2d784cd0d4a18a41098b6483830964662419383f202ba0b8c06f1b9e378c01581c08047016401181930142020c0ab81b300b205f40f880af17fa2fec2588b0f04b22fb424684cd0d4a18a40b882570337066c58641f18132008c041819f172213545fa81ff1785008e041805917f6008c0ccc54317f9008e0418bfd010601640508191015e2fec0ab81b302fa008c12c848d00820664662419387be0f741f3402396b2150c0114191847202660418bfd014207c4041853500b205f40fd8ee71ebe02640d98b0f0082064424684b117fe2fb412c80df099a05d435282550c522d920c8c0411b2e037c6c484d51979026677380af02fa170c5ff8193034a12c47738bff09f613f403a817d008a2fb404c85af06ce1334352868b0a4a10c40c841fb83e2020c050805903f606cc106855f04a30684587420d8142016404181f103f606cc118820c8427094412a82631bea171a106cb910b8e053c0a689db01b616ec07f404396b22c6c5a88b5d091a010c2d7820f198907ee057853503f305f42e18bed16e6010c0d284b10b5e3314266843106d21a945fa8f6d0c520a745b2825517cd07c60418bfd03e2020c05080af00b22fec2588157036614d40be848d04b213343528629161e05c45f68257161a135464341f181062ff4050808302ae06cc02c8bfb0a6a05f4246802300820964662821f0abe0682011cb5916862c6c0118b5080b301640dcc08317710166041805917f906865fc80a316e5067e43d8031141d0166050819f036a020c0ab80590a6e2ffc286823907f2055a02cc1b517da055c0cf80591eda0e2c51d825504ae05d65f3829d17e901660dc8b0f008205f45ff80df17ea0f441b4817500b1067e0dc817d0a6a159c2ae808317f22ffc27f825b16e6064e587804101be06461e88bf4831b07e431a865283170dec16f8d6c82ff07c42f740a1885602842e38415058d008e246802280d70ddc0358d6c817f32ac61a866b1ac90286215817f017e02820b6cf4f202502fe02585c708060ad4702816d07750286050817f085615ac0c540a182fe10ac05080bf031612d41c485c70b0a16241dd850d08960b8a0c5c18112ad062616d85d4817f10ac0bf80a103120ac433f850d0316156c1c4830505fe09d416a8149048202fa0c5c04b00621cdc0fd418983120284215818b085615bc27485350b8e10041a583b88317084c2e340a18142094a0c0c26d030235b2050c18b0142156c0c88370814306340c58189094214d40bf842b0712012c018819103260bfc182835b0141064e39b83f707620d220c8ce8d031106360c48e8d161d062e215827881bf13fc10680de831310ac15a41878322062c0c48b58830314dc6b7417f82fe06040c38b3d0856342c68b81a11b8e34820c3c42b0302067c685418182fe) (ReplayFast.packedGroup 6 0x33cc0b18d1f0116124c0c685dd0305037e03f8025004604cc025407f80461b4402ec025009614b4011855900ba01fc34383910046009402585590aae010a03fc02304f601760258023004a155c2ac80ee80970174025802300fe25e40af825304ba08d4034407f80ba012c11d805d0096008c06f825300fe097206fc0250046037c01180250b3603dc23784a7094616dc343872d07e2403479d40f780462cbc01240df9dce1b245974073959a00c445c405d80ba012c11c405d8096008c012805d00e6037c25a853102f2090c0cf83c902fd037e011805d0da201cc12180f702f206fc3a2804b01bd03de011805d0da20c64011805d04860094282804b0da201cc07b817f0dae166c27781bb207e3a8436c8e0280e700940398531077901ce011805d009600942828f250782090c0bf86d70eb6166c80684ef0b6e1b6434d405d83161a1c0128ee70086008c012818b1e4a064c11681bc8097020c213804b0046057c012805d168a05e40938e6b147601cc034818512e625bc4b388bf081a1362039c04b024e008c02e84a712f2010c7b4816880bb0094735807306de008c01284b502be13c40398127060a01740dd4073804a04042e6804b024e09047358e050046056425386d102e2010c04d84cf1e0e091c1e689810b7a403c039839282e3008c368804b02e1057e0118025029a2cba025c0251e4a061c011804b02be141417f82d7031601a40c289a902fd062e0128023094e2cba0c3c023004a012c0af83c105fe0c140e182db00b906164a489470bb225120afc505096a2d2c2788533068a0de40dd86d10325012e0258b4105fe1c4c182404b9c22008c0128505093612d42998379030a13d41a283431cd6061c025818b1c5a0af473581271c223a742c2828f02bd062e0ae817f0e61061e0ac8169000e002c1238f071c0626020c2c59b1e1a0f020c0ce03038d05e60bc85510a9a35aa0bccd690a9e364203fc069094e01a46df807e826715642aa81bc81ef0c34187837e808703dc5b94025804a008c2848179004a008c021818103e5010e0118025177e04cc0118025030a05f4079850902ba173c73180af06a226947338042830b06040998ee304a601a412e4181804600940ae8151003203d2099c023004a142409981799ef226a20bacbbf01e614240ae8e3a826708e4012802302ba0baa043c5090229010e4c780430946021c0ee40f797aa02945fc40e1894e37c407a40bf801a268a043cbd51772123c5b9404381c2010a031c4eb09d2018a03fc187010e342a012cee3004900ee3b882710f75009601280bf0075010e6b7853b1ad500ee021803b038600ec02180f7010e01fc09940f79a1634ac6b78b491ad6061c29d80f681c315042a78d96810f061c0bc404382ea06040be807f0076010c070806b8a822ffa021cd0b1a5635bc0358b49010e12cc6828503008618b46b4868f077a0d9c293418180fe094a0bcc1a3167901fe011802502b201fc09380fd02a105de5bf8bf707a630020bac0230da20092070cbff17722f0c07b8b0e810f021c685407f8046009403f80b302b2173c27b83d70eb501fe01d80f301c100ee03f823900760bec2e9403b804a01fc0ba81b50472008c01d830105b6026c2dd8215094e146c2e7850716260fec287834d078100ee012807f0106008c10a803b04a105d611b807f804601fc0128f5d004501fe118820700fd0386011817f01c1021e6958d6f01ee2d22021c53f0aa235ba012c0e3004a020c2174025804a081c021403b865600ec21d808682db1614135403b8a36141c1954025804a008c118856302ea05b401d807e82eb009401185630462087c0b6807f80fe0baa0b6c59b0b7616e2099c13300d6085c057415f92de28ec4ac88bf0aee16b406c810b01a225b20a8c4f70b9d009601280e2829b128c6344133928a251c2ec8ee31291009611b80af004615940128207128a020c5d683a31281048679a85c8804b3b8c0c2825300460094071c0830d0d03862e784f700ff1d8c3af85dd0ed501ae6858d2b040635ba034c1971a162fc46b5404b80fe065468540439dc61b5a012c5630309008e0128023010609f4130804302420fa47bc8fd503b5010e021859b004a020c1308023009606ac5f4817880970094041827d00460fa40344043804a020c13080430046012c03581ab04a5012e02180250096172c2298303010609846ce862b0062008c5648abf06ba0efc5c883bd021205340718aa305c20382090c1a9060a0bfc0998192813307dc1b54085897212fc1768f0d019101a601281810322010e0118043004a021403482ff010606a404c830502da064a04cc085004605d425e8043004a06ac0ec802504fa0544042c02302ea010c012826104ea12f417f82d30109010e0ba852d004a008c25e804b0062010c090815f1d5a0c5c2d9817a808705d42968025008615cc01184bd009600c413e83ed0132057e0a6815e80d3008c0ba8beb004a12f40348d4f032501a6011806902e9010e0ba8177004a008c0d5867f04ea048418b852d029a010a0bbc02302ea009414583e90006322c33f4175804a15ac0418023004a09840d5844100060a2a0a8c035004606ac76c828a804b008c0ba8375004605dc0d783e7035a05f40ba8def015e020c5ff85c3034a12bc0c58cf71b062d6c01281508317008c0ba8def02ee)))) (q (q (ReplayFast.packedGroup 6 0x2fe00f8337026a03ca04fc45b024e027a059c42905e63a7204fc27f0576258c011401d803a0c2c095409d84622e7a03ec447075218bc3504071867e02ba02cc45b0062049c0a78447102a09bc7568a3f1462042406b807d00b20ff4527809d08a610640388b8e813b00c40668a550116317a03ec40f006201f444d8a50813302bc032c09f00c9023e1d08a5080fb00c405e80c300f9021626382a680f7204c15987f480ef0e3c04740599ffe0162039c0011c6501a60008f2880cb0acc011405f8e1600c43dc405d820e0342024cf6d1dc5000610c80490132000402e8e6500ca38b402f82e480cb012404c800100ba10842cd86a91c5e3b8c7168451015e0a541498291010608e41158155064207940ac871f083610da02fc0490132000402e8e651c3201a202ece0d0842166c3548e2f1dc638b42288031028e04c40979043019a107402e83af06e610b4059843f01160f3457f841b06261eca02ec41d1dc614740188a5913ca294c1108ffc80030174211804908a20ab404c8e65204a0004038809d006229643be877914a202fc1d78fc100ca0b642df858718123c1c29b8c0a80030e1c018830300e6041c02f841d14b21ddc3bd8e51017e184c30a83af0cc21a043368001149d01a60188a5914a223b451f86cb13c9019652c8f8f14b5017604c804900620ab403281471bd63ecc18182bd00ba134440a40658092114404c8031055a3ab402c8069082e01c4032802d0062205472e8a4e80cb11447c3803114b22944529808513ca01940a5406980923ab403b8099055a0c0c20e807b0062296c034881480f7012404c83030116033403d8ead0062016403b8451055a3e1c75880c105f23044032c06514a503060458ead006211442e885d30676041408e86131c9228c452d80f1102901de22880490062386403b80590106051c5c7405f820e00c45668ac1074a394430a85fd1e16284202ec0311236051c3f4805f00ba107c6f64099813202ba050c031147d026604f8049055a0aec2288077083a3eac05f4073806223b2034c03100be2a84545810901ae09cc31d4049815e0f8c15d845100ee0a240248099110e020c034813d047201cc45488ab0842166c7168295014101ce57b82bb070e3864228886d01922f5c14a8155087e01cc78b85bf0dba0d9423b8df70912126c763889080e701cc45a83731dc501a62288077010620fc4248847044a10842cd8ee30a2a1aa411c8b2f17bd012604f88830576114403b8289070e386404c82ad044a0124034886d05ea176c325903710f501a615d845100ee01a204cc09907c60aea04cce051c3202647d5801f08a201dc14483870182031406488ab0dfa1162064c86d011d03167d5801f116e1c1422c40c19f56007c3758459109102660418099057639ac22881cd1bc20bdc37d855b0aae03142e2871f16d2000c0178dc9038502667028e1901823eac44388a3112621bc2288ea701320d4c2ca809100ee227c71a883f08220c8c06c82d1025903067d58887055a0b9c15d84511d4e386403b804905120e1c173822501820174422883d10720c8c1a982c501220c1c1b640c1844a21b409280c0818b155c7b681e481830bd42ff8fdc817f00c4529849911d902ce0188a548143089c29a8f1715ee37dc301408f811e374c2fb8fdc81330e7c1c788ac811700c4061881480031314208844d06260b0c74d83cf021e0d7c06280c1064a0c9c2bf857d0a260002042c60f0cce04647c8867880ff042c44c40698bb6211a032c09113c9017648c8031108101667cb8da28097041c485404980623eda012c0a51605008e0128059004606b4119802500b2008c0d683ee8047008c0248059004a056c175404980b208e4032804b004601645df80250cae01242b282311aa602bc0418b0f17f62eb419a805d17f6063c5f685af12e20e8c4b4405d9c3e271c0c7896507460802024ce6b004a012c011804900b9019601280590046069c7ae4059804a01640258beb01150166012804b004601640d4806480b3012c011805900cb2efc071405980b202cc0254059804a012c024802301de0a342e78f890581011e6a784bf008e0a2c02c80648097009406f804b035a0744045404b804a037c0258d4f097a022a025c02502b6008c025806901e60542034c0230096155c04180428097012c012802300fe02142e78f89097e01a2042c07f01be00940d481b10b9e3f5425f8f1880ff037c01281a90362012c011836f1cd6386475686d7010a090c03f80af06620e6c61a8d2b0b5e02340e48916810b06a434e86868097009406f8047004602146a78b53051611f40254085804a037c023815b004606c40d48059026603cc04285171f36028404c80bf01ed021601280df008e06c402c81a9029a02140648f1102f5053606f8025004604cc079814d0352056c34380430a120f047238f0c8267011c0d8805904be06a40ad8505097a0dbc7018f110016018206fc0830266037c01141338106064c11c8427032501fe03f8d6a81ef03d434340df8326159412840a1829a190a025c15b029a012c72383f481333bac70e80c8811702842e7407f98a207d46a240698dae05ec04c800d01e9017636e817a8097380c12f4025804a012c296805d0ae20094011804b0aaa156403f806900ba090c29685570a6a05fc06f894512860e5c6b48c4f1b22) (q (ReplayFast.packedGroup 6 0x25604a85ca814f029c58c40f384fa120c704408b819a220c52a8a51149e02b4045839f18ed02961d9833906fa0fc48124025814605ac01280a51631029e0f48b168147028c0534025804a1c040b540f19156011456540258e02009206fc9db1b8e11aa068c0a105660abc44140a5814a2c2a051c0a301e1029e5ba80a716dd02ce29a83a1072a037c1c08395157902a6771852f0a62020474e408f8002023c10c800a811f041407980ff020e111c07b8219011e0ab408f860f1baa38644f283c71461023e10c80f7011e03cc049c0451105023e07b89e502463ae407b8a3f059e220c0478a5b081a023409f8dd50d26176400f852d14a6073c528408f81ee0864054881501fa043c08580110166007c8218a55011e110c2028e2d057a0044068845d01b21a4c5188dd50cde04a44f285890b0a024c04b8a528153086407b89e5021e086407e80f7059e01b400f808f0df2220a047c21901ee023a036c59b00223b8c3fc80a90a3a294c528806d149d043e0798105808a03fe07b8219110503f607b8219147d03de2ee803111220044771851d0bbe007c80380a911122214036888681e7000447b8011043223b42ef85dd003e23ec77180a9200e147447788f100da23ca050c0a1110103c63808bda81df128435c85e704f9037607780dd1ae2077c6a640dd83da0372077cd8b1a8207846b240ed8c7240b2075c3871d9d035e05783e101ad039607280e99616077c58440e588d6077c5e080eb16f503760f38d2c81af030401b40c58432151a060c177087207b46038c0f07a62e0a05fc06508660062004c009030102d60048150815300242f940978012106a04ac0090c9d02260048f06810300247014065818a02ba02fc91b0062210a01dc0d71721005e01d8017071e0e5c571403b87320e941d68adc802f2ba41d18ade8023037410c8017002200ec3b98f410eb20b5459a8719012a0d0404682fb16d500ee3ac80af039202bc0ae86f3166a0acc5e1401f80be29ec00f8a5909e6007c52c80af111e017c53d8e6b007623e40328a7f000220847b58361006e113c20b83db01062ea45f681ef03c62fcc5e084a507f214340ba403b80be29ec232803a80cb002402f8a7b0f12223c018880314b1018e2378f4680bf00ec02f8a4b015e116c032888e80bf007c7028a588077296400fc031111d0076203886a80333d740b2803504f9004e0f580ae8017295c018888c8013004c004844f0016000424084750a36172a009c009003a004c01d845301d9004e00484850796121c23a8453061203a405f80fc8013007c1878485090e11d400480130d460c242e98f89057a006402f8063006201143c987b70f6a1c8406c808880c7007438785dd0dfd006609380fc80270024005cfab003d002600487d309021214243847d08ea1dc4005801d0faa176c3db400988ea11f400e8487090a12040048771003e11447c380010016004c01887b5073a0c0c03980b50b95004e00e870f0bb61bfa005c45101d90026004801f0616002c00c80130fb61f642288f870f8e0c4c38680310f7613cc04080610d6e1ba2004c01d09021214243847d08ea116c3b8803b00121c3200ec01d200e007a00ec06301e21c342408485090e11f423a877100c600747068131028d018e242848708ea018c184818901f9018e2cd801d024e39ac120900d01c9008604b8020803b03cc70680a901e6002c009801d1c2603ec5f4806301de1204242848708fa11d406040a981e638340548031003e166c3fc8264815303cc706801f090a166c3fc80a881e703cc0a28787008e1bd2079c6f501e300c43be40ef890a02a201dc481090a121c23e84750075039e018883b059221aa06fc031115d03763bc80310de5036e5b681ef16ed035e5c281ef1735034e04183e4812f025c0ef81ca81932e2c5c881e9170903161f28e9f0869030e17e8b9080ab015440b40c18ee2011c3ed40a988ea11f42438481022d026604c8329024a02444224099988e30fc12a8c2a80f718642d4861080b308a41d58adb073e2b8a026c4730495011e70280af008e041c223845b00ca278c05483a31485011e70280d2801300dc7358101057a00242ec8a3b00b2041c06c815301a1002608082bd1cd638140048037008e293402683ad14fd01362028ce905321a4c06c8dd50191011e0048045018224e2004ce05009a01ec02380090165011e22d804d00f600dc202804701a602644f18a2f09b2290a023c4291c3e167c33780dd08da03fc0238267135a003c366407b806e030c22d8045029208640668c6101a6116c0228149006e0c0403d82bd0189034e22d8045013223aa061c405008a030c2ce88130fce0d6440c409f85f61a1a026c037008a027c0838e2d057a33b406280d31aea0d542c2804d011a04a46ea869319d20e1c1d682410f12106c53840c5820e031436740d39cd600dc202804d10420e9c408409f806e011406980e7013e23e2069cee30a3a01143f38d7506aa1614026871b0e3223e420d82210489032627389fc818b18746fc811a8183176402288fa813f01143f380c311e20e84388823f11de15ec81e405991f2011606080450276027a022c0c100b2036c093845b013e0b840698e191d560cf41f985a10a5a11a41f5824b05561b7c02280fe8183049c0188a590182049c0dc40c19d12027e04f81270141) (ReplayFast.packedGroup 6 0x314061401380020582003cbc117a6077c5f6400580ee220a001c08f009e02bc0038003001a3d740b281671bfe001423881d7190d00360478f368007020c047804f015e001c009803b0006001c2b28de0800f001c001804f015e023c0a2814305f6020c00c82610d0e1444052800d00420ed41ff81c5003600cc426400d81ea00140068ea700c10086027800705f6023c00180af010600643438143014a404c02180a3014e1bdc01640198006013c0038143011e00644bb8f69009e001c0478003003202bc4bb800501ea00bc288814500ae033404182fb028600940c983b301ca206c3f3881904d21f8a00cc145015e015c06680371626020c17d801104fa03040528b6920260014017802503ae117c0344007809e023c17f8019009e000c02980af011e08c40418021028600e40038433054600aa01cc003015e020c016808f02ae029404d86f701b62dca015c02b16190086038804e8033013c047830100320082019c051050d008602780030286020c0108509011e26a407a807905490086029804f011e0a8c04a802d005602bc11885591eba00e45fa81e3178900660018053011e006422880cb1e4d00667f1850908a20452001c033011e000c071804d004200cc032800300aa013c057808f162600644bb86d1090600bc074802d1ed2085c0128bd90ac22f740a48333026e29840238884809b00cc001808f078900860198065000602bc0478021009a07a40ef8c7b0da22e22026cc9903c62e2c3688c7c806700cc001808f00ce0a8c026857502410136019800300a6019c04782f0800f05940b380070099019e0278231000602bc04782fb00ce3d742554067809e0bec00180af011e019a032c08f004500ce03280330006023c00882eb01c501960198055009e00447ae86d112ee08c40178f69004a155c05a403999ae33ec10482031846354c665403380060154029804f015e023c0198039005603741188dff004601940f381e319f1019666b81ef1a99016e0478496807300cc0018055015e023c01682170072112405f80ef0c8215ac03d85731d7a147429688fb01d629ca01cc04f0066000c057808f04620bec6ff86a68067000c02a8053009e02bc047827d033600ae01682cd11d60b44517401b8126263a001c04f0006006c34e85591ef1006e001804f0056006c118843300a60ce40168055011e008c0198075099e3d7c31580848067015405780db011a024447b883b117623cc03e8e3911dd00ae027800305f6020200dc04f0006022c00d82fb1b9e00ac01980fa8037013c0378e9f0486014c0478dcf000e021421e82b88007013c057801b1626022c029808f005a10cc10b80e100062da45b1846f08e2138c0eb800d00de05ec0e1803901f201ca01cc0af0182031c06b4003803610cc045805500a6000c0028f6900b600e401a81d71e560094770847906ae05ec0e184ed0771006e02780af011e00b419c8217012a0194150808304c203d400d8005002a00dc067831f15ee10e42de808680cb1a7403240958916013a049c223174a0674585408b80aa0524040c083009e02bc016821700a6023c03980f5000a01d44bb80c9046215640b98b8716d6083c5ce4073815e00ec2198231171501b605780678106030a02ac127009d014605782231616014402a40539cd6013e03b805314ae01b40274053809e01dc210805314a60ecc81240539d4e00b4048807714a2220c52782e90ce619ec33486010cf20c440568a551bd63bfc05e904705de20540a088ec809f01dc441807700a623b4016806714a602440398a5714a20e3c19682ef069e17dc33380bd009e02ac33c821d0622253c77f8a55017602b2029c02d00ee019c529809100e6295c5288ea71cca293c40a82e900a6093433d406780ee01cc52b806700ee0ecc0478ea71f460202033c07700e6019c52b40819cca2ccc045407380ee01cc5188a5b081a00b470c8ead147e29441ac88ec80e701dc52d840d005a294426c809311d901a623c847f012900b6057808310d6007404089ef005a278c15989e9089a023c32c8b910c1e050c6ea88d71da239ac4f0402d803a02044f78073011e028404f88d705a63cd4016805701a227b2016c9e90142235c14289eb011e01cc00e809f05a63cd4083808113de277406181451f0e20244f380d50812104c02989ed005a01a47a18b0681a313cc72b83d9101101ce435801d010227bc073801f01a201cc16d81431ebe04e2073c08f13d2020c039851513c61a741598bfc80e70284068801d010227bc22880730bca0ae2068c01d010227bc46b886b014a27a414289ea813f028446b89e101b2007404089ef011e027c065c11300e5027e00e808113de21ac05088d7020e023c15e8f030c3a37e42798809023627b46f580570106027a050c08f022221ac00e804505b627bc28081431c9e021406582a68103011c4354077806203dc4468011011e00c403b801f0bb6224422880731dc610842e58505071a020203bc031014220ec7d58889110e02bc0738076814303f400f8031011e0b9c07f888d1f5621ac4448091015e03b404180a101a22dcc0e48f5f178503fe047803105ce116c2ee802311223a2406880ae81fb00c407e8011006203fc44485db1122166c77180730d56161404440ff80620d9c29a808f0bb622442288ee3016e172a07ec5df1119))) (q (ReplayFast.packedGroup 5 0xc74202859b07423f9441f400f803e0004022800f004a38b415e859b088e02cc00d8abd00be281c083802e804b002c212801080370e8400d8001008a23b200dc001001e38b415e800b084a410c2cd8447000e1474083801b141600bc0088ac28037111c71682bd020e0b2c67486930ce21b1c000800b084a0044015400f801e009a003c001001e174c7718f89057a00845668ac101e22a3c1d08007123e036402e8302801f006c012400b8016003c03b80270037176400d40278002296a012c00114ad002e000800a801f000403b8a5700ee410c00780010b61003e000807700362ae477184290022009c1c68ee30206018c70c859b068e373400780250019009e000859b000a3a82008c0110151001e000904314b500060008e05000d00660478018804b023c1544023811e09f200ec08f04c1005e0478686802b023c2e4400d811e172a003c0071102011c5244007811e008c05782b3001a39ac2d18007003622342ec8890800f023c73580af0092001c2e3887f0036221c5d5802d0a2a009a006c101000e023c01180af0566171c006801502da1624008801b111a221c2cd80970742145401680491e1a0edc6a84015811e008c057800d0566049c73585cb02de00740e98f5f005210ec1fc8f6d002a11fc2e7824f07f6005c1c2832b0131003604785c7015e0034118808301a609f44ed88c71eda3d7c2b5856f036e13b41dc838505b60d8a00ec08f015e040400e8007040a112200ec08f015e040424b8035000e09f417d86da800b023c2cd8e2d057a004477185850b1202242d688b1000a00c4022801d004a00ac476802f85963e82015c03114a5008601088a68053074c15b89a8804f072469f8d3704aa341a012c0250212012a012c07f107d003e7f180110112092c00780b91e01008645585d91151004e04785c68003000422880070b95002600980110842166c2dc85b71dc6186c28280088037000c00f401980422bea003c00300562cbc7718025005602bc36e80c5165e146c10c801b0032020c08082fb162600bc0be81ab09e20cbc00f8007006e2f6401382830b5600a40798b7c804f00dc57b8dc7000e16f44ed8033004e37dc14f8dde806f150401b8bcc804f2f645be8bd116162edc013803f008202c201bc54103be2ffa019cdc713b6037c072806a805f007c017803303be2fec29e8bfe80672f3429e8bc8805f2f7429d8be08057129c012c01b0032020c0e6868705f60402010caf703d22bd200cc019003714241fc4019803602bc04e821901060064057401b84320c1400f801b094e2cbc0628083036a2e7429d8b98803708640364017870e005c1c180588033) (q (ReplayFast.packedGroup 2 0x1c00e4003800a000c00581f3001900160008083000a016c01e82810046129c001800b0a360054004810c8003000c000400b88a20012003c0170032021a000c0010471001600180770002295c000800b001e008421280110002003c01088a911420e8443780071146006c7448005016e004a00dc0012086) (ReplayFast.packedGroup 0 0x15e020c00080030016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23143 : (runProg 6 (evenMask 217) (s23143,get4 s23143 0) p23143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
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
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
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
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h16 h26 h64 h72 h78 h86 h87 h90 h92 h102 h126 h127
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s23143 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4960 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1160,(R Z5537 u87 87),Z1160,Z1160⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z7007 u6 6),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3399⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z5116 u26 26) u78 78) u90 90),(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1467,Z5654,Z1467,Z1467⟩,⟨(R u113 Z2516 113),(R Z7298 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3710⟩,⟨⟨(R Z616 u92 92),(R Z5250 u102 102),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R Z1674 u92 92) u128 128),Z6458,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u49 Z2688 49),(R Z7491 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩,(R Z4156 u78 78)⟩,⟨⟨Z991,(R (R Z5427 u86 86) u87 87),Z991,Z991⟩,⟨(R Z2046 u111 111),(R Z6911 u6 6),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R (R Z2968 u26 26) u62 62),(R Z7736 u92 92),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩,(R (R Z4444 u26 26) u90 90)⟩⟩,⟨⟨⟨Z35,(R (R Z4987 u26 26) u90 90),Z35,Z35⟩,⟨(R u8 Z1211 8),(R Z5569 u87 87),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u107 Z2274 107),Z7070,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3464⟩,⟨⟨(R u8 Z359 8),(R (R Z5149 u78 78) u102 102),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1506,Z5708,Z1506,Z1506⟩,⟨(R u113 Z2552 113),(R Z7325 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3765⟩,⟨⟨(R (R Z697 u6 6) u16 16),Z5279,(R (R Z697 u6 6) u16 16),(R (R Z697 u6 6) u16 16)⟩,⟨Z1784,(R Z6764 u16 16),Z1784,Z1784⟩,⟨(R Z2808 u63 63),Z7534,(R Z2808 u63 63),(R Z2808 u63 63)⟩,Z4216⟩,⟨⟨Z1007,(R Z5448 u86 86),Z1007,Z1007⟩,⟨Z2063,(R Z6932 u6 6),Z2063,Z2063⟩,(R u127 (R u107 Z3037 107) 127),Z4504⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5064 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1270,(R (R Z5599 u26 26) u90 90),Z1270,Z1270⟩,⟨Z2329,Z7123,Z2329,Z2329⟩,Z3598⟩,⟨⟨Z466,(R (R (R Z5209 u26 26) u86 86) u90 90),Z466,Z466⟩,⟨Z1574,(R Z5765 u102 102),Z1574,Z1574⟩,⟨(R u113 Z2617 113),(R Z7367 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3866⟩,⟨⟨Z810,(R (R Z5332 u87 87) u102 102),Z810,Z810⟩,⟨Z1876,Z6801,Z1876,Z1876⟩,⟨(R u64 Z2849 64),Z7597,(R u64 Z2849 64),(R u64 Z2849 64)⟩,(R (R (R Z4318 u26 26) u86 86) u90 90)⟩,⟨⟨(R Z1039 u92 92),(R Z5478 u86 86),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R (R Z2101 u72 72) u102 102),(R (R Z6961 u6 6) u92 92),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,(R u126 Z3203 126),Z4596⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z5095 u78 78) u86 86),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1398,(R (R Z5620 u26 26) u90 90),Z1398,Z1398⟩,⟨Z2479,(R Z7179 u16 16),Z2479,Z2479⟩,Z3654⟩,⟨⟨(R u107 Z556 107),(R Z5229 u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u127 Z1614 127),(R Z5820 u102 102),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨Z2666,Z7428,Z2666,Z2666⟩,(R Z4092 u102 102)⟩,⟨⟨Z883,(R Z5382 u102 102),Z883,Z883⟩,⟨(R Z1966 u6 6),Z6863,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2878,(R Z7648 u92 92),Z2878,Z2878⟩,(R Z4384 u87 87)⟩,⟨⟨Z1099,(R (R (R Z5509 u26 26) u87 87) u90 90),Z1099,Z1099⟩,⟨Z2205,(R Z6979 u6 6),Z2205,Z2205⟩,(R u64 (R (R Z3286 u62 62) u63 63) 64),(R (R Z4906 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4966 u26 26) u87 87) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1164,(R Z5544 u87 87),Z1164,Z1164⟩,⟨(R u43 Z2246 43),(R Z7027 u6 6),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3434⟩,⟨⟨Z300,(R (R (R Z5120 u26 26) u78 78) u90 90),Z300,Z300⟩,⟨Z1472,Z5660,Z1472,Z1472⟩,⟨(R u113 Z2521 113),(R Z7304 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3719⟩,⟨⟨(R u45 Z628 45),Z5255,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6718 u6 6),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2714 113),(R Z7502 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z4168 u78 78)⟩,⟨⟨Z995,(R (R (R Z5433 u26 26) u86 86) u90 90),Z995,Z995⟩,⟨Z2050,(R (R Z6919 u6 6) u16 16),Z2050,Z2050⟩,⟨(R u126 Z2983 126),Z7771,(R u126 Z2983 126),(R u126 Z2983 126)⟩,(R (R Z4454 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5009,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u8 Z1218 8),(R Z5577 u87 87),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u107 Z2278 107),Z7087,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3498⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),(R Z5153 u78 78),(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨(R Z1517 u125 125),(R Z5728 u102 102),(R Z1517 u125 125),(R Z1517 u125 125)⟩,⟨(R u113 Z2556 113),(R (R Z7333 u16 16) u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3799⟩,⟨⟨(R Z748 u16 16),(R Z5287 u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1807,(R (R Z6769 u16 16) u92 92),Z1807,Z1807⟩,⟨(R u127 Z2815 127),(R Z7568 u92 92),(R u127 Z2815 127),(R u127 Z2815 127)⟩,Z4232⟩,⟨⟨Z1018,(R Z5455 u86 86),Z1018,Z1018⟩,⟨(R u8 Z2067 8),(R (R Z6936 u6 6) u92 92),(R u8 Z2067 8),(R u8 Z2067 8)⟩,(R u64 Z3063 64),Z4530⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5070 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1302 u90 90),(R (R Z5603 u26 26) u90 90),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u45 Z2334 45),(R Z7132 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3616⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z5213 u86 86),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1580,Z5779,Z1580,Z1580⟩,⟨Z2647,Z7402,Z2647,Z2647⟩,Z3892⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R Z5337 u87 87),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1885,Z6820,Z1885,Z1885⟩,⟨(R u64 Z2854 64),Z7602,(R u64 Z2854 64),(R u64 Z2854 64)⟩,(R Z4334 u86 86)⟩,⟨⟨Z1044,(R (R Z5484 u86 86) u102 102),Z1044,Z1044⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6966 u6 6),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R (R u126 (R Z3207 u125 125) 126) u128 128),Z4612⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5099 u78 78) u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1418,(R (R (R Z5627 u26 26) u90 90) u102 102),Z1418,Z1418⟩,⟨(R u49 Z2490 49),(R Z7217 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3672⟩,⟨⟨Z573,(R (R Z5235 u26 26) u90 90),Z573,Z573⟩,⟨(R u64 Z1629 64),Z5843,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨Z2671,(R Z7434 u92 92),Z2671,Z2671⟩,Z4108⟩,⟨⟨(R Z932 u86 86),(R Z5394 u102 102),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z2006,Z6872,Z2006,Z2006⟩,⟨(R Z2887 u128 128),Z7654,(R Z2887 u128 128),(R Z2887 u128 128)⟩,(R Z4408 u87 87)⟩,⟨⟨Z1106,(R (R (R (R Z5513 u26 26) u87 87) u90 90) u102 102),Z1106,Z1106⟩,⟨(R u43 Z2214 43),(R Z6984 u6 6),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3325,Z4927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4979 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1173,(R Z5548 u87 87),Z1173,Z1173⟩,⟨(R u43 Z2250 43),(R Z7043 u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3452⟩,⟨⟨(R u8 Z310 8),(R (R (R Z5124 u26 26) u78 78) u90 90),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1493,Z5674,Z1493,Z1493⟩,⟨(R u49 Z2525 49),(R (R Z7310 u16 16) u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3756⟩,⟨⟨(R u109 Z660 109),Z5261,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1731,(R Z6724 u6 6),Z1731,Z1731⟩,⟨Z2734,Z7507,Z2734,Z2734⟩,(R Z4194 u86 86)⟩,⟨⟨Z999,(R (R (R Z5437 u26 26) u86 86) u90 90),Z999,Z999⟩,⟨Z2054,(R (R Z6923 u6 6) u16 16),Z2054,Z2054⟩,⟨Z2999,Z7782,Z2999,Z2999⟩,Z4472⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5036,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1245,(R (R Z5588 u26 26) u90 90),Z1245,Z1245⟩,⟨(R u45 Z2305 45),Z7102,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3519⟩,⟨⟨(R u1 Z414 1),(R (R Z5166 u78 78) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1522,Z5738,Z1522,Z1522⟩,⟨(R u49 Z2579 49),(R Z7341 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3825⟩,⟨⟨Z756,Z5294,Z756,Z756⟩,⟨Z1850,(R Z6777 u16 16),Z1850,Z1850⟩,⟨(R u127 Z2830 127),Z7574,(R u127 Z2830 127),(R u127 Z2830 127)⟩,(R Z4258 u87 87)⟩,⟨⟨Z1025,(R Z5459 u86 86),Z1025,Z1025⟩,⟨Z2081,(R Z6942 u6 6),Z2081,Z2081⟩,(R Z3099 u128 128),Z4540⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z5083 u78 78),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1360,(R (R (R Z5609 u26 26) u90 90) u102 102),Z1360,Z1360⟩,⟨(R u126 (R u109 Z2358 109) 126),Z7140,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3632⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z5217 u86 86),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1589,(R Z5792 u102 102),Z1589,Z1589⟩,⟨Z2652,Z7411,Z2652,Z2652⟩,(R Z4064 u86 86)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5344 u26 26) u90 90) u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1889,(R Z6839 u92 92),Z1889,Z1889⟩,⟨(R u64 Z2860 64),Z7619,(R u64 Z2860 64),(R u64 Z2860 64)⟩,(R Z4348 u86 86)⟩,⟨⟨Z1065,(R Z5490 u86 86),Z1065,Z1065⟩,⟨Z2155,(R Z6971 u6 6),Z2155,Z2155⟩,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R Z4632 u102 102)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5106 u78 78) u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1422,(R (R Z5634 u26 26) u90 90),Z1422,Z1422⟩,⟨(R u113 Z2507 113),(R Z7251 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3680⟩,⟨⟨(R Z588 u16 16),(R (R (R Z5239 u26 26) u90 90) u102 102),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u64 Z1640 64),Z6006,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨Z2675,(R Z7449 u92 92),Z2675,Z2675⟩,(R (R Z4132 u78 78) u86 86)⟩,⟨⟨Z960,Z5409,Z960,Z960⟩,⟨Z2021,(R (R Z6891 u6 6) u92 92),Z2021,Z2021⟩,⟨(R Z2891 u128 128),Z7663,(R Z2891 u128 128),(R Z2891 u128 128)⟩,(R (R Z4424 u26 26) u90 90)⟩,⟨⟨Z1149,(R (R (R Z5517 u26 26) u87 87) u90 90),Z1149,Z1149⟩,⟨(R u107 Z2228 107),(R (R Z6995 u6 6) u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3352,(R Z4944 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4983 u26 26) u90 90) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1205,(R (R Z5563 u87 87) u102 102),Z1205,Z1205⟩,⟨(R u107 Z2270 107),(R Z7056 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3458⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z5138 u78 78),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1498,Z5687,Z1498,Z1498⟩,⟨(R u49 Z2530 49),(R Z7320 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3761⟩,⟨⟨(R (R Z692 u6 6) u16 16),Z5268,(R (R Z692 u6 6) u16 16),(R (R Z692 u6 6) u16 16)⟩,⟨(R Z1778 u102 102),Z6736,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u126 Z2771 126),(R Z7525 u92 92),(R u126 Z2771 126),(R u126 Z2771 126)⟩,(R (R Z4202 u26 26) u90 90)⟩,⟨⟨Z1003,(R Z5443 u86 86),Z1003,Z1003⟩,⟨(R u8 Z2059 8),(R (R Z6927 u6 6) u16 16),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R u107 Z3028 107),Z7791,(R u107 Z3028 107),(R u107 Z3028 107)⟩,Z4490⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5059 u78 78) u87 87),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R Z5593 u26 26) u90 90),(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨(R u45 Z2312 45),Z7114,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3553⟩,⟨⟨(R u65 Z446 65),(R Z5187 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u126 Z1549 126),(R Z5753 u102 102),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u113 Z2605 113),(R (R Z7358 u16 16) u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3842⟩,⟨⟨(R Z774 u111 111),Z5307,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1859,Z6788,Z1859,Z1859⟩,⟨Z2844,(R Z7588 u92 92),Z2844,Z2844⟩,Z4280⟩,⟨⟨Z1034,(R Z5474 u86 86),Z1034,Z1034⟩,⟨(R (R Z2097 u72 72) u102 102),(R Z6950 u6 6),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,(R (R Z3103 u92 92) u128 128),Z4572⟩⟩,⟨⟨⟨Z165,(R (R Z5090 u78 78) u86 86),Z165,Z165⟩,⟨Z1371,(R (R Z5613 u26 26) u90 90),Z1371,Z1371⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7173 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3641⟩,⟨⟨(R u43 Z531 43),(R Z5223 u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u127 Z1605 127),Z5804,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨Z2660,Z7417,Z2660,Z2660⟩,Z4076⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5369,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1939 u102 102),Z6851,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2870,(R Z7643 u92 92),Z2870,Z2870⟩,(R (R (R Z4370 u26 26) u87 87) u90 90)⟩,⟨⟨(R Z1093 u86 86),(R Z5496 u86 86),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2178,(R Z6975 u6 6),Z2178,Z2178⟩,(R u64 Z3281 64),Z4680⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5110 u78 78) u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1432,(R (R Z5640 u26 26) u90 90),Z1432,Z1432⟩,⟨(R u113 Z2511 113),(R Z7293 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3686⟩,⟨⟨Z602,(R (R Z5243 u26 26) u90 90),Z602,Z602⟩,⟨Z1654,(R (R Z6061 u6 6) u92 92),Z1654,Z1654⟩,⟨Z2679,Z7464,Z2679,Z2679⟩,(R Z4144 u78 78)⟩,⟨⟨Z986,(R (R Z5420 u86 86) u87 87),Z986,Z986⟩,⟨Z2032,(R (R Z6901 u6 6) u16 16),Z2032,Z2032⟩,⟨(R Z2942 u125 125),Z7682,(R Z2942 u125 125),(R Z2942 u125 125)⟩,(R (R Z4430 u26 26) u90 90)⟩,⟨⟨Z1154,(R Z5526 u87 87),Z1154,Z1154⟩,⟨(R u107 Z2233 107),(R Z7003 u6 6),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3393,(R Z4955 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4961 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1161,(R Z5538 u87 87),Z1161,Z1161⟩,⟨Z2242,(R Z7012 u6 6),Z2242,Z2242⟩,Z3401⟩,⟨⟨(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102),(R (R (R Z5117 u26 26) u78 78) u90 90),(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102),(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102)⟩,⟨Z1468,Z5656,Z1468,Z1468⟩,⟨(R u113 Z2517 113),(R Z7300 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3712⟩,⟨⟨(R Z617 u92 92),Z5251,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z6713 u6 6),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u49 Z2694 49),Z7492,(R u49 Z2694 49),(R u49 Z2694 49)⟩,(R (R Z4160 u78 78) u102 102)⟩,⟨⟨Z992,(R (R Z5428 u86 86) u87 87),Z992,Z992⟩,⟨(R Z2047 u111 111),(R Z6913 u6 6),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R (R Z2972 u26 26) u62 62),(R Z7737 u92 92),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩,(R (R Z4446 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4988 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u8 Z1213 8),(R Z5572 u87 87),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u107 Z2275 107),Z7074,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3465⟩,⟨⟨(R u8 Z360 8),(R Z5150 u78 78),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R Z1514 u125 125),Z5713,(R Z1514 u125 125),(R Z1514 u125 125)⟩,⟨(R u113 Z2553 113),(R Z7327 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3773⟩,⟨⟨Z724,Z5281,Z724,Z724⟩,⟨(R u43 Z1789 43),(R Z6765 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2809 u63 63),Z7535,(R Z2809 u63 63),(R Z2809 u63 63)⟩,Z4220⟩,⟨⟨Z1008,(R Z5449 u86 86),Z1008,Z1008⟩,⟨(R u8 Z2064 8),(R Z6933 u6 6),(R u8 Z2064 8),(R u8 Z2064 8)⟩,(R u127 (R u107 Z3042 107) 127),Z4516⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5065 u78 78) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1278 u26 26),(R (R (R Z5600 u26 26) u90 90) u102 102),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u45 Z2330 45),(R Z7128 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3613⟩,⟨⟨Z472,(R Z5210 u86 86),Z472,Z472⟩,⟨Z1575,Z5768,Z1575,Z1575⟩,⟨Z2628,(R Z7377 u16 16),Z2628,Z2628⟩,Z3868⟩,⟨⟨Z813,(R Z5333 u87 87),Z813,Z813⟩,⟨Z1880,Z6809,Z1880,Z1880⟩,⟨(R u64 Z2851 64),Z7599,(R u64 Z2851 64),(R u64 Z2851 64)⟩,(R (R (R Z4320 u26 26) u86 86) u90 90)⟩,⟨⟨(R Z1040 u92 92),(R (R Z5481 u86 86) u102 102),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6962 u6 6),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u126 Z3204 126),Z4600⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z5096 u78 78) u86 86),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1399,(R (R Z5621 u26 26) u90 90),Z1399,Z1399⟩,⟨(R (R Z2482 u111 111) u128 128),(R Z7184 u16 16),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,Z3656⟩,⟨⟨(R u107 Z557 107),(R Z5230 u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u127 Z1617 127),(R Z5828 u102 102),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨Z2667,Z7429,Z2667,Z2667⟩,Z4098⟩,⟨⟨(R Z907 u26 26),Z5384,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R Z1967 u6 6),Z6869,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2879,(R Z7650 u92 92),Z2879,Z2879⟩,(R Z4402 u87 87)⟩,⟨⟨Z1100,(R (R (R Z5510 u26 26) u87 87) u90 90),Z1100,Z1100⟩,⟨Z2206,(R Z6980 u6 6),Z2206,Z2206⟩,Z3317,(R (R (R Z4908 u26 26) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4973 u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1165,(R Z5545 u87 87),Z1165,Z1165⟩,⟨(R u43 Z2247 43),(R Z7028 u6 6),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3436⟩,⟨⟨(R u8 Z307 8),(R (R (R Z5121 u26 26) u78 78) u90 90),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1473,Z5663,Z1473,Z1473⟩,⟨Z2522,(R Z7305 u16 16),Z2522,Z2522⟩,Z3721⟩,⟨⟨(R u45 Z634 45),Z5258,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6719 u6 6),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2719 113),Z7503,(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4172 u78 78)⟩,⟨⟨Z996,(R (R (R Z5434 u26 26) u86 86) u90 90),Z996,Z996⟩,⟨Z2051,(R (R Z6920 u6 6) u16 16),Z2051,Z2051⟩,⟨(R u126 Z2984 126),Z7772,(R u126 Z2984 126),(R u126 Z2984 126)⟩,(R (R Z4456 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5023,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1219,(R Z5578 u87 87),Z1219,Z1219⟩,⟨(R u45 Z2298 45),Z7089,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3500⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),(R Z5154 u78 78),(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨(R Z1518 u125 125),(R Z5729 u102 102),(R Z1518 u125 125),(R Z1518 u125 125)⟩,⟨(R u113 Z2557 113),(R Z7334 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3800⟩,⟨⟨(R Z749 u16 16),(R Z5288 u102 102),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1815 107),(R Z6770 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u127 Z2818 127),Z7569,(R u127 Z2818 127),(R u127 Z2818 127)⟩,Z4236⟩,⟨⟨Z1019,(R (R Z5456 u86 86) u102 102),Z1019,Z1019⟩,⟨(R u8 Z2068 8),(R Z6937 u6 6),(R u8 Z2068 8),(R u8 Z2068 8)⟩,(R u64 Z3065 64),Z4532⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5074 u78 78) u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1304 u90 90),(R (R Z5604 u26 26) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u45 Z2336 45),(R Z7134 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3617⟩,⟨⟨(R Z507 u78 78),(R (R Z5214 u86 86) u102 102),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1583,Z5780,Z1583,Z1583⟩,⟨Z2648,Z7403,Z2648,Z2648⟩,(R Z4052 u78 78)⟩,⟨⟨(R Z826 u78 78),(R (R Z5340 u26 26) u90 90),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1886,Z6823,Z1886,Z1886⟩,⟨(R u64 Z2855 64),Z7607,(R u64 Z2855 64),(R u64 Z2855 64)⟩,(R Z4336 u86 86)⟩,⟨⟨Z1045,(R (R Z5485 u86 86) u102 102),Z1045,Z1045⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6967 u6 6),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R (R u126 (R Z3208 u125 125) 126) u128 128),(R Z4624 u102 102)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R (R Z5102 u26 26) u78 78) u87 87) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1419,(R (R (R Z5628 u26 26) u90 90) u102 102),Z1419,Z1419⟩,⟨(R u49 Z2496 49),(R Z7228 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3674⟩,⟨⟨Z579,(R (R Z5236 u26 26) u90 90),Z579,Z579⟩,⟨(R u64 Z1632 64),Z5847,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨Z2672,(R Z7444 u92 92),Z2672,Z2672⟩,(R Z4122 u78 78)⟩,⟨⟨(R (R Z934 u86 86) u90 90),Z5397,(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z2017,(R (R Z6885 u6 6) u16 16),Z2017,Z2017⟩,⟨(R Z2888 u128 128),Z7655,(R Z2888 u128 128),(R Z2888 u128 128)⟩,(R Z4410 u87 87)⟩,⟨⟨Z1108,(R (R (R Z5514 u26 26) u87 87) u90 90),Z1108,Z1108⟩,⟨(R u43 Z2223 43),(R Z6988 u6 6),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3337,Z4931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4980 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1202,(R Z5553 u87 87),Z1202,Z1202⟩,⟨(R u43 Z2251 43),(R Z7053 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3454⟩,⟨⟨Z320,(R Z5128 u78 78),Z320,Z320⟩,⟨Z1494,Z5675,Z1494,Z1494⟩,⟨(R u49 Z2526 49),(R Z7311 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3758⟩,⟨⟨(R u109 Z663 109),Z5262,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1742,(R Z6725 u6 6),Z1742,Z1742⟩,⟨Z2737,Z7508,Z2737,Z2737⟩,(R Z4196 u86 86)⟩,⟨⟨Z1000,(R (R (R Z5438 u26 26) u86 86) u90 90),Z1000,Z1000⟩,⟨(R u8 Z2056 8),(R (R Z6924 u6 6) u16 16),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u43 Z3002 43),Z7783,(R u43 Z3002 43),(R u43 Z3002 43)⟩,Z4476⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5042,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z5590 u26 26) u90 90) u102 102),(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨(R u45 Z2306 45),(R Z7108 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3540⟩,⟨⟨Z429,(R Z5173 u78 78),Z429,Z429⟩,⟨Z1527,Z5739,Z1527,Z1527⟩,⟨(R u49 Z2588 49),(R (R Z7353 u16 16) u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3826⟩,⟨⟨Z758,Z5299,Z758,Z758⟩,⟨Z1853,Z6779,Z1853,Z1853⟩,⟨(R Z2836 u87 87),(R Z7578 u92 92),(R Z2836 u87 87),(R Z2836 u87 87)⟩,(R (R Z4262 u26 26) u90 90)⟩,⟨⟨Z1027,(R Z5460 u86 86),Z1027,Z1027⟩,⟨Z2083,(R Z6943 u6 6),Z2083,Z2083⟩,(R (R Z3100 u92 92) u128 128),Z4554⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z5085 u78 78),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1361,(R (R Z5610 u26 26) u90 90),Z1361,Z1361⟩,⟨(R u126 (R u109 Z2361 109) 126),Z7142,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3633⟩,⟨⟨Z512,(R Z5218 u86 86),Z512,Z512⟩,⟨Z1599,(R Z5793 u102 102),Z1599,Z1599⟩,⟨Z2653,(R Z7413 u92 92),Z2653,Z2653⟩,(R Z4068 u87 87)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5345 u26 26) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u45 Z1892 45),(R Z6842 u92 92),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2863,(R Z7633 u92 92),Z2863,Z2863⟩,(R Z4352 u86 86)⟩,⟨⟨(R (R Z1089 u86 86) u87 87),(R Z5491 u86 86),(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z2175,(R (R Z6972 u6 6) u92 92),Z2175,Z2175⟩,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R Z4636 u102 102)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R (R Z5107 u78 78) u87 87) u102 102),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1423,(R (R Z5635 u26 26) u90 90),Z1423,Z1423⟩,⟨(R u113 Z2508 113),(R Z7253 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3682⟩,⟨⟨(R Z590 u16 16),(R (R Z5240 u26 26) u90 90),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u64 Z1643 64),(R (R Z6037 u6 6) u16 16),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨Z2676,Z7455,Z2676,Z2676⟩,(R (R (R Z4138 u26 26) u78 78) u90 90)⟩,⟨⟨(R Z983 u87 87),Z5412,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z2025,(R Z6892 u6 6),Z2025,Z2025⟩,⟨(R Z2892 u128 128),Z7665,(R Z2892 u128 128),(R Z2892 u128 128)⟩,(R (R Z4426 u26 26) u90 90)⟩,⟨⟨Z1150,(R (R (R Z5518 u26 26) u87 87) u90 90),Z1150,Z1150⟩,⟨(R u107 Z2229 107),(R (R Z6997 u6 6) u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3357,Z4946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4984 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1206,(R Z5566 u87 87),Z1206,Z1206⟩,⟨(R u107 Z2271 107),(R Z7059 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3460⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R Z5143 u78 78),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1500,Z5688,Z1500,Z1500⟩,⟨(R u113 Z2549 113),(R (R Z7322 u16 16) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3762⟩,⟨⟨(R (R Z693 u6 6) u16 16),(R Z5269 u102 102),(R (R Z693 u6 6) u16 16),(R (R Z693 u6 6) u16 16)⟩,⟨(R Z1779 u102 102),Z6739,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R (R Z2783 u86 86) u102 102),(R Z7526 u92 92),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩,(R (R Z4204 u26 26) u90 90)⟩,⟨⟨Z1004,(R Z5445 u86 86),Z1004,Z1004⟩,⟨Z2060,(R (R Z6928 u6 6) u16 16),Z2060,Z2060⟩,(R u127 (R u107 Z3031 107) 127),Z4492⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5060 u26 26) u78 78) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R Z5594 u26 26) u90 90),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u109 Z2315 109),Z7119,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3572⟩,⟨⟨(R u65 Z449 65),(R (R Z5195 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u90 90),Z5757,(R (R (R Z1566 u78 78) u86 86) u90 90),(R (R (R Z1566 u78 78) u86 86) u90 90)⟩,⟨(R u113 Z2612 113),(R (R Z7360 u16 16) u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3843⟩,⟨⟨(R Z775 u111 111),(R (R (R Z5314 u26 26) u86 86) u90 90),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1862,Z6794,Z1862,Z1862⟩,⟨(R u64 Z2845 64),(R Z7589 u92 92),(R u64 Z2845 64),(R u64 Z2845 64)⟩,Z4296⟩,⟨⟨(R Z1036 u92 92),(R Z5475 u86 86),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R (R Z2098 u72 72) u102 102),(R Z6955 u6 6),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,(R (R Z3104 u92 92) u128 128),Z4576⟩⟩,⟨⟨⟨Z181,(R (R Z5091 u78 78) u86 86),Z181,Z181⟩,⟨Z1383,(R (R Z5614 u26 26) u90 90),Z1383,Z1383⟩,⟨Z2435,(R Z7175 u16 16),Z2435,Z2435⟩,Z3649⟩,⟨⟨(R u107 Z545 107),(R Z5224 u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u127 Z1608 127),Z5807,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨Z2663,Z7419,Z2663,Z2663⟩,Z4080⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5377,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1949,Z6852,Z1949,Z1949⟩,⟨Z2872,(R Z7644 u92 92),Z2872,Z2872⟩,(R (R (R Z4372 u26 26) u87 87) u90 90)⟩,⟨⟨(R Z1094 u87 87),(R Z5499 u86 86),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2202,(R Z6976 u6 6),Z2202,Z2202⟩,(R u64 Z3282 64),Z4696⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5111 u78 78) u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1433,(R (R Z5643 u26 26) u90 90),Z1433,Z1433⟩,⟨(R u113 Z2512 113),(R Z7294 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3688⟩,⟨⟨(R Z612 u92 92),(R (R Z5244 u26 26) u90 90),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1659,(R Z6066 u6 6),Z1659,Z1659⟩,⟨Z2680,Z7465,Z2680,Z2680⟩,(R Z4148 u78 78)⟩,⟨⟨(R Z988 u87 87),(R (R Z5424 u86 86) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2038,(R Z6904 u6 6),Z2038,Z2038⟩,⟨Z2946,(R Z7692 u92 92),Z2946,Z2946⟩,(R (R Z4431 u26 26) u90 90)⟩,⟨⟨Z1155,(R Z5527 u87 87),Z1155,Z1155⟩,⟨(R u107 Z2238 107),(R Z7004 u6 6),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3394,(R Z4957 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4962 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1162,(R Z5539 u87 87),Z1162,Z1162⟩,⟨(R u43 Z2243 43),(R Z7016 u6 6),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3432⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z5118 u26 26) u78 78) u90 90),(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1470,Z5657,Z1470,Z1470⟩,⟨(R u113 Z2518 113),(R Z7301 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3715⟩,⟨⟨Z618,Z5252,Z618,Z618⟩,⟨(R (R Z1677 u92 92) u128 128),(R (R Z6715 u6 6) u16 16),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2708 113),Z7493,(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4162 u78 78)⟩,⟨⟨Z993,(R (R (R Z5431 u26 26) u86 86) u90 90),Z993,Z993⟩,⟨(R Z2048 u111 111),(R (R Z6917 u6 6) u16 16),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u126 Z2973 126),(R Z7738 u92 92),(R u126 Z2973 126),(R u126 Z2973 126)⟩,(R (R Z4448 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4997,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u8 Z1215 8),(R Z5573 u87 87),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u107 Z2276 107),(R Z7085 u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3467⟩,⟨⟨(R u8 Z363 8),(R Z5151 u78 78),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1515 u125 125),Z5719,(R Z1515 u125 125),(R Z1515 u125 125)⟩,⟨(R u113 Z2554 113),(R Z7328 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3793⟩,⟨⟨(R Z746 u16 16),Z5282,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u43 Z1792 43),(R Z6766 u16 16),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2810,Z7536,Z2810,Z2810⟩,(R Z4224 u102 102)⟩,⟨⟨Z1009,(R Z5450 u86 86),Z1009,Z1009⟩,⟨(R u8 Z2065 8),(R Z6934 u6 6),(R u8 Z2065 8),(R u8 Z2065 8)⟩,(R u127 (R u107 Z3044 107) 127),Z4520⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5066 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1292,(R (R Z5601 u26 26) u90 90),Z1292,Z1292⟩,⟨(R u45 Z2331 45),(R Z7129 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3614⟩,⟨⟨Z477,(R Z5211 u86 86),Z477,Z477⟩,⟨Z1577,Z5770,Z1577,Z1577⟩,⟨Z2645,(R Z7390 u16 16),Z2645,Z2645⟩,Z3875⟩,⟨⟨Z822,(R Z5335 u87 87),Z822,Z822⟩,⟨Z1882,Z6812,Z1882,Z1882⟩,⟨Z2852,Z7600,Z2852,Z2852⟩,(R Z4322 u86 86)⟩,⟨⟨(R Z1041 u92 92),(R (R Z5482 u86 86) u102 102),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6963 u6 6),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R (R u126 (R Z3205 u125 125) 126) u128 128),Z4604⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z5097 u78 78) u86 86),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1409 u92 92),(R (R (R Z5625 u26 26) u90 90) u102 102),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R (R Z2484 u111 111) u128 128),(R Z7205 u92 92),(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩,Z3660⟩,⟨⟨Z559,(R Z5231 u87 87),Z559,Z559⟩,⟨(R Z1619 u87 87),Z5839,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨Z2669,Z7430,Z2669,Z2669⟩,Z4100⟩,⟨⟨(R (R Z930 u86 86) u90 90),Z5385,(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨(R Z1969 u6 6),Z6870,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2882,Z7652,Z2882,Z2882⟩,(R Z4404 u87 87)⟩,⟨⟨Z1102,(R (R (R Z5511 u26 26) u87 87) u90 90),Z1102,Z1102⟩,⟨(R u43 Z2212 43),(R (R Z6982 u6 6) u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3318,(R Z4922 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4975 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1166,(R Z5546 u87 87),Z1166,Z1166⟩,⟨(R u43 Z2248 43),(R Z7031 u6 6),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3439⟩,⟨⟨(R u8 Z308 8),(R (R (R Z5122 u26 26) u78 78) u90 90),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1477,Z5666,Z1477,Z1477⟩,⟨(R u49 Z2523 49),(R Z7307 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3724⟩,⟨⟨(R u109 Z657 109),Z5259,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6721 u6 6) u92 92),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2720 113),Z7504,(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z4176 u78 78)⟩,⟨⟨Z997,(R (R (R (R Z5435 u26 26) u86 86) u90 90) u102 102),Z997,Z997⟩,⟨Z2052,(R (R Z6921 u6 6) u16 16),Z2052,Z2052⟩,⟨(R u126 Z2989 126),Z7773,(R u126 Z2989 126),(R u126 Z2989 126)⟩,(R (R Z4458 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5024,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u8 Z1221 8),(R Z5581 u87 87),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u45 Z2299 45),(R Z7097 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3506⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z5158 u78 78),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1519,Z5732,Z1519,Z1519⟩,⟨(R u113 Z2558 113),(R Z7337 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3818⟩,⟨⟨Z750,(R Z5289 u102 102),Z750,Z750⟩,⟨Z1833,(R Z6772 u16 16),Z1833,Z1833⟩,⟨(R u127 Z2821 127),Z7570,(R u127 Z2821 127),(R u127 Z2821 127)⟩,Z4240⟩,⟨⟨Z1021,(R Z5457 u86 86),Z1021,Z1021⟩,⟨(R u8 Z2069 8),(R Z6940 u6 6),(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z3067,Z4534⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5075 u26 26) u78 78) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1305 u90 90),(R (R Z5605 u26 26) u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u45 Z2338 45),Z7137,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3618⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z5215 u86 86),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1584,Z5783,Z1584,Z1584⟩,⟨Z2650,Z7405,Z2650,Z2650⟩,Z4056⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R Z5341 u26 26) u90 90),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1887,Z6824,Z1887,Z1887⟩,⟨(R u64 Z2857 64),Z7608,(R u64 Z2857 64),(R u64 Z2857 64)⟩,(R (R Z4340 u86 86) u102 102)⟩,⟨⟨Z1057,(R Z5488 u86 86),Z1057,Z1057⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6968 u6 6),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u127 Z3255 127),(R Z4626 u102 102)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5103 u78 78) u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1420,(R (R (R Z5629 u26 26) u90 90) u102 102),Z1420,Z1420⟩,⟨(R u49 Z2505 49),Z7230,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3675⟩,⟨⟨(R Z586 u16 16),(R (R Z5237 u26 26) u90 90),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1636,Z5854,Z1636,Z1636⟩,⟨Z2673,(R Z7445 u92 92),Z2673,Z2673⟩,(R Z4124 u78 78)⟩,⟨⟨Z941,Z5404,Z941,Z941⟩,⟨Z2018,(R Z6886 u6 6),Z2018,Z2018⟩,⟨Z2889,Z7656,Z2889,Z2889⟩,(R Z4412 u87 87)⟩,⟨⟨Z1110,(R (R (R Z5515 u26 26) u87 87) u90 90),Z1110,Z1110⟩,⟨(R u43 Z2225 43),(R (R Z6992 u6 6) u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3339,Z4933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4981 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1203,(R Z5555 u87 87),Z1203,Z1203⟩,⟨(R u43 Z2252 43),(R Z7054 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3455⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z5133 u78 78),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1495,(R Z5681 u102 102),Z1495,Z1495⟩,⟨(R u49 Z2527 49),(R Z7312 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3759⟩,⟨⟨(R u109 Z664 109),Z5264,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1754,(R Z6732 u16 16),Z1754,Z1754⟩,⟨Z2750,Z7513,Z2750,Z2750⟩,(R Z4198 u87 87)⟩,⟨⟨Z1001,(R (R (R Z5439 u26 26) u86 86) u90 90),Z1001,Z1001⟩,⟨Z2057,(R (R Z6925 u6 6) u16 16),Z2057,Z2057⟩,⟨(R u43 Z3009 43),Z7787,(R u43 Z3009 43),(R u43 Z3009 43)⟩,Z4480⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5043,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1249 u86 86) u87 87),(R (R Z5591 u26 26) u90 90),(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨(R u45 Z2308 45),Z7109,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3545⟩,⟨⟨(R u65 Z437 65),(R Z5174 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1533,Z5740,Z1533,Z1533⟩,⟨(R u113 Z2602 113),(R (R Z7354 u16 16) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3829⟩,⟨⟨Z764,Z5300,Z764,Z764⟩,⟨Z1856,Z6781,Z1856,Z1856⟩,⟨Z2840,Z7580,Z2840,Z2840⟩,Z4268⟩,⟨⟨Z1028,(R Z5461 u86 86),Z1028,Z1028⟩,⟨Z2092,(R Z6944 u6 6),Z2092,Z2092⟩,(R (R Z3101 u92 92) u128 128),Z4556⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R (R Z5088 u78 78) u86 86) u87 87),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1362,(R (R Z5611 u26 26) u90 90),Z1362,Z1362⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7148,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3637⟩,⟨⟨(R u43 Z519 43),(R Z5219 u86 86),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1601,Z5796,Z1601,Z1601⟩,⟨Z2654,Z7414,Z2654,Z2654⟩,(R (R Z4070 u26 26) u90 90)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5346 u26 26) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u45 Z1899 45),Z6849,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2867,Z7634,Z2867,Z2867⟩,(R Z4358 u86 86)⟩,⟨⟨(R (R Z1090 u86 86) u87 87),(R Z5494 u86 86),(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨Z2176,(R Z6973 u6 6),Z2176,Z2176⟩,(R (R u127 (R Z3262 u111 111) 127) u128 128),(R Z4640 u102 102)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5108 u78 78) u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1430,(R (R Z5638 u26 26) u90 90),Z1430,Z1430⟩,⟨(R u113 Z2509 113),(R Z7255 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3683⟩,⟨⟨(R Z591 u16 16),(R (R Z5241 u26 26) u90 90),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1646 u16 16),(R Z6042 u6 6),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨Z2677,Z7456,Z2677,Z2677⟩,(R (R (R Z4140 u26 26) u78 78) u90 90)⟩,⟨⟨(R Z984 u87 87),(R (R (R (R Z5418 u26 26) u86 86) u87 87) u90 90),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z2026,(R Z6895 u6 6),Z2026,Z2026⟩,⟨(R u113 Z2928 113),Z7667,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R (R Z4428 u26 26) u90 90)⟩,⟨⟨Z1151,(R Z5521 u87 87),Z1151,Z1151⟩,⟨(R u107 Z2230 107),(R Z7001 u6 6),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3359,(R (R (R Z4953 u26 26) u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4985 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u8 Z1207 8),(R Z5567 u87 87),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u107 Z2272 107),(R Z7062 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3462⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R Z5145 u78 78),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1503,Z5693,Z1503,Z1503⟩,⟨(R u113 Z2550 113),(R Z7323 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3763⟩,⟨⟨(R Z694 u16 16),Z5270,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1780 u102 102),Z6742,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2787,Z7531,Z2787,Z2787⟩,Z4206⟩,⟨⟨Z1005,(R (R Z5446 u86 86) u102 102),Z1005,Z1005⟩,⟨Z2061,(R (R Z6929 u6 6) u16 16),Z2061,Z2061⟩,(R u107 Z3033 107),Z4496⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5061 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1253 u72 72) u86 86),(R (R Z5595 u26 26) u90 90),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u109 Z2317 109),Z7120,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3575⟩,⟨⟨Z459,Z5202,Z459,Z459⟩,⟨Z1572,(R Z5761 u102 102),Z1572,Z1572⟩,⟨(R u113 Z2614 113),(R Z7365 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3847⟩,⟨⟨(R Z776 u111 111),(R Z5324 u86 86),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1869,Z6797,Z1869,Z1869⟩,⟨Z2847,(R Z7592 u92 92),Z2847,Z2847⟩,Z4300⟩,⟨⟨(R Z1037 u92 92),(R Z5476 u86 86),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R (R Z2099 u72 72) u102 102),(R Z6959 u6 6),(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,(R u126 Z3201 126),Z4580⟩⟩,⟨⟨⟨Z187,(R (R Z5093 u78 78) u86 86),Z187,Z187⟩,⟨Z1385,(R (R (R Z5617 u26 26) u90 90) u102 102),Z1385,Z1385⟩,⟨(R Z2457 u16 16),(R Z7176 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3652⟩,⟨⟨(R u107 Z548 107),(R Z5225 u87 87),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1610,(R Z5818 u102 102),Z1610,Z1610⟩,⟨Z2664,(R Z7424 u92 92),Z2664,Z2664⟩,Z4084⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5378,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1955,Z6853,Z1955,Z1955⟩,⟨Z2873,(R Z7646 u92 92),Z2873,Z2873⟩,(R Z4376 u87 87)⟩,⟨⟨Z1096,(R Z5500 u86 86),Z1096,Z1096⟩,⟨Z2203,(R Z6977 u6 6),Z2203,Z2203⟩,(R u64 Z3283 64),Z4700⟩⟩,⟨⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R (R Z5112 u78 78) u87 87),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R Z1439 u26 26),(R (R Z5644 u26 26) u90 90),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u113 Z2513 113),(R Z7295 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3707⟩,⟨⟨(R Z614 u92 92),Z5247,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1665,Z6122,Z1665,Z1665⟩,⟨Z2681,Z7468,Z2681,Z2681⟩,(R Z4150 u78 78)⟩,⟨⟨Z989,(R (R Z5425 u86 86) u87 87),Z989,Z989⟩,⟨(R Z2043 u111 111),(R Z6905 u6 6),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2949,(R Z7693 u92 92),Z2949,Z2949⟩,(R (R Z4432 u26 26) u90 90)⟩,⟨⟨Z1158,(R Z5529 u87 87),Z1158,Z1158⟩,⟨(R u107 Z2239 107),(R Z7005 u6 6),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3395,(R (R Z4958 u86 86) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4963 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1163,(R (R Z5543 u87 87) u102 102),Z1163,Z1163⟩,⟨(R u43 Z2244 43),(R Z7018 u6 6),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3433⟩,⟨⟨(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102),(R (R (R (R Z5119 u26 26) u78 78) u90 90) u102 102),(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102),(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102)⟩,⟨Z1471,Z5658,Z1471,Z1471⟩,⟨(R u113 Z2520 113),(R Z7303 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3716⟩,⟨⟨(R u45 Z622 45),Z5253,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6716 u6 6),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2713 113),Z7497,(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4166 u78 78)⟩,⟨⟨Z994,(R (R (R Z5432 u26 26) u86 86) u90 90),Z994,Z994⟩,⟨Z2049,(R (R Z6918 u6 6) u16 16),Z2049,Z2049⟩,⟨(R u126 Z2978 126),(R Z7744 u92 92),(R u126 Z2978 126),(R u126 Z2978 126)⟩,(R (R Z4452 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5006,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u8 Z1217 8),(R Z5574 u87 87),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u107 Z2277 107),Z7086,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3496⟩,⟨⟨(R u8 Z372 8),(R Z5152 u78 78),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R Z1516 u125 125),(R Z5727 u102 102),(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u113 Z2555 113),(R Z7330 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3794⟩,⟨⟨(R Z747 u16 16),(R Z5285 u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u43 Z1793 43),(R Z6767 u16 16),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R Z2813 u63 63),Z7546,(R Z2813 u63 63),(R Z2813 u63 63)⟩,Z4230⟩,⟨⟨Z1016,(R Z5451 u86 86),Z1016,Z1016⟩,⟨Z2066,(R Z6935 u6 6),Z2066,Z2066⟩,Z3052,(R Z4524 u102 102)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5069 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1301 u90 90),(R (R Z5602 u26 26) u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u45 Z2333 45),(R Z7131 u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3615⟩,⟨⟨Z500,(R Z5212 u86 86),Z500,Z500⟩,⟨Z1578,Z5775,Z1578,Z1578⟩,⟨Z2646,Z7399,Z2646,Z2646⟩,Z3881⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R Z5336 u87 87),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1884,(R Z6819 u92 92),Z1884,Z1884⟩,⟨Z2853,Z7601,Z2853,Z2853⟩,(R Z4326 u86 86)⟩,⟨⟨Z1042,(R (R Z5483 u86 86) u102 102),Z1042,Z1042⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6965 u6 6),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R (R u126 (R Z3206 u125 125) 126) u128 128),Z4608⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z5098 u78 78) u86 86),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1410 u92 92),(R (R (R Z5626 u26 26) u90 90) u102 102),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R (R Z2485 u111 111) u128 128),Z7215,(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩,Z3671⟩,⟨⟨Z565,(R Z5232 u87 87),Z565,Z565⟩,⟨Z1625,Z5840,Z1625,Z1625⟩,⟨Z2670,Z7431,Z2670,Z2670⟩,Z4104⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R Z5393 u102 102),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1996,Z6871,Z1996,Z1996⟩,⟨Z2885,Z7653,Z2885,Z2885⟩,(R Z4406 u87 87)⟩,⟨⟨Z1104,(R (R (R Z5512 u26 26) u87 87) u90 90),Z1104,Z1104⟩,⟨(R u43 Z2213 43),(R Z6983 u6 6),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3320,(R (R Z4924 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4976 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1167,(R Z5547 u87 87),Z1167,Z1167⟩,⟨(R u43 Z2249 43),(R Z7032 u6 6),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3451⟩,⟨⟨(R u8 Z309 8),(R (R (R Z5123 u26 26) u78 78) u90 90),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1479,Z5669,Z1479,Z1479⟩,⟨(R u49 Z2524 49),(R Z7308 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3733⟩,⟨⟨(R u109 Z659 109),(R Z5260 u102 102),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6722 u6 6),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2726 113),Z7506,(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R Z4180 u78 78)⟩,⟨⟨Z998,(R (R (R Z5436 u26 26) u86 86) u90 90),Z998,Z998⟩,⟨(R u8 Z2053 8),(R (R (R Z6922 u6 6) u16 16) u92 92),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R Z2996 u90 90),Z7779,(R Z2996 u90 90),(R Z2996 u90 90)⟩,(R (R Z4460 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5033 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1223,(R (R Z5587 u26 26) u90 90),Z1223,Z1223⟩,⟨(R u45 Z2301 45),Z7098,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3517⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R Z5165 u78 78) u102 102),(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨Z1521,Z5733,Z1521,Z1521⟩,⟨(R u49 Z2576 49),(R Z7339 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3823⟩,⟨⟨Z753,Z5292,Z753,Z753⟩,⟨Z1837,(R Z6773 u16 16),Z1837,Z1837⟩,⟨(R u127 Z2827 127),Z7572,(R u127 Z2827 127),(R u127 Z2827 127)⟩,Z4242⟩,⟨⟨Z1022,(R Z5458 u86 86),Z1022,Z1022⟩,⟨Z2080,(R Z6941 u6 6),Z2080,Z2080⟩,(R u64 Z3070 64),Z4536⟩⟩,⟨⟨⟨Z141,(R Z5078 u78 78),Z141,Z141⟩,⟨Z1306,(R (R Z5608 u26 26) u90 90),Z1306,Z1306⟩,⟨(R u109 Z2356 109),Z7139,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3620⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z5216 u86 86),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1586,(R Z5791 u102 102),Z1586,Z1586⟩,⟨Z2651,Z7406,Z2651,Z2651⟩,(R Z4062 u86 86)⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R (R Z5342 u26 26) u90 90),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1888,Z6833,Z1888,Z1888⟩,⟨(R u64 Z2858 64),Z7610,(R u64 Z2858 64),(R u64 Z2858 64)⟩,(R Z4346 u86 86)⟩,⟨⟨Z1064,(R Z5489 u86 86),Z1064,Z1064⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6969 u6 6),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R Z4628 u102 102)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5105 u78 78) u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1421,(R (R Z5632 u26 26) u90 90),Z1421,Z1421⟩,⟨(R u113 Z2506 113),(R Z7250 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3677⟩,⟨⟨(R Z587 u16 16),(R (R Z5238 u26 26) u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u64 Z1638 64),Z5857,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨Z2674,(R Z7447 u92 92),Z2674,Z2674⟩,(R (R Z4130 u78 78) u86 86)⟩,⟨⟨Z959,Z5408,Z959,Z959⟩,⟨Z2020,(R Z6889 u6 6),Z2020,Z2020⟩,⟨(R Z2890 u128 128),Z7657,(R Z2890 u128 128),(R Z2890 u128 128)⟩,(R (R Z4422 u26 26) u90 90)⟩,⟨⟨Z1113,(R (R (R Z5516 u26 26) u87 87) u90 90),Z1113,Z1113⟩,⟨(R u107 Z2226 107),(R (R Z6993 u6 6) u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3351,(R (R Z4939 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4982 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u8 Z1204 8),(R Z5556 u87 87),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u107 Z2269 107),(R Z7055 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3456⟩,⟨⟨(R Z348 u72 72),(R Z5135 u78 78),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1497,(R Z5682 u102 102),Z1497,Z1497⟩,⟨(R u49 Z2528 49),(R Z7318 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3760⟩,⟨⟨(R Z665 u78 78),Z5265,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1755,Z6733,Z1755,Z1755⟩,⟨(R u126 Z2762 126),(R Z7522 u92 92),(R u126 Z2762 126),(R u126 Z2762 126)⟩,(R Z4200 u87 87)⟩,⟨⟨Z1002,(R (R (R Z5440 u26 26) u86 86) u90 90),Z1002,Z1002⟩,⟨(R u8 Z2058 8),(R (R Z6926 u6 6) u16 16),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u43 Z3015 43),Z7788,(R u43 Z3015 43),(R u43 Z3015 43)⟩,(R Z4484 u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5058 u78 78) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R Z5592 u26 26) u90 90),(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨(R u45 Z2310 45),Z7112,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3546⟩,⟨⟨(R u65 Z440 65),(R Z5175 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1541 u26 26) u62 62),Z5743,(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u113 Z2603 113),(R (R Z7357 u16 16) u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3830⟩,⟨⟨(R Z773 u111 111),Z5303,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1858,Z6784,Z1858,Z1858⟩,⟨(R u64 Z2842 64),Z7584,(R u64 Z2842 64),(R u64 Z2842 64)⟩,Z4276⟩,⟨⟨Z1031,(R (R Z5473 u86 86) u102 102),Z1031,Z1031⟩,⟨(R Z2096 u102 102),(R Z6947 u6 6),(R Z2096 u102 102),(R Z2096 u102 102)⟩,(R Z3102 u92 92),(R Z4560 u102 102)⟩⟩,⟨⟨⟨Z161,(R (R (R (R Z5089 u26 26) u78 78) u86 86) u90 90),Z161,Z161⟩,⟨Z1365,(R (R Z5612 u26 26) u90 90),Z1365,Z1365⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7152,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3639⟩,⟨⟨(R u43 Z522 43),(R (R (R Z5222 u26 26) u87 87) u90 90),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u127 Z1602 127),Z5803,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨Z2659,Z7415,Z2659,Z2659⟩,(R (R Z4072 u26 26) u90 90)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5348 u26 26) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1930 109),Z6850,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2869,Z7635,Z2869,Z2869⟩,(R Z4360 u86 86)⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R Z5495 u86 86),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2177,(R Z6974 u6 6),Z2177,Z2177⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127),Z4676⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5109 u78 78) u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1431,(R (R Z5639 u26 26) u90 90),Z1431,Z1431⟩,⟨(R u113 Z2510 113),Z7272,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3684⟩,⟨⟨Z596,(R (R Z5242 u26 26) u90 90),Z596,Z596⟩,⟨Z1653,(R Z6054 u6 6),Z1653,Z1653⟩,⟨Z2678,Z7457,Z2678,Z2678⟩,(R Z4142 u78 78)⟩,⟨⟨(R Z985 u87 87),(R (R Z5419 u86 86) u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2028,(R Z6897 u6 6),Z2028,Z2028⟩,⟨(R u113 Z2934 113),Z7680,(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R (R Z4429 u26 26) u90 90)⟩,⟨⟨Z1152,(R Z5525 u87 87),Z1152,Z1152⟩,⟨(R u107 Z2232 107),(R Z7002 u6 6),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3392,(R Z4954 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4986 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u8 Z1209 8),(R Z5568 u87 87),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u107 Z2273 107),(R Z7063 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3463⟩,⟨⟨(R Z352 u87 87),(R Z5148 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1504,Z5695,Z1504,Z1504⟩,⟨(R u113 Z2551 113),(R Z7324 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3764⟩,⟨⟨(R (R Z695 u6 6) u16 16),Z5274,(R (R Z695 u6 6) u16 16),(R (R Z695 u6 6) u16 16)⟩,⟨(R Z1782 u102 102),Z6758,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2797,Z7533,Z2797,Z2797⟩,Z4208⟩,⟨⟨Z1006,(R Z5447 u86 86),Z1006,Z1006⟩,⟨(R u8 Z2062 8),(R (R Z6930 u6 6) u16 16),(R u8 Z2062 8),(R u8 Z2062 8)⟩,(R u107 Z3035 107),Z4502⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5063 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1254,(R (R Z5598 u26 26) u90 90),Z1254,Z1254⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z7122,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,Z3587⟩,⟨⟨Z463,Z5204,Z463,Z463⟩,⟨Z1573,(R Z5764 u102 102),Z1573,Z1573⟩,⟨(R u113 Z2616 113),(R Z7366 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3861⟩,⟨⟨Z809,(R (R (R Z5327 u26 26) u87 87) u90 90),Z809,Z809⟩,⟨Z1875,Z6800,Z1875,Z1875⟩,⟨(R u64 Z2848 64),(R Z7593 u92 92),(R u64 Z2848 64),(R u64 Z2848 64)⟩,(R (R Z4314 u86 86) u87 87)⟩,⟨⟨Z1038,(R Z5477 u86 86),Z1038,Z1038⟩,⟨(R Z2100 u72 72),(R Z6960 u6 6),(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R u126 Z3202 126),(R Z4592 u102 102)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R (R Z5094 u78 78) u86 86) u102 102),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1397,(R (R Z5619 u26 26) u90 90),Z1397,Z1397⟩,⟨Z2476,(R (R Z7178 u16 16) u92 92),Z2476,Z2476⟩,Z3653⟩,⟨⟨(R u107 Z551 107),(R (R Z5227 u87 87) u102 102),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u127 Z1611 127),(R Z5819 u102 102),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨Z2665,Z7425,Z2665,Z2665⟩,Z4088⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5379,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1965 u6 6),Z6857,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2876,(R Z7647 u92 92),Z2876,Z2876⟩,(R Z4382 u87 87)⟩,⟨⟨Z1097,(R Z5503 u86 86),Z1097,Z1097⟩,⟨Z2204,(R Z6978 u6 6),Z2204,Z2204⟩,(R u64 Z3284 64),Z4712⟩⟩,⟨⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z5115 u26 26) u78 78) u90 90),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1466,(R (R Z5647 u26 26) u90 90),Z1466,Z1466⟩,⟨(R u113 Z2515 113),(R (R Z7297 u16 16) u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3708⟩,⟨⟨(R Z615 u92 92),Z5249,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1673 u92 92) u128 128),Z6206,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u49 Z2682 49),Z7489,(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z4152 u78 78)⟩,⟨⟨Z990,(R (R Z5426 u86 86) u87 87),Z990,Z990⟩,⟨(R Z2044 u111 111),(R Z6908 u6 6),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2960,Z7702,Z2960,Z2960⟩,(R (R (R Z4440 u26 26) u90 90) u102 102)⟩,⟨⟨Z1159,(R Z5536 u87 87),Z1159,Z1159⟩,⟨(R u107 Z2240 107),(R Z7006 u6 6),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3397,(R Z4959 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23143 ok23143)
