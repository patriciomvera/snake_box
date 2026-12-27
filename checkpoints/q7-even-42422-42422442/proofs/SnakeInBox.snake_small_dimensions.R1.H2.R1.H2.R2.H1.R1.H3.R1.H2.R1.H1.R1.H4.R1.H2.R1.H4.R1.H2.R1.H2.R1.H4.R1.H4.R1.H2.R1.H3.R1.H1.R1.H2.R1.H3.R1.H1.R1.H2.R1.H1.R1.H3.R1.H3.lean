import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s21606 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214597963822) (lf 57349) (lf 57349)) (node (lf 8633913990596238000266) (lf 92364077383720) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928820162629) (lf 140748897206284) (lf 59928820162629) (lf 59928820162629)) (node (lf 8892402629997261095088) (lf 9003074054247129382960) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1138699) (lf 86871082647582) (lf 1138699) (lf 1138699)) (node (lf 132504104607913) (lf 8265069181109560524844) (lf 132504104607913) (lf 132504104607913)) (node (lf 1777815) (lf 7674638249566820237332) (lf 1777815) (lf 1777815)) (node (lf 3195149) (lf 1153052362329145452) (lf 3195149) (lf 3195149))) (node (node (lf 1253401) (lf 6862900447727854010392) (lf 1253401) (lf 1253401)) (node (lf 12953526425) (lf 900825483691229248) (lf 12953526425) (lf 12953526425)) (node (lf 1925315) (lf 17181474884) (lf 1925315) (lf 1925315)) (lf 3391829)) (node (node (lf 11342749829) (lf 756691601904173086) (lf 11342749829) (lf 11342749829)) (node (lf 141300197744825) (lf 7231889363602151653384) (lf 141300197744825) (lf 141300197744825)) (node (lf 7584194661) (lf 8560081975002093977638) (lf 7584194661) (lf 7584194661)) (lf 107212988088350))) (node (node (node (lf 7158066364012550996100) (lf 1080971125167358006) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538393350157) (lf 7600923341861002149928) (lf 33538393350157) (lf 33538393350157)) (node (lf 8781650092566125297862) (lf 1062953972912341004) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147507) (lf 8560145035292481929272) (lf 8121147507) (lf 8121147507))) (node (node (lf 43433863667727) (lf 92368641392680) (lf 43433863667727) (lf 43433863667727)) (node (lf 8929061901273685835922) (lf 1080969471201902638) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120901705) (lf 104464745218086) (lf 8120901705) (lf 8120901705)) (lf 3473695)) (node (node (lf 7969822186296669536392) (lf 6715389545532692463640) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1126004372998078618) (lf 8265069196502723313736) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16443580645) (lf 6789149506826970382372) (lf 16443580645) (lf 16443580645)) (lf 3473761)) (node (node (lf 26940786663461) (lf 8855211861385427648542) (lf 26940786663461) (lf 26940786663461)) (node (lf 5167947781) (lf 8560145008904202862600) (lf 5167947781) (lf 5167947781)) (node (lf 7584211023) (lf 1153049059096592422) (lf 7584211023) (lf 7584211023)) (lf 878288798956634136))) (node (node (node (lf 1105927) (lf 109964249628744) (lf 1105927) (lf 1105927)) (node (lf 129754184655012) (lf 900814488306303020) (lf 129754184655012) (lf 129754184655012)) (node (lf 123709085573321) (lf 9529950222) (lf 123709085573321) (lf 123709085573321)) (node (lf 16846315707) (lf 1098992666072973372) (lf 16846315707) (lf 16846315707))) (node (node (lf 114910844559503) (lf 100065222426678) (lf 114910844559503) (lf 114910844559503)) (node (lf 34638307680295) (lf 864791189114060854) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728667) (lf 114361021104176) (lf 1728667) (lf 1728667)) (lf 3211569)) (node (node (lf 1261716) (lf 7084369463003828371480) (lf 1261716) (lf 1261716)) (node (lf 35738356146207) (lf 738665108095467528) (lf 35738356146207) (lf 35738356146207)) (node (lf 16040911015) (lf 1153018272636338212) (lf 16040911015) (lf 16040911015)) (lf 3408241)) (node (node (lf 31339370061833) (lf 7379535385880762466334) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535120453701) (lf 78069352218636) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856946281) (lf 1153029268155433002) (lf 62129856946281) (lf 62129856946281)) (lf 878301993499017246))) (node (node (node (lf 84122371432583) (lf 123158389522528) (lf 84122371432583) (lf 84122371432583)) (node (lf 35737416622121) (lf 837764096744439852) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728659) (lf 882783596854083598) (lf 1728659) (lf 1728659)) (node (lf 141303352131776) (lf 8707800059272789360708) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 10268876947) (lf 1080973871396290632) (lf 10268876947) (lf 10268876947)) (node (lf 35737953558569) (lf 1080963974181027894) (lf 35737953558569) (lf 35737953558569)) (node (lf 9445746397716005191888) (lf 12751192124) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3227973)) (node (node (lf 1335331) (lf 8855301930079440338968) (lf 1335331) (lf 1335331)) (node (lf 105015911309471) (lf 17180983304) (lf 105015911309471) (lf 105015911309471)) (node (lf 1049465172316979368) (lf 8781505953182282924068) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3391869)) (node (node (lf 128105521225897) (lf 8855364983772758523934) (lf 128105521225897) (lf 128105521225897)) (node (lf 128107132035209) (lf 828752495148040204) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507192107185) (lf 140749300006960) (lf 132507192107185) (lf 132507192107185)) (lf 1008913530189774888)))) (node (node (node (node (lf 155659) (lf 109964249595950) (lf 155659) (lf 155659)) (node (lf 33538393350187) (lf 6863008542915004121128) (lf 33538393350187) (lf 33538393350187)) (node (lf 12249124497688531386436) (lf 1071953475719790604) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1666396741098692658) (lf 1062947375842558002) (lf 1666396741098692658) (lf 1666396741098692658))) (node (node (lf 5033517067) (lf 900806796556959774) (lf 5033517067) (lf 5033517067)) (node (lf 1080969475564863656) (lf 1080958476622889004) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 2023623) (lf 11006345252) (lf 2023623) (lf 2023623)) (lf 3293455)) (node (node (lf 48932092846089) (lf 8855148807692109463576) (lf 48932092846089) (lf 48932092846089)) (node (lf 34638710399027) (lf 900825486644019264) (lf 34638710399027) (lf 34638710399027)) (node (lf 1597603) (lf 134154378182736) (lf 1597603) (lf 1597603)) (lf 3539285)) (node (node (lf 8412490009117514285188) (lf 7379454321087469649950) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140750441922744) (lf 7674638242969750470664) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315497005) (lf 8560118003799113007142) (lf 7315497005) (lf 7315497005)) (lf 107214598701110))) (node (node (node (lf 1409392645) (lf 927848738104918074) (lf 1409392645) (lf 1409392645)) (node (lf 59927477723173) (lf 900812292504485928) (lf 59927477723173) (lf 59927477723173)) (node (lf 8781650092016033906830) (lf 1062963868517138444) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 974963) (lf 882809985133166652) (lf 974963) (lf 974963))) (node (node (lf 87420906365063) (lf 864785696119324716) (lf 87420906365063) (lf 87420906365063)) (node (lf 12416491669) (lf 113254932774958) (lf 12416491669) (lf 12416491669)) (node (lf 14564270233) (lf 17181229094) (lf 14564270233) (lf 14564270233)) (lf 3195173)) (node (node (lf 2080595987) (lf 774702703892070424) (lf 2080595987) (lf 2080595987)) (node (lf 4362575931) (lf 1008916275747618888) (lf 4362575931) (lf 4362575931)) (node (lf 15906676933) (lf 1153012775078117412) (lf 15906676933) (lf 15906676933)) (lf 3162467)) (node (node (lf 31339370061863) (lf 864777994169073694) (lf 31339370061863) (lf 31339370061863)) (node (lf 1026930679425286276) (lf 8707745983091911983112) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449960495) (lf 8707655929791062081578) (lf 7449960495) (lf 7449960495)) (lf 107212584632344))) (node (node (node (lf 2617368583) (lf 1080973874818842696) (lf 2617368583) (lf 2617368583)) (node (lf 26941189316623) (lf 1080958476085477420) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085573265) (lf 130851414065166) (lf 123709085573265) (lf 123709085573265)) (node (lf 25502318700) (lf 1099005860212703292) (lf 25502318700) (lf 25502318700))) (node (node (lf 936845489248256136) (lf 864793392700719162) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 101717107957927) (lf 864791192066850870) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956932425629850) (lf 17181311024) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3359031)) (node (node (lf 14765211796) (lf 8855256894083166552088) (lf 14765211796) (lf 14765211796)) (node (lf 34638576148511) (lf 140746615259144) (lf 34638576148511) (lf 34638576148511)) (node (lf 62129454243913) (lf 7231952429390097743908) (lf 62129454243913) (lf 62129454243913)) (lf 3359091)) (node (node (lf 97318121824421) (lf 7379562407478526738462) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535120437257) (lf 11140382732) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856913457) (lf 1153051258388316202) (lf 62129856913457) (lf 62129856913457)) (lf 107212987531294))) (node (node (node (lf 84122371432581) (lf 774702708455473176) (lf 84122371432581) (lf 84122371432581)) (node (lf 62126769446953) (lf 8265006130714777223212) (lf 62126769446953) (lf 62126769446953)) (node (lf 186924762071060) (lf 8781505941087655018510) (lf 186924762071060) (lf 186924762071060)) (node (lf 3260675) (lf 1153055658179723332) (lf 3260675) (lf 3260675))) (node (node (lf 1220741) (lf 131951059927116) (lf 1220741) (lf 1220741)) (node (lf 66524279136297) (lf 864793391090106426) (lf 66524279136297) (lf 66524279136297)) (node (lf 1153045214564909264) (lf 15838576700) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3375433)) (node (node (lf 417827) (lf 8265042148516679974936) (lf 417827) (lf 417827)) (node (lf 105565935550622) (lf 738665109706276872) (lf 105565935550622) (lf 105565935550622)) (node (lf 7315742795) (lf 8707745998485074772004) (lf 7315742795) (lf 7315742795)) (lf 3539325)) (node (node (lf 8560118009301034123428) (lf 1080950780041494558) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560262138234951729288) (lf 1044925280483049484) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 141303419363505) (lf 8560172052492199690288) (lf 141303419363505) (lf 141303419363505)) (lf 837764099630121004)))) (node (node (node (node (lf 1335429) (lf 123158389325870) (lf 1335429) (lf 1335429)) (node (lf 24741897609229) (lf 819747499211669544) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028331806735) (lf 140749836845068) (lf 61028331806735) (lf 61028331806735)) (node (lf 2007157) (lf 1153035865762168882) (lf 2007157) (lf 2007157))) (node (node (lf 909820593553129611) (lf 86871083253790) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 63225878470707) (lf 1080963973643681838) (lf 63225878470707) (lf 63225878470707)) (node (lf 1777753) (lf 127554355527716) (lf 1777753) (lf 1777753)) (lf 3277077)) (node (node (lf 84628054252196339615170568) (lf 6715371531134182948888) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 33539064487963) (lf 105561169952832) (lf 33539064487963) (lf 33539064487963)) (node (lf 7047258181) (lf 17181769832) (lf 7047258181) (lf 7047258181)) (lf 3490135)) (node (node (lf 88859811084653856798556166) (lf 756691606870229022) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 565315) (lf 8560117987306438590472) (lf 565315) (lf 565315)) (node (lf 131957302051044) (lf 936839987327369254) (lf 131957302051044) (lf 131957302051044)) (lf 109964250185800))) (node (node (node (lf 4630683653) (lf 900825483422728227) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292645) (lf 92367030419496) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843434573) (lf 1071986461069115404) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577781943) (lf 936856480001851452) (lf 16577781943) (lf 16577781943))) (node (node (lf 113810124955783) (lf 1008900884195442732) (lf 113810124955783) (lf 113810124955783)) (node (lf 101167016476820) (lf 113257751363630) (lf 101167016476820) (lf 101167016476820)) (node (lf 1827037) (lf 127554758180906) (lf 1827037) (lf 1827037)) (lf 3227943)) (node (node (lf 1269907) (lf 819738698689396760) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 1080987063388209228) (lf 1564735) (lf 1564735)) (node (lf 15369543845) (lf 8707628904894762926116) (lf 15369543845) (lf 15369543845)) (lf 3228009)) (node (node (lf 57728185999399) (lf 6863008537417445982238) (lf 57728185999399) (lf 57728185999399)) (node (lf 6912811079) (lf 8781695088973470040072) (lf 6912811079) (lf 6912811079)) (node (lf 132507192058063) (lf 8707691958588081111082) (lf 132507192058063) (lf 132507192058063)) (lf 1008889885857439768))) (node (node (node (lf 11208302727) (lf 123158389325900) (lf 11208302727) (lf 11208302727)) (node (lf 25841409253391) (lf 7379517379178834346028) (lf 25841409253391) (lf 25841409253391)) (node (lf 132505178546321) (lf 8781388847497343172622) (lf 132505178546321) (lf 132505178546321)) (node (lf 25636552766) (lf 140753461166140) (lf 25636552766) (lf 25636552766))) (node (node (lf 3422724115) (lf 105562780565568) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669479) (lf 900819989085880374) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826975) (lf 17181327410) (lf 1826975) (lf 1826975)) (lf 3244349)) (node (node (lf 1288063580369010702) (lf 837753098675372056) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 4228341791) (lf 91268592222216) (lf 4228341791) (lf 4228341791)) (node (lf 62129453998121) (lf 855774093315112996) (lf 62129453998121) (lf 62129453998121)) (lf 3408249)) (node (node (lf 128104984289447) (lf 8855301933377975222302) (lf 128104984289447) (lf 128104984289447)) (node (lf 99135164195684672269221896) (lf 13959299084) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129722499121) (lf 828759092486406192) (lf 62129722499121) (lf 62129722499121)) (lf 1080971123556745246))) (node (node (node (lf 110512261177481) (lf 864774701003046936) (lf 110512261177481) (lf 110512261177481)) (node (lf 11216124835161333661736) (lf 7600959372857044434988) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 974919) (lf 1153049057485979662) (lf 974919) (lf 974919)) (node (lf 3514795) (lf 8781713142954398154832) (lf 3514795) (lf 3514795))) (node (node (lf 3691241495) (lf 113259362320462) (lf 3691241495) (lf 3691241495)) (node (lf 66524816023577) (lf 900822188109135930) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925349) (lf 114361960628286) (lf 1925349) (lf 1925349)) (lf 3375437)) (node (node (lf 1466531) (lf 1080947480969445400) (lf 1466531) (lf 1466531)) (node (lf 35738356260913) (lf 8781388844198808289288) (lf 35738356260913) (lf 35738356260913)) (node (lf 15906726059) (lf 8707908128071660404772) (lf 15906726059) (lf 15906726059)) (lf 3441023)) (node (node (lf 32438613270539) (lf 7379472340983537303592) (lf 32438613270539) (lf 32438613270539)) (node (lf 5302231115) (lf 91263491948556) (lf 5302231115) (lf 5302231115)) (node (lf 132507057856689) (lf 8707800048277673082928) (lf 132507057856689) (lf 132507057856689)) (lf 107213927055404)))) (node (node (node (node (lf 1335435) (lf 107214598144054) (lf 1335435) (lf 1335435)) (node (lf 59926403964941) (lf 8264979106917989695528) (lf 59926403964941) (lf 59926403964941)) (node (lf 12322920481182758551566) (lf 127550328635404) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8121131109) (lf 1062950674377441336) (lf 8121131109) (lf 8121131109))) (node (node (lf 1207006484530044938) (lf 900812294115098664) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 12550856883) (lf 102262634922030) (lf 12550856883) (lf 12550856883)) (node (lf 729113) (lf 93469628776486) (lf 729113) (lf 729113)) (lf 3490073)) (node (node (lf 101715094446217) (lf 8264898033328603856920) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015911276715) (lf 1080969471739166784) (lf 105015911276715) (lf 105015911276715)) (node (lf 7852564549) (lf 134156391448686) (lf 7852564549) (lf 7852564549)) (lf 3318163)) (node (node (lf 1035920284480454790) (lf 7379472335485979164702) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663171) (lf 1044909887320457224) (lf 1663171) (lf 1663171)) (node (lf 130307833233580) (lf 8781505954281794551846) (lf 130307833233580) (lf 130307833233580)) (lf 9664659491))) (node (node (node (lf 13221568645) (lf 927848738507571264) (lf 13221568645) (lf 13221568645)) (node (lf 96768634470564) (lf 1080956277599633448) (lf 96768634470564) (lf 96768634470564)) (node (lf 53331750395977) (lf 140753863868428) (lf 53331750395977) (lf 53331750395977)) (node (lf 13872496543863466164280) (lf 1098986069003108412) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 927828394321764486) (lf 9664299054) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1499191) (lf 7084387493895012302902) (lf 1499191) (lf 1499191)) (node (lf 1810587) (lf 101166881374256) (lf 1810587) (lf 1810587)) (lf 3195179)) (node (node (lf 10671579275) (lf 1008889885857529880) (lf 10671579275) (lf 10671579275)) (node (lf 4362592315) (lf 1008919574282502222) (lf 4362592315) (lf 4362592315)) (node (lf 7449927751) (lf 7010555471708161441828) (lf 7449927751) (lf 7449927751)) (lf 3342701)) (node (node (lf 57727649128485) (lf 8264961087021922041886) (lf 57727649128485) (lf 57727649128485)) (node (lf 15503794375) (lf 1153052355618258952) (lf 15503794375) (lf 15503794375)) (node (lf 131957436268750) (lf 1071950177185005610) (lf 131957436268750) (lf 131957436268750)) (lf 1080971123154092056))) (node (node (node (lf 13355835527) (lf 1080977173353726030) (lf 13355835527) (lf 13355835527)) (node (lf 61026049777679) (lf 7379535393577343860780) (lf 61026049777679) (lf 61026049777679)) (node (lf 1080987069898670224) (lf 8707655914397899292686) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 141303419248833) (lf 8560226103384309628990) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1220629) (lf 105562780926016) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 8265069186607118663734) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 23623114840) (lf 114361557975096) (lf 23623114840) (lf 23623114840)) (lf 3408193)) (node (node (lf 999886538786652302) (lf 837753101628162072) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228243487) (lf 114358336749576) (lf 4228243487) (lf 4228243487)) (node (lf 132506789159081) (lf 1062939679261163556) (lf 132506789159081) (lf 132506789159081)) (lf 3506553)) (node (node (lf 128104984289445) (lf 8855337962174994251806) (lf 128104984289445) (lf 128104984289445)) (node (lf 119311039013061) (lf 2097164) (lf 119311039013061) (lf 119311039013061)) (node (lf 13577312605488510795824) (lf 882802288551755824) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 92369915854888))) (node (node (node (lf 7379454313395251101828) (lf 1080947483117223960) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 106114751766673) (lf 927836086473424940) (lf 106114751766673) (lf 106114751766673)) (node (lf 1777875) (lf 1153055654555844622) (lf 1777875) (lf 1777875)) (node (lf 3227913) (lf 8781713156148537688168) (lf 3227913) (lf 3227913))) (node (node (lf 12282159251) (lf 6198817661073102192664) (lf 12282159251) (lf 12282159251)) (node (lf 12416639129) (lf 927843785873408058) (lf 12416639129) (lf 12416639129)) (node (lf 1925351) (lf 17181425726) (lf 1925351) (lf 1925351)) (lf 3457359)) (node (node (lf 10773348921001831055364) (lf 8855446045267516456984) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1441187619047702584) (lf 747672308961034248) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15772246187) (lf 1153052357497307172) (lf 15772246187) (lf 15772246187)) (lf 13086605347)) (node (node (lf 129205167038635) (lf 774711502937882664) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893197963) (lf 855777391849848844) (lf 13893197963) (lf 13893197963)) (node (lf 141303419314353) (lf 8707908134668730171440) (lf 141303419314353) (lf 141303419314353)) (lf 94566053412899))))) (node (node (node (node (node (lf 90117) (lf 102265520603182) (lf 90117) (lf 90117)) (node (lf 1053944578863022218) (lf 927833887449923624) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 44535388872717) (lf 96761050169356) (lf 44535388872717) (lf 44535388872717)) (node (lf 9445818464106941382832) (lf 1153051258790969392) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1006739467) (lf 819742003264143390) (lf 1006739467) (lf 1006739467)) (node (lf 132503030800529) (lf 8855364991469339918380) (lf 132503030800529) (lf 132503030800529)) (node (lf 2023635) (lf 91270471270436) (lf 2023635) (lf 2023635)) (node (lf 3244301) (lf 1153055660864077932) (lf 3244301) (lf 3244301))) (node (node (lf 13745439023113) (lf 7084261376612771282968) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416524441) (lf 7600959383852160712768) (lf 12416524441) (lf 12416524441)) (node (lf 1925283) (lf 127557308317776) (lf 1925283) (lf 1925283)) (lf 3424597)) (node (node (lf 15369314469) (lf 6715371534432717832222) (lf 15369314469) (lf 15369314469)) (node (lf 141300197744817) (lf 6789194527430081380360) (lf 141300197744817) (lf 141300197744817)) (node (lf 7584194637) (lf 1153018272770555942) (lf 7584194637) (lf 7584194637)) (lf 107213659177000))) (node (node (node (lf 872488965) (lf 107214598504502) (lf 872488965) (lf 872488965)) (node (lf 59927477755949) (lf 8265006128515753967656) (lf 59927477755949) (lf 59927477755949)) (node (lf 8191291231262545068174) (lf 1071961172301299724) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 991351) (lf 8781505964177399201848) (lf 991351) (lf 991351))) (node (node (lf 9961593105863866925062) (lf 94567664042028) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12416606357) (lf 105561169854510) (lf 12416606357) (lf 12416606357)) (node (lf 8120901657) (lf 114360350015526) (lf 8120901657) (lf 8120901657)) (lf 3490079)) (node (node (lf 972878684850667656) (lf 6862963498122637312024) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1126004372998013082) (lf 8855365006862502707272) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15638241477) (lf 747687702123823140) (lf 15638241477) (lf 15638241477)) (lf 3490145)) (node (node (lf 31338833174565) (lf 774706005379743774) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681079912863791333380) (lf 8781505937789120135176) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7584210991) (lf 1153051258119880742) (lf 7584210991) (lf 7584210991)) (lf 774708756306296856))) (node (node (node (lf 1006706695) (lf 927851487487967304) (lf 1006706695) (lf 1006706695)) (node (lf 26941189349415) (lf 94563100639276) (lf 26941189349415) (lf 26941189349415)) (node (lf 132505178595529) (lf 107761669537806) (lf 132505178595529) (lf 132505178595529)) (node (lf 16846250171) (lf 140751447654460) (lf 16846250171) (lf 16846250171))) (node (node (lf 114910844559497) (lf 1008906381753581622) (lf 114910844559497) (lf 114910844559497)) (node (lf 93696104730989123407855638) (lf 7600923349557583544374) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056395) (lf 127555160834096) (lf 2056395) (lf 2056395)) (lf 3244337)) (node (node (lf 14765211796) (lf 819738700165857304) (lf 14765211796) (lf 14765211796)) (node (lf 4362592303) (lf 74770817318920) (lf 4362592303) (lf 4362592303)) (node (lf 16577781927) (lf 801730897652367396) (lf 16577781927) (lf 16577781927)) (lf 3457393)) (node (node (lf 57728186064937) (lf 837756397210255390) (lf 57728186064937) (lf 57728186064937)) (node (lf 40136939708425) (lf 1062927584632881164) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856946257) (lf 1153035865225297962) (lf 62129856946257) (lf 62129856946257)) (lf 878304192522305566))) (node (node (node (lf 92918464454791) (lf 131954482544752) (lf 92918464454791) (lf 92918464454791)) (node (lf 62125695688745) (lf 7379562415175108132908) (lf 62125695688745) (lf 62125695688745)) (node (lf 7852302357) (lf 1044913185855340558) (lf 7852302357) (lf 7852302357)) (node (lf 141303352131776) (lf 1153035866970128452) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1220755) (lf 109960827437128) (lf 1220755) (lf 1220755)) (node (lf 35737953558553) (lf 7379562422871689527354) (lf 35737953558553) (lf 35737953558553)) (node (lf 1013431976714764496) (lf 13153894460) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3293509)) (node (node (lf 303139) (lf 864774699392434200) (lf 303139) (lf 303139)) (node (lf 105565935583414) (lf 6125057697579801018376) (lf 105565935583414) (lf 105565935583414)) (node (lf 1080992019110232232) (lf 1153025969217847332) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3416479)) (node (node (lf 128104984289417) (lf 927828392710619166) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560262142083443769540) (lf 90163980304396) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 141303419363561) (lf 8707718983484380266544) (lf 141303419363561) (lf 141303419363561)) (lf 107213658980392)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10939367470) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 7084369471799921393704) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249124497688531386380) (lf 140749299908620) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16577896691) (lf 140749434224690) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476787339) (lf 86871082893342) (lf 11476787339) (lf 11476787339)) (node (lf 1080969475564863632) (lf 837769590141796398) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1630359) (lf 104464611000356) (lf 1630359) (lf 1630359)) (lf 3326223)) (node (node (lf 10330428896601853558792) (lf 711652312061558808) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 34638710399019) (lf 927847081589702720) (lf 34638710399019) (lf 34638710399019)) (node (lf 8929278100447367282850) (lf 17181573200) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359063)) (node (node (lf 30239724216359) (lf 7600815249972386922526) (lf 30239724216359) (lf 30239724216359)) (node (lf 140750441922736) (lf 8560081958509419560968) (lf 140750441922736) (lf 140750441922736)) (node (lf 110016382146554406048989228) (lf 1153022670817132582) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 107214867136570))) (node (node (node (lf 2483134469) (lf 1008913531397734458) (lf 2483134469) (lf 2483134469)) (node (lf 59926403915789) (lf 927833887450169384) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 140751447654412) (lf 1712209) (lf 1712209)) (node (lf 974951) (lf 1062953972912341052) (lf 974951) (lf 974951))) (node (node (lf 113809185431687) (lf 900814493138354220) (lf 113809185431687) (lf 113809185431687)) (node (lf 16443187365) (lf 123151745384494) (lf 16443187365) (lf 16443187365)) (node (lf 123159866572952) (lf 96768432144426) (lf 123159866572952) (lf 123159866572952)) (lf 3227941)) (node (node (lf 2080595979) (lf 7600833261072361553944) (lf 2080595979) (lf 2080595979)) (node (lf 4094124077) (lf 1080973869785677896) (lf 4094124077) (lf 4094124077)) (node (lf 15906676901) (lf 6494019616045590200356) (lf 15906676901) (lf 15906676901)) (lf 3228003)) (node (node (lf 26940786663433) (lf 86866519244830) (lf 26940786663433) (lf 26940786663433)) (node (lf 125357547602052) (lf 1153029265873731592) (lf 125357547602052) (lf 125357547602052)) (node (lf 7449731119) (lf 1153018273038991402) (lf 7449731119) (lf 7449731119)) (lf 878301993096364056))) (node (node (node (lf 4764852231) (lf 109962102505544) (lf 4764852231) (lf 4764852231)) (node (lf 61026184060967) (lf 94566053429292) (lf 61026184060967) (lf 61026184060967)) (node (lf 132505178595473) (lf 17181032462) (lf 132505178595473) (lf 132505178595473)) (node (lf 25502318652) (lf 140753058463804) (lf 25502318652) (lf 25502318652))) (node (node (lf 114361021636750) (lf 102264245682234) (lf 114361021636750) (lf 114361021636750)) (node (lf 105015777091751) (lf 7600959378354602573878) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843421) (lf 104465550524466) (lf 1843421) (lf 1843421)) (lf 3424567)) (node (node (lf 1802388) (lf 819738703118647320) (lf 1802388) (lf 1802388)) (node (lf 4228341815) (lf 6493893499862860808200) (lf 4228341815) (lf 4228341815)) (node (lf 66527500738633) (lf 8560118002699601379364) (lf 66527500738633) (lf 66527500738633)) (lf 3391859)) (node (node (lf 92919941079177) (lf 864777994974527518) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259970569) (lf 11408850956) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856716849) (lf 1153055656434892842) (lf 62129856716849) (lf 62129856716849)) (lf 927848736225869854))) (node (node (node (lf 92918464454789) (lf 83572547764248) (lf 92918464454789) (lf 92918464454789)) (node (lf 11215908654132681343016) (lf 8855301941074556616748) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 729159) (lf 8707745986390446866446) (lf 729159) (lf 729159)) (node (lf 3285391) (lf 8707908152260916215888) (lf 3285391) (lf 3285391))) (node (node (lf 1237015) (lf 9664659532) (lf 1237015) (lf 1237015)) (node (lf 66524279136281) (lf 7600959380553625829434) (lf 66524279136281) (lf 66524279136281)) (node (lf 876647) (lf 15972810812) (lf 876647) (lf 876647)) (lf 3408201)) (node (node (lf 1351843) (lf 8855337958876459368472) (lf 1351843) (lf 1351843)) (node (lf 105015844192414) (lf 7010501413119470108680) (lf 105015844192414) (lf 105015844192414)) (node (lf 7315742763) (lf 8781532974780047196196) (lf 7315742763) (lf 7315742763)) (lf 3359103)) (node (node (lf 8560081976655523119240) (lf 6715389554328785485864) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560262142083443769480) (lf 1062939679260966924) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132507191877809) (lf 8707746005082144538672) (lf 132507191877809) (lf 132507191877809)) (lf 878304193461829676)))) (node (node (node (node (lf 1597573) (lf 131954482479150) (lf 1597573) (lf 1597573)) (node (lf 59926403964965) (lf 7084387486198430908456) (lf 59926403964965) (lf 59926403964965)) (node (lf 61028197556239) (lf 104457765879820) (lf 61028197556239) (lf 61028197556239)) (node (lf 958579) (lf 1153051258925187122) (lf 958579) (lf 958579))) (node (node (lf 1206988890263601156) (lf 774711504548495400) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11289668611578869858322) (lf 100063611633710) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 794713) (lf 129753378816036) (lf 794713) (lf 794713)) (lf 3375385)) (node (node (lf 10330573028832560988168) (lf 6862945483724127797272) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 34638576115755) (lf 927847084408291392) (lf 34638576115755) (lf 34638576115755)) (node (lf 7047258149) (lf 130857722298476) (lf 7047258149) (lf 7047258149)) (lf 3359067)) (node (node (lf 100616656707719) (lf 774706000413687838) (lf 100616656707719) (lf 100616656707719)) (node (lf 581699) (lf 1153022668803866632) (lf 581699) (lf 581699)) (node (lf 1080994218402152620) (lf 1044926379994873894) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 13087408204))) (node (node (node (lf 4630814725) (lf 900825483422752832) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577771) (lf 927833890268758056) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750412361) (lf 1099008059235991564) (lf 53331750412361) (lf 53331750412361)) (node (lf 135805928259766) (lf 1044942872669356092) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 711647915559436422) (lf 94567664648236) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134152768077988) (lf 1080987063388209198) (lf 134152768077988) (lf 134152768077988)) (node (lf 1810643) (lf 129753781469226) (lf 1810643) (lf 1810643)) (lf 3309863)) (node (node (lf 1269899) (lf 837753097467314200) (lf 1269899) (lf 1269899)) (node (lf 35738356244535) (lf 123153356161100) (lf 35738356244535) (lf 35738356244535)) (node (lf 9003074085041038983332) (lf 1153014974101405732) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3309929)) (node (node (lf 57727112241161) (lf 7084369466302363254814) (lf 57727112241161) (lf 57727112241161)) (node (lf 6912860231) (lf 1153049057083326472) (lf 6912860231) (lf 6912860231)) (node (lf 1080995317913796814) (lf 855777391849996330) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 1008889885857701912))) (node (node (node (lf 13355786375) (lf 131954482479180) (lf 13355786375) (lf 13355786375)) (node (lf 61026049810471) (lf 819749695282135084) (lf 61026049810471) (lf 61026049810471)) (node (lf 132506252353681) (lf 747675607495917582) (lf 132506252353681) (lf 132506252353681)) (node (lf 25636487230) (lf 140753863868476) (lf 25636487230) (lf 25636487230))) (node (node (lf 10134659219) (lf 927847086018904128) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841255) (lf 1008906378532192310) (lf 105015642841255) (lf 105015642841255)) (node (lf 1843297) (lf 12348522552) (lf 1843297) (lf 1843297)) (lf 3326269)) (node (node (lf 1288063580368977934) (lf 7600896311467144855576) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 34638307647519) (lf 93467615510536) (lf 34638307647519) (lf 34638307647519)) (node (lf 66527500509225) (lf 882795691481989156) (lf 66527500509225) (lf 66527500509225)) (lf 3424633)) (node (node (lf 101716168335497) (lf 864777997927317534) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135754527527676485877768) (lf 15570108428) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129454063665) (lf 8560118009296671146032) (lf 62129454063665) (lf 62129454063665)) (lf 107212987891742))) (node (node (node (lf 110512261243017) (lf 900803498022076440) (lf 110512261243017) (lf 110512261243017)) (node (lf 106114751766697) (lf 8265042159511796252716) (lf 106114751766697) (lf 106114751766697)) (node (lf 581655) (lf 8781713106670514438158) (lf 581655) (lf 581655)) (node (lf 3547567) (lf 1153051260938453072) (lf 3547567) (lf 3547567))) (node (node (lf 10671562903) (lf 1080987065535823968) (lf 10671562903) (lf 10671562903)) (node (lf 66524279021593) (lf 1008908577555447866) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990885) (lf 129755123646526) (lf 1990885) (lf 1990885)) (lf 3391821)) (node (node (lf 1351717) (lf 83570937397272) (lf 1351717) (lf 1351717)) (node (lf 35738356228145) (lf 1153011673687425032) (lf 35738356228145) (lf 35738356228145)) (node (lf 16040943819) (lf 1153049058962374692) (lf 16040943819) (lf 16040943819)) (lf 3473791)) (node (node (lf 58827831877675) (lf 774711499985092648) (lf 58827831877675) (lf 58827831877675)) (node (lf 7181279307) (lf 1062940778772611084) (lf 7181279307) (lf 7181279307)) (node (lf 141303419347153) (lf 8781587024572645507120) (lf 141303419347153) (lf 141303419347153)) (lf 1008900885470511148)))) (node (node (node (node (lf 1597579) (lf 927848737836482614) (lf 1597579) (lf 1597579)) (node (lf 33538393350181) (lf 8855274917277769089064) (lf 33538393350181) (lf 33538393350181)) (node (lf 12322920481182758518798) (lf 129749620326412) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 958565) (lf 1071957873766400056) (lf 958565) (lf 958565))) (node (node (lf 1207006484530044932) (lf 92368641032232) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 12282388627) (lf 105558217064494) (lf 12282388627) (lf 12282388627)) (node (lf 6510288969) (lf 96768163708966) (lf 6510288969) (lf 6510288969)) (lf 3522841)) (node (node (lf 828746454143238280) (lf 8855193843688383250456) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 138001528610987) (lf 927851479636213832) (lf 138001528610987) (lf 138001528610987)) (node (lf 7852564517) (lf 17181818990) (lf 7852564517) (lf 7852564517)) (lf 3375457)) (node (node (lf 8486322021408760414342) (lf 774706002426953758) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1613893) (lf 1071931485487333384) (lf 1613893) (lf 1613893)) (node (lf 131957302001836) (lf 8707745999584586399782) (lf 131957302001836) (lf 131957302001836)) (lf 10939924600))) (node (node (node (lf 11074183301) (lf 1008913531800387648) (lf 11074183301) (lf 11074183301)) (node (lf 1062946280693907620) (lf 819749693805674540) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62127843418185) (lf 90169483231246) (lf 62127843418185) (lf 62127843418185)) (node (lf 13872496543863466033208) (lf 140750642249788) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 927828394254614662) (lf 9664659502) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 34638441930803) (lf 837769591349788726) (lf 34638441930803) (lf 34638441930803)) (node (lf 2056415) (lf 11811651632) (lf 2056415) (lf 2056415)) (lf 3309867)) (node (node (lf 12550660251) (lf 1080947480969199640) (lf 12550660251) (lf 12550660251)) (node (lf 35738356211759) (lf 1080977168320561230) (lf 35738356211759) (lf 35738356211759)) (node (lf 7449927719) (lf 7674638258362913259556) (lf 7449927719) (lf 7449927719)) (lf 3162479)) (node (node (lf 31338833158153) (lf 8855256897381701435422) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503843527) (lf 1153055654153191432) (lf 15503843527) (lf 15503843527)) (node (lf 131957436235982) (lf 140748897353770) (lf 131957436235982) (lf 131957436235982)) (lf 107212585238552))) (node (node (node (lf 1122313) (lf 113262784872526) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 837764093791649836) (lf 1450033) (lf 1450033)) (node (lf 1080987069898621072) (lf 1153018271159943182) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 17248944352) (lf 8781695118660283990078) (lf 17248944352) (lf 17248944352))) (node (node (lf 1677893651) (lf 109960827076680) (lf 1677893651) (lf 1677893651)) (node (lf 9076626847213796245654) (lf 8855364996966898057270) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 23623114832) (lf 129754720993336) (lf 23623114832) (lf 23623114832)) (lf 3506497)) (node (node (lf 999903581552459926) (lf 7379562404179991855128) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115691405495) (lf 129751499767816) (lf 106115691405495) (lf 106115691405495)) (node (lf 1080992019110461640) (lf 140748494700580) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3187075)) (node (node (lf 101716168319113) (lf 900806794946347038) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035269) (lf 747687700647411724) (lf 128107132035269) (lf 128107132035269)) (node (lf 13577312604388730732592) (lf 936845484885508144) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 107213658374184))) (node (node (node (lf 7379454317793297612932) (lf 83572548370456) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 132504104607917) (lf 1008900880974053420) (lf 132504104607917) (lf 132504104607917)) (node (lf 1827033) (lf 104463537258516) (lf 1827033) (lf 1827033)) (node (lf 3293449) (lf 1153051262549065832) (lf 3293449) (lf 3293449))) (node (node (lf 10671546503) (lf 6346391613663047041048) (lf 10671546503) (lf 10671546503)) (node (lf 106115288719529) (lf 8855446063959214129210) (lf 106115288719529) (lf 106115288719529)) (node (lf 1990887) (lf 114362363281476) (lf 1990887) (lf 1990887)) (lf 3490127)) (node (node (lf 10773348923200854310916) (lf 1008889887468552216) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1441187619047702576) (lf 8560036922513145774088) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1941613) (lf 1153055656032239652) (lf 1941613) (lf 1941613)) (lf 10939293742)) (node (node (lf 837764100167843978) (lf 819747494782418984) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 44535388921925) (lf 936842186350477324) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789224625) (lf 8781695110963702595632) (lf 132506789224625) (lf 132506789224625)) (lf 94568939716652))))) (node (node (node (node (node (lf 90119) (lf 107214866432046) (lf 90119) (lf 90119)) (node (lf 1417261) (lf 1008898681950552104) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 936845484885409804) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986913395) (lf 1153052358302613552) (lf 7986913395) (lf 7986913395))) (node (node (lf 2885787659) (lf 837756401773658142) (lf 2885787659) (lf 2885787659)) (node (lf 132504104607889) (lf 927836089292013612) (lf 132504104607889) (lf 132504104607889)) (node (lf 1728663) (lf 93469494558756) (lf 1728663) (lf 1728663)) (node (lf 3293453) (lf 1153055660998295662) (lf 3293453) (lf 3293453))) (node (node (lf 31337759301641) (lf 711652309108768792) (lf 31337759301641) (lf 31337759301641)) (node (lf 864792845495894168) (lf 8265042170506912530496) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1990851) (lf 129756331606096) (lf 1990851) (lf 1990851)) (lf 3473749)) (node (node (lf 11611185285) (lf 6862945487022662680606) (lf 11611185285) (lf 11611185285)) (node (lf 141300197695665) (lf 792708305234821128) (lf 141300197695665) (lf 141300197695665)) (node (lf 7584194605) (lf 7010564480006927826982) (lf 7584194605) (lf 7584194605)) (lf 107213927612460))) (node (node (node (lf 2483101701) (lf 900827140340645946) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416781) (lf 8855301938875533361192) (lf 59926672416781) (lf 59926672416781)) (node (lf 8781650092566125297806) (lf 1062957271447273484) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121147495) (lf 1153025970560024632) (lf 8121147495) (lf 8121147495))) (node (node (lf 87420906365067) (lf 819749699845537836) (lf 87420906365067) (lf 87420906365067)) (node (lf 12013838485) (lf 927851479636181038) (lf 12013838485) (lf 12013838485)) (node (lf 15101272265) (lf 129753513033766) (lf 15101272265) (lf 15101272265)) (lf 3522847)) (node (node (lf 972878684850651272) (lf 7084324427007554584600) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1126002723126591642) (lf 927851482454802504) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15638241445) (lf 8560036937906308562980) (lf 15638241445) (lf 15638241445)) (lf 3514795)) (node (node (lf 22542605918217) (lf 819741997224280094) (lf 22542605918217) (lf 22542605918217)) (node (lf 109964384813188) (lf 1153025967338799112) (lf 109964384813188) (lf 109964384813188)) (node (lf 62129856700463) (lf 792726996932493354) (lf 62129856700463) (lf 62129856700463)) (lf 878296495538143256))) (node (node (node (lf 2617319431) (lf 1008916278633300040) (lf 2617319431) (lf 2617319431)) (node (lf 26941189349391) (lf 927836086473179180) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858284177) (lf 114358739402766) (lf 114912858284177) (lf 114912858284177)) (node (lf 138004951548090) (lf 1062977062656868412) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 96766755192968) (lf 1080963975791640630) (lf 96766755192968) (lf 96766755192968)) (node (lf 93696104703966975552176150) (lf 8265006136212335362102) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1663131) (lf 129754184122416) (lf 1663131) (lf 1663131)) (lf 3162419)) (node (node (lf 14765211796) (lf 7600878297068635340824) (lf 14765211796) (lf 14765211796)) (node (lf 4362592287) (lf 882780298318807048) (lf 4362592287) (lf 4362592287)) (node (lf 15503777959) (lf 1153019372147982372) (lf 15503777959) (lf 15503777959)) (lf 3482023)) (node (node (lf 57727649128457) (lf 8264979101420431556638) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874311) (lf 140747017928716) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129856946225) (lf 8707908131370195288106) (lf 62129856946225) (lf 62129856946225)) (lf 878307491057238046))) (node (node (node (lf 110510650499207) (lf 711652313672171544) (lf 110510650499207) (lf 110510650499207)) (node (lf 62126769446959) (lf 864785691555921964) (lf 62126769446959) (lf 62126769446959)) (node (lf 186924762071108) (lf 1062927584633257998) (lf 186924762071108) (lf 186924762071108)) (node (lf 141303352131776) (lf 8707908145663846449220) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 10268876933) (lf 113259361976396) (lf 10268876933) (lf 10268876933)) (node (lf 66524816023607) (lf 864793388137316410) (lf 66524816023607) (lf 66524816023607)) (node (lf 1153045214564942040) (lf 13959299132) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3342661)) (node (node (lf 319523) (lf 900803493458673688) (lf 319523) (lf 319523)) (node (lf 864796144299327646) (lf 6493992579054663139336) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1080992018976014504) (lf 7674728330355460833316) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3441021)) (node (node (lf 128105521160329) (lf 8855446048566051340318) (lf 128105521160329) (lf 128105521160329)) (node (lf 7969930299079227113608) (lf 855774093314916364) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507192074417) (lf 1153025970023153712) (lf 132507192074417) (lf 132507192074417)) (lf 94568939110444)))) (node (node (node (node (lf 1106053) (lf 13086851118) (lf 1106053) (lf 1106053)) (node (lf 59926672416811) (lf 819747496258879528) (lf 59926672416811) (lf 59926672416811)) (node (lf 12249124497688531337228) (lf 101159096745996) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16443662515) (lf 8707718984583891894322) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476885643) (lf 1008893187614048286) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 864791188308672558) (lf 1466419) (lf 1466419)) (node (lf 2023575) (lf 107763145932836) (lf 2023575) (lf 2023575)) (lf 3178773)) (node (node (lf 10330573011789929414664) (lf 6346436649659320827928) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638710399003) (lf 1008911876090331200) (lf 34638710399003) (lf 34638710399003)) (node (lf 1876069) (lf 129757942218856) (lf 1876069) (lf 1876069)) (lf 3424599)) (node (node (lf 30239321546759) (lf 8264898036627138740254) (lf 30239321546759) (lf 30239321546759)) (node (lf 140750441873584) (lf 1153018270757289992) (lf 140750441873584) (lf 140750441873584)) (node (lf 132507057873069) (lf 855775192826740774) (lf 132507057873069) (lf 132507057873069)) (lf 105564056191040))) (node (node (node (lf 4630618117) (lf 1080971125435793466) (lf 4630618117) (lf 4630618117)) (node (lf 59927477723149) (lf 1008898681950797864) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535523156041) (lf 1062977062656868364) (lf 44535523156041) (lf 44535523156041)) (node (lf 974903) (lf 1071961172301299772) (lf 974903) (lf 974903))) (node (node (lf 113810124972175) (lf 94567664287788) (lf 113810124972175) (lf 113810124972175)) (node (lf 16443187349) (lf 131948912148526) (lf 16443187349) (lf 16443187349)) (node (lf 614427) (lf 11408998442) (lf 614427) (lf 614427)) (lf 3309861)) (node (node (lf 3959676955) (lf 8264916047727113371672) (lf 3959676955) (lf 3959676955)) (node (lf 4362575917) (lf 1008919572671742028) (lf 4362575917) (lf 4362575917)) (node (lf 16443547845) (lf 765702100633337892) (lf 16443547845) (lf 16443547845)) (lf 3260771)) (node (node (lf 57727649128487) (lf 1008893184392413214) (lf 57727649128487) (lf 57727649128487)) (node (lf 1630279) (lf 1153035862943596552) (lf 1630279) (lf 1630279)) (node (lf 110620845065368920025317422) (lf 801734196187250730) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 107212584878104))) (node (node (node (lf 9597689991) (lf 109964249989192) (lf 9597689991) (lf 9597689991)) (node (lf 61026184060943) (lf 6863008545114027376684) (lf 61026184060943) (lf 61026184060943)) (node (lf 132506252353737) (lf 738668408241160206) (lf 132506252353737) (lf 132506252353737)) (node (lf 25502253116) (lf 1099008059235991612) (lf 25502253116) (lf 25502253116))) (node (node (lf 936845489248256136) (lf 1008908580776837178) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 135802505339063) (lf 8265042165009354391606) (lf 135802505339063) (lf 135802505339063)) (node (lf 1843423) (lf 114361155321906) (lf 1843423) (lf 1843423)) (lf 3391803)) (node (node (lf 1302559) (lf 7084387477402337886232) (lf 1302559) (lf 1302559)) (node (lf 34638576082975) (lf 639585917903945736) (lf 34638576082975) (lf 34638576082975)) (node (lf 66528037642313) (lf 8707691955289546227748) (lf 66528037642313) (lf 66528037642313)) (lf 3252619)) (node (node (lf 128104447402149) (lf 7600923336363444011038) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874249) (lf 11811553292) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129722695761) (lf 801737494722134064) (lf 62129722695761) (lf 62129722695761)) (lf 1008895937332641822))) (node (node (node (lf 92919001391241) (lf 819738704729260056) (lf 92919001391241) (lf 92919001391241)) (node (lf 91882494649641645491191848) (lf 864785694508711980) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 974937) (lf 1153029266276384782) (lf 974937) (lf 974937)) (node (lf 3293443) (lf 8781695128555888640080) (lf 3293443) (lf 3293443))) (node (node (lf 2080579607) (lf 1008919575893114958) (lf 2080579607) (lf 2080579607)) (node (lf 35737953443865) (lf 8265042167208377647162) (lf 35737953443865) (lf 35737953443865)) (node (lf 106994141370981130044981282) (lf 2097212) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424585)) (node (node (lf 1368227) (lf 900803496411463704) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 8560027915313891016712) (lf 1581121) (lf 1581121)) (node (lf 7449960491) (lf 8707800041680603316260) (lf 7449960491) (lf 7449960491)) (lf 3383707)) (node (node (lf 8560118009301034107016) (lf 6862963506918730334248) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262142083443753096) (lf 1071946878649925644) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 141303419347177) (lf 1153029268558086192) (lf 141303419347177) (lf 141303419347177)) (lf 864785697394393132)))) (node (node (node (node (lf 1138823) (lf 10939727918) (lf 1138823) (lf 1138823)) (node (lf 33538124898317) (lf 7379535391378320605224) (lf 33538124898317) (lf 33538124898317)) (node (lf 12322920481182758551622) (lf 107756703416332) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8121131109) (lf 936849882932019256) (lf 8121131109) (lf 8121131109))) (node (node (lf 1207006482449645572) (lf 92368640786472) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 11289920815357227327522) (lf 864793387331960878) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 729161) (lf 130852890460196) (lf 729161) (lf 729161)) (lf 3408153)) (node (node (lf 10330573028832560971784) (lf 7084306412609045069848) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 32439015923739) (lf 8855446067257749012544) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315693637) (lf 134156257230956) (lf 7315693637) (lf 7315693637)) (lf 3391835)) (node (node (lf 819747502366670982) (lf 6715389548831227346974) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1614019) (lf 882780298319200264) (lf 1614019) (lf 1614019)) (node (lf 1080994218402152620) (lf 1071947978161750054) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 123158389719136))) (node (node (node (lf 10000343173) (lf 900827140743299136) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125925) (lf 8855446054063609479208) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843434569) (lf 140753326931980) (lf 62127843434569) (lf 62127843434569)) (node (lf 66528306077753) (lf 1062957271447273532) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 927820697673220230) (lf 100065222246446) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 134152768077972) (lf 123153356161070) (lf 134152768077972) (lf 134152768077972)) (node (lf 1810635) (lf 130853293113386) (lf 1810635) (lf 1810635)) (lf 3326247)) (node (node (lf 1532059) (lf 864774695634190360) (lf 1532059) (lf 1532059)) (node (lf 35738356244527) (lf 131949449314380) (lf 35738356244527) (lf 35738356244527)) (node (lf 7449944167) (lf 6789194542823244169252) (lf 7449944167) (lf 7449944167)) (lf 3342697)) (node (node (lf 31339370061861) (lf 7379517371482252951582) (lf 31339370061861) (lf 31339370061861)) (node (lf 98531217785703672605851654) (lf 8781713103371979554824) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131957436268774) (lf 936842186350624810) (lf 131957436268774) (lf 131957436268774)) (lf 1008913529116033048))) (node (node (node (lf 10134610055) (lf 13087211596) (lf 10134610055) (lf 10134610055)) (node (lf 34637770743823) (lf 8264961094718503436332) (lf 34637770743823) (lf 34637770743823)) (node (lf 1080987069898670280) (lf 765690006005432334) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 210014640652350) (lf 7674728344649111994430) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 12013707411) (lf 1008911879311720512) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 1080963973643862070) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 193520556769360) (lf 104465953177656) (lf 193520556769360) (lf 193520556769360)) (lf 3350935)) (node (node (lf 10551816850382935736334) (lf 8264979098121896673304) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228309039) (lf 96766150443016) (lf 4228309039) (lf 4228309039)) (node (lf 108807456308923179341512744) (lf 936838887815741476) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3449251)) (node (node (lf 128105521160359) (lf 7600959365160463040542) (lf 128105521160359) (lf 128105521160359)) (node (lf 99135754527527676485861384) (lf 15838576652) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13577312605488510992464) (lf 1153022671488221232) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 774711505823563816))) (node (node (node (lf 6198790635083801870468) (lf 83572548010008) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318390276241) (lf 8855337969871575646252) (lf 97318390276241) (lf 97318390276241)) (node (lf 974871) (lf 1153051256509267982) (lf 974871) (lf 974871)) (node (lf 3178761) (lf 1153052360450097232) (lf 3178761) (lf 3178761))) (node (node (lf 12282175639) (lf 123154966970464) (lf 12282175639) (lf 12282175639)) (node (lf 12953526455) (lf 1080966172667117626) (lf 12953526455) (lf 12953526455)) (node (lf 1876163) (lf 130854635290686) (lf 1876163) (lf 1876163)) (lf 3457357)) (node (node (lf 10773348923201055662114) (lf 8855364980474223640600) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 35738222010417) (lf 6494001586253917896712) (lf 35738222010417) (lf 35738222010417)) (node (lf 16040943787) (lf 8781713118765142343716) (lf 16040943787) (lf 16040943787)) (lf 3506559)) (node (node (lf 90068884478223274941366282) (lf 8264916056523206393896) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5167996939) (lf 792726996127137804) (lf 5167996939) (lf 5167996939)) (node (lf 141303419347121) (lf 9002947953457562779696) (lf 141303419347121) (lf 141303419347121)) (lf 1008913530458210348)))) (node (node (node (node (lf 1335443) (lf 1008913531129298998) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 837761897721184296) (lf 26941055082509) (lf 26941055082509)) (node (lf 12322920480632667160590) (lf 130849266171916) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16443654372) (lf 140749836877880) (lf 16443654372) (lf 16443654372))) (node (node (lf 1171471) (lf 1008898685172187176) (lf 1171471) (lf 1171471)) (node (lf 16308953267) (lf 927847081589604398) (lf 16308953267) (lf 16308953267)) (node (lf 8120967257) (lf 101166210285606) (lf 8120967257) (lf 8120967257)) (lf 3359007)) (node (node (lf 972861642219094152) (lf 756688308335345688) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 855786745484361882) (lf 1008916274136842312) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6778560549) (lf 17181868148) (lf 6778560549) (lf 6778560549)) (lf 3408225)) (node (node (lf 1035927981061849222) (lf 7600833264370896437278) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5167980613) (lf 140746615652360) (lf 5167980613) (lf 5167980613)) (node (lf 1957999) (lf 1153035864956862502) (lf 1957999) (lf 1957999)) (lf 9664659523))) (node (node (node (lf 13221666949) (lf 1080971125838446656) (lf 13221666949) (lf 13221666949)) (node (lf 129754184655018) (lf 837764092583591980) (lf 129754184655018) (lf 129754184655018)) (node (lf 62128917192781) (lf 91268994875406) (lf 62128917192781) (lf 62128917192781)) (node (lf 13872496543862660726840) (lf 1044949469739221052) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 97316511015049) (lf 837769595913191478) (lf 97316511015049) (lf 97316511015049)) (node (lf 31339772796967) (lf 8264979114614571089974) (lf 31339772796967) (lf 31339772796967)) (node (lf 1826971) (lf 104465416306736) (lf 1826971) (lf 1826971)) (lf 3391789)) (node (node (lf 12550627475) (lf 83570937151512) (lf 12550627475) (lf 12550627475)) (node (lf 35738356211743) (lf 1080987063925211232) (lf 35738356211743) (lf 35738356211743)) (node (lf 16040927463) (lf 8560081973902582349860) (lf 16040927463) (lf 16040927463)) (lf 3285391)) (node (node (lf 57728185999397) (lf 819742001653530654) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893165191) (lf 9529573388) (lf 13893165191) (lf 13893165191)) (node (lf 131407344877774) (lf 8707718980185845383210) (lf 131407344877774) (lf 131407344877774)) (lf 107212987285534))) (node (node (node (lf 40134926082057) (lf 1080987066810892384) (lf 40134926082057) (lf 40134926082057)) (node (lf 35737416622125) (lf 7600896322462261133356) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728707) (lf 828740400788733966) (lf 1728707) (lf 1728707)) (node (lf 17248944320) (lf 1153049060707205182) (lf 17248944320) (lf 17248944320))) (node (node (lf 1677893637) (lf 927851484065415240) (lf 1677893637) (lf 1677893637)) (node (lf 9076653869361651826838) (lf 8855446061760190873654) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 193520556769360) (lf 134152767569976) (lf 193520556769360) (lf 193520556769360)) (lf 3522881)) (node (node (lf 999903581552459918) (lf 864774696439644184) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115691405471) (lf 130851011411976) (lf 106115691405471) (lf 106115691405471)) (node (lf 1080992019110461608) (lf 8560145024297365651492) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3219847)) (node (node (lf 128104447385737) (lf 1080950779504328734) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455598217) (lf 765702099425329164) (lf 114912455598217) (lf 114912455598217)) (node (lf 141303419363565) (lf 1044931877553012784) (lf 141303419363565) (lf 141303419363565)) (lf 819747494782369827))) (node (node (node (lf 7379454317793767399558) (lf 756691608480841758) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 132503030833297) (lf 1080958476085723180) (lf 132503030833297) (lf 132503030833297)) (node (lf 1777863) (lf 114359142055956) (lf 1777863) (lf 1777863)) (node (lf 3326217) (lf 1153052362060709992) (lf 3326217) (lf 3326217))) (node (node (lf 12282224791) (lf 711652307095502872) (lf 12282224791) (lf 12282224791)) (node (lf 106115288719513) (lf 1008908579166224442) (lf 106115288719513) (lf 106115288719513)) (node (lf 1892547) (lf 129755526299716) (lf 1892547) (lf 1892547)) (lf 3539279)) (node (node (lf 11611218085) (lf 1080947481506611224) (lf 11611218085) (lf 11611218085)) (node (lf 1441187619047669808) (lf 8707610875103090622472) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7584194667) (lf 7010528451209908797478) (lf 7584194667) (lf 7584194667)) (lf 123158389325859)) (node (node (lf 1053944578930204834) (lf 837761893560336424) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 59928551710789) (lf 1044928579017981964) (lf 59928551710789) (lf 59928551710789)) (node (lf 141303419117745) (lf 1153049059767681072) (lf 141303419117745) (lf 141303419117745)) (lf 94566053601324))))) (node (node (node (node (node (lf 286727) (lf 107215269134382) (lf 286727) (lf 286727)) (node (lf 26941055131685) (lf 92367030173736) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928551661581) (lf 1062946276330831884) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852679219) (lf 828760191998033970) (lf 7852679219) (lf 7852679219))) (node (node (lf 2885804043) (lf 864777999537930270) (lf 2885804043) (lf 2885804043)) (node (lf 864788446778294416) (lf 1008900882584829996) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1826967) (lf 96768029491236) (lf 1826967) (lf 1826967)) (lf 3162383)) (node (node (lf 31337759285257) (lf 8264852997332330070040) (lf 31337759285257) (lf 31337759285257)) (node (lf 1531963) (lf 8855337980866691924032) (lf 1531963) (lf 1531963)) (node (lf 1990819) (lf 130855843250256) (lf 1990819) (lf 1990819)) (lf 3490133)) (node (node (lf 15369347237) (lf 7084306415907579953182) (lf 15369347237) (lf 15369347237)) (node (lf 106115624272048) (lf 7231916385199915925512) (lf 106115624272048) (lf 106115624272048)) (node (lf 7315693645) (lf 828753594928267302) (lf 7315693645) (lf 7315693645)) (lf 13087408174))) (node (node (node (lf 4630585349) (lf 107214866579514) (lf 4630585349) (lf 4630585349)) (node (lf 33538124849165) (lf 864783495485456424) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092566125265038) (lf 140750642249740) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8121147447) (lf 1153051259327840312) (lf 8121147447) (lf 8121147447))) (node (node (lf 113809185431691) (lf 837764098355052588) (lf 113809185431691) (lf 113809185431691)) (node (lf 16443138197) (lf 109959216431150) (lf 16443138197) (lf 16443138197)) (node (lf 15101272217) (lf 130853024677926) (lf 15101272217) (lf 15101272217)) (lf 3178789)) (node (node (lf 1269787) (lf 7379472332187444281368) (lf 1269787) (lf 1269787)) (node (lf 35738222026797) (lf 8855446071655795523656) (lf 35738222026797) (lf 35738222026797)) (node (lf 16443613413) (lf 8707610890496253411364) (lf 16443613413) (lf 16443613413)) (lf 3539297)) (node (node (lf 57727112241189) (lf 837756396002197534) (lf 57727112241189) (lf 57727112241189)) (node (lf 1026930679425286276) (lf 8560172030501967134728) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449960527) (lf 7674638261661448142890) (lf 7449960527) (lf 7449960527)) (lf 89620398587928))) (node (node (node (lf 4764803079) (lf 1008916280780783688) (lf 4764803079) (lf 4764803079)) (node (lf 61026184060971) (lf 1008900880973807660) (lf 61026184060971) (lf 61026184060971)) (node (lf 132506252353743) (lf 129751902421006) (lf 132506252353743) (lf 132506252353743)) (node (lf 7852630077) (lf 1071984262045827132) (lf 7852630077) (lf 7852630077))) (node (node (lf 114358941237384) (lf 100065222787126) (lf 114358941237384) (lf 114358941237384)) (node (lf 93696104730989123407757334) (lf 8855301946572114755638) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056347) (lf 130853695766576) (lf 2056347) (lf 2056347)) (lf 3277107)) (node (node (lf 1802394) (lf 8264961083723387158552) (lf 1802394) (lf 1802394)) (node (lf 34638576148527) (lf 1062924286097981448) (lf 34638576148527) (lf 34638576148527)) (node (lf 1908841) (lf 828752495416639524) (lf 1908841) (lf 1908841)) (lf 3506545)) (node (node (lf 57728185999369) (lf 837756400163045406) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874309) (lf 11006148620) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129856913489) (lf 9003074050948594499626) (lf 62129856913489) (lf 62129856913489)) (lf 900827138461597726))) (node (node (node (lf 110512261111943) (lf 756688309945958424) (lf 110512261111943) (lf 110512261111943)) (node (lf 62126769446957) (lf 7600923344060025405484) (lf 62126769446957) (lf 62126769446957)) (node (lf 186922882859028) (lf 1071934784022216718) (lf 186922882859028) (lf 186922882859028)) (node (lf 3252619) (lf 1153051260133146692) (lf 3252619) (lf 3252619))) (node (node (lf 1253525) (lf 123154966773836) (lf 1253525) (lf 1253525)) (node (lf 31339772715033) (lf 8265006138411358617658) (lf 31339772715033) (lf 31339772715033)) (node (lf 1153045214564942032) (lf 15570108476) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3293511)) (node (node (lf 352291) (lf 7600959361861928157208) (lf 352291) (lf 352291)) (node (lf 105565935583390) (lf 6789140484234552836104) (lf 105565935583390) (lf 105565935583390)) (node (lf 7449976939) (lf 8560172045895129923620) (lf 7449976939) (lf 7449976939)) (lf 3506557)) (node (node (lf 6789194545579406164104) (lf 1008893186003435550) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560226109437932765320) (lf 936838887815544844) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 141303419363537) (lf 7674728336952530599984) (lf 141303419363537) (lf 141303419363537)) (lf 107213926809644)))) (node (node (node (node (lf 1138821) (lf 113262784528430) (lf 1138821) (lf 1138821)) (node (lf 33538124898341) (lf 8264961092519480180776) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535523106831) (lf 1062950674377408524) (lf 44535523106831) (lf 44535523106831)) (node (lf 9224480056519836713138) (lf 8781505960878864318514) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624500363) (lf 1080950781652107294) (lf 13624500363) (lf 13624500363)) (node (lf 32439284424723) (lf 1008906378532012078) (lf 32439284424723) (lf 32439284424723)) (node (lf 9076798002143725928598) (lf 114360215797796) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3227925)) (node (node (lf 10330573028832560988180) (lf 756688303369289752) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 33539064487979) (lf 1080969471202000960) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315726437) (lf 130857453863016) (lf 7315726437) (lf 7315726437)) (lf 3473751)) (node (node (lf 56628540153895) (lf 8855193846986918133790) (lf 56628540153895) (lf 56628540153895)) (node (lf 1597507) (lf 828737102253850632) (lf 1597507) (lf 1597507)) (node (lf 132507057823917) (lf 882796790993616934) (lf 132507057823917) (lf 132507057823917)) (lf 107215269789760))) (node (node (node (lf 2483200005) (lf 107214866939962) (lf 2483200005) (lf 2483200005)) (node (lf 90673421238059478307602444) (lf 1080956277062467624) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 53331750412365) (lf 140753058463756) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577880247) (lf 140750239547452) (lf 16577880247) (lf 16577880247))) (node (node (lf 113810124955787) (lf 927836090902626348) (lf 113810124955787) (lf 113810124955787)) (node (lf 16443023509) (lf 8053686318) (lf 16443023509) (lf 16443023509)) (node (lf 23220273178) (lf 114360618450986) (lf 23220273178) (lf 23220273178)) (lf 3162407)) (node (node (lf 1302683) (lf 774702706844860440) (lf 1302683) (lf 1302683)) (node (lf 1423172670715281452) (lf 1080977167783411788) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 16443547813) (lf 7010528450110397169700) (lf 16443547813) (lf 16443547813)) (lf 3309923)) (node (node (lf 31338833174537) (lf 86869472034846) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302198343) (lf 8707908112678497615880) (lf 5302198343) (lf 5302198343)) (node (lf 132507192090831) (lf 8707664936990316838954) (lf 132507192090831) (lf 132507192090831)) (lf 927848735823216664))) (node (node (node (lf 10134560903) (lf 113262784528460) (lf 10134560903) (lf 10134560903)) (node (lf 34637770743847) (lf 7084369473998944649260) (lf 34637770743847) (lf 34637770743847)) (node (lf 123709085524113) (lf 8707601871202370748430) (lf 123709085524113) (lf 123709085524113)) (node (lf 25636552814) (lf 140753326932028) (lf 25636552814) (lf 25636552814))) (node (node (lf 114361021636744) (lf 102264246042682) (lf 114361021636744) (lf 114361021636744)) (node (lf 101717107859607) (lf 8855337975369133785142) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827023) (lf 129754318340146) (lf 1827023) (lf 1827023)) (lf 3178813)) (node (node (lf 1288063580369010710) (lf 7379535382582227583000) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 4228341807) (lf 1152999579059339272) (lf 4228341807) (lf 4228341807)) (node (lf 66528037642281) (lf 1153022670682914852) (lf 66528037642281) (lf 66528037642281)) (lf 3375481)) (node (node (lf 97318121824393) (lf 8265006123018195828766) (lf 97318121824393) (lf 97318121824393)) (node (lf 99135754527527676485877828) (lf 491532) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129722695729) (lf 7674647272159237783600) (lf 62129722695729) (lf 62129722695729)) (lf 1008913529518686238))) (node (node (node (lf 110511187435657) (lf 837753103238774808) (lf 110511187435657) (lf 110511187435657)) (node (lf 11216124826914795126824) (lf 900814488574951468) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 729111) (lf 8707908115977032499214) (lf 729111) (lf 729111)) (node (lf 3350935) (lf 1153049061915164752) (lf 3350935) (lf 3350935))) (node (node (lf 3691192343) (lf 1080977169931173966) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023593) (lf 8855337977568157040698) (lf 66524816023593) (lf 66524816023593)) (node (lf 1892581) (lf 107764890763326) (lf 1892581) (lf 1892581)) (lf 3457353)) (node (node (lf 1400995) (lf 1008889885857775640) (lf 1400995) (lf 1400995)) (node (lf 35738356260921) (lf 8707601867903835865096) (lf 35738356260921) (lf 35738356260921)) (node (lf 16040960235) (lf 8781587017975575740452) (lf 16040960235) (lf 16040960235)) (lf 3408255)) (node (node (lf 1400875) (lf 7084324435803647606824) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 140748494503948) (lf 1663051) (lf 1663051)) (node (lf 132507057856721) (lf 8560226095687728234544) (lf 132507057856721) (lf 132507057856721)) (lf 878307491996762156)))) (node (node (node (node (lf 1597575) (lf 13087211566) (lf 1597575) (lf 1597575)) (node (lf 59927477723179) (lf 837761894768394280) (lf 59927477723179) (lf 59927477723179)) (node (lf 12322785372643846045710) (lf 114354578489356) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 991349) (lf 1044936275599523896) (lf 991349) (lf 991349))) (node (node (lf 9887797121270128132100) (lf 819747500822282280) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11289920815357025861650) (lf 1008908577555300398) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 991321) (lf 17181212708) (lf 991321) (lf 991321)) (lf 3424537)) (node (node (lf 84122774184073) (lf 756688305382555672) (lf 84122774184073) (lf 84122774184073)) (node (lf 11584834534455803985946) (lf 1008911877701107776) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 7315693605) (lf 17181802604) (lf 7315693605) (lf 7315693605)) (lf 3490139)) (node (node (lf 1035927981128999074) (lf 6862963501421172195358) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1630403) (lf 936823494652952584) (lf 1630403) (lf 1630403)) (node (lf 131957302050988) (lf 140748628918310) (lf 131957302050988) (lf 131957302050988)) (lf 131954482741360))) (node (node (node (lf 11074084997) (lf 107215269232704) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577765) (lf 1008898683561574440) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192783) (lf 140753461166092) (lf 62128917192783) (lf 62128917192783)) (node (lf 13872496543863466164312) (lf 1071964470836232252) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 927828394321764490) (lf 105562780467246) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 134152767963284) (lf 131949449314350) (lf 134152767963284) (lf 134152767963284)) (node (lf 2056413) (lf 17181261866) (lf 2056413) (lf 2056413)) (lf 3162411)) (node (node (lf 10671579283) (lf 83567984361496) (lf 10671579283) (lf 10671579283)) (node (lf 35738356244511) (lf 8855446074954330406990) (lf 35738356244511) (lf 35738356244511)) (node (lf 7047274535) (lf 792723698397610020) (lf 7047274535) (lf 7047274535)) (lf 3244397)) (node (node (lf 26940786647049) (lf 819741998700740638) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893181639) (lf 1153051256106614792) (lf 13893181639) (lf 13893181639)) (node (lf 1080995317913796814) (lf 1062942977796046890) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 1080953530968047640))) (node (node (node (lf 11208351879) (lf 1008919579315667022) (lf 11208351879) (lf 11208351879)) (node (lf 61026049810447) (lf 819749698234925100) (lf 61026049810447) (lf 61026049810447)) (node (lf 1008921229322158224) (lf 7231916388498450808846) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 210014640652350) (lf 8560172060188781084734) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 7748434236364146507923) (lf 1080969473349779520) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 100063611813942) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 193520556769360) (lf 107764488110136) (lf 193520556769360) (lf 193520556769360)) (lf 3375425)) (node (node (lf 105014031999119) (lf 8855274908481676066840) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228309023) (lf 9127297032) (lf 4228309023) (lf 4228309023)) (node (lf 132506789404873) (lf 1044925280483246116) (lf 132506789404873) (lf 132506789404873)) (lf 3473785)) (node (node (lf 97318121808009) (lf 8265042151815214858270) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455614661) (lf 15972810764) (lf 114912455614661) (lf 114912455614661)) (node (lf 13577312605488510992432) (lf 855780690384879664) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 878296496611885096))) (node (node (node (lf 7379382255801213173892) (lf 1008889889079164952) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 132503030833321) (lf 900814491527741484) (lf 132503030833321) (lf 132503030833321)) (node (lf 1540295949652901910) (lf 1153052356020912142) (lf 1540295949652901910) (lf 1540295949652901910)) (node (lf 3211529) (lf 1153055658985029712) (lf 3211529) (lf 3211529))) (node (node (lf 10671546515) (lf 131951059992688) (lf 10671546515) (lf 10671546515)) (node (lf 12416639145) (lf 102262635069498) (lf 12416639145) (lf 12416639145)) (node (lf 1876131) (lf 134153170223166) (lf 1876131) (lf 1876131)) (lf 3359055)) (node (node (lf 88255274378863047984037892) (lf 927825094175735832) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11806208975238779568176) (lf 6789149491433807593480) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16846250155) (lf 1153051257985663012) (lf 16846250155) (lf 16846250155)) (lf 3539327)) (node (node (lf 102815948431499) (lf 8855211866882985787432) (lf 102815948431499) (lf 102815948431499)) (node (lf 15772278987) (lf 93462515236876) (lf 15772278987) (lf 15772278987)) (node (lf 132507057660081) (lf 1153035865627951152) (lf 132507057660081) (lf 132507057660081)) (lf 1080971124496269356)))) (node (node (node (node (lf 1597587) (lf 1080963977066709046) (lf 1597587) (lf 1597587)) (node (lf 59926672416805) (lf 864783492532666408) (lf 59926672416805) (lf 59926672416805)) (node (lf 131405666967695) (lf 17180360716) (lf 131405666967695) (lf 131405666967695)) (node (lf 2023543) (lf 7674701319752812838968) (lf 2023543) (lf 2023543))) (node (node (lf 25840603750407) (lf 1080956279210246184) (lf 25840603750407) (lf 25840603750407)) (node (lf 102816619585683) (lf 1008911876090232878) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510288921) (lf 11140562982) (lf 6510288921) (lf 6510288921)) (lf 3408159)) (node (node (lf 972878684850667668) (lf 774702701878804504) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1126004372998078634) (lf 1080973869248512072) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15906709733) (lf 6494001601647080685604) (lf 15906709733) (lf 15906709733)) (lf 3440993)) (node (node (lf 1384489) (lf 8264916051025648255006) (lf 1384489) (lf 1384489)) (node (lf 6778626117) (lf 7231979435594699227144) (lf 6778626117) (lf 6778626117)) (node (lf 7584211051) (lf 8707908129171172032550) (lf 7584211051) (lf 7584211051)) (lf 13087408248))) (node (node (node (lf 13221798021) (lf 107215269593152) (lf 13221798021) (lf 13221798021)) (node (lf 129753983303844) (lf 864785690750468140) (lf 129753983303844) (lf 129753983303844)) (node (lf 62128917192777) (lf 96766553096206) (lf 62128917192777) (lf 62128917192777)) (node (lf 13872496542763149099064) (lf 1062963868517138492) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 114908697059465) (lf 864791193677463606) (lf 114908697059465) (lf 114908697059465)) (node (lf 34638441930791) (lf 8855274924974350483510) (lf 34638441930791) (lf 34638441930791)) (node (lf 2056403) (lf 107763951239216) (lf 2056403) (lf 2056403)) (lf 3178801)) (node (node (lf 12550627467) (lf 6863008534118911098904) (lf 12550627467) (lf 12550627467)) (node (lf 4362592311) (lf 2097375) (lf 4362592311) (lf 4362592311)) (node (lf 15638257831) (lf 8707655926492527198244) (lf 15638257831) (lf 15638257831)) (lf 3342703)) (node (node (lf 57727112224777) (lf 7084387480700872769566) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 738668406630367244) (lf 1646665) (lf 1646665)) (node (lf 1974385) (lf 8781505956480817807402) (lf 1974385) (lf 1974385)) (lf 819744752982736926))) (node (node (node (lf 9740205152082650513412) (lf 1080987068958376032) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 62125695688749) (lf 8855274919476792344620) (lf 62125695688749) (lf 62125695688749)) (node (lf 1990867) (lf 1153022669206519822) (lf 1990867) (lf 1990867)) (node (lf 17248813248) (lf 1153051259730493502) (lf 17248813248) (lf 17248813248))) (node (node (lf 1243006692703223812) (lf 1008916277358231624) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1515577) (lf 1008906380142968886) (lf 1515577) (lf 1515577)) (node (lf 141302345441489) (lf 17181376568) (lf 141302345441489) (lf 141302345441489)) (lf 3547567)) (node (node (lf 999903581552427150) (lf 8265006119719660945432) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115691372703) (lf 134149546344456) (lf 106115691372703) (lf 106115691372703)) (node (lf 8855486620552901755048) (lf 8707718976887310499876) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3375485)) (node (node (lf 101716705222793) (lf 86869472280606) (lf 101716705222793) (lf 101716705222793)) (node (lf 128107668971721) (lf 792723697592205324) (lf 128107668971721) (lf 128107668971721)) (node (lf 132507192107217) (lf 1062946276330930224) (lf 132507192107217) (lf 132507192107217)) (lf 878301994170105896))) (node (node (node (lf 7379454317793767399556) (lf 774706006990356510) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 106114751733905) (lf 94566053675052) (lf 106114751733905) (lf 106114751733905)) (node (lf 2023641) (lf 17181081620) (lf 2023641) (lf 2023641)) (node (lf 3178765) (lf 1153055660595642472) (lf 3178765) (lf 3178765))) (node (node (lf 12282159239) (lf 6715326495137909162008) (lf 12282159239) (lf 12282159239)) (node (lf 12953526441) (lf 1080966173204283450) (lf 12953526441) (lf 12953526441)) (node (lf 1990891) (lf 134153572876356) (lf 1990891) (lf 1990891)) (lf 3375445)) (node (node (lf 95119098552453) (lf 6346436652957855711262) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115691389105) (lf 1153012773199069192) (lf 106115691389105) (lf 106115691389105)) (node (lf 7315742797) (lf 6789194543922755797030) (lf 7315742797) (lf 7315742797)) (lf 13087211555)) (node (node (lf 1053936882281627786) (lf 864783491727212584) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 42336231399437) (lf 1062942977795899404) (lf 42336231399437) (lf 42336231399437)) (node (lf 9445818464107210014928) (lf 8781713125362212110384) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 107213927415852))))))
set_option maxRecDepth 524288 in
private def p21606 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25fc0768f17021e27b47d4c0d913ef04d40a247d593d603f43ea47d793f227bc24e84d90e3a1d8c3b087d713da185c7a247d7826a27da3eac4d11f523a32030c9eb0faa1f5c17c80e713ee046c099813100c2224a7b6c0f505f23db24fbcfa11e5527ce4fc8ebf08a627c42b189f713e6165c2a685831a191bee37d86549f5327e47d3c3311f4b188c3284fa193de27e426589f513e6127474786170e3a1c8c3b187250e021d64232839d13e23e8448682f11f47188c31d4fa193f2185c747871d0ec61274380846901b227ac07a84a905f2047a7cfc29905f20ad2756c06f1d593e1626686591ef53d6e23487010e0e1d8c39287510ede1d9c31b864f0b821922034cea90ea10186034806100413c1624e8f0493d73e844fa84cb1f3e25fc4f589f91f0a3d6c0938f29028a1dac06c876d092e1bfc2344fa193d627e424e84d90e461c943ac871d0ec61c0431389f30c2e11942348e930c760e7406c890d05be27c408d806f11253e7e7cf8f9913e93e7e4fc849d09b21c8c39287590e3a1d8c38089eb0c4e27cc30b846508d218ec749839d01b20b7c48689f101e612a408f46cd8ec61b327cec39d08c91b263b686c89f371d4431d4f9989963e5e09781469f2b3ccc3a74f93875e1c2e3b6870b08ed3e463b6876b1e513e363aa8f8c9f1f133422684a509c13e3638f84d89e431a741948f209f1704d479546df8cbe337a36ec6df0db93e2674787230e4a1d647c3c6170c753e1630b89f89f071dcc37cc7450df13d6e1ab8f5a9f030c0408d4f7f8ca23df679a84d89ef7114c2734f7986b23d027bbc35b070d3dd60978f3e89ab126c21f84d49ee7117c2644f718896109a7b7c0e903113db6073811e9ed70e7467d4e9589a23a527adcf5b1d153a561ae8e949ed33c940768f678e4e053c352c6df0d493d9605f81229ec73cd426a46cb8eaa1b2a7b0c71f1ebf1d5434b4f5d8b063a0a7adc31f1e513d663b187610c991b6e36d8f578e4a1c8c26c4ef99df21daa74dc0ef0692127c0968e9b029d3d5620f85b69e771a8c79d837a9ea702b42114f51998e32ac1298c9a9e9f33547a6c37519793d2e39287229d373a6c087407f81da3c5a03ec07d001a01fa7a4c26506f93d1e14c831c9e8b0ca43254f4385320c827a0c5a30ca53cfe268835f01fa056a79ec4d90e361db434e876b1e0d3af607d8ebc827304e405281589e1712647854f3b8e4a1b6a786cf0d0e013ce67478f379e523cd638d8f338eda1daa798c62d067e1942797c0d902893cb638d8e8e9e57039c0a24f298c5a0d5c3284f2786c203f474a4f25893e1362791c6510ed63c863b686d706f1038607280e100413c7e1ce89f29e3b133426584e49e370edc1f54f198ec61d8278bc337025a053a78ac7070e4a1d9c32543d587aa1bae38087630dd51c0e3aa87029e27124c788c4691d563a3a787c64b0ca21d84786c7630edd3c2e234810f1e131c043b186949e0f3a840a74f058c961364752cea50ec13c0e07a811e9e030a6416c4eff8e4a1a8a77ec7230e4a1d6277dc69d1df31db436b4177806605da357c5a10ca5151602f86af0eb619d22a1c5450a86123a77bc5750b691a663ac87250d313bd628f855c8a4314842ae47398e721aa2046c08d09913bce2b881fc9de315b412b808703e9074629f81d11dc53bbe043825103e93bb604581fe8dc71c64371417b82c605ea775c1630a3605d2774c08301251cc62df85908a5b00f429646c58e9a1cc209fc56f0b2504f609f813d00411a063ae86808d1f1a3c3a686d08d1b1a3434dc75b0d8919ce339869a9dcb3b9436243ab872a0eaa773c53d0abd3b963ad86ce9dc7015c0cc4ee18d021ce63ae86c08cdf19bc39c46b18eb61aba333c6670d613b7e35f826e8d731d7435c4ed7839205ac76e818909de13c476b4edd801a003c0cc84f903fd3b6e2b881fe8d8f0344149466b8cd61b1a76cc13506410ea61ca803f0a620ea235bc75b0d6d3b5e0cc801503fd3b5624082dc8d0b1c643424ed38d061b863a686e09da305ac01f853103111cde39b86ab8e9a1aaa767c517005e05ea395c6670e5613b22cdc57503fd165e2cb84f10b353b260b3804904a2064205cc76d0d3902de05b80150171237646e8ec9087610b447748dd9d92238421888dc9d9b0bbc17282f112213b2e17482f312813a167428e7e9d932394474843511b53b1e022853703213a1674185c11d093b1623d847902663b0e04784c89d83022c2b88202931309f406545658aca26244ed854f13b11bbe3a286ee9d7f1334252844f09c53af60548eba8acb15944c8854d131d15962a8855313d1158e2b284ef0ac52db60d681a116d93aee09781589d3f133c74f4eb98aea16da75bc319054213fc1014eb58aee07fa759c3251d63190c320850a87db04e401043e787da11f41f3452d872a14b41d54eaf826204cc0104ead8952048a755c71d1d531d8c3804ea782720242752c7630e393a8e2c18adc8df71dd420a86718ce21bea750c4750ca13a7e1db84269d3b2dd45c181b1171516ee2ba82028b7316ec27c85b89d371a743b686929d3304b40a88e978ca20c7e35187250ee904960fd81ff026a15dc2bc84c882370494240811a863b0c7c263831c9d2b04ec0ad4e9389460bac31d4e91867a3a2a747c49309b13a36097815a9d1703c40a74e89893e1352743c16302ed) (ReplayFast.packedGroup 6 0x1c7c3768a63074a2994081839d0cca34023f6c0f700411ce6532892514d200bc5368e990e3e1ca438e8ea9093e3b740838ece854f056409d83628537120475d410388a23f0c531402f8e72040c0178113124a31f453682eb149e29b416f87ed0fde132c271847f09020a6c30b8d08853703a415382db03263abc0a340d78536035a39cca69124a127c0818ef314d9040e0178113124a041c5ac806b00e21ce4531402f8226040c0174e9780d21192017ca6d19b200bc63e8a6d0c2e0ab46844103820624942a58a6c8e7329941d28f6a8a97126430b84691e163aa423a8f9a83cb132c27141039dde044c492810319b2132c17b8ebf14da293c0f28a6287870d2474b41e58c4e126430b8e930e9e1d443858ea907861192017c19f19b22d640f281db03be01c46818c8f1982298c2a5802f0a9a09c6743873904e13dc61f884169e43144c7434ef38c2e135c75584689ddf29a45368925093e044c66c84d70e3e1ca417b8ecb149d19b63368710879f0f3c31b4edd94da185c232839d14c611443328faa9d9f249453684a30c2e3e8a765c6171d250f3e23883ce9d8f153431f4eb78e36137274cc4a309b92db61f8841493eb0a6416a49f386623dfa3b6c5a306aa19523b1c5a10829060e0c1818107551d7607f875b80a6123a3aac0f900411bc621885830812105437b86f0824b05bc0924753825a3c823a6c12d13e51d2e31689f48e9305c475b474586a23a6239fc4cf1ee105de28e81768e7b05bc779473b82ca3bba39ac2ef1d951cbe0d58b6c8d8f05a4363472d83663b1a392c16f1db90a5e0b18ece852b05a414a429382d20a5a0fac169052506460b2819082cf059c0fa43a387220e8a0bac16302e905e60b18178895f1c9425746698e4a19a233cc74d0cf11aa63ae86a88deb1d1437a46e78eaa1b9a394c7550ea51c563b187148e1b1d8c38646f38ec61bca35ec7630d7918263b686088e1f1db438746d58daa1cfa38cc6d50e691b9636a86e4876b1c641da46898e321a2233dc7190cf51a4639e86908e271d6c38947178eb61cea343c75b0d0d18263a486088e2b1d2c30444ed8e5a13b2389c72909d91c4639784ec895f1c5c257470f8e2612ba386c715095d11de38784768dcf1c3423b46698e2211da1dac6e70769002e334800a9f9f188c78fc12d1e3d3bc60978eed81e6056a749c6271d253b8e0b38ef09daf05bc7764ec182da3b8a75ec4d11d793aee2688eba9d6b05bc760460f82de3ad22ddc16f0b75118622f860e81af118406b418982d606220cdc16d033506760b6819c83f705bc0fd44e7899a139a272c4cd09c9138e26684e289c31334270419982da06620cbc16d032d06560b68194874b0e541d243a7872a0e9a211c4cf084513a626684e8840705bc10141fd82de07f2100c16f040107fe0b781fe884b133c2124421899e1082213c4cf084d10a62678428854305c4150415f89a2057a0acc4d102b1056e268815a82bb13440ae41d182da0742380c2311dad044e38081129ef7132c7bd4701924a018453688a909460bcc2658ebf14c6154c30b863f0ea21d8c3808fc79f8e1192746c4d11d193f361dc848e9f87112c5338a65075e0e741e84fab94d629942cb8583176d3e3609c8020822729a4492806114da044c7d547239f2a18ea089c2f3093e185c0898a6b0a9e3e3234bc05b0221044e24f84d90e3a1c8c38f87630e4a1d5438087590d2e0bcc30b84650c7618fc1cd84750a8e044c02d8fc307cd3e367c6863e9f97133c1db848e8273134409c4fc986c203f416c4fc7873a29927e2c7070ecd3eae5318f250e461c7c39287550eb21a5c7d540a9814a02a40104fc388a222a27d5c4a305e601742a98faa9f830ba4313863a9f7f1d4431b4fbd81da053a77ccef906f93eee06c811e9f731b5c1bd46ed8eaa1bb2085cf6102153eae7d581129f6f10b453d4fb58c7a1d3c34cc76d0d313ece77e863c9f630d2c7d7c62d0ca13cf679e846f08da3a5a7bdc4cd1ef528fe2d28a3e9ea713441db84451ea53eb617486270c793e367c687529f5711d431e4fa1875e0f4a7b7c16b05653d6e21e8a649df70acc7b782b48cdb002c38c866c8b3705bc2cd4edb81da043a74ec0d908d127e630f8627091e03d452747078e4a1c1a37bc76d0ded04560b78eda82170454237810a93eb0d543b047438e8a1d0a4f8ccf906e233b24f6c26106860df24f5c6d706f925fe6c081c71d391d860c582c685af0b5c3b0490d866e03b41bc8efb1e2d1dae78c86d8891b128c24646a380d218ea34cc76b0ca101864f889ed00c227ac7ba897f025a27d44fc862306a219443ba87250d461f540a780ed1219123608786990c750b5e3b1875085ab0b5424682d69e4f188c24b86171eb53c8607686231e3f0d4474bce97029d27d603089eb1eea25fc4f889ed025a27d44fc89f3893a0d4479e49f180c227ac1ad81350532051c4f7c4b709720c823ebc61708d11a562688f2680c327e44f787d712fe018448682f101da1a544f683371e423c5a449c32906f11a761ce836719dd1a5634e8893094a27c409a87d712fe018448680ed13de27e41788fa1028a03644fc84a3021e1a543b187011e3e119a449cfa10d3a133427189f311251f5e7d08f968fab129c7b6469d9f4227bc4fc89f5093a136438d871f0eda1d5434e876b0d2e1f5c48682f10faa)) (q (ReplayFast.packedGroup 6 0x2c76218843516392c6e21b843f1635423621784391645422e2b78590822f013c08b907aa11316c41dd8420a10f126c26e462f893610cc2d584dd0c5e1c6a7b3c46b08e63d9c26b5085886e1684841864f08da11c426b8e970829420e3b987750df23d2c20a846b09ad377e6018d370456377a840c24103f941fe2b8852b046a165283ecd13198e173c687505d8c4641725bac7430e412d961df855a96c72d940dc81ad038a2d8a5b2cb65037e069c5ba506da0fa41fc6f04b65a0da2d9283fcd41044e302a83ed07d1ab6087460f507d843608845f7507b806a01ea699d07b1a6630041138dbaa0f741ec10a820f17dd41ee83d8d5aa0eb0adc06a82a097ef2f641138c96842741f483a8bf704262f8a83ac21920e941f660d8d59042236da5ffcbff042a089c6984bff97fe083c5f54de39bc641f46de8215184141f610b822d17f1378e7158db30432304a6ebc8610a9a211a69ccd391bae357c1118d509baf086c10f8e2a9a7334e46f182291bad41ee60f82111b7541e65e5820f178d41de6aa8c17043a376a83ac22b1a5941ce0b5816f1a6541c61898cb68c7b405c31e506f8aea07f2836c1b31a3d3ece24e854f1f661362812c623204941ae43c843d10e941a624e84d8816310f426b40af816202bc010506782da05ac0f5506589fa14042db506389e216da79bc49d058b3cdc26c416982ca05a41625061826a051a82fc4b709720c8a82ec63b1f2a193a82dc48b01f6108c82cc3f900411c461248ca68df716ac1d783f10df502a682480a887db147c0f540a98152057e824815f02ba03ec1f6414b80d6018c0104141828212e40a5404787e20fcc3858711008e0ed282bc0ad0195415609d815ca0a7120424583e8a0a30ef40558422a05701c4815504f8c5a3dfa826c3471279412e22880cea09303dc7465047825e0512822c5552087017c33d873288330fc420c47ed81f61fb23b1c43b07e20ebc3b150418892139a351c6170d4513a6252844f09d140fe2a68d10a07b160c326503b894a11342745039873a3402351c6a308c940de313900ea06b07ec5fa50338b121932818c2391d6a0902815c55908a20f9a5fad02b206640c46d2822717e940ce103821d04362fda818c20f0422300a815d02b1a6e2f7c10a8d2aa05740ac5ee82211a5940be103821f043636da816c20f0426377a815c20b04122f8a814d02920560d641a789b0a05726941a88a8aa0530d541a58357134d409e01e83aaa04b18b44a550239f2a18f2810c6cb0ee23ec280fc0f101de242a34cc69909ad043e077810ea03b188c8074467873a119a80dcf0d1e511c8e3918650a03318ec80bcefd09ad183e190860f0639405600781fea027111c273501183f2142a807c497201b185c7e1500b894a1392804c3cb1a011ae635c86c0a00f189c3918fb0a00b11f42704ff79fee0f8a337c66f0b15400e1ad829913dd1a6634c871aa0033c6434f4fff801e01da3a3c4950e8d3ff604580209ff70bac2a54ff9869e19427fbc03907553fd6297861c9fe73b2c77e8e8e9fe30d3c7a04fef9ef2292a7eecfdd065d3fb62bc808f03fd3c06240847f06b63c027f5c12d06a23cf27f4c2d505661c0418e46e38e221b8c1d14fe79e663de27f2ced307453eae0968faa9fc7062400681989fa714a41d34f838c460fc41d785a11f050f0e07883c29e5704bc795402f9fa600ba7f0c75f0c9101a623280690c6d00be01784cb02953f7e0788f290c5a1b9c3b84fdd8e561b42181c30302353f6e1db84209fb31ca437683ce9faf160c3244cd79e96136a536c39d19ad29a61f8870e94cb0ebc5b644af892610e41ce84ae94c702ac01048a98aa63eb2017c02f14c629a42498a6508720e7426b871d1d52119430b8a6c890f14c41d5402f805e29a4243806f11513f566818ca3034e323a74bc6f90e4127e60798122890f00bc073802f0952121c2158fd4890f124c5368617005e12a408d811d05be1214243848b13f20f9431d839b1d2d3a2e1a4812d1d153f565368617092600bc26b8ef30e3e0364394811d02361214243848b05be27e431d4fd381ce00ba7e8c05103d13f1e37c87730ca90f561ce83d508cd3f0e35184689f570d447de4f9b9f8a19227c1c4151f06193a7b5c4cb028d3d6e22684cb094a138a1e1c12d07853c2e02680769dbb188c76e4113873a044c7334eef8df21a8274ec6111d393b762d0864e8c5f3ccc327429d8c5e0a7423043f787ee16bc2104ecf8c46193a755cf291f2a3a4a07cc4fb0c39035e07c80d69d33022c2cd45818b021922017c02f115129ae1db842294cf0e7452749258c463dfa3f7c3af082d044e01c83a4805f00bc089842b14d624943f7828314da185c24c84cb1d7e299c5314a6b8fde00bc5328a6b0876298c3aac4cb1d7d03fe07f875494cf299c31186ff1d521c0c79987510eca193c31b86490b3a151c2bd860098fb3bfc0a94a678c2e3f1a3f7c02f0856044c53487ef0506299421c8a6300e2033a527c6171d1e28fe75584648fdf29a40178f5b14d51d1e1ce84670deb102437a87048e73106c7c18652895f119c754871d09ad040e2578774805f00bc081845314d6113c5318a6d0a9a112453383af14ca0fc42c18a3f082a1754338c6710e8d040e4928a6d14d2127c0818ef314d1040e536802f0226249439c805b00d601c4534849f1d32) (q (ReplayFast.packedGroup 6 0x1d443b28fa50c9e14e431b864b06b20cbc36886cf0d8a1c5c2aa83af0b59456e25180d922b63e9478687d6a2bb17cc065515b86a20d6454b51598a4e18728abc2eb0c4e1ca43658e930586184414682b4a2ab05f412051539ff226b28a8c285070d064e0c980208eb3185c24e8e930ea21d647548f191e96135c324840108c9453e1b58386a29b44b43b78fa4a12b0d3c34c458d8b1a142a76ac47f1da93f4684a817d1fa201da06bc13101ad3e9e7d38386a29745041c3514985ea3dda8a3c331124b12744925145825a44b26d8cdb11b89450e1b5838aa263185c898512b813a443a347c6170d1d2a8684d8aa122562c544b091431fe62b1a8a1caa101fa44ac58a849d1d1a45061988924a27f0cc489ecf331f4944ae89589791eea2b7430b8e930e9e3ccc7d2835515653c7e06c814095433c7c58a89d10c4612745508f7e8d1f127426c83b5225e3c1438e83a11d523c6489687d70c9204a42c4832f0d1e037a550c35915413c7e84d8f1ea27712a47b64f8180de039c7c051398a52409a89ac3b721c544b678c8ea9092e185c232912d0e1928fe21c839d147e135a78fcf1f121244d44dd89e505ea196c31184a31efe0cc41c4513593ca3fcc4844f1fa25625e489a82f501da196c3118f1f15f60d6c1c45137884a10a41db845aa26b25e456e86171d5544ce06c900ea2631624324512f893a13641da86170e3a3c6438d812d0e1e44b61fe8648a257127426c871d1d520504894c0d90fad449e028819c91c310e4470512586a21a6217dc2fb04fe3dda76dcedb22473d84792512181da3c7a88fcdbd074922662a6854f113119c62d284190ce2176220cc5a5083144763b5837aa237003400780b29e3712942208f1aa2333bbc20b4ef99e6638361a28fa49c130ce477c910285af0b5c3244da99a7e293c6d4407381ce01ca6dec0e9028136de09981469b5f36bc6de8e0d061e38aa6d7ce091b6e0c246d74e0986260c2c7044db19b6218d46e34e6d872e11742474183830607b2708c479090a047a0a1c4b7098e050a5d2cba51cba06fc6b148ed898e051a1f5c3eb07ca148e29183aa8f83370c708830f1c8518fe21e843111d918e631c846d0c7d1efe096870e8c1b125c73642b7856e0ac430682a086071efc3e0802080e701cc181511786720ca47875115893a135c889c71d22233c6430b8648a21f1114535510d88623e0a787c6230c2e3c3a885c4a50882138a884c5830b122682883c39d0d4543b630b839d1e8a3f1423240fb8892138c23e8481084613140ac40d381f6034c01050b382da42ca39bc22b0e6d299e24d8a6687ab12541ea4ec789363b1a875c57121d9425617f90ea9e870d647a150938416424a846cb1b21192c7621b8b1c8edb18b43b6502d8ae24252527c20720590ed62498a4e87270e4c1da504189964102780c08b03f505de17a8f0082c7058c0bb510584661cf274ac0f31d29440e19c8fa49e7b0d1479e5059884e10941de9058a203135421f87210e86176a378c3f10de1423e09d8158a07b0fc48474f4f84f208f265cc32920790dc67a7836f06e232e23fbc27904811fc63f885830b121fda3f8c8530b0a1fc287fc76f21fb3c6432450fb86a23e9287cc3990a020e5c27e844921ed3e6e1ca839709fa13d4252844f07c60f94038855c9cff185c73f464597fe084a264c645099139b630b8f9a9cd739ac6f785c51cd943de2da8420a1df16d42144f0783ae06226ebcdd710bd2d8e22890f28e5f2d8c877872f1a4a06dc5bd431586a23c1a188c6c90e1e0b1c1618311062a069469650f585fe0a041c6508182e6084c1148bfe909f420411d4843909e10bc21c8842909f213c2198840a1e70e541cb806f09520f92878c45100e943be5b18b8b1a7a06946c04efb83b23bea876c2330b2943ae0be827303d943a61ce8836a1cf08ac60650e582fa0aca871c0a707f2108a7cdcf9b08d135762658d5c915f22bc05088a29de7127477950e19e6a3ec286fcf371475437629483aaa1b7003400780baa17717a42dc4fe38a7e07242928fe2967f42ec59f50d583f607f400790d4a1b3038c010472d82e205bc192416582ca1cb286bc05100e94356278818882f3430c0bc50d385960da285fc02b217d434600a81fea19f14fc1658196a19b04b47de50cb8a4a0774864c0370311431e14c8368a18b017c861c67b0d5942161f89084a18300ac04190bfa16205ea85ec057032942ee266865e9e870d141ab8a8c897b12f425d8f42a17301440cc4a038b46168450150b78086017a1e1c62d078542d625e84b1028d26c61a2833f067226c2858d0b10d5942ce0cc80170a1542c63428092839f073c02890af8a82066212ac255010e059a856c56d02cd42ae29a8554a153012412c90a0a14f0d2c1a88982a14b09ec32d50a393fa0d444c050a18a76064284fc2ff03d942762f385b88d73022c2dd426b8926135a122c087048a1ae4135509b81ce050284cc5bf0b71425e2a08ec09da7022c02b80ba9abb129c2724b6b96d606f40dd8ba096d735740e38b6a812b00b41d18ed30129425629582350b313d562b882331dad1cde28b90950b171cdc2c5456f8ade15042ef8f54a12b00ac7434ee18ada091c13786b98d72059a04bc26f1dc2025a849c0850486059a848c5ab0ca5423e1d78433082d42368468b1f08662cba58dc43d1635) (ReplayFast.packedGroup 6 0xcf407891750d46403c3a78391006202e4364870b1d22054c0b4800a81a303440fa868d01bd3c0e17c8f029e7745cc3ab8e0d0ede3c6426986171e8a019c4a84ef980ce21d23abce0d0ede3aa43ab86ce94cb14740bd475781b21bbe26589f6829f3cec0a746eb885a2992091c86b04ca21e208fc49d1df21c6c26c411d8c2e0ebc250811d0c720b7c08f812301b2016c36786eb07a5047625087510eae3aa437786cf1f42036402d811c9f7703ac7dd4f9f893a40621e7c43b079d3dc62178f709e9b0e7471443cf873a15341e74aef89963e2a50aca150a9e2bba714c49708c91dae0738f9e8c6318c47e643cf89420f3a1bbc76b06ed0fae1db844507d5019e84d806695670cb4819487387de1c32034c49700d11c1633386828d230d9c714406780ce21cc34843cf88ca1c1475486ef0ea20f3a4b3c54f0c71254e19483371e8a1dac1bc487390e63fdc29c87550996445c706886f0ede04d47548f2f0d9d253e14c90e490e73fdc29c91770b0621cc7a6895312ce185c1f88fe11e46253a4a9c49721da3c8c886895290e7125c439839d0c2e153421d8fd915653d367a6865d208145de7a68ff70a7225ac25090ed1e46255a7a6cff70a72125c7a68873073a185c1a291769e9b3c8c7a651779f4a3c342324f4d892e14e40a6836722ee09f488b894f068a0e743118f0f1e9a1a8a8bbc49722ee162449390ed124545de1a2916f8c2e43fa828cf3322053fde29c88711f9f14e43aa895b09420e7430b84650dfe3ccc7d2835912693f0e25283b708820f92791c4cb20c13b0e1ac88b695cf11041db84a51fee3c6a340c5290a3e0f8a33bc6810ced14e68b9853895671d947eb453981da050406c8fcf1e4e14e24afc70d0d3d1ece22490508f633b0c092469195662b9c3d987b100ce257c791892d092e185c7ac89470c4e0b9419e80f10c763f0c351874f006202e4385814f02a6002e02581290256002c34880de9eb3185c14c8623068a3e943b787711d521ca4367863b01b20b7c17782b102fa2462791cab300ce2b9c4af832d0b123c8c4a382e5067a3d62791c2990c460d1487f8f2322de184416f82b4a2eb189c172863aa2df036478ac6cf0c2e3c52559cae712aa019c88b895e946b0fc4386454582ca01142a24a05946a2acc1348a04946b09841328a34a18f185c3254f59865a3d62573d17315cd3d662c483790db33d6436c4ae780ce45d41758ac505e6288c16f8ae7053245bc30b8fa521fe1dbc2c48ea9005e05f415880d90d9d0c8e19290c7064545d603384a30c46185c31d874f1e6645bc7d24ae780ce1d4c573517385e2128c3118345227a1d3c7c3517184fa08f28b7c359153d45b62228e9ea2d710c405084189ddf10c405081551dde10628b4c6f90e09459e27a84fd0ab9079e27781e6a2cb13f428286331cd913262828501073213222adc4f509fa156a070c39907f20382877c4fd072e14041cc90eea2a70fa42f783e480cf426c0335075809a02ca7f4c06f209531e617f82730719121e01f848682070fc408140db81b619b21f0c3e10ac531d683a82b298bf188c7d2854f2045023e0478202943705ac0b78238923705f411c47d788fe120416d47498cb60e32033c14100ce191606c8f26891b36dc10141e98ae216420f3c4f90b21019e03382df0327036480e406780ce0c1c1b6814d032619143628497091a036445787d680cf185c1b6814d03261914362848d01b2038c0748cdd00ce0bcc63a406786da05340c986c50c1a15ec2658db7123609cc0be838722a608ec15984f109f2140c280874905a600840f381e900ce156a362c65904f60e32322c0d90c8a1b12457c35b1eee0a647f44645891a0db40a68193099619647c2901309ce0e342fb85fb18be191431a8e4b0c8e39ea322c14d016e3a0c4578c78891b0abc8ac861106da05340c984cb01b2191450d86c51b6e418424647d78a72252480d87d6891b12348a9827318ea0bcc48d448d98ea03b4246516388fe120416c5153840608ea362c36d029a064c26590610c1a16243628a5e98eb255c09691528c8b0ab415791590c220db40a681930996036432c8f852026139c272838d071209ec14085f706621914183817718be14e487f858900c20ba44904c5f829a02dc7138c5f115f16244574645829a02dc29681fd0c8a22bc63a8bc5080e31b2322c5890c891236311848c86af0d441ab88bca2c30b7c8adc61722b5457e02680749a2b185c2c18d14a2b7188c24b82d6a2b313c427f861ca2a7255c49d912d0c461dbc7fc4ee59dca0cba8a6c2370b2d449e0f4912703d9286e8a491589237246c3a98a1a9fc31efc7f050ffa1fe3e928a4c4f309fe16420c9c1410b0e1f340c9512987e210bc2d590830ca91f3606c8ef30c1a10041da46978d2e033a0c9c9070d1e26e43e787cd120e0364894835b0c46038c07482f505320c7416a860d201e1624179899f131a07dc0c95129920e128c06c89c50fae1bfc799862322a51c5e21784d68b0f161c0a080d91e521dbc75486cf892e1f5a347c62701b20bac80745878282161c367868e85af0b5c31d470393121b460538a628d9f3c9438e8ea9093a44a22c3caa10b0e251c43b82850d8a45244aa46c5825a0d448a645878282456c18380d90a73188c07684a30c2e1f5c807860d0dfe3aa438182f30b0e16242bf8f330e16)))) (q (q (ReplayFast.packedGroup 6 0xc6c3d84a4f9a6e40bc5278da49a6f34dc6ac820d1a5943ee311870721f5460e1ae835f0541460672986351c95077e08c803503be02f48af517f893e3dfa8bec6cb0ee23e92069c13b02b6057407480d3028e022c82f40f989de03e28bdc35d0711136e21e84daa077196481d51799dfe4332841c5ab07e2420c848437986520cd41bc5169a27a1b5a88cc36d0cb9411e87084d89efb129c0f2429f853e1c6a77ac49d1efa440a36dc6d70db63ccc748c46d0ca1331e1b08ef08dc703f4746456b885e135c534871a86e70e4437143719d220dc41b98cd284ab15ac12a4c3d88020f241d14595840a1652318c0f5095218c25ffc5f11de90a9e15383688e232ffc663871118912ffe5ff824d04b2326a5ffcc3f049630f25eec015001e01d2109c21317fe08b410b8bdc87bf0f7c2b14689804e411c02f4087810e3b8c05186890d75059e0c8800502cd043e171810e9ecf1964809467188ce45a420b43418b0609943384137826e05620a4c0e9029103ee22480fa82a302841a081511ece4462838ccf920e233428bbc1a5036e360a1f4cb9d079638ea1dcc3b907d1430e0f38ef4a08f430c0b1463d893a18f26fed0471bfa171c6fb50478b9617247374fc7825a03c41a481549e6b010c756c02300bd15de0458202843f087c2bb4ddf81b2352e265904681cb03940a04d359e6a440a66bc49d09b90a7e37b8f33053d300e1a28653063e3ef2124c049049206425f1c051039601ea5efcd351a9606b4690415d825e057210fc21f17be086c10e8c1a97bf087c60382271bbd087e114822b043e300a2bbc57717c62f7c1168dde97c7088c5f145779a7e2fac1108d5888eb18b4163441b8aee07f2164c36d00d10a7e20d84710c9d05fe14f82c9004205fc0f540fb815a03ec25a84b90846122c0ac42fd85fa3ab220ec15302a211cc23a84ad1f8e1072449ccd70ed90cce1998892a1bf132c7c24d138b42344a801cf7513253fd62b88ed6948329047fa891e9483290486f4ff59fea12743a98a3d220228ec801861722ed3fd603488a2856b3fd415a4a41a276185c8ba8a47092e290451f8a42a2ef3fac7888fa91479161e24e86231f4a1a6487f87710b9a161a7cacf951e6145d652584d31486019c7cc8992a28b0d1479980b922891066218841888d3124c234457989261192233c49508cd023e2bc808e82270efc08946fb885a1bea82dc0f720b50c560968f3301720c522a0c5411ded45167508152a27f1c6c89ecf330ca52f8e1128be29eaf3d84086446f86b211ba133c32d04cd11be8488c7d0eea11bc7ab4c7da1221dd40508c7ca26b0b9c3a5512f9e963c9276dc49f1db5335e66b8774a21b0d64848510781da054a880c49f058943f617882ef122d43b62229134824312a482981209f9705f41584ab9869a2ae21bdc4a91f950c9e193837a9b5708546d5437b84ba0dea7facff5056140ce17c82b09d4b1364752864c820f16140834fb39efe0d644984f738ab20f8a758c2f31f65035e07180d68a17185c31b44cf899e42242858eb11ee540661dd873e8aaf155c1f34ff78a9a44027f0c31f02a93eb62a78fac9fb305c40b58fcf85623a741594fcd826a1cb27ddc42f1a1503460688cde94c7438c531842284cf099c1bd4fb5887e3ed2068c0d119913ed638d90869f431b5435a4f8794320f0c5074a2d80ce28b27acc6231f693d265b08c97034a32a279dc0c5019e0274215841686e70dbc1b98cba9d230dc4670495382e205bc18e411d86823d22034c953001601a4748895d094e185c24b875516023cec587854d023a2b0407886270c6e1d3c38583af161611240f2411d961e153425380f503ca129c2158449023a2c2a79dc4a708a607921e8c3af085a0f42748c0691577134c0334a1780ae066a3b0c0f106a61d82506c17d04ea09024b2c58519d1254e034810100161d4c7918fcf15c91c1e3b885878e5218da034d09b00d10f1624e85870b0610f426b90fd0e390f062628146820f0cac32640698016064c16f81070e0e125c506896f12ba254c30b89430c4e0ba448b827f0e920e1c0c1833112ca3f7c34c83c1078a01a2506c7cd00cd060e038855920560a0c0c147cd8f9a0502383c1070e0e050406c8951126e0d3463f4707820e002c033870700ce44bc4a6410783260b7c17582f3020e14e455d895315a62834792827f0e3644fc1c341078326041c55d82f305be050406c8a1718ff1b3c89e86fe942f0cc41c3827f14020d3450b4abb80162c34509cf250e3a3aa478f86ce820f064c00580670e0e019c792871d1d520bcc0059145076a299c3678a1307362b8c083902b00e219945b042d7892e0b5a4a9c35b05ea454432d838891530bfc13f874885af188c30b86a31f3e100416b475784f20e1a383c587087a160c88a419383260502346c6171e090f3e24b8f86867b185c1e741f58942441a0b4c4a1115103461ba8cec80170db40a6800b068a197c67c8369057238343b78ea902d204040738f0318fe07d424883070532334430b80d108c907d61a28cf906da05341b341699c1a1dd47a5906902d245cc24b8ced065a3d6449641699c1a1dd47a5906901be45cc4aa40d18062034206fc32919d9002e3ab8f3b094e0404269800b0faa037c30b8f4512a61d7c3b382df01721c1c78b8fbb0d9d037e0338aba8017185c24b862705ca) (ReplayFast.packedGroup 6 0x19641c442b590b60e4c40d8627003e141415082b50f5e0bac8998140856b141418080e705690e4e1c9885710523dd47f587ca87271f54414885b0f5e3dd43a987ca84274204109431186aa413a163c42b21e6210a161c4bf0976123a15bc58f0b190a462b3868a851f0ebc1ce86f083e732c45e941f186623e943b78ea91bbe1b3a0c7c4950a9a142a0c6c4951e12119a008c12f0021062e26584e6802300440b483310996051406c8c7f117505a684d801102d221ac1af8331228e0584549416986be0cc45478ab502d224e200ece9109b100460088f99156a00447cc801d06be2a3c198816989460bac3914165875e0e7438584770dd21be41e840478b42346a00ed09b00223e6449c4011803a426c1ae83310022011c49986171f4a1dc4394876f1e3212742c3864b1f8243fc49d832b121e15ec1429155123d011e0238011003a0cc417580ef093a189c7d287711eb21a643948f5f0d96455c31d82c701b2185429b8111079a06cc0b280450d661ad438c8555086e0e4c373401189260074008862d02d1004613f8279002105a6198869908562abc82b842f1561011e00e909b0662011c49e8161893e413a023c2df06622afa00ec35f1526426c1af8931093e450200cc4a71eca3df2008c35d066205a400c84f700221dec3ec88030c5a202c84d87a7075603bc1738499003a0e0440a8fb11eb2011c3b881a70d9611d2023c16b02e235140b58d5b061e41ca00ec49905ce03bc0b7816b02c2007415c8fd9056e1bfc38480d90d9219cc16182c702220a440c7805d06220694023839f1a9105a615c8ebd032a003427a80130fb606241ae880521361ea400f850523060cac40682e7003607ec4028779072a0e3c0b4828f0522062c6918d2d1aa6063c0c681f303e20e841cf866c83170b9c00d81fb0a0213d40c590e70b3238620c5c50109ea0dfc2cc8a4e82d336b46a18e07040e0dfc6e64019a13636f41ae8331001a0064195893313fa0b9c24c87231531006675e8019014a0084071814080330ae475e8195025e0d740068ebb01ee1fb40a384b51d4e07f486a873d09fe087c8c1838306fe365c70582bd1c39003684d8019001a05a41988a470fce247c316849f1b7a1a642158a43085e29147c880ad20b505a600680190fce2b6a006c01900c20ae40c58169001a0d54650416980c2426c198835d0c1e05a417382e9125d183e49180ef226a05b636587711f5d05a619880610316426c3168fb10ee21b2c16380ef125e01840c5862d06623ec43b886cb058e426c077872902d2267455f892c8033426c03087a301de0b9c3fd86270fca062c00c833106ba0b1c81087e880331f94030816f02da05c400c87e91afa361200cc01902e204ec1ae860e958f10dc2d08ac6a3470d5489451a1885e468437b86f90e361dcc74884d6a3430fc4217841708d611c434c519f8ee61be4375519d8346374a8cdca8900ce29f28ccc0fd1d754446316881e9e5b3a847965109894e196478e4f91815a3aea4f5c33f1f220b8c4f54ad595aa3e6443f4ad595aa22b253bc343148d267653b8f9913393b761a58722933b46644cd84cb1eb6442c4d189a12212267476e91110edd46668cc875511594666269875515ab019c45948af85ea22ba53bc4d314ee3e644cc806714dd0f461e8805b15a91bee31683550df53f6e1ce8ce2915722b421c88aa9df703bc89a4b6797062ddc0d08b66947b0d541a58a3c9b1b3bec15941b99b1206e46bf4d7d83160d1c6be830f1b1936160c58d8482bf00f41d2400d832e42f40ca84fd001a057a6c2c3471b093ede2218fda974f0e745d34f099e12044239bc4050e6d29ce53984331f6d29ce539842f14dd1b5621185bc8d17170c29d8411014616b436a868aa32f15ec8c9d193179e2f2c10b8bd49e0f00dc7834c85a32e32141138caca32f08541088c88a32b0aa40a04cb1996208546735193a32632cc10a8ce8a32708b410c8caca3233474688863519bd463e1058caca31b2f3c1048bca9f7313fc2cc4f3b9e2e3cec659820919d13cee111820d19593c5e6558cc5042e32ea750c3452279326e3b7869f1d423c5a570cc9b190e06945aa4add868a0c541948fb895ab0ebc1f88f3a8e7316ac39c4ac7853e09aa55fc49d0e450cce172833293773aec00b801b0169252624b87238c2e188c391467187e219c2462c6171e212086079908e903f0d0c894437986f223123b4c729079d0de61bc8abf0ed23c8c56e4769903e20846de876913764634054476995aa2b1c0058ae086f32b8456a8ac706520de44a48a910d1a2b721bccad5158e0bc430b8f450ed21b7456a8379158d2a4632e8d5c86f30de45484ad595aa0db45508ae0a31b0cc44928ae095ab2b842698acf1376019c56a4acf918a2b3c40f882115b736f40544acf918a3e6456e8ad515220cc48418adb1f2e050425a80d91ea612bc5675083885e420a8c5c34f0b56195a764c34f06b226122b6d05f20c1059e29d856d04a6059a39dc6b10d6e3b24275873aa31307842af51698b4645a408e43358a3e1642193c335064d042e08584d8a30f1c041c3518586520cb4530517581e63aea874c2651175369651c800b131d35660338b189a6f23dc005888e951b221c03388d0951743a441a43138aa2238a160ca9513520d24546424f8626093c1608a8a948f45d4523431b826a)) (q (ReplayFast.packedGroup 6 0x66e00c8047105e1e7c0838817021e21541ca801b002e0b1c0cd80bb188609ac1ce871b109a1bdc14f419b9d2a20fc34a91111045043e04e80a110421f4a083c855008e20bc79188610336213400c842f0f76127c023882f0e2e1c6c38f86f71ebe041c41f829f0d2a208c78f810e820f006424f87170e361bdc2178047105e041c14fc7d30f3e006400d8017102e02ec050916b188a1144431410786ba415440b809d0b56041a0cdcf2310c2215478f84ae820f0a7c7444047820e011c00c819b10c20ae43e98f751046215415088168573041c0cd8861003204b4249856b10a9066e0cd810710c6006428084fd09ea21542c885830b66344a0cdc047020e19647bd879e82d3188c24e9094820f011c183909b02d2041c32c84f507ca3dec27e801705ae0e340a082ff0552158417a819b05710b5e265865909ce3dec0098501003613d413d82810bee08040c482130f090ae6009801700ee1cbc3c14107a1360ae43da8107057200643118fab0d4a1ddc8c5881085731d3408341698a0a13d430e86172136041c00c850109fa16cc68c86230b4244843dc4107808e00640838169057244243e782d7064f10bc3e442d7a2121f3c24b86230d320d3c3de42b9820e05a415c87a10f7a05a431184a3020e011c18380190a02006c27e8017231616ac1a780bb0b7a1dd42c68f4b05ea1f241c687170cb21f3a15cc047050a1e020b4c107008e006400d80171eea426c7cc8169050a02d40ae82b9002105a67ba8497057205a41c382df05ae3b7440e42d78e460d2c16b88188573188c8c5834f0ee21dd43948f4b0572161c40e42b9892e0ae438b8ecb0f690ae63d683271d250a861a59082820f0c1c22e82a1099a132c25f81068543006415087cf0fa212742d08ecf0eea3d2c38b87c88543011c00d80170cb60ae40ae838b016a13d42808591060e007c2828f750542006c13c82030fe236ba15cc50109a2011c7ba8333089a13f400b819b057245942d9801102ae0dfc388444d89fa0ccc27a855d0a0a196c30e919086670ae419944358b4a3122199c04705fe3dd42808307003e141415083950a120e5c00d84f50cb618741c68c7904fe3634100845907c623743e042b9808e0c1c00c801b002e120475d8e8d013a02d445483310a02006c1018f75002613d42c88f4f0312084c0068a5323421fd2083c7c90fa2140428284f50c3a164468a40478666113421a82b9020e006428084fd0936128423a85b30cc6011a23acf9b08ea1e02250c06710a23e6c3c94333889a10d40838333103a3e6c3c44333857219cc19990510dad126e3cb8f9b10bd11363398ef5057110d633982b91dea0ae40838673086a0f943da844d072a40ac3f082f11c120984408444d886a041c1f28794886b041c7ad8b630f290f963aa83e4882f185c34543e5872a004c1cb8017094a18ec22683e4857319cc15c886100323a3c38d8f330672424440b42b9820e1d543cf41758f9e05460338850820f0ae40a8855b0ce600641c78665093610d4430877f109a10dc84383290e3a3c647a2864d020e186c309857d0ffe105c2a885490b821f8c389817d0d4e05d48328d78886b141427a82b902a2199430e855b086a375c73f4435803219cc0a882b9093610dc21a449b9092218c42f8433086b34d413544178652392a15cc4cd060e117426584bf09a6054415c87d110c6019c42942b98ce6006415c884d09761dcc37c876310a90ae600c82b90f8e10d47c187c8857314040a884fd0b66156c15c80190a9a168468742b989a6019c42041518ce600640a882b9222e1e7a15cc4cd060e117420b83f109961324093812f222e0ae43e94417860e133422e84cb09922154034812f0f9105961e38ce482a319cc00c8151109a211c24e91030eea3d2c38b884082a3059420b801909361c5c38d86f7207a027479983f1086619cc25081511f62208a0a8c15123321f4a0a8c12d02a2205a250c49b1a6a1c5a20bc01902ca19cc219849b10aa414475b43278c2e21520b2c851003219cc3ca84fd09ea0c9c2b087e110c2059437c8773220505964308553085a0fc41d78417013a019c3e78ebb1a22340c2fe8164864f0a0c21683f110c20ebc18385010036019c3e781651d76027420b820310221bf436e832712361fd20b2c861094203ac07e881d0c4e05921f2c07507c919ce3c7883f0ce620ec35983070a1519ce00c8673085e20da339c83f0c46127433946b380d21f12345c64b1e323efa339c699069e201a31dc395072e12942268f728c2b3dd4567460f892628fa2c6c5010036080c27e8017033a0dac6348d9904a236fa2c3d083103115566768cb7061e3342285c4d108ba132c25fc12f099112ee19c86ae88eb03f44dd42b986721c3464d42b5a012344200cc0190f5e0ad441c82b90eca1ca423a42b9856a20e415c84bb06523c8c41444bb8c96185c42d4477873a2eaa23ac85b07a30bc431183ce85730ad441c80190f5e215c24f84d90e363ccc42d8fa50686203a00cc3d110ae132c15c881b00321f2c1e18f8b10510ae61e887d510ad00661e88857094e13340798e6d0572206c3718ebb13760b3400c42b987a2215c25380f3099a0ae48b243d190b60ad441c800b0f96451c77842b59e3e216c15a88570743127446242b5856a216c26589f701b2188c8078c7f1e4e0b7c19888590727) (q (ReplayFast.packedGroup 6 0x5a373ca4f0dce1ba410482231a611ba669f82171a551b9e527902f045236a2364c3970732005c22586c788423a647f684228d6b40540c446b394e62a0453c843914e11a8e1cb8483002d1a2e1058209183d19ce0628015001e1216228807a8907112c211440d88760e7420642d9890a120c16c465787e21d1a32ac2bd199518ee2d983868abb14942ae463381b231fa304c61f0e8916ce84d827904e6219c13982790b6622743048f9910f9182613982790b6616de4508067113516ce13c8273112a09ec44f849f0b6621f41ac85a3227e13622d9c27904e6225413d889f1eea16cc44988968b67227c21e889a8b5b3b2485145a78b4e27ec1a589fc8b4f0d3c1aa8a088b1b0a8c0a0458b86020bfc03e43538cba139a1a3c4210846167404e8fe10cad00767998f4b00390b064d882c10b160d1c1a989be8b172ae44d945878afa3b3417682e112950e8e28a802d074515f62be89151d9a24722bec57d14160bac513457d85c63b34508455b8a2606fc7434545804615122a4c1cd212d14ee24b8493093225ea28bc51716f1146e2c18b14849f093c65442fd81ea0bf228bc5171b250fb629583ec8a2f06fc69142978a2e162c14b4249860e3ad20d6c1ad0e0a092220fc41f2139142e28d817a8a13072c85c44eb89d6424a27ec24721590aee15d83091dca1b1a26ec4c10966051a124c5370491134628f85ef0abd13262f4865c897f14ec8548fa10b590bbe17782e5130512ee27784f10b69129e0c3823e894312547ce449b8936309c73184051ccd126e24d8e73080630d224dc401080e30aa059c08b016511be2618322871f0d148b44333802e0e3c199844b0f0d0cce00b8397073210842ce846f10220ccc40b8475893a3d8c76743338f0e205c2378811071e005c1cc8397084216742df8ecf0eea3d2c792833308722032237c017071e205c31183970732111c210859d09ea3b3c3b787711d521ca430b84970c6e20342a3846d15ce2022236c6171e990e3e1c783c50f0d0e3e4098017073214041cb84fd10221e1c1c788070b6a0f94210809d015a11143de8809228a3ed21c7c78709fa140400b8399072e0e3c22290f6871f13f428088131022202400b8787072e0e642da842109aa1c6c79983e5018211b43de8f291fd62004402835b071d11b63c38017015a0f9222ec78f0f2e09943c34257868a1b6a043c257010d0b064d882c0889b290452344358a2a30f2219c03717c507560ea90ce87cb43bc00b43c5a1f2005a1d9c2731fa10e4e24b86a2871f196c1c541b595c20e3c0da8c82871f06ac0d48b66836b06d464e41b183620e3c4bf81c303822dea1c7c1b116ee35fc0e28d88836306c41c781ab035a2e421c7c1b1170606cc6e941b1835206c40d78b8a837306e41c78bdf035206c469e41b9872606e40da81bd1b010e4e6908d1f038634921c7c1a1034e4672181cb93034a353a163c42f11dd0ae68358876854341f415085c50b923432150ccc50b82330a14fc29f194e091c64c429f8496090c65a428d993e32ec1258cea833733cc6678cb3049e32920a8cd1b1a16170c68b413b8c2e274a083c35d015a4152023c3431e81007e1ac8c7c802f005c00f40198c2e18e200bc107002e04ec84d80470032185c28284f50c3a0db445783c5053d04ee023801702a2041a023cf230031007e00f80170016041a00fc107002e01a43c74019808e006400b801f0276066c32c882b08de20120cdc501008e041c00c84fd105a16cc2d0850509ea187430b8d18803f007c09dc017020e01a40cd401f8336007c023813b10560064146882508a23eec413428d820e011c09d882b093a005c00c843309ba1c6c37b82b9104d04ee00f90df0335007e0838047003e011c4168017020e006405a882b093a209c1638716816b129478e401f905a20942ad903e802f007c0238393002e142c4154017802e0e4c00f8107016a1ed409d8f75103a189c1759133072602d4083801f02763dd440e835d06da005c3da877d008e00641c789f713de2144146861705d6128c82e85a70c4e0f3c351874f0ea20e7c1f28f190766192c89886091fb904ee05a8393020e005c3da883b05e204ec40e86271f2a0f3a09dc695003d02d600f813b1ed5005e00f84d101e6005c05a84a7054102d600f80171d2a03cc1c984d1020e006441d86230d2a459440884a9060616ac42387730df21bac4284017803e0e4c023882b099613f407984d1094e39b4282863309c604bc07984d1094e39b400d801702b6056416680b5017e27e21f2c62701de1c2a1c9c3930c2e041a1c9c107093a3c7c78843278c2e188c24e84d9124a3c1438f836f0ed10c0e2d583430ca90a7e40c8ff30f59007e083801f0f9e127400c832709ae1c6c799829f1d9d007e08383930f8a011c3e180190c2e125c28284f50c3a007c14f905c803f004c00f801b002e0b9417883030ed61e821c9c0470f86041c26589f7092e036463f86231e4e0cc480687d105be0e4a199c7a910262d8c40442d7885e11b423884d71d2e2db2163c71b0dee45ac40242b9a07a0284402429f8b561ef20cdc0470f15043e38e8f24820f041c42a879f008e20bc00c819b10c21334253829f109a10b408787d301e60a8634a9164821f1e7c00c8047105e205c0878501003613f400b814d0176311422988630b6e10d214fcb631f35) (ReplayFast.packedGroup 6 0x66488854f003115e647f831111f90e7e1cf86190af1160630d85809133168c3274633866218ca0b8c1711edd0a7e14f8f508627226418949f98b8237ca4fbcb491822071c61749f18e42098c3a1874488630ea421849ed89e2061c2c7884e90cf30bc608863518711f468c08e1c89ff41344a544fb89f613fc89385ed109d11ee4678fb1118d049623d812485df0bbc3e847878f0e416a080c2ed0201203e40788669047143c41140bb80aa02ea4e1c061050200ba378c1b30de10aee1b782ba8a8b06cc2a249bb887a25ca4d8c27904fe00324d2c19905a90f0e1e18ade8ecf0d5449f401d8ebe00743b34585867216124a7cebb129e05724c7c1111ec2135a20dd1971a2d049623c812508363b1248fc1a716fd1e5e17b87968f0711247304735923e23a2357c05100f502260448ee083970d143c14079839601e2173c12d0d5d0406080873505ce2b224bfca2700d2261a481c90300d2258a46ed0bd0e5d063602e818c8db32a3446c458586a22372133c5850db2099a4afc997001629824a7c0fd06c523be477897c9273466c4d04937801625f248fc8f700ce223a48dcff1117523be484806712e1053e076814e8c971d7c32548e18bba1ba246ec34f13510976559825d2239231604e9106841b083418b48af8e6a15f2401c80312050a6e265829b09c5109e213842508fa12d427148a991c6017443d48019002219244fc497082d10d601281bf079a431421a4853877e1582414c85310512276277889c858f0b1c479489d89f2166244ac571046a14ac35a4893810620aa433d08d164e2cc42168b36905338f45cb83cb1c61203e58d880e826f082c60b40f781ee04da3c3c39707321e1a35fc0151ffd07f61ad81fc842335446d98211182518c66428bce84db08ac60f4247848e09b436186bf0d561adc414407980f242e204cc4ef09e243440cc4079806e014404c863100f1217e10281fe8eb7013c3ad485b8002064242cc0451d5916ee83085ba90af27bc83045bb9b6e16ea2b9c53d0b7216d425d857314d63b9a429c8531c660f345ca4853878e0f245cc48499092355c5b481c71a8d212642481bb037a2e62424ce17037e2e3a28bc8490a2d21466328bc104563132426c22b1825212642481a703662da2424cd57173206946c948479c7e35541158c168aeb15d475c90ed0405210e29e8ef690770054007807a8dab1fb475d40bb8116055c05d409b8d7215d404786d4813300dc86b40038132000c04d48399aba02d403e44bf8ace12fa417c6671059059e35b8166905b092c85043a7877e0e9a08cc11920f520ae01290b1086920a627e80031d0d05e60bc805e8bbf2dd4058413f8bbe04fa163c2c711d1208e2e090aa9043008c33bcee90cee42da40fc2310116049240ec52b046e3c1a04ac0830129206e01684031fca026a21fc43f087a23821e0c4b50781206608c8140812b0f1c04a445b8186116a04ac4030a22025221fc8e9087e236a40bcaab00ce2ad240aca0514462c541318a9e90271ac476f43e987d2392a408cdbd21b1203e58e8b2108762cb2406c43b11cd202e5168a36901322e405088e4900f019c473414f825a053a3b1c76313bd20166ac8b0e90072574033896290033be443d47ef926e019c49e408d8ae2023c04682028fcf32e4800807e8fcb160c4e543fd87fa1c323f0c12d12bd146e28d8b0c8fb725bc483806712f5066e8cb819a882f188c20b47d995d201a44df47d1930e0ba44d946af946a1dbc35747cfa32e33a210ec21d19111dfe674877f19110a2e102828a8f9730346a3822b1c311f260d58d2889e713cc7dc47c786aa3eba3e2d1311f8a11b23e1c5850b122c3a3e0cb07073a2c3a3ded0a507111ee62d185a115391d2e3b886cb0e951ebe17985b28eaf0d743ab47ad869e1e3a335c5610c010ac614c82b08b53197c6f243e5802e02b435183e489db19ac2d484ec8f5302747b844319fa609021a0c4310681012612c80488ea71d4c46c45878dd241622adc36d0b0d10d6012855a8747101c1d143b3804e10d20bfd06702fd034e4a980d285230bfc1d9404980920a423d3c351193512fe2088259097d1e5e14c8fc8866f0fc43cb414f866e053a3d1c34311011e8600b844b0dd1093612691448f2f10b43f7478f8b56467c84842d78b560b5c40f478b807e0f9a3c3c423002d1d162c187448a870d0c45d42d985ee253a106c20d0c9907e614c8f4705aa458c16c81f90a8642ca3c2c339068a271a3c1c3430672269a3c0c25d1e2d1dee1a1877a8ce30ebc21686708eff08ac5e7477d85da27b2126c24d1d411dee1b6833f1e8626923bcc9c1073a270a158c17d21ca3a741584769a1c23a3a081c10321211d9677788f08ec70e744ed4753a1d223da3a7cea908cd1d364f88cc88e8b10f42ec45d78b06175a39cc5a30bb10fae254806f07d51c8e31691a288b344dc22c435f84f20d7a1a3c12d06a20d1a1afc35f05ea0e1a38cc6231d611c4e1a789248e23127431183591efd1c2e38587111aae08b45f44711845208ac60c470b985a35c41138e448e13019c4c7470586b2028439c46af86a21aba37ec5b1203110e621c9086897300d4063410b893e042a192c4b9064918f6313863c8de3011429b90448d171a2c6f08dab18151a8e1cc86a28dd712d425c80908d171a2c6dd822118011ba61cb83990842))))) (q (q (q (ReplayFast.packedGroup 6 0xba42d943c39f4a1dbc75488750c2e38a420090fe876b19bc2d9438b8fc243321c0c34b069e2a3a1b9c1a316e50d26448888f1102188c17984a30a9e168c1a4435786b23d621a4d0231d9d0cbe1aa834b152d0c063de8386836f125c18081b706f10c061748948836f153c0db42f591d623dc3b288ba836f188c30b87071f49064e1b988ce831b201c44640198af2006413d818d0326050475e830105fe36f4154903113121214062419385fe06347ba857900320c0416f8193036e28442d38948836f3dd42d387e31292281c518862d22fe28dc2658f671eb628cc37d8a28832708142bc801904f606340c982df036e3dd44638f75116a0d3c4a441b78af2006413d818d060208140c981b7082612320dbcf7505be1b4a0c9cf75060204bc2df82df0326132c32c84e5107205141c5848101b20aa41988ebb217a068463f8a1c83271d9c1b681b70326202a0dbc1b71439064e467832f10dd063617f82f505be15e400c83570602437c0c9814101b2063413d82a90f1214ec3fb857b06920ed21abc193003209ec2bc82df05fe0c0417a835709a619641c583310b6e25244c8435786ae23e44c18985131a127c853904e86af3e1c7f58a092202244a0c9c2f50326050406c801921be09ec2df857905be08141b68301055214ec3fb857b06ae0e041da901d13cd0ed61da83c30c1a26f21e1c0ef069618b47d786990ee210ac7af8696876b18344854381938a240419789c686af00640c9830102820aa43fb857b21be14ec06c857905be0d5c3d583499db60d24306894a86930d243168faf224a1dd42158eff131202747e3435792663b6c4ac9037127d064e00c827b05ea0c040c9857906ae22440cf8feb078640ec32c8839102d0d5e17a82df06ae0f4c4414357825a0bd41ab91430602196440382df1ed21d2a0c9c2f5060215e40c988cf06e622120c9c86f093e136438d8f33119e188c44283570ca106360c689128233127c4c7401980323e640c980191eea15e417f83010a76046451b8a1d208e284208cc0190602064c08c861512fa05b455b411980320c0417f81931eea15e41c083b504f2050475e838b032a0aa400887f7034240c411c826303ce046462d85751b06096470243b58a763dd42bc88cf076a231c246c16d11750ed64bd82b909fe409434c4381803215e41c0838502ba0504154903083270b7c0c941b794123fcc50c401985ea00620c6ca191db6261206ec54f11d10066180857905be0bfc00c80dd076a09e40a082a90fee08e40c681b715bd063606c8239203e06dc0c689e6836f15c4246418d836e14ec51b8afd0ad22ca40c68b328ad328dc59990c30ad21a4c088805b11ba03122b4c12d017229a43878fc716720fbc89541b7923a25f44bd87550ac625b44b9911f0aa210ec1ce83d51bd206dc6b343b581ba224406e88f705fe037445085790602037400c88f505fe0ed42c588a90ac6447c47588e306262e9a1dac4cb2216233c47582e711e1037606e83b4891b132c24643b585fe0b7c1da83790ad2260c2a786170c721d4478c8fd7136d15a61da801911810ed600c83b488e3160c44543b5876a104e16f83d38c2e125c80343b58af222142bc837380ce232a00cc30105fe15e416f801906e609e40a082a90fee08e42bd857101b20ed44a58edb13790ed606c83b506e6134c29d901f07a6242c209871f1ebe044402d85770189104e4f480b113bd0f4e06c84d30a7604b474d891d12fa15a4376862108e226ec135871b0e4202e43df87431f8e0fbc04e80c500b60f4c2a8896d221e25cc2b5897687a702742ea83d30b3a104c4b6916d12ed188606c8e9b0ad21b2c3b0893c8ad31c7c4dd84d6876b256476d89c686e7134c29d84d90e3602e446788c71d16224200cc30105fe15e416f801901bb050406c82a90fee15ec306401989a614ec3138379117a220c09684d90e3a1c7c3948f190c2e00641e7854b076a44b42c0870d12ce192476386210c4a03742b487dd06e5189e3138f889267271457e806715e5202e57e8955157a28b454b47c9833e28523b3c7c90ece24ca3e4c94912b110c601e84308343068440591770f91205e4548b608af33c8c2bc41a190162dcc0d08b7e90172e348bb8d408da71b4c43d47e3929224723a5c94910f515e63a585790e22005c08387948e970bd417f9061028215e416f8789054627bc19887e30e96205a3f1c94913cd1f7e4a4897a8e971d2c4a48ade8f57205c3a5901d15bd1e26405898c8af31eac2bc82ff1eea1c441f283330f121f7c7f987e28f131e24516879e8f5715e47ba8e9505be1c4419987ab06aa25243dd471186ba034c0a046d390da21ac1aa89488af30bd42bc468d88a20edc53145798af20b7c346814120c2163406c89ef06623b6c4a489bc8d1b15e417f849f1fe61a341888a068d1b44040b689ae8cdf405c337457985fe0b7c1808579126223fc388894a8af315e448e8f3711f115e62bc890b0e9624f22bcc49d1e6e15e2337cfad15410cbe311849f0d1a185c8ad8393065e41747cf85670802145433786d282db3bec1aa816c8e9703c43a58f28945b3bec1aa917c92a7220c460c067118112f65ab8b5f0c8e2d6a0fcc49f01da3d5c79241859e8e07dc25e8953030a061c07f81f8942b154c50a4a05844a376a4fdc2c514ad186614c835b05ea27d47a391871f9d) (ReplayFast.packedGroup 6 0x426c43442eba13621a4189812f1e7e0a3c1b688a505d60c6c2a9806113860bfc1c3833112910c6e06982eb077e22ac31e431391660a3c0698493050a0c4c4d1812f1e7e295c525862d06aa1a64317842b20ae2a12189d09b0603034c249892f1e4a3fac38e89fb05ce2982147c28f15110ba67f580d2851f0db406984d31541034e06982e9092a2672069c2e901a600bc4ce84cb06263e147cc828f060224e430b80670a9a43ec7938fa914b50c4e56a82e886030ba4069802f133a132c4d1887f13363e1419e89a0851f0ba4069802f133a0efc26588b31f0a24e453f8597223e10ec2c1828f073a1e0c54240d385d2132c266836d01a60c040a683450ff61ffc189831f077e22cc2298a7f223e079423c847d073a33ec6778ce3085a461454281350dde438c18d88110646130c3d9431f933a0ba2189c2e9133a0c04069836d05d22a444978a8909960d4c2158313150a11244594313868a16841d7865318061dcc25686f908290c0606989a31f320ba2069c0d305e229dc4a440d385d20c04577800b0f4a04d426588fb028a18cc069430185d2002c18084cb222e3cac4cb4301a22e248a17acdbd1d7a03f406b8f8c85d32a1c17a82e9133d0bd60a080d911623af484d892d0fe61fd4408813901fa3fec52a42e980ce29ea044c345025a1e9c56e83290716300c3668089062d0b9e7548618851f16841474291a21a0c7c20e418384b6060c0c2427b889a292a13cc16f202109ce5d981a51b4108ae6fe8e051cfa174c73a41b7831a37bc6fc85c31bf506360c685cd0b8e37fa0c6c9f91be1061673585cb0ba239e20c1c5c90ba639c20b6c1b317b505a65a48bef037e30ba086c10d177e08b4627410d8452089c5e14103820608a41138bd482072f1c1168c9281df08b470140dd979a2f3c10d8bc681b7321483c8630803335ec741822b1871004606e801100324544198909b031a09e40a080d90782286c0718dbd021a0d7c1ad80db126605a44f38861156a2ccc09681031672112c38140db81b603bc63f89af13be1f4c841829081b706dc63f89590f7625cc257812d12da1a3406d410d821a09cc06e801100324544198814101b2063463f8adf156a2ccc0b68faf146e1dbc0c1818484e7426c0c687db128e09ec4bd410d802203740a0801922a20cc484d818d04f20e3429d80d90782286c0718dbd04e603bc1738ebd021a0f9440883b5014a19cc4c442e798fe26bc4ef89bd0fa61c8c148c4af13c61a344ed4273a13631fc49e87bb12e6409434c912908561c0c4bb41b798fe242a0c9c01d0c91063606e80190d8906163a78b28821b004400c875681ff2a844be40dd802209e400c80dd071a04bc0a384cb0cb503be24f91231e4a03b4086871b00b602e446280c481bb004413c8019071a05041c38a1b066203740b480ef0eaa0f142658db7028e426c6de8811024e130426287b306d603fc0c68185135e276c4ef878f13c506160c284cd018a033c04e805909be18242474185899a013406584df0eba187c328876f0eea45e40c2418d95ee2a64578878f15f106164b98a3512ed05a6008801904f20504319838681df004413c80190e910376008827900323c8c3a440db927a040c4bb4029887e237c40688f2802300447ba802900321b143ea80db10ca2244447888b0692160c174833122dd036e01480190d8a036c077825b04e616cc26580dd11ee22ec4758f790b461dcc37c874322d6175c478910b06250376269806709460bcc06e8357117103be0148019070e0cc40088f7701b603b46de87d50d8a132c2698193025a03bc47b88bb11d60bd47bc85a30b06442c3b988e30e8610ec2ec85d504c6151c14888a081df04b407684cb09a6019c3118fa511d21dc43ba87291dfe0554404910b031e236a06dc02900221f542698f75100100a606d802900223dd444840db81b600a447a40db81b63c9438e8ea9093e00a400880190f3e3fac467835b026a0a641908641056206147e740db8052426c43d402980223dd40b4818c802300a4463801900221b14265802901b604bc0a280d91e4e0de206dc0110052134c4a988c6805300442658f970051012e78f84668053006400886c509a60c040db88010e6a18b407784cb065e1e643ce889111d6233c23d8583025a1dbc3ba86f31d523c6477f86491f8e1264173870d0b02184c33488f107ea0fcc025910b11c6103423383b10052036a197c2eb094600648a7902918be16ca0dbc0111efa10ac00c83010d8a453c814825b0b663ebc0db877311d623dc45d87430b061ce2180cf23002101f603e847685d3006431d42b99b162dfc0dd8d2882d3006449283310601004600888f50022426c00c8169057209ec55e894715a60e0430b894921fe0bcc7518a0f0b660ed4242427b857209ec175832f12910ae600c835d082645ea13dc0190f6a25bc3888617065e1f7c87f82e90b0624642d98979076a31e20b4c18d0023426c29d801102d2136438d8f330f3e1c4423d41698022231c79c889080230f4c246909b10da426c29d8019057209ec1c3833106ba05a400843b593da05f427d861d18e905a61e1816910dd0ae600c836d0cb60ae41da838c87a70f4c246d09b0a760064242865b04f6452a242c019071a1ebc66f43d3a13614ec31183d31f6623fa1e9d14700320f4c209d0a5070d0f4e00c838d19be)) (q (ReplayFast.packedGroup 6 0xb1c31f81e3086e239a0f1c63f11c9063e195813515fd04a68cb8d0481cb05bc0b58a1b17ea003200dc23b0dce003200cc4ef20c5005e009816f1ff9004e00d80170026006482080e48037006427a85050c3a347200cc013002e006400d844711c1006600c836d0cba004c09480190a0a13d430e8017072a111c37485e315ce078c194818f042607fc791882684273c8c41241ff873a33fa0f1c0170026111c37485e30252063c27a8013002e2b9c282861d072a39047248e39078e21042008e4c831f005c00984470dd2132c07285bb22e104a600c801309ea005c1cc8501072e00342cc801b088e1b1c37485e90f020cca00dd1190033006400d8013078a039630b879e8037039400986590035039600c8617107d006e0098017088e062a00cc01901ca004c28284f50c3a140400d88370022003432c81ff0b32394c6e582171d05039600c8129106d006627a85010032164400985050c3a005c1ca8129107a03942c18f9b1f862b9c22e916703c63802094c4f50a021644282861d0036004400687f103fe39346e382151865039641f8835067a20f200cc013002e111c374859d0032039432c883f106a3b3c786846c81cb006400b8013088e141427a861d072a14047348e7708023a0c2cc8011151500667ad8013802e0e64009801901ca20fc41b86170c1e20d40c78fb70cbe1674094418f8026039441f8617106e141427a861d0a0216443328f5d1079039619980e5003205d624e84d902c31c6c799815586863e92094c01908ea0e5428284f50c3a39a42018c38823f177c3a240e58032215424980e510c602c438d8f33008d039600c879f002e1e8435180ad0b3a3cb43e9401981ca1e52009c013003203961f280e480331e54009c0110a0213d400985930cb61fc4008800d0a02006c61a8e4f042a07fc6e4401382520044006850509ea187400b80130732140400d81551f6e110c0ff8599023e01cc42a85e90502185c0c4801882ab1e443cf8a670f2504a600886c9050a140427a859900e5047e0088017072a0e641cb86e90d8e126c087c5e900e503960ba886081a70f1c5d040739e7608f4006406195c60e745724031847e084c006402f805e269c1a28a94805f0d641a189be801b0184006802f01a6124c26c871b1e663cc401886950e3e1ca4039892107a2295a018c0730062003401780d311f63a3c38f872907a2268a039c10f0062268c0878031001a00bc06986171336183c4cc84a900e63db417780e51291043e030813501a63bb4198892500c21a54069849314960c4452b4061801a00bc03080d309a60ca4083c65f19d90186018800d005e034c4cb87eb0fd2041c4918061149a0bd4453410794c2188c0188997025e034c24989f31dd903c6194809f8cc233b2018c0d30926003401784d90e3a3c64754871b228a3cb41a280f10c2211a423280310722002c79e8f7f0c921fe409581290c5618a428a85670cda027c13d40f181a600340178feb029a257c0698493001a00bc078811f13f503c6006802f0016003401780d30926136414c871b1e660d1432886290c561ff43fc82c51fd63cb4269865f1a3a334430d829509da09ea072c345067e2652030c33f02c100360698493031e003403080e505d2296430c909b1d52043c49340e5801a44ec072806101a624941ac827a81cb0c04030c00d1eea21fc0c7800d1eea266417e88fb01ca1dc43ba87291e9603c44d083491346018431182f3079d03c606984930162266a072c00d1eea034c24980e501e22684142831f134503c67ba80d30b463fc44cb82fb133601844f880b081cb400c006c0e501e218b40aa871b1e660a3c7948faf0f8e193c1988107148a1684524828522a20c6c17f800d1345041e0838992851f03c40aa871b1e661f1c45141559d1e034a078c8a5031e29440788379050a3fa449081550636295a0aacf2501a503c61478a5301a6124c058871b1e66226451d40e581ca0c4c17380d3092618b4078815514be0d2c34c842f14f90556316818f01a6124c26983211f620d2c3b887750d321ca40aa8347001a0d2453943218c5a034c2498a3d0d3210bc52d40f1831e034c24980f109ae1c6c7998fb114be29641428451065d03c60c7842b01e229d452f8a831f620edc3b78321134226c482b43218c5a0c82078c42b031e0a141978fb10ee21ca40788347001a0d2482b8a7086930a14815855900e2121c84f434793323e044d18ecb11f503c67d887751dfe1dbc215862d01a6124c26980f1220204b47ef8fc70e1a0eb404e83ef019a0d1c359806f12550cbe0698a5914ba415c4cb91011fd2248a189c8a706260b9a0aaceff01e204b40aa840f0cd10c86078812d10e60d1a189c76901a50b9e0698a4d1d1e1c6c7998a3b1ff20a3e3118a5681cb039452680d3092628ec7f887751e9602c452940e581ca18b40698493147a1a6421e8a5a81cb18b40c780d309263ec41a587750d323d2c21e8437115a29e40698a6f1e4a24a407283ea831f063c069828f09aa1c6c79982e701a60a3c0c784d50e363ccc7ba8fef13450b9e52b876d1495063e069828f09aa1c7c3948623031d0a3e069828f06260b9c142831f863641a2175c6230dfe3aa4799875105d50c6e311871b0e3e3ccc39482eb9f4e0b7c1e742e781a6124c175831b10fe3c948808feb0e3a229417388a68637) (q (ReplayFast.packedGroup 6 0x134c1b281cb0eaa447c1b681ef138e1d8c194869083df07c40e584530eaa447c0f78329025a1e9c6718ce507f61c320f7c36d0d3a2bc20e5c2ab03e2072c1cb88cf075e07c40e583150f4e04b43af86cd06522b74326831704b615ec0f7801b090e0ff467143af83e20aac0e58891072f134c1b2c067064a445c480432585e22522155cf7d0be617f47cc836d0faa0b041b28371055633dc670864719e50aae8ac82ab1a720e5a180c4b706490a5e05c913d220e3ef42ce809d024e11bc21241f186da16fc0f88f7d1eb6179c2f985fd223e3e6407387d515de0c041b28371197a33cc67a8ce119de31ec2b3822308c60a5c67b82ab191507c67cc81f113be2414178894906860fd20f8c465075e07c41a291731e1e0ca44a843af868a45cc4a482e5128507c61a2829903e2252478780d905be43f419683ae88cb132c2df89730112418457b43f589a60fd45579173135511767cc8890889b0d146018fbd0b3a1a7c439842086df03640f8cc7f1e2a0dbc80e415b889a132c09784e5090207c40ad444d89963d6c80984cb09ca120475d809d1a96036447188eb0ce223c2080c8af0ab615f40808962888705f4120401f81da007a21fc60b0c3910e65ce8bbb0c8e2eda21bc04d002d023e1e08447011e10c479186b8886310c4210408f811e111c218c47d03c9023e2238423096a418404743f58fde23f210ec3f5046a19aa06ec43101ba088410e443181ba32ec1138c86885b038c0748016883b30a41118c0487eb14ac1fa4417853240ca20ac0b90e361a8437c871708d63dc2209c4130b96174474044139ce6171473a43f9a0ea02dc1fc8fb70d7d103e6b583cb16e10d3e464834f116d10368588e86849f093c65b4401806a43c483d41b791aa10f446b418584fa033a0c1c1b70306173c0c243f58a4a18021f7c51107961bc21f2c0a50dd503fe1f2830307de255c43c869506f224ec07f89610f6e1f1c3ba8f4b067e3af44b88439210625ac4ba814121da0baa1f7cdbd060604bc1f7815901fa1da41bc43ef92e20c0c07f896106720fbc4ba908312750fbe07f83070f6e02bc1f5d04901ae0d8a07fc16509a60db407f43e5921224dc4b0816509a603fa1e9c4d306050f3e5508b18840b08142794279840a40d2006c27900190f16218800c878740c40064011802200321dac2051139049610281248133081404c41fd840a07f21d8c205219104fe102813e85630ac400643af9f96003216cc2d9001904561028114875b081435a4399894e003215bc2b700190e5e427800c872b08147fa4381840a36321b9ca0d001905fe0bf800c86d708147f6435f840a1ec21adc2050e790d5e1028fe2869708148654349840a43521a3c20520dd0cce1028e98865f08142cd432b840a3c02190c2051dad0c7e4c4800c863b0814768431b840a1c9211bc237001908d611a800c846308c40064233846600320bec17d001906261028188850f08141434289840a0a220fdc20503f509f613e800c84ef09dc0064313840a165a13ac2050b310806102820084830904006425d8b1e00320c3c187001908e611c800c841b09d400641f783ee00320a7c32d04b902261948339025a01fc486814f0d3e0bb43668f19041a0222181c16501e2197418183130eaa447c59a903916550c4e189806915223e6448443138c4613a40348f9913b227444ee82f103e90c0e46b88f71522188c43c82f111ee34dc8998d4a82cb03c40b280f111ee23a40338f99111d03c6078836d15422cf2078c0f113ca426c4bc8b1522e62cf2078c8f3025e0c0c0068b1510ba3af40a0814705d603c405286eb03ee2bea181cb15065a027a180cd4b05810bf614c82b285f714fc2ae42f5979a088c5ea42f391522282177caff1fd627a20b3c6b102cd004e00982f484f3004c13c40af802602ba175c01310210ba600986d4856f004c15b414b8026052a163c0130da105fe009817e8573004c267413d802604f2054c0130151063e0098eae82ef004c759402180260082025cea9009505967cc875521be134c0b289d91656019c58f416582ca1d5488f84cb21be05dc59a842d002200342cb82c70b12063c797865682ef05947cc90df2136125c30b8177085610b40f2897113ba188c07682e91f26192a0bbc011001a437c7cc8165075e185c0bb89dd0e0a2ab20bbc3f109420e742c486f482cb437c0b281771f3227820bbd0df02ca2cbc55d8b3a82cb437c15c81650996134c84d8011001a112407d81e511de0ba40c78b3513d20cac0a28aff01b205dc233901b06f10ba6008800d06561f144ee8af50c2e05dc755837885731d542698b2316562c7c07d806713b105963aa911f21be05942248fdb165d059615c8755223e437c84d8011001a07942408597058e05947c88d4b0c2a1a3c4ba41658022003486f8755223e165c16381e50922134c173827f05d6185c20b816508c90b9e3848a2e85731d5486f911f002200342cb82b9058f2cd41ce85891c690ae62a9889e852b0a9418e428f8f922bc42a88afe8477211c11d8229045a2f9a142c229045a2f8213dc3bf0abd093e67c824f19a109b600987ed1d1906be15c8303035e0dca11ec23d1ab62fbc1168d76847b08f41368e4e847b08a411e423f8206441406d423d844e30d211dcd6d044e30a2081c1030efd084e672822d17a107fe1e5854483c7) (ReplayFast.packedGroup 6 0x23611c808d03e1023e13e8dbd011e13dc0b5816f0a061644018408f822e132c0a3818f038e0f043d9827d0b723e64265906106ce0504154820d1d7e426c269835303ce030c06084d10cba0aac0fe8ba5011d071e1e087b304fa132c8308141055a0aa46db8ebf0062080c27884f92312132c2dc84d306063e6483083670cba0aac7428e5f0c8e38ba08bc4cb04fa08348308141022e08dc157835301863e6432e84cb1d7e158c68884cb1d7e426c26981e508720a3c0e38e1c83cb08444bf411789963afc1e08147031e1ecc13e820d02823e64830909b09a6158c17386af022e030c0f2847f05b90a3e2b2828f06220ca4402434f882209645544311851e15442a7832916110b761b383030b720aac16e81011c4638842e38e1e85cf132c75f90611f32051c106827d0ac60f040c787b309a60d9c18185b9055633d45018b6b19a90aae2c2802e811f023c4bf82ab1462287448e8a390fce2642155c06905ce16944c042118aca002c6d28a31143a1f9c48e41fd9ac2396c6118ba3112631a20dbc1fd0421046e76a82aa81630e046024079862223542498079036e22fa03cc0b1062223542498079069e232203cc2f9167e0c4446a8e8f0e3a3aa424982991f9e039c14c82f91e06384408d80790fad0c4626983ea829f0d640a741b7862222da058c8d9036e0eec05841b7824623640db83971a96191446b41b791aa06dc45f875911a10fae46a8f990db106de34a81b68777221c1cb88d51d8624921a7c30711aa3fac8238887117e06de1f5812f11aa1e3407e834f116e05646de80af11a6420c46840b191ae23442c185bf01622a4446a81b7222902c62c1812309460eec46a911301610eee2c184d30db2377c3064037806e1e2a100c4f104010ebe1968a26872f3e64269801f0db108ee2fe85f504750e4e19688d88713389c1168c10870f06fc0d38b7c870b2df40d38bae86ff2fc460e84bf183509fe13f837f045a08a45f2437f909a35421bdcd731a5206cc5b9436d9a4e35c40d98b6e86bb0f2c399867b10b10d5610a8cb6862f3a0c31a8e7a824721ac18b8871011221dc00f84cb01fe048c2d180470ee61d0c43a85830bb210ac1a94317862e21dc7cc8800862f21ec008886b062e21941ac916f0b1221d218bc36d10f621ac7ba835d10da0c5c1aa82df12910db643d886b0e2621ba096c2e5129102261b6812d01120dec441833f124a22421bdc00b1e72231a044c089124a03d44488feb01ce233c20b876b0a5e184447588bb029e23c430e860f08be182c1bd88e286db0db41bf886d067e249443d437f9de20cc44928493209e231a1b6c36d09a6197c1bf838501be233a1c2c37f124a3bd41988ef110dd0dfe663812d90f624941a1886a814304b48c580a11fc10aae32e84e4841f07641444205861e01820f7c52503dd07f61c28d2f044e083a06dc0db0ae20044155837f070e081413a852703f90e1e1c3802907120dfe06d801106b60e1c1bf83658b1a215a0fec1fd06c90e1e00880dd0557036c2b882ab0021036e06d8011070e0e4c10a820b19750e4e06d8bcd00220e1c1048bce870f2f2c06d80111956088465640db8022036c29582ff05020c4a0f0c1e117fd0e161088215041d0e0e2818274841f08445fc820f17c90e066ed82271a750d96159831918e904de6da81371bb50c5e1c3802907110a5603284ab0eb507ee2118425077617a42da40db81b60042014c029002207ec1894029802200a4081427f9abe30841138e2a83f700a4008819b8bea040a092c1250e1606f40e38b41109208b45b74029870600a42fa836500220a0418b4029a29a050413f81c907060e140fd802907060a541c18029002209fc0e482a503350d968c9801084ff00a40088315232500a61c18011005209fc18bc34902820a9442b4029a05a0e0c00881e302820dac1528857068e0cac22c80290426078c195836b068e00a422c8d0483c7132c0f18f6a83f70a9416a41e3a0c204cc0fd40298856078c74f8028862b14ac17fc2b903110afe6578ce5041e323a0b2c4d302c90ae601d8140852f0afc32a42858a5600ec0c44217842e2ff41168dc4842f085c10a8c2c824b0a143e5405d8cb201741c68f1d0022132c0c585fb0bee41840a0823d024a0abc3e88297045a08546d8405d80ba15ec8b0405d8022196481d82b921be3e6488482ff10720c548b0805d0b12236a02ec58910ea017421c431589a6226c033887c85730ab40a042b18ae20aae2958274850b0a1460782271a990a5e600821718690436086885081df37840778c0a852317ec2f781f0803b007455942678706132212ec02707dd091e0198a6483fb07f4008424197ea08e210fc2f70561081e196826683eb081c12341ef82e20e020adc48703e1053e05085ab0521052629585250bfd049e09a8322811f262c5198067145502261a287a2803f072c2658f8f1ef6056c6ae84d31002007c311917305e2222c0fa8888803f072c6ae8f7b09a6056c40084cb1f1e0db42df88bb11c623ac448879b0686053c00f8447011e138423e8089089a0fdc4678127052e0c8c0a486ff098619041d284a105721084844861103de09740c385e50a6507c610f824083df0adc0c3801a803f20044788891003e22ea0e5c4cb20c23e6415581cb0eaa07bc1a283390f0a24043bc862305e20e4a0f7c2ab03e2)))) (q (q (ReplayFast.packedGroup 6 0x33b204fc181029e027c16bc18106522bc204fc011013e0b260088181003e053c32f80df15e10aee008836284ef126410f41af9d52087a0c0c01103020b24419883109262c04747871b0e3a1c7c7998ea91e321ca458489250c463b3c1d08617073e431c7d19131225a192431b82bb061a15fc29a87151fb9038600880ad01c2253a0c0c01116023e644e4909b12b614e458440d78592053c747871b1e66035c5958047154d053e19382c881c302b42258f91091636f4241878709863f3206bc2c9109604d40d789db01ae238c7478f2d0e3616748a2809d01c20b5c2d58aa681c3112c39f8425077a12d4070814481af276c4718345059225b413b910115a20bb45148aa7029e0b5c16f912f0eea0a6406b86530b3a127c425844b1e4a1c6c38e91451d5202747e781810b0d09de16482f51e4a1c6c1268aa6835f06bc083c011020d06be17d81af06ea0cb413b909b12d909de00882e305da2b44514836104ee16a217dc343154d06be00882c90cbe0cb436d837d04b6238c0d780d085930bec16489d685f70c0457682fb0d2a2b3217dc011160a0cfc008831f16520bec582431f80222ca41808aed160a0b244eb8cc71de22b34198812c86230ca465c826506ed0c06008884511be0b244eb830700260d8c10842c98022237c58282c916510a2e008828a85f70c944b442e58022027a0e5c1cb0cb90b86196896485af00441708aeb16060b5c4ea8b250d2a2b2c55282e506762522170cb250022445c58142d780222c0c0058b2480d3004403442918bda17bc14842a1972a101c5a142919c762e741e48e4284c300444fe832913fd0496008909b060a04920d7cdbd1d7a050413e90610b1a038c072830103ee0082092c011024a06bc130812521360a8414888ff05da050406c854b13790a46005894b05da050406c8edb06210986092909b0eaa447c130801f06f20a444db89b5067a26f2148c2c9002204045688a6d15ad098600881af85f626ca0b8c0110119049609284f70a0e18740b84125802204940a083c11d7a426c83d8f531f3203640d78261158a2b04561842f1de62b22130c19505420a4402d8d871c3a0b5c0858a8f04c2374405e90bb18ba096470d42d7928e250c4988945085e098470a80c31ba10a4615082e105da251c4a182d7126106be008909b0202004409283c11d7a426c0a0907b1ea63e6402d80d9025e06bc5628ac11586250424f842f0e2e046438d80eb08e61bdc3d48158835f04940a0805b01b2426c148810b07823af484d907b1ea63e6401a81af065a0de420082eb014a0c7a148cf971d7a0ca419682eb127e07dc1f241af9d7a2b4c5478ad906520cb41a08abd013a0bac0fb814a824b004475e82a11f320dcc06380c5070204940ca8661035d0a260088288824b09f414885f702490e060088373018a031c84d82b90296225411882890bfa0404156437382820d6e75e8028862300444dc8ac500162b7a17ac34505e90bee0348ac885eb095c1be42a180220a845078a11112e01a47cc89828543004450582a11306002c50842a19422127431182f512223c9477e82a085eb27cc77842a180220f445054281a086208a10ac4f70705036e25b88ec8053029417540118052004406d919500520a84676801117b208b410a8d17050232da156c3891c390a06295907f0ae20a0415642f38602418213fcde3069209fa173c2e705e6281460b42f3845a1072173cce91be2088461442e185da0b844a241658a6e1aac333885b1e4101f661382151b8101762df839702ca017405a910921ea447c47588e305e601f216ed09b02010b066918d951b222fc42b38736810f00a432e40019dc61aec34280830822024c0008086855b0eb411842a180520e3204bc24b012e09bc002882f0d85086e5888069139502c683b80b1043608845f340db81b608f2147c31d020508e62fc823c844b149417f4191808a090c275819082630214098421d976e399c73d825d1b450866041820f805610320dbc20f046d046e1ad81b681df046c07742119b7a02a2069c0d316b239541e58e5881a7034c5cf83cd1cad034e1e480d2840b24544c38a232202282a0b2c65902c907f66d38215180907960f281fd0442085465541fda31e32ea0f2d18d179900a6008802901b607360e68ce9198a08845ea41cd839a08b417a41cd997608945e741c7970208645a241b18a8a2dba0c2c1850b9a171c6ba41859ada17046b7414b825e0ba437581468277073417d41318046024a08dc11b044a0884727411b986a088c60f41178276272c4e4860f139d023e2098e031c0a170c6fb408d8996133483081470982131c047808d057213342659061028e1304263808f011a05f426590611f32051c260808f01ca063c0988117018a015c26684c7011a050475f82a90ac606c42658ebf0ac6426c1b3865d0b5a079472e4117811e03942658147031e04c426690610982131c046811707821ecc0a08ebf078a3e6484d84d308660a941548367060616e408d837105821ee46778dbf1c5a0814707413188a60614026831e822f13342659061028e1304263808f011a03940988db71d7e080c2dd84f9022e114c0c2814b0439045e2658db720c2080c27c84f1099a051c26084c7011e023411a8ebf022e0dcc2af41178996418426681470982131c047808d0b7608d426982a10605) (q (ReplayFast.packedGroup 6 0x3af402e40a7832a03140a082df01ae029c0e081390786061c073813300e615ec05783f521160a7c130890f02123a9206bc0c50282018402b8ec102ae10b427c813900e6090405780d6832b04cc18f8cc88317050412082a505e5055e0a08057032a10b416982f2814f03145aa8b5716a2029c125824316ba1ae45a94139865601cc1428240815f036c0a08055054a08d41798061018a04cc072818b037203a4071834102ae02bc22b8ebd02720baa0c5c14101d2437402a82a5055e03940c58461056e155c228805c831711fc244915280ab050426e80e7216a01840628133048210b402c80551d6a0c64159852701be10fc24784ab20960172092c31f01a101860da80730482018483f8141054a215c0928133018a079c50b8347049d04960a08061018a1b8c0c5842d00e609040f382a5134901860d78371026603940a081b500e609042b68285055e0a9424382dd0dc60b548b1812505d636dc25b829d056e0c7c29f83b91a0241c403041b9819e01720dac14101d20dc4062813301b20394045842d04da015c09282a5036a0f441d08368835f04cc210418ba13604941b88141018a015c0c582a513ea06a60f88eb50481062e09980c500ae0504152834703420812092c05d018a015c16a8857024a40a466a8297194106061be83d1158e0e0a062c0c500b905d661b8c77043235e20b8c1b901a2109a099cf6b026605c402e4133826a04cc0a0827905720a140c4820100e505362c18366825b0a440c04129973638dc1e58e4682472de46c783cb1b25043e1f38829013d041e228809e81730f047a9407f8796027a03cc34119f1017602e807900fe041c05c8882820f043c0838078821f426c09140df83e207a4120407f80f2037c08781231de20cc4096807e821f037c083c2e3067e252403f40df81be053408340df80ba0e4c45a807f02ea230a02ec07f00ba01e205ac3b7013d017630b805d1e3e3c4a02ec0df2136048c17884cb00ba021c1a98303016a139466f809f05ee15341ef8d1081bf002c4468695119a0c7c06f410780fe185c0838d4b01b21b3c75487512136048c265805d09a601fc03c8303010e0bc431c900b0a9a027a083d09b0246017403f888f071a0bc4238915a8173002c03f4089894a027a03fc10f011201741e98397040e022422e807f119e022484d8123072e01741e983eb117627ac1c78fe7118e0bb437f8277114101fe1cb80892136048c02e83d300fe1a943bb891a81130224083889111ea127c05c82c5118d02e608388f5093e224409483970172233c45d82571e4a1df438e81af114102e6083889111ea0e5c03f80b90e363c92083c8f5072e022424f810706523c94467871b0e4e3ccc36e88bb1e621df41a188c711423dfc30f8796811323d4044839682530c5c083410f8a860e5a059c309005d029e1ba81a90609003e007805d03c605c2007c00f031600c2007c4cb0316029c094800f21363e6480981c71e3601341fc80b3021d071e094800f1f32446c84d8f0b0752027c7cc80a7088e4184155412982e2071c00780a70316111c10d8283017a0c7478d84e3013e11f409483f70641071e00780a70316111c10d828703ae3c6c223818b014e003c10d828703ae1374266809f0752207c094c8290252085c1e383cd038e2ea210dc601066601ca007c00f00ba111c06540118022086a218c0110f810b7600882dc836f00440db41178022045a102c01104090ebe00883ae80f3004403c4101802204021e7c011079d10be0088584805f0044017406180220182213c01112fd108600886de883b00444a744138022240a208c0111005103600890d2880300443ec43fd80221f921fdc0110a350fd6008881487df00443e1435380220d4a1f5c0110ea50a9e00882a687a30044511428780220a1a1e2c011143d0ef60088b0a877700444e543ad80222c421cfc01116190e5e00888d88727004445f438d8022221a1c4c01116250e1e0088a9c870700445104381802227321bec01114490dde008898686d300445134367802225721b1c01112290d860088ae886bf00445724355802225321a3c0110cc50d0600883668647004454d4305802227fa14dc011153d07ee0088934828b00444e941278022273a07dc011137d033600889a881570044182409b80220da2046c011159101de0088b16801f003c2238077011a08c4008829b024d02360088447001e01dc26e84cd053604d41af832280ef130c321842303f64012007c00f088e01dc2f484e680ef111c213400f8022029c223818b0c0216bc2d880730136080c1a383bd076e003c04f83a90156426c0468077055502ae07d805c814f0174053910b0a4a111c37e85610506077406640a7888e029c2f184e6814f017422380ab014e138c23e8421098a05ac0a2433b80220c8a155c01106ce0aac069418b888e062c2ee8447078210c2192c35517b10c5e00883928453219c116831682db1c2c28b816d04520e1a0b6c5170e160db4116816d1681051617581448123008409e81f701210c7e008865e861b0f9c04f43018022199434580ef20fe41b217dcd111a160f1c68041cb8022072a16bd15d03e10b260be81ec83030fa42f98828829f004455140d78a56164204fc0d71e46027a06bc09f01ae060204fc09f1f320044164865d0302053c4ed91171381053e0c0800b05ae) (ReplayFast.packedGroup 6 0x100c67e4065845a02ca02cc07b005e17f42fc83e700de016c141827d014e0d2401b816f00ca04f47b580590282036419683bb073e02de0fc836681672f245de804917ad017e053870104fa0dac01785f500f617f42fc85e901662f4c1168e791cca017c6cf8403017a10941a78c6e81670efc13e8283014e00bc2fa807b079a0f1c05783b109e2217c84d883a814f09f40cd802e80f700bc13e85f505060a3a02fcbaf07923992017c05904fa0a0c03d8341005e09fc2f085f10bee046c0a4805e80f701ec053841b04f9029e03d827d014e08f2057cb45045a2ea2053c07b014e09f41418224814f426c13e82830b7e029c18e8701015e009c17f81410a5e0aa4156821d045208b44fb83ae815f09f41b58283017a030c1d885ff09de13c419785bd221e20ea053c23d04f901ee13e807b0506225404ccbf719d901ee09a805904fa0a0c03d828502860cea03dcd3304f9017e18e83b101a60c32017c42f005d016675e814100b2029402f807582d60baa02fc05f00b2050475e8069885a00c202fc059014a050475e805505d5016613e828300be0c5402c405f85063aec07e814104fa017c2fe823d05520b74156405f84fa0a0c75d80c722ea3af40a084b900f6040c2458481063a0d2c1f140598bee031c05e85f70bea09f414180590902122c0798d330ae2045441d868104e90166847823e80ab13dc28180e5042a09f42c84053876a085413a857102ed01466f383cb1bdd009e01380510625009e013810280a3009c034805100a617f411e4053804e014403480530472043a028c05300aa01a2013c05300d2014401380558bee17c4087402780a2014c03480af004e043c0ec8314804f10ac034825b02e601442bd8055045e1af43a08b5701322fc40228053182a009c0608bc100b2306405383cb0366017c33a86b12152176202ac06916ae02640288055036e014c034810f0a560a2c0608c6118c6314c875813f03fe31541298c6680ab2d5c028852b0132014c02a80b3021e01d409f8c9f016e09641288db8816f15140f9407580a601d202cc1b700d1015683f805196ae0264029805100d233a4087805519da01d402c8c151b1e38cc14581b3008a008c04f8445050242ec71b4059813e0a2c060844500b20e8c372867d016e318c62981b310b102de1d186e50cfa3cd40cf828880b3009c5e08c1917e2010c0d982812176307202ac05300a2043c03485eb0bfa33a404c8b5700b2015471d8e4b183e365c728835d1045014603480510167025c034409980d21c043e780690392014c14483570bee043a04bc1d90511014e02e8069012e0a0c18e80ab006208f42fc809902da014a04cc31b01320eaa04bc097007a050204bc097074902be1458068815744e40a0409799da1d541a34069839a0794189809700ba01a40558451013e41b41d4812c81570324199860280d3025c02e85f300d1025e02e8395019215c42f7851f0b2901d65ab8ce70796338a029c0530be633a42f385fd03e201d402e85bf08a20ea404f8123025202ac5c28b43172a0a840168096815701140558ddd04ba3762055c24b102620b2053cc1504ba306203ac0530be617f40e6406981920e5410d40538372014c02e40599c962e740d98d9680ab0efc1d483e880a70a0c13e810f063a16fc2f485f5006208ec385805306420504278902680a733a4160850f00a604341e6837f00461bc2029cb7917362e5c25f8b4c80a317e4676404f83e2149c06f4011809e050402a803501ca038c0738011009a10dc8af82eb0482062c05282a500a203442aa84008023004402e405182660c7a008c0cb00b20504073804f00aa016c09980d9002211440928413022e01a40fc80768023032c0a0805500b2038c0278035026603941e0830107c20d1c06883cf0022024403a4011868e03440088583084e0f84028805300ca05c404f8455030e1544214908b1cf501d60688401084e0d042178e251cba070c6f240598282039c0278055006a016c09980d901ca0f0409782e902b205747538bdd107603ac07e8331019610ac2288301068e04040fb80591ba90186065805c809f01540a0803501c60aa4120843700c2005402781f10ae20a8c099820310ae0a9c83084b302820a8c42b90b510320b3414a805c80c301540a0803501c60aa4120843703e20a8c40c813301ca0f0403a807b05d6032c040845101be0c4c286809101560d1c009834117b242fc6a28d630166356a02cc3f500b2018408580ff06c6245c188891280c3098c08c80fe80b30fd4249826b0e3e3d7c08880ff121e09a40fd405580aa0314072814106b6017202ac055018a03940a080e301d20b1c02e405580aa029c1b280a720c212cc2588055018a04cc0a080e301ce0aa4074818b03e2037400b8ed3017643740208059016e033c05582cd00c2123c0d08b61192e340425583bf0d11029e02a80c502820aa40d440618be60d1a02ac0a7028201840c5805503e20abc66d8cdd0c8e334a053c0af014e0b7c030c34100c102be053819502820b7c07480e701c60184062813301ca062c216805700aa07c4243805d019e0b1c0f882af018a12f4198809d038202bc1ba8ced19d22f3c671841f080e0a3450040af87a20d8c1e2838306ee041420a815280ab03141ca823500a9029e0a080c5014e02bc0c540a7818a050405380af885a))) (q (ReplayFast.packedGroup 6 0x65ec80bd1896020c40e8c97013200ac1198093196e1a0c33f80011a36073c654825101721cec68881a30a7a078466f403180e206e200dcd0b00f203c415f8caf017603a401980310d4e1adc0298cd900363f540e78d0702823b8c0ef8c44803702ec0cf801b015203d41a3405380621a9c35b8033017603a403c80f1057e323c65781bd0346340c65181cf03a2341c7718c44806303c4647803119f601e415f8246806702ec074819f003603c4647803119f600cc03c82bf195e2d6402981a501ba06ec6518c4519b214fc5ff85211a0a342428586a70d6e09540ea8cf08177006c03c8caf19ca02ec198830b0016417c1a98346817702ec6608cf101f6099c68340fb81e2323c0188cfb00f20afc0b186a70d6e32bc0b38ee3194631140e880bd00a502ee078807904b6090200dc0f1191e00c467d851d00f232bc2df802701d2330400d8d0b0bba341c05d81f4806303c403c80ab006103c603c8ce502820a9407880f785e6002a029cd0316b2014c67d407980f216fc0438d0a81bb06940df8ca303a2340a03cc01d00f2009c660407980f2096c06e801102fa096c00e81f10bba342a03cc25b037203a406e801117a233946838079191e07c401580f719f6058c28e86a90d8209bc138824b06ea328c0e98cd880f308d40ee807881f3009c00e40f78a5200440dc807100d60e9a06ec1cd01ba40b40f240f58996022427140f1995e0c3c66640e181c20072074c19f002101e60c186010039002e009807901ea03dc18f80e9001603c44e38f250e361e141a0801d004e37941268a98801703c40748f250e363ccc0058155134d03de07a8079003f007c00e40f586c203d42698f9901f6019c1af40f581d20d8450980f080f316fc043801301ea03dc3c2807881ef0dbc0a040f586c219140a040c78996031a079c0390159031e04480c681e3426c078835500162562078c013120103be06782c881d7039c00e40e9802624ca063c06d09c50076009801c816b02d4211405d818e0172052c0a500b9039e083805c80e301c402e40e18896017206bc44900b90306060805c81a7114c02e40bf817e0172061c0c300b901ae035805c819f083402e406380c6017205ec0bd00b9004e009805c804f009c02e40af815e2e52065c32519d901f603e8e3a819306ac0c840a1869a028205dc1cb063d02e60d381648167082c09840ad877e0e92054c3bf0ac5027e1ed809e814f0f7404f40a5888a027a04bc3d7013d01c6038809e81230f6404f408d86a20e2a00ec3d3079e03c4046849f09b21c7475487270dba0244005834505de413c1bc8097003a2cd204bc21f14721df455b4091812203c2046c0ff079e03c40468091864e27a2046c0f10926002c1a28f7f209e3fac30f837915fe03d43b580e705f20a6430880f9082e0b6c59a84870276183c2848121013d01fe5a490c1169d01ee012817902d206fc8608c7080b301645d6407586f609cc0df891e80df103416782d105863b62036c09f089e0172034c06d00b90196064805c80bf04dc0fe822104122fea028c3e7013e017c0328051171101961e383cd170d017e1f3809f1bde2e2c1e48de880b339bc1e58e6280ab0a1c013828880a70f9c03f40498882027a01dc4d3003e1042014d06d056203ba009c029004e00440978f6b0092004c0be831f01dd004e014802701ca0504024803b015204bc152805300260aea029c52b05e6014c11a40498052009c0a08ebd0482012421682d6809300a401380e502820f0475e906d009203dc20e80c5006a0242024c0270482050475e842c805300a40978f6b02820d1c02480ad0b720154037805f041a037c0f880590a3e44e403880bf101e08ac2188e6280bf02b404e812f1ed60d1c01481411d7a06040348011017a079c7608f4880ab012405281411d7a01d2024c12f1ed60d1c014814101b60f0475e8ebb01ee107407e872d009200ec152809102960c4c1f780ef055e0aa43808ce91b46384c71381ef04520af40464049825e036c20e872d01ee3dac1a3814107823af403d4029825e3dac0a083c100523e4405680e10172122c2118429068e027c0af84bb2116012422d805f00aa00c202fc02901c204bc7b583c11f22122c056842301720d1c21484bb0092116c06d841d0e5a05040af809f0076052c02ac843005d012600880c501a2076c06f4029805203940a0804906b6032a014c12f1ed6009c014805504620cb41724055828204bc0a3816b1d7a0f941754029805205bc02a8030805300a41b9841c805304bc7b58027068e01bc024814101b60f0475e872d005203dc25c8090809304bc7b5814101b60f0475e8049013e11441a3805f0186030420e8ebb01ee1cb4032807b80de03a4048406f862608f2032c03b090e024404b905280bf012404f81411d7a004407280710052031202cc0c500223af40f8824101be079c75a83ed0d2a0672024c12f1ed605041e08ebd077e115401380e501c603a417582110026029415d809100920b5c83640498552049201bc38506d900be15a8b60804f09f401785f5232600bc2fa85fd0bd209f414180a70e0200dc0138ce9017a0ec4278885f010233ac1098c9f0092310201bc27d005e17f42fa80370426341201bc0a70e020a0c13e807b005e17f42fc85e90bea017c04f803707ce062405e84f110be020402c806517aa) (q (ReplayFast.packedGroup 6 0x2600c8079000a03ec8168c950ae202e48168c8d0196001406e902d0012320c0118bc6801340b400480bf1875002600280fb01ba40b411985470012008400a840f018a15bc0294021801240b42b8801916b20f2c05c8d64801315c42a3800901720c32004c00501ba40b42a38015014a002407f8020804700b40d68ee8804303ec6b58b7118a22fb401681c50ced002606e902d046600aa002c0dd046600148168c86800b03741198bcd01ba15c411985470012008c06e8021010203741198009002a020c0128005197d0096816857101ba08cc2a3819f037e00ec3978b4b014a42f476980750049001604180050a8e03741198009006a0f2c5aa403581ba40b411980a50d122d2c015c01103d6004c7694009a05a0374119804f0011008628990be8013144c06e90c1003203741198571017200dc2898c3f00560374816823302de02fc0458df50a1642fc35380090d3601342318c81006a008406a8dcf0c0e03c414940379bce02fc62b401980f6025400c80dd046615c405c8cbe804702e4028401980f60254037801902b637aa00cc095007e08c4011806f003230946b48513006e02f40e78c6b1b36020c0d3820e806f01bc215854702062ea200cc03f019e08c4011806f006e2fac00c8b47086a010402290af17e5006601f8231004610ac01c80bd07820eac05680b5003100de01f803700aa144c8604055807e08c40378c92806f00fc118802300de00dc6bb8c4f014e023c18f40378056144c01f80cf0462008c037817b217e1ab40028685086a000c04e805d188e01bc2158547017a425c01b801301ea1e22011c06100de10ac2a38c310242144c86090bf18e6001405e8435004500fe01f806f19d20254215854700aa02a461282271ad2075c0578103879a0c32054c487020500fe04a807b00de10ac08d8deb066607c4298803f063a01941d38070812b01ec037842b01520494093811b0666316404a8c06824f151c1cd842b078e0c34092807100a90496054842b078e1444037881b186a03d418f40a9878e144403d806101ba08cc40d8c09014315c405480a0817314a4050408f899602e2007c08f001d008e011800e81a7034c007404f809e003a06fc0df001d048e0a6800e8243061400740198032003a074c0e9001d047e26d800e81bb0374007411d823e003a08dc18d001d046638c800e8197032c007411787fa003a060c0c1001d04563f3800e817702ec00741119fce003a055c0ab001d02a6054800e821f42140074047808e003a086c33d001d027e04f800e82173fdc0074109823a003a048c091001d041e8b5800e810f021c00741058832003a080cf27001d03fe84c800e81fb167c00740fb8b92003a07cc54f001d03b6134800e81d7097c00740e38b46003a070c5cf001d02c62c1800e81431cc4007409d8876003a03dc5d3001d01be2e6800e80c3171c007405d887a003a021c5d5001d00f62ec800e8077154400740338b4a003a018c263001d009e132800e803f0174007401d8bb6003a00bc00f01ba0b82007c00f003e03e400e8027002e0182013c01d028203e400880e50026003c0be8dbd01c6009c0f88241004201ec01980430e99005e0a080f9002205f46de80e3004e005c120401d863e03e400e906c804f03e40f88011004e018c037805300ae031200ec0f9003900a6014868a803b33b46648209044632dc8168d16801f03e4072801300620334008814101b2426c0fd803b003a003c7b58027007a063a01dc32301f20a6c79281f90e36016c37b81b9018a0384075809d066e0e1a018c03100760e7c00983bb06b224941d64031806202840a0403181f203ac01880108143036401d8013095e01de03b81268077004c269801d001e132c84d80f5007602e405883bb075a0ef40768623014102c63d6838100ce0e2203bc39f00ce01da02fc05f016240b417340f380863382069c5bf16c90076069801c807700ec00e404f8b7e013a078c3070351037e2df80de803316fc00c40e98b7e210a005c8570015039e16c800a81bb16fc189400d801a002a065c5bf0a8103062df83fa817716fc1f740b9a0c2002a055c5bf06a502a62df84ba814f0c1c35c409f8b7e0cd204cc17f0015025e7e6800a812316fc0f340878b7e452203fc177001501ee2f9801c80eb0c1c101406f8bde0072036c135001501762df808680870c1c1a0403da1b600d4032403383ee002a00ac03d00da0052012c69500150056012803d028214b400980970122121c813913909de13c41cc81f1019e06640cb801504060a6403782fc804b00f404f8487014e017403a80ab01ce050429680530182007405290270a1a00640ba8e8500663bac03f86ad00f6009434280050086024c5e2405d807a039c1a3403380ba00cc5f58c4f1a4e09640d8405d803a1704648405383d6004201ec141007a02b2019cc2d1ae24304637402780c606e2007c00f0039008e5da85cd176100060008011028206e4030804d00e203cc17d81dd085a0902000c02700022d840198bd900ba008c7aa8cb70196021406782370126325c341867f105619e4688851f03a232a47a48167008a3ab468d853d04f500ce00d8027003a345c2e68d1100022d846768bd9028208b420280030d061b841d98d01007a148a000c027003a33b400d80bd17b200040a88d170b9a08b468880cf0ae5) (ReplayFast.packedGroup 5 0x800b0019000600980012136000c26984108007006400140018026000c000801f000a000c26584e5021a0222000c001018e0032000c001000602741c480b102820fc406c8746800305140048007063e0294000400d800a000a004c00f0006027418f80090036036c0a08bd900220054680802f080e0ffc68b808d0122021c28f806d012e003403f8853054a033c06f401181ba02ec68b400f8996035c0554007809203d2001c00f063e001c00b8001002a3404676832902822f6400186830d56091c64b82a501ee08c415480d0801f001c005c08f0652004c19c80f2800f050406c81010759001618f801119be001c00c8017000a004c4f3909b0fb6045417182ed15be28dc067817d009e039a003c019000a0bc403380132136241a002c7cd000e001408f871b0222053a003c00b000a0d1408f871d0de61c6c799801700ba02c40878f3d228a19447508193095a04ac315860501fa10242058391005a146404986830cfe1cac34380070145002e002811f02221c6a002c013000a03341938005002626ba002c00500260514013909b1216127c01040058026008c058805d19ae1c843a1801d00220c7c0048377000a1674021803d0a8e03ac0774005863e017400480b119ae1c843a1801d06ee004401480cf000a002c07780250122003a00ec03101f20072014c0dd01d639cc740810b006602941c040258e3a1bcc38d86f7014a0e041f88033020a102c4108bb8804701740b08cd680230044058916080230064008801305be008c4f381090dae3ccc02340238032004401384930043038c08e4019802601dc00c87cd029d006600980770f9a004c03b805d028a09ac38d871d0dee041c1c4804b014a006a008c011156a019c00989ac8023004c84d801100260c7c3bd809b19f1004616f82f70a76136438d8f33002200644c08119135d006670682f501da281a008c8fd1c1a24f2007c51f01a5002e00880290885001600480651856017c6fb800b001e09040028571013e39ba007cbad090e40b46e1808501661a0c33f86670d6e032427e8d9d1cea152402c830c801737dc7398073001e03840748e6e8013006c02d8013018602fc07280110282067c038806900d6018c06c818f1ed602b4004800b1a020e7405b83ba8017016c1cf83d5073a1d1c08980051bda31b403e83f3048a3702004c123022e07e406040058016002400280a101ba144c86080fb17ad002e00280fb0032002c05f80a11891002e06e8233018a0374119854700220374816823303d6092402b81ed011602440ce82cb0132002a00cc01900f1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21606 : (runProg 6 (evenMask 217) (s21606,get4 s21606 0) p21606).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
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
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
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
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h42 h62 h63 h64 h70 h78 h80 h87 h90 h94 h102 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u106 := (R u42 Z2155 42)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u42 Z2335 42) 45) 62)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u62 (R u45 Z3108 45) 62) 63)
  have u41 := (R u45 (R u43 (R u42 Z2103 42) 43) 45)
  have good : Claims4 f s21606 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4376 u87 87),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1093,(R (R Z5332 u87 87) u102 102),Z1093,Z1093⟩,⟨Z1955,(R (R Z6970 u64 64) u70 70),Z1955,Z1955⟩,⟨Z2889,Z7683,Z2889,Z2889⟩⟩,⟨⟨Z194,(R (R Z4770 u8 8) u87 87),Z194,Z194⟩,⟨Z1245,Z5489,Z1245,Z1245⟩,⟨(R u107 Z2230 107),Z7232,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3373,(R Z7850 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z565,Z4926,Z565,Z565⟩,⟨(R u90 Z1451 90),(R Z5753 u102 102),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u113 Z2516 113),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3708⟩,⟨⟨(R u90 Z923 90),(R Z5194 u87 87),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1658,Z6811,Z1658,Z1658⟩,⟨(R u62 Z2745 62),Z7507,(R u62 Z2745 62),(R u62 Z2745 62)⟩,(R Z3984 u8 8)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4500,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1109,Z5375,Z1109,Z1109⟩,⟨Z2043,(R Z7012 u70 70),Z2043,Z2043⟩,⟨(R u43 Z3002 43),Z7743,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z320,(R (R Z4796 u8 8) u124 124),Z320,Z320⟩,⟨Z1306,(R Z5547 u87 87),Z1306,Z1306⟩,⟨(R u43 Z2250 43),(R (R Z7312 u16 16) u80 80),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3464⟩,⟨⟨Z615,Z4954,Z615,Z615⟩,⟨(R Z1515 u94 94),Z5797,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u113 Z2550 113),Z7401,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3761⟩,⟨⟨Z990,Z5218,Z990,Z990⟩,⟨(R u42 Z1749 42),Z6858,(R u42 Z1749 42),(R u42 Z1749 42)⟩,⟨(R u63 Z2795 63),(R Z7560 u64 64),(R u63 Z2795 63),(R u63 Z2795 63)⟩,Z4056⟩⟩,⟨⟨⟨Z88,(R Z4592 u102 102),Z88,Z88⟩,⟨(R (R Z1147 u70 70) u94 94),(R Z5422 u87 87),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z2080,(R (R (R Z7059 u16 16) u80 80) u94 94),Z2080,Z2080⟩,⟨(R u109 Z3150 109),(R Z7785 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z389,(R (R Z4841 u8 8) u102 102),Z389,Z389⟩,⟨Z1371,(R Z5664 u102 102),Z1371,Z1371⟩,⟨(R u109 Z2324 109),(R (R Z7337 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3546⟩,⟨⟨(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),Z4992,(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94)⟩,⟨Z1580,(R Z6716 u70 70),Z1580,Z1580⟩,⟨(R u113 Z2614 113),(R Z7433 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3827⟩,⟨⟨Z1006,Z5259,Z1006,Z1006⟩,⟨Z1838,(R (R Z6892 u70 70) u94 94),Z1838,Z1838⟩,⟨Z2841,(R Z7617 u64 64),Z2841,Z2841⟩,Z4208⟩⟩,⟨⟨⟨Z172,(R Z4700 u124 124),Z172,Z172⟩,⟨Z1206,(R Z5461 u124 124),Z1206,Z1206⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7138 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z3314 u126 126) u127 127),Z7819,(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4872 u8 8),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1418,(R Z5702 u124 124),Z1418,Z1418⟩,⟨Z2482,(R (R (R Z7362 u16 16) u80 80) u94 94),Z2482,Z2482⟩,Z3635⟩,⟨⟨Z830,Z5017,Z830,Z830⟩,⟨Z1610,(R (R (R Z6778 u16 16) u64 64) u80 80),Z1610,Z1610⟩,⟨(R Z2678 u124 124),Z7465,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3874⟩,⟨⟨Z1033,Z5294,Z1033,Z1033⟩,⟨Z1882,(R Z6936 u70 70),Z1882,Z1882⟩,⟨Z2870,(R (R Z7659 u64 64) u94 94),Z2870,Z2870⟩,Z4296⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4388 u87 87),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1097,Z5352,Z1097,Z1097⟩,⟨(R Z1964 u46 46),(R Z6979 u70 70),(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨(R (R Z2916 u41 41) u61 61),(R Z7701 u94 94),(R (R Z2916 u41 41) u61 61),(R (R Z2916 u41 41) u61 61)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4775 u8 8),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1249 u87 87),(R Z5503 u124 124),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u107 Z2238 107),(R (R (R Z7298 u16 16) u80 80) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3388⟩,⟨⟨Z585,Z4933,Z585,Z585⟩,⟨Z1467,(R Z5758 u124 124),Z1467,Z1467⟩,⟨(R u113 Z2520 113),(R (R Z7386 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3715⟩,⟨⟨Z932,Z5199,Z932,Z932⟩,⟨(R (R Z1674 u80 80) u94 94),Z6823,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u62 Z2754 62),Z7526,(R u62 Z2754 62),(R u62 Z2754 62)⟩,(R Z4004 u8 8)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4528,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1113,(R Z5387 u124 124),Z1113,Z1113⟩,⟨Z2048,(R Z7023 u70 70),Z2048,Z2048⟩,⟨(R u63 (R u43 Z3011 43) 63),(R Z7769 u94 94),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨Z331,(R Z4803 u8 8),Z331,Z331⟩,⟨(R u90 Z1347 90),(R (R Z5559 u87 87) u102 102),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2277 107),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3489⟩,⟨⟨(R u45 Z631 45),(R Z4958 u102 102),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u62 Z1523 62),(R Z5808 u124 124),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u113 Z2554 113),(R Z7410 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3765⟩,⟨⟨Z994,(R Z5225 u87 87),Z994,Z994⟩,⟨(R Z1781 u106 106),Z6865,(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨(R u63 Z2802 63),Z7574,(R u63 Z2802 63),(R u63 Z2802 63)⟩,(R Z4068 u87 87)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4608,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1154,(R Z5427 u87 87),Z1154,Z1154⟩,⟨Z2084,(R (R Z7065 u16 16) u80 80),Z2084,Z2084⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R Z7789 u94 94),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z402 u70 70),(R Z4849 u8 8),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1388,(R Z5669 u124 124),Z1388,Z1388⟩,⟨(R u109 Z2328 109),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3572⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z4998,(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1584,(R (R Z6730 u64 64) u70 70),Z1584,Z1584⟩,⟨Z2634,Z7446,Z2634,Z2634⟩,Z3833⟩,⟨⟨Z1016,Z5268,Z1016,Z1016⟩,⟨Z1850,(R (R (R Z6918 u16 16) u70 70) u80 80),Z1850,Z1850⟩,⟨Z2847,(R Z7629 u64 64),Z2847,Z2847⟩,(R Z4224 u102 102)⟩⟩,⟨⟨⟨Z178,(R Z4736 u8 8),Z178,Z178⟩,⟨Z1219,Z5468,Z1219,Z1219⟩,⟨(R (R u42 (R Z2178 u41 41) 42) u46 46),Z7149,(R (R u42 (R Z2178 u41 41) 42) u46 46),(R (R u42 (R Z2178 u41 41) 42) u46 46)⟩,⟨Z3323,(R Z7832 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z4879 u8 8) u102 102),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1422,(R Z5714 u124 124),Z1422,Z1422⟩,⟨(R Z2486 u80 80),(R (R (R Z7366 u16 16) u80 80) u94 94),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3652⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5024,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z6784 u94 94),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u49 Z2687 49),Z7470,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3879⟩,⟨⟨Z1037,(R Z5307 u124 124),Z1037,Z1037⟩,⟨Z1887,(R Z6941 u70 70),Z1887,Z1887⟩,⟨Z2875,Z7668,Z2875,Z2875⟩,Z4326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4404 u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1101,(R Z5360 u124 124),Z1101,Z1101⟩,⟨Z2006,(R (R Z7000 u64 64) u70 70),Z2006,Z2006⟩,⟨Z2946,(R Z7722 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z244 u70 70),(R (R Z4781 u8 8) u124 124),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1267,(R Z5528 u87 87),Z1267,Z1267⟩,⟨Z2242,(R (R Z7302 u16 16) u80 80),Z2242,Z2242⟩,Z3417⟩,⟨⟨Z589,Z4940,Z589,Z589⟩,⟨Z1472,(R (R Z5765 u102 102) u124 124),Z1472,Z1472⟩,⟨(R u49 Z2525 49),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3722⟩,⟨⟨Z959,(R Z5205 u124 124),Z959,Z959⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6843,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2781 u102 102) u126 126),(R Z7533 u94 94),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩,(R Z4016 u8 8)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4553,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1122,(R (R Z5394 u102 102) u124 124),Z1122,Z1122⟩,⟨Z2052,(R Z7031 u70 70),Z2052,Z2052⟩,⟨(R u107 Z3045 107),(R Z7776 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z344,(R Z4808 u8 8),Z344,Z344⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R Z5569 u87 87) u124 124),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u109 Z2313 109),(R (R Z7327 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3501⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4967 u87 87),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1572,(R Z5828 u102 102),Z1572,Z1572⟩,⟨(R u113 Z2558 113),Z7419,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3795⟩,⟨⟨Z998,Z5247,Z998,Z998⟩,⟨(R u43 Z1792 43),Z6875,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2819,Z7593,Z2819,Z2819⟩,Z4101⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4632 u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1160,Z5445,Z1160,Z1160⟩,⟨Z2094,Z7079,Z2094,Z2094⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R Z7795 u64 64) u94 94),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4860 u8 8) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1395,(R Z5677 u124 124),Z1395,Z1395⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3601⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z5004 u102 102),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u63 Z1588 63),(R (R Z6765 u16 16) u80 80),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨Z2647,(R Z7453 u94 94),Z2647,Z2647⟩,Z3859⟩,⟨⟨Z1022,Z5273,Z1022,Z1022⟩,⟨Z1859,(R (R (R Z6926 u16 16) u70 70) u80 80),Z1859,Z1859⟩,⟨Z2856,(R Z7643 u94 94),Z2856,Z2856⟩,Z4240⟩⟩,⟨⟨⟨Z186,(R Z4741 u8 8),Z186,Z186⟩,⟨(R Z1227 u8 8),Z5474,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u43 Z2222 43),(R Z7166 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3337,Z7837,Z3337,Z3337⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4886 u8 8) u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1432,(R Z5722 u124 124),Z1432,Z1432⟩,⟨(R u113 Z2507 113),(R (R Z7371 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3671⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5032 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1627,Z6790,Z1627,Z1627⟩,⟨(R u113 Z2714 113),Z7479,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3883⟩,⟨⟨Z1050,Z5318,Z1050,Z1050⟩,⟨(R u45 Z1892 45),(R (R Z6950 u70 70) u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2879,Z7674,Z2879,Z2879⟩,(R Z4340 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4484 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1105,Z5368,Z1105,Z1105⟩,⟨(R Z2020 u47 47),(R (R Z7004 u70 70) u94 94),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u42 Z2960 42),(R Z7737 u94 94),(R u42 Z2960 42),(R u42 Z2960 42)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R Z4790 u8 8),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R u90 Z1281 90),(R (R Z5539 u87 87) u124 124),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u43 (R u42 Z2246 42) 43),(R (R Z7307 u16 16) u80 80),(R u43 (R u42 Z2246 42) 43),(R u43 (R u42 Z2246 42) 43)⟩,Z3437⟩,⟨⟨Z605,Z4947,Z605,Z605⟩,⟨Z1503,(R Z5783 u124 124),Z1503,Z1503⟩,⟨(R u49 Z2530 49),(R (R Z7395 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3756⟩,⟨⟨(R Z985 u87 87),Z5213,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6851 u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2785 u102 102) u126 126),Z7543,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩,(R (R Z4037 u8 8) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4564,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1142 u70 70) u94 94),(R Z5412 u124 124),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z2060,(R (R Z7036 u64 64) u70 70),Z2060,Z2060⟩,⟨(R Z3074 u64 64),(R Z7780 u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z351 u87 87),(R (R (R Z4818 u8 8) u87 87) u102 102),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1360,Z5653,Z1360,Z1360⟩,⟨(R u109 Z2317 109),(R (R Z7333 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3519⟩,⟨⟨(R u109 Z659 109),(R Z4974 u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u63 Z1576 63),(R Z5844 u124 124),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u49 Z2587 49),Z7426,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3817⟩,⟨⟨Z1002,Z5253,Z1002,Z1002⟩,⟨(R u107 Z1818 107),(R Z6882 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R (R Z2837 u87 87) u127 127),(R Z7602 u94 94),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩,Z4108⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4660,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1167,Z5455,Z1167,Z1167⟩,⟨(R Z2099 u102 102),Z7114,(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z3310,Z7803,Z3310,Z3310⟩⟩,⟨⟨Z459,(R (R Z4865 u8 8) u124 124),Z459,Z459⟩,⟨Z1409,Z5688,Z1409,Z1409⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R Z7356 u16 16) u80 80),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,Z3615⟩,⟨⟨(R Z772 u80 80),(R Z5009 u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u63 Z1592 63),(R (R Z6773 u16 16) u80 80),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨Z2673,(R Z7457 u94 94),Z2673,Z2673⟩,Z3863⟩,⟨⟨Z1028,Z5281,Z1028,Z1028⟩,⟨Z1874,(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),Z1874,Z1874⟩,⟨(R Z2864 u64 64),(R Z7653 u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩,(R Z4258 u87 87)⟩⟩,⟨⟨⟨Z190,(R Z4747 u8 8),Z190,Z190⟩,⟨Z1241,(R Z5481 u102 102),Z1241,Z1241⟩,⟨(R u107 Z2226 107),(R Z7172 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3353,Z7843,Z3353,Z3353⟩⟩,⟨⟨(R u107 Z554 107),Z4921,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u90 Z1442 90),(R Z5735 u124 124),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u113 Z2511 113),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3684⟩,⟨⟨(R Z907 u26 26),Z5047,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z6797 u94 94),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2726 113),(R Z7487 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R Z3918 u87 87)⟩,⟨⟨Z1077,(R Z5324 u124 124),Z1077,Z1077⟩,⟨(R u109 Z1931 109),(R Z6963 u70 70),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2884,Z7678,Z2884,Z2884⟩,(R Z4357 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4378 u87 87),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1094 u87 87),(R Z5333 u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1956,(R (R Z6973 u70 70) u94 94),Z1956,Z1956⟩,⟨Z2891,(R Z7684 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u1 Z195 1),(R Z4772 u8 8),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1246,Z5490,Z1246,Z1246⟩,⟨(R u107 Z2233 107),(R (R Z7293 u16 16) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3375,(R Z7851 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z567,Z4927,Z567,Z567⟩,⟨(R u90 Z1453 90),Z5754,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u113 Z2517 113),(R (R Z7383 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3710⟩,⟨⟨(R u90 Z924 90),Z5196,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1660,Z6819,Z1660,Z1660⟩,⟨(R u62 Z2748 62),(R Z7511 u64 64),(R u62 Z2748 62),(R u62 Z2748 62)⟩,(R Z3988 u8 8)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4504 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1110,Z5377,Z1110,Z1110⟩,⟨Z2044,(R Z7013 u70 70),Z2044,Z2044⟩,⟨(R u63 (R u43 Z3005 43) 63),Z7745,(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4799 u8 8) u87 87),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u90 Z1336 90),(R (R Z5548 u87 87) u124 124),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u43 Z2252 43),(R (R Z7314 u16 16) u80 80),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3465⟩,⟨⟨(R Z616 u80 80),Z4955,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1516 u94 94),Z5798,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u113 Z2551 113),(R Z7402 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3762⟩,⟨⟨Z991,(R Z5219 u124 124),Z991,Z991⟩,⟨Z1754,Z6860,Z1754,Z1754⟩,⟨(R u63 Z2796 63),(R Z7563 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩,Z4062⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4596,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1149,(R (R Z5423 u87 87) u102 102),Z1149,Z1149⟩,⟨Z2081,(R (R Z7061 u16 16) u80 80),Z2081,Z2081⟩,⟨(R u109 Z3151 109),(R (R Z7786 u64 64) u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z398,(R Z4844 u8 8),Z398,Z398⟩,⟨Z1383,Z5665,Z1383,Z1383⟩,⟨(R u109 Z2325 109),(R (R Z7338 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3547⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R Z4994 u102 102),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R u63 Z1581 63),(R (R Z6722 u70 70) u94 94),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u113 Z2616 113),(R Z7435 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3829⟩,⟨⟨Z1007,(R Z5260 u102 102),Z1007,Z1007⟩,⟨Z1841,(R Z6897 u70 70),Z1841,Z1841⟩,⟨Z2843,(R Z7622 u64 64),Z2843,Z2843⟩,Z4212⟩⟩,⟨⟨⟨Z173,(R Z4712 u124 124),Z173,Z173⟩,⟨Z1208,Z5464,Z1208,Z1208⟩,⟨(R u42 Z2175 42),(R Z7140 u94 94),(R u42 Z2175 42),(R u42 Z2175 42)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7822 u64 64),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z4873 u8 8) u124 124),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1419,Z5708,Z1419,Z1419⟩,⟨(R Z2483 u80 80),(R (R (R Z7363 u16 16) u80 80) u94 94),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3639⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5018 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1620 u87 87) u127 127),Z6779,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R Z2679 u124 124),(R Z7467 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3875⟩,⟨⟨Z1034,(R Z5295 u124 124),Z1034,Z1034⟩,⟨Z1884,(R (R Z6937 u70 70) u94 94),Z1884,Z1884⟩,⟨Z2871,Z7663,Z2871,Z2871⟩,(R Z4304 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4390 u87 87) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1098,Z5353,Z1098,Z1098⟩,⟨(R Z1967 u46 46),(R (R Z6981 u64 64) u70 70),(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨(R u113 Z2921 113),(R (R Z7704 u64 64) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4776 u8 8) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1251 u87 87),(R Z5521 u87 87),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u107 Z2239 107),(R (R Z7299 u16 16) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3390⟩,⟨⟨(R Z586 u16 16),(R Z4934 u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1468,(R Z5761 u102 102),Z1468,Z1468⟩,⟨(R u113 Z2521 113),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3716⟩,⟨⟨Z941,Z5201,Z941,Z941⟩,⟨(R (R Z1675 u80 80) u94 94),Z6824,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨Z2757,(R Z7530 u64 64),Z2757,Z2757⟩,(R Z4008 u8 8)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4536,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1114,(R Z5390 u102 102),Z1114,Z1114⟩,⟨Z2049,(R (R Z7026 u64 64) u70 70),Z2049,Z2049⟩,⟨(R u63 (R u43 Z3016 43) 63),(R Z7772 u94 94),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨Z333,(R Z4804 u8 8),Z333,Z333⟩,⟨(R u90 Z1348 90),(R (R Z5561 u87 87) u102 102),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z7320 u16 16) u80 80),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3491⟩,⟨⟨(R u45 Z633 45),Z4959,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u62 Z1528 62),(R Z5811 u124 124),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u113 Z2555 113),Z7411,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3769⟩,⟨⟨Z995,(R (R Z5227 u87 87) u102 102),Z995,Z995⟩,⟨(R (R Z1782 u102 102) u106 106),(R Z6868 u64 64),(R (R Z1782 u102 102) u106 106),(R (R Z1782 u102 102) u106 106)⟩,⟨(R u63 Z2807 63),(R Z7577 u64 64),(R u63 Z2807 63),(R u63 Z2807 63)⟩,Z4076⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4610 u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1155,(R (R Z5428 u87 87) u124 124),Z1155,Z1155⟩,⟨Z2085,(R (R (R Z7067 u16 16) u64 64) u80 80),Z2085,Z2085⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R Z7790 u64 64) u94 94),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R (R Z4851 u8 8) u102 102),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨Z1391,Z5673,Z1391,Z1391⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7345 u16 16) u80 80),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3575⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R Z4999 u124 124),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94)⟩,⟨(R u63 Z1585 63),Z6736,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨Z2642,Z7448,Z2642,Z2642⟩,Z3835⟩,⟨⟨Z1018,(R Z5269 u102 102),Z1018,Z1018⟩,⟨Z1853,(R (R (R Z6919 u16 16) u70 70) u80 80),Z1853,Z1853⟩,⟨Z2850,(R Z7632 u64 64),Z2850,Z2850⟩,Z4228⟩⟩,⟨⟨⟨Z179,(R (R Z4737 u8 8) u87 87),Z179,Z179⟩,⟨(R Z1222 u8 8),Z5469,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u43 Z2212 43),Z7154,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3324,Z7833,Z3324,Z3324⟩⟩,⟨⟨Z512,(R (R (R Z4880 u8 8) u102 102) u124 124),Z512,Z512⟩,⟨Z1423,Z5718,Z1423,Z1423⟩,⟨(R u49 Z2495 49),(R (R (R Z7367 u16 16) u80 80) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3653⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5025,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1624 u87 87) u127 127),Z6785,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u49 Z2688 49),Z7471,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3880⟩,⟨⟨Z1038,Z5315,Z1038,Z1038⟩,⟨Z1888,(R Z6942 u70 70),Z1888,Z1888⟩,⟨Z2876,Z7669,Z2876,Z2876⟩,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4408 u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1102,Z5363,Z1102,Z1102⟩,⟨Z2012,(R (R Z7001 u70 70) u94 94),Z2012,Z2012⟩,⟨(R u62 (R u42 Z2952 42) 62),(R Z7729 u64 64),(R u62 (R u42 Z2952 42) 62),(R u62 (R u42 Z2952 42) 62)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z4784 u8 8),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R Z1275 u26 26),(R (R Z5529 u87 87) u124 124),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u43 (R u42 Z2243 42) 43),(R (R Z7303 u16 16) u80 80),(R u43 (R u42 Z2243 42) 43),(R u43 (R u42 Z2243 42) 43)⟩,Z3432⟩,⟨⟨(R Z590 u16 16),Z4941,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1477,(R Z5771 u124 124),Z1477,Z1477⟩,⟨(R u49 Z2526 49),(R (R Z7392 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3733⟩,⟨⟨Z970,(R Z5208 u87 87),Z970,Z970⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6847 u64 64),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2782 u126 126),(R Z7534 u94 94),(R Z2782 u126 126),(R Z2782 u126 126)⟩,(R (R Z4020 u8 8) u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4555,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1125,(R Z5400 u124 124),Z1125,Z1125⟩,⟨Z2054,(R Z7032 u70 70),Z2054,Z2054⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7777 u94 94),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4810 u8 8) u124 124),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5577 u87 87),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u109 Z2314 109),(R (R Z7328 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3505⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4968 u87 87),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1573,(R (R Z5829 u102 102) u124 124),Z1573,Z1573⟩,⟨Z2574,(R Z7422 u64 64),Z2574,Z2574⟩,Z3799⟩,⟨⟨Z999,Z5248,Z999,Z999⟩,⟨(R u43 Z1801 43),(R Z6877 u64 64),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R Z2834 u127 127),(R Z7597 u94 94),(R Z2834 u127 127),(R Z2834 u127 127)⟩,Z4103⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4636 u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1161,(R Z5446 u102 102),Z1161,Z1161⟩,⟨Z2095,(R Z7086 u94 94),Z2095,Z2095⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R Z7796 u64 64) u94 94),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4861 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1397,(R Z5682 u102 102),Z1397,Z1397⟩,⟨Z2435,(R (R (R Z7353 u16 16) u80 80) u94 94),Z2435,Z2435⟩,Z3604⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z5005,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1589,(R (R Z6766 u16 16) u80 80),Z1589,Z1589⟩,⟨Z2648,(R Z7454 u94 94),Z2648,Z2648⟩,Z3860⟩,⟨⟨Z1023,(R Z5274 u124 124),Z1023,Z1023⟩,⟨Z1862,(R (R (R Z6927 u16 16) u70 70) u80 80),Z1862,Z1862⟩,⟨Z2859,Z7647,Z2859,Z2859⟩,(R Z4244 u124 124)⟩⟩,⟨⟨⟨Z187,(R Z4742 u8 8),Z187,Z187⟩,⟨Z1238,Z5476,Z1238,Z1238⟩,⟨(R u43 Z2223 43),Z7167,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3339,(R Z7839 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u107 Z545 107),(R Z4894 u8 8),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1433,(R Z5727 u102 102),Z1433,Z1433⟩,⟨(R u113 Z2508 113),(R (R Z7373 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3672⟩,⟨⟨Z883,(R (R Z5033 u102 102) u124 124),Z883,Z883⟩,⟨Z1630,(R Z6792 u64 64),Z1630,Z1630⟩,⟨(R u113 Z2719 113),(R Z7482 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3884⟩,⟨⟨Z1051,(R Z5319 u102 102),Z1051,Z1051⟩,⟨(R u45 Z1898 45),(R Z6955 u70 70),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2880,Z7675,Z2880,Z2880⟩,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4488,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1106,Z5369,Z1106,Z1106⟩,⟨(R Z2021 u47 47),(R (R Z7005 u70 70) u94 94),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u62 (R u42 Z2963 42) 62),(R Z7738 u94 94),(R u62 (R u42 Z2963 42) 62),(R u62 (R u42 Z2963 42) 62)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R (R Z4791 u8 8) u102 102),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R u90 Z1283 90),(R (R Z5543 u87 87) u102 102),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 Z2247 43),(R (R Z7308 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3439⟩,⟨⟨(R Z612 u80 80),Z4948,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1507,(R Z5789 u102 102),Z1507,Z1507⟩,⟨(R u49 Z2531 49),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3758⟩,⟨⟨Z986,(R Z5214 u102 102),Z986,Z986⟩,⟨Z1731,(R Z6853 u94 94),Z1731,Z1731⟩,⟨(R (R Z2786 u102 102) u126 126),Z7548,(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩,(R (R Z4038 u8 8) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4572,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1143 u94 94),(R Z5419 u87 87),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2061,(R (R Z7053 u16 16) u80 80),Z2061,Z2061⟩,⟨(R Z3075 u64 64),(R (R Z7781 u64 64) u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z352 u87 87),(R (R (R Z4823 u8 8) u87 87) u124 124),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1361,(R Z5655 u102 102),Z1361,Z1361⟩,⟨(R u109 Z2320 109),(R (R (R Z7334 u16 16) u80 80) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3524⟩,⟨⟨(R u109 Z660 109),(R Z4975 u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1577,(R Z5847 u124 124),Z1577,Z1577⟩,⟨(R u49 Z2588 49),Z7428,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3818⟩,⟨⟨Z1003,Z5254,Z1003,Z1003⟩,⟨(R u107 Z1827 107),(R Z6883 u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R (R Z2838 u87 87) u127 127),(R (R Z7604 u64 64) u94 94),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩,(R Z4112 u124 124)⟩⟩,⟨⟨⟨Z141,(R Z4664 u124 124),Z141,Z141⟩,⟨Z1201,(R Z5456 u102 102),Z1201,Z1201⟩,⟨(R Z2101 u102 102),(R Z7117 u64 64),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),Z7809,(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u42 Z463 42),(R (R Z4868 u8 8) u102 102),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1410,Z5689,Z1410,Z1410⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R Z7358 u16 16) u80 80),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,Z3618⟩,⟨⟨(R Z773 u80 80),Z5012,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1599,(R (R Z6775 u16 16) u80 80),Z1599,Z1599⟩,⟨(R Z2675 u124 124),(R (R Z7460 u64 64) u94 94),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3866⟩,⟨⟨Z1029,(R Z5282 u124 124),Z1029,Z1029⟩,⟨Z1875,(R Z6932 u70 70),Z1875,Z1875⟩,⟨(R Z2866 u64 64),(R Z7654 u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩,(R Z4260 u87 87)⟩⟩,⟨⟨⟨Z191,(R (R Z4748 u8 8) u124 124),Z191,Z191⟩,⟨Z1242,(R Z5483 u102 102),Z1242,Z1242⟩,⟨(R u107 Z2227 107),(R (R Z7180 u16 16) u80 80),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3357,(R Z7845 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u107 Z556 107),Z4922,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1444,Z5743,Z1444,Z1444⟩,⟨(R u113 Z2512 113),(R (R Z7377 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3686⟩,⟨⟨(R Z908 u26 26),(R Z5048 u124 124),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R (R Z1649 u16 16) u64 64),Z6801,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2734,(R Z7488 u64 64),Z2734,Z2734⟩,(R Z3919 u87 87)⟩,⟨⟨(R Z1089 u87 87),(R Z5328 u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1944,(R Z6965 u70 70),Z1944,Z1944⟩,⟨Z2885,Z7679,Z2885,Z2885⟩,(R Z4358 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4380 u87 87),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1095,(R Z5335 u87 87),Z1095,Z1095⟩,⟨Z1959,(R Z6976 u70 70),Z1959,Z1959⟩,⟨(R u49 Z2895 49),(R Z7686 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4773 u8 8),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1247,(R Z5491 u124 124),Z1247,Z1247⟩,⟨(R u107 Z2234 107),(R (R Z7294 u16 16) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3378,(R Z7852 u64 64),Z3378,Z3378⟩⟩,⟨⟨Z573,(R Z4929 u102 102),Z573,Z573⟩,⟨(R Z1464 u124 124),Z5756,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u113 Z2518 113),(R (R Z7384 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3712⟩,⟨⟨(R u90 Z926 90),Z5197,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1669,(R Z6820 u94 94),Z1669,Z1669⟩,⟨(R u62 Z2749 62),Z7514,(R u62 Z2749 62),(R u62 Z2749 62)⟩,(R Z3992 u8 8)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4520,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1111,Z5378,Z1111,Z1111⟩,⟨Z2046,(R Z7018 u70 70),Z2046,Z2046⟩,⟨(R u43 Z3007 43),(R Z7747 u64 64),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z328,(R Z4801 u8 8),Z328,Z328⟩,⟨(R u90 Z1341 90),(R Z5552 u87 87),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2273 107),(R (R Z7316 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3467⟩,⟨⟨(R Z617 u80 80),Z4956,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1517 u94 94),(R Z5799 u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2552 113),Z7406,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3763⟩,⟨⟨Z992,(R Z5223 u87 87),Z992,Z992⟩,⟨(R (R Z1779 u102 102) u106 106),(R Z6862 u64 64),(R (R Z1779 u102 102) u106 106),(R (R Z1779 u102 102) u106 106)⟩,⟨Z2797,(R Z7569 u94 94),Z2797,Z2797⟩,Z4064⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4602,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1151,(R Z5424 u87 87),Z1151,Z1151⟩,⟨Z2082,(R (R Z7062 u16 16) u80 80),Z2082,Z2082⟩,⟨(R (R Z3153 u126 126) u127 127),(R Z7787 u94 94),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R Z4845 u8 8),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨Z1384,Z5667,Z1384,Z1384⟩,⟨(R u109 Z2326 109),(R (R Z7339 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3553⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4995,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R u63 Z1582 63),(R Z6724 u70 70),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u113 Z2617 113),(R Z7443 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3830⟩,⟨⟨Z1008,Z5263,Z1008,Z1008⟩,⟨Z1843,(R (R Z6900 u64 64) u70 70),Z1843,Z1843⟩,⟨Z2844,Z7623,Z2844,Z2844⟩,Z4216⟩⟩,⟨⟨⟨Z174,(R Z4734 u8 8),Z174,Z174⟩,⟨Z1210,(R Z5465 u102 102),Z1210,Z1210⟩,⟨(R (R u42 (R Z2176 u41 41) 42) u46 46),(R Z7141 u94 94),(R (R u42 (R Z2176 u41 41) 42) u46 46),(R (R u42 (R Z2176 u41 41) 42) u46 46)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7823,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4876 u8 8) u102 102),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1420,(R Z5709 u102 102),Z1420,Z1420⟩,⟨(R Z2484 u80 80),(R (R (R Z7364 u16 16) u80 80) u94 94),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3641⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5021 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1621 u127 127),Z6781,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R Z2680 u124 124),Z7468,(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3876⟩,⟨⟨Z1035,Z5303,Z1035,Z1035⟩,⟨Z1885,(R Z6938 u70 70),Z1885,Z1885⟩,⟨Z2873,(R Z7666 u64 64),Z2873,Z2873⟩,(R Z4314 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4392 u87 87) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1099,(R Z5355 u102 102),Z1099,Z1099⟩,⟨(R Z1969 u46 46),(R (R Z6992 u70 70) u94 94),(R Z1969 u46 46),(R Z1969 u46 46)⟩,⟨(R u113 Z2928 113),Z7708,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4779 u8 8),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1254,(R Z5522 u87 87),Z1254,Z1254⟩,⟨(R u107 Z2240 107),(R (R Z7300 u16 16) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3412⟩,⟨⟨(R Z587 u16 16),Z4937,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1469,(R Z5763 u102 102),Z1469,Z1469⟩,⟨Z2522,(R (R Z7388 u16 16) u80 80),Z2522,Z2522⟩,Z3719⟩,⟨⟨Z944,Z5203,Z944,Z944⟩,⟨(R (R Z1677 u80 80) u94 94),(R Z6828 u64 64),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨Z2764,(R Z7531 u94 94),Z2764,Z2764⟩,(R Z4010 u8 8)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4540,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1115,(R Z5392 u102 102),Z1115,Z1115⟩,⟨Z2050,(R Z7027 u70 70),Z2050,Z2050⟩,⟨(R u63 (R u43 Z3018 43) 63),(R Z7773 u94 94),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨Z335,(R (R Z4805 u8 8) u102 102),Z335,Z335⟩,⟨(R u90 Z1349 90),(R (R Z5562 u87 87) u102 102),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u45 Z2310 45),(R (R (R Z7323 u16 16) u80 80) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3495⟩,⟨⟨(R u45 Z634 45),Z4961,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u62 Z1534 62),(R Z5818 u102 102),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u113 Z2556 113),(R Z7414 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3771⟩,⟨⟨Z996,(R Z5230 u87 87),Z996,Z996⟩,⟨Z1784,(R Z6873 u64 64),Z1784,Z1784⟩,⟨Z2810,(R Z7579 u94 94),Z2810,Z2810⟩,(R Z4092 u102 102)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4612 u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1158,Z5443,Z1158,Z1158⟩,⟨Z2092,(R Z7073 u94 94),Z2092,Z2092⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R Z7792 u94 94),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4854 u8 8),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1393,Z5675,Z1393,Z1393⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7347 u16 16) u80 80),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3591⟩,⟨⟨Z724,Z5002,Z724,Z724⟩,⟨Z1586,(R Z6739 u94 94),Z1586,Z1586⟩,⟨Z2645,Z7449,Z2645,Z2645⟩,Z3854⟩,⟨⟨Z1019,Z5270,Z1019,Z1019⟩,⟨Z1856,(R (R (R Z6920 u16 16) u70 70) u80 80),Z1856,Z1856⟩,⟨Z2852,(R Z7634 u94 94),Z2852,Z2852⟩,Z4234⟩⟩,⟨⟨⟨Z184,(R Z4739 u8 8),Z184,Z184⟩,⟨Z1223,(R Z5470 u124 124),Z1223,Z1223⟩,⟨(R u43 Z2213 43),(R Z7157 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3325,Z7834,Z3325,Z3325⟩⟩,⟨⟨(R u43 Z519 43),(R Z4884 u8 8),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1430,Z5720,Z1430,Z1430⟩,⟨(R u49 Z2505 49),(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3654⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5026 u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1625,Z6788,Z1625,Z1625⟩,⟨(R u49 Z2694 49),Z7475,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3881⟩,⟨⟨Z1041,Z5316,Z1041,Z1041⟩,⟨Z1889,(R Z6943 u70 70),Z1889,Z1889⟩,⟨Z2877,(R Z7672 u64 64),Z2877,Z2877⟩,Z4330⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4410 u87 87) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1103,Z5364,Z1103,Z1103⟩,⟨(R Z2017 u47 47),(R (R Z7002 u70 70) u94 94),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u62 Z2957 62),(R Z7735 u94 94),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R Z4785 u8 8) u87 87),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R Z1276 u26 26),(R Z5532 u87 87),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u43 (R u42 Z2244 42) 43),(R (R Z7304 u16 16) u80 80),(R u43 (R u42 Z2244 42) 43),(R u43 (R u42 Z2244 42) 43)⟩,Z3433⟩,⟨⟨(R Z591 u16 16),Z4942,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1483,Z5779,Z1483,Z1483⟩,⟨(R u49 Z2528 49),(R (R Z7393 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3735⟩,⟨⟨(R Z983 u87 87),Z5210,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6849 u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2783 u102 102),(R Z7536 u94 94),(R Z2783 u102 102),(R Z2783 u102 102)⟩,(R Z4032 u8 8)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4556,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1128,Z5408,Z1128,Z1128⟩,⟨Z2055,(R (R Z7033 u64 64) u70 70),Z2055,Z2055⟩,⟨Z3067,(R Z7778 u94 94),Z3067,Z3067⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4814 u8 8) u87 87),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R Z5578 u87 87) u124 124),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u109 Z2315 109),(R (R Z7329 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3506⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4969 u87 87),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1574,(R (R Z5832 u102 102) u124 124),Z1574,Z1574⟩,⟨(R u49 Z2576 49),Z7424,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3800⟩,⟨⟨Z1000,Z5249,Z1000,Z1000⟩,⟨Z1807,Z6878,Z1807,Z1807⟩,⟨(R (R Z2835 u87 87) u127 127),(R Z7599 u94 94),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4640 u102 102) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1162,Z5449,Z1162,Z1162⟩,⟨(R Z2096 u102 102),(R Z7098 u94 94),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),Z7797,(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4863 u8 8),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1407,(R Z5683 u102 102),Z1407,Z1407⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R Z7354 u16 16) u80 80),(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩,Z3613⟩,⟨⟨(R Z750 u47 47),Z5007,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u63 Z1590 63),(R (R Z6767 u16 16) u80 80),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨Z2651,(R Z7455 u94 94),Z2651,Z2651⟩,Z3861⟩,⟨⟨Z1024,Z5278,Z1024,Z1024⟩,⟨Z1863,(R (R (R Z6928 u16 16) u70 70) u80 80),Z1863,Z1863⟩,⟨(R Z2861 u64 64),(R Z7651 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z4254⟩⟩,⟨⟨⟨Z188,(R (R Z4743 u8 8) u102 102),Z188,Z188⟩,⟨Z1239,Z5477,Z1239,Z1239⟩,⟨(R u43 Z2224 43),(R Z7169 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3351,(R Z7841 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4895 u8 8) u124 124),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u90 Z1440 90),(R Z5728 u102 102),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u113 Z2509 113),(R (R Z7374 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3675⟩,⟨⟨(R Z905 u26 26),Z5038,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1636,Z6794,Z1636,Z1636⟩,⟨(R u113 Z2720 113),Z7483,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3885⟩,⟨⟨Z1065,Z5322,Z1065,Z1065⟩,⟨(R u45 Z1899 45),(R Z6959 u70 70),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2881,Z7676,Z2881,Z2881⟩,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4496,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1107,(R Z5370 u124 124),Z1107,Z1107⟩,⟨(R Z2022 u47 47),(R (R Z7006 u70 70) u94 94),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z7740 u64 64) u94 94),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z300,(R Z4794 u8 8),Z300,Z300⟩,⟨(R u90 Z1284 90),(R Z5544 u87 87),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u43 Z2248 43),(R (R Z7310 u16 16) u80 80),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3460⟩,⟨⟨(R Z613 u80 80),(R Z4949 u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1513 u94 94),(R Z5791 u102 102),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u49 Z2532 49),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3759⟩,⟨⟨(R Z988 u87 87),Z5215,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u42 Z1742 42),(R (R Z6855 u64 64) u94 94),(R u42 Z1742 42),(R u42 Z1742 42)⟩,⟨Z2787,(R Z7556 u64 64),Z2787,Z2787⟩,(R (R Z4039 u8 8) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4576,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1145 u70 70) u94 94),(R Z5420 u87 87),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z2063,(R (R Z7054 u16 16) u80 80),Z2063,Z2063⟩,⟨(R Z3077 u64 64),(R Z7782 u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z385,(R Z4838 u8 8),Z385,Z385⟩,⟨Z1362,Z5658,Z1362,Z1362⟩,⟨(R u109 Z2321 109),(R (R Z7335 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3528⟩,⟨⟨(R u109 Z663 109),(R (R Z4976 u87 87) u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1578,(R Z5863 u124 124),Z1578,Z1578⟩,⟨(R u113 Z2602 113),Z7429,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3823⟩,⟨⟨Z1004,(R Z5255 u124 124),Z1004,Z1004⟩,⟨(R u107 Z1828 107),(R (R (R Z6885 u16 16) u70 70) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R (R Z2839 u87 87) u127 127),Z7608,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩,(R Z4200 u87 87)⟩⟩,⟨⟨⟨Z161,Z4694,Z161,Z161⟩,⟨Z1203,Z5457,Z1203,Z1203⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7128 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R Z7811 u64 64),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u42 Z474 42),(R Z4869 u8 8),(R u42 Z474 42),(R u42 Z474 42)⟩,⟨Z1411,Z5698,Z1411,Z1411⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z7360 u16 16) u80 80),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3619⟩,⟨⟨(R Z774 u80 80),(R Z5013 u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1601,(R (R Z6776 u16 16) u80 80),Z1601,Z1601⟩,⟨(R Z2676 u124 124),Z7463,(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3868⟩,⟨⟨Z1031,(R Z5288 u102 102),Z1031,Z1031⟩,⟨Z1876,(R Z6933 u70 70),Z1876,Z1876⟩,⟨Z2868,(R Z7655 u94 94),Z2868,Z2868⟩,Z4265⟩⟩,⟨⟨⟨Z192,(R Z4768 u8 8),Z192,Z192⟩,⟨Z1243,(R Z5484 u102 102),Z1243,Z1243⟩,⟨(R u107 Z2228 107),(R (R Z7182 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3359,(R Z7847 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u107 Z557 107),(R Z4923 u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1445,(R Z5744 u124 124),Z1445,Z1445⟩,⟨(R u113 Z2513 113),(R (R Z7379 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3688⟩,⟨⟨(R u90 Z920 90),(R Z5051 u124 124),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6802,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u62 Z2736 62),Z7493,(R u62 Z2736 62),(R u62 Z2736 62)⟩,Z3954⟩,⟨⟨(R Z1090 u87 87),(R Z5329 u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1949,(R Z6966 u70 70),Z1949,Z1949⟩,⟨Z2886,(R Z7681 u64 64),Z2886,Z2886⟩,(R Z4359 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4384 u87 87),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1096,(R (R Z5337 u87 87) u124 124),Z1096,Z1096⟩,⟨Z1962,(R Z6978 u70 70),Z1962,Z1962⟩,⟨(R u49 Z2902 49),(R Z7688 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4774 u8 8),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1248 u87 87),(R Z5500 u124 124),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u107 Z2237 107),(R (R Z7295 u16 16) u80 80),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3382⟩,⟨⟨Z579,Z4932,Z579,Z579⟩,⟨Z1466,Z5757,Z1466,Z1466⟩,⟨(R u113 Z2519 113),(R (R Z7385 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3713⟩,⟨⟨(R u90 Z927 90),Z5198,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R (R Z1672 u80 80) u94 94),Z6822,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u62 Z2751 62),(R Z7522 u94 94),(R u62 Z2751 62),(R u62 Z2751 62)⟩,(R (R Z3996 u8 8) u87 87)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4524 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1112,(R Z5379 u124 124),Z1112,Z1112⟩,⟨Z2047,(R (R Z7021 u64 64) u70 70),Z2047,Z2047⟩,⟨(R u43 Z3009 43),(R Z7765 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z330,(R Z4802 u8 8),Z330,Z330⟩,⟨(R u90 Z1343 90),(R (R Z5556 u87 87) u124 124),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2275 107),(R (R Z7317 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3488⟩,⟨⟨Z618,Z4957,Z618,Z618⟩,⟨Z1521,Z5807,Z1521,Z1521⟩,⟨(R u113 Z2553 113),Z7407,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3764⟩,⟨⟨Z993,(R Z5224 u87 87),Z993,Z993⟩,⟨(R Z1780 u102 102),Z6864,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u63 Z2801 63),Z7572,(R u63 Z2801 63),(R u63 Z2801 63)⟩,(R Z4066 u87 87)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4604,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1152,(R Z5426 u87 87),Z1152,Z1152⟩,⟨Z2083,(R (R Z7064 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u62 Z3176 62),(R Z7788 u94 94),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (R Z4846 u8 8) u124 124),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1385,Z5668,Z1385,Z1385⟩,⟨(R u109 Z2327 109),(R (R Z7340 u16 16) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3559⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),Z4997,(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94)⟩,⟨Z1583,(R Z6727 u70 70),Z1583,Z1583⟩,⟨Z2628,(R Z7444 u94 94),Z2628,Z2628⟩,Z3831⟩,⟨⟨Z1009,(R Z5265 u124 124),Z1009,Z1009⟩,⟨Z1849,(R (R (R Z6917 u16 16) u70 70) u80 80),Z1849,Z1849⟩,⟨Z2846,Z7628,Z2846,Z2846⟩,Z4220⟩⟩,⟨⟨⟨Z177,(R Z4735 u8 8),Z177,Z177⟩,⟨Z1216,Z5466,Z1216,Z1216⟩,⟨(R (R u42 (R Z2177 u41 41) 42) u46 46),(R Z7142 u94 94),(R (R u42 (R Z2177 u41 41) 42) u46 46),(R (R u42 (R Z2177 u41 41) 42) u46 46)⟩,⟨Z3322,(R Z7829 u64 64),Z3322,Z3322⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R Z4878 u8 8) u102 102),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1421,Z5712,Z1421,Z1421⟩,⟨(R Z2485 u80 80),(R (R (R Z7365 u16 16) u80 80) u94 94),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3649⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5022,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1622 u87 87) u127 127),Z6783,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u49 Z2682 49),Z7469,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3878⟩,⟨⟨Z1036,(R Z5304 u124 124),Z1036,Z1036⟩,⟨Z1886,(R Z6940 u70 70),Z1886,Z1886⟩,⟨Z2874,Z7667,Z2874,Z2874⟩,(R Z4316 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4396 u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1100,Z5358,Z1100,Z1100⟩,⟨Z2003,(R Z6997 u70 70),Z2003,Z2003⟩,⟨Z2942,Z7709,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z239 65),(R Z4780 u8 8),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1266,(R Z5527 u87 87),Z1266,Z1266⟩,⟨(R u107 Z2241 107),(R (R Z7301 u16 16) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3415⟩,⟨⟨(R Z588 u16 16),(R Z4938 u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1471,(R Z5764 u102 102),Z1471,Z1471⟩,⟨(R u49 Z2523 49),(R (R Z7389 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3721⟩,⟨⟨Z945,Z5204,Z945,Z945⟩,⟨Z1678,(R Z6839 u94 94),Z1678,Z1678⟩,⟨Z2773,(R Z7532 u94 94),Z2773,Z2773⟩,(R Z4012 u8 8)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4544 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1121,(R Z5393 u102 102),Z1121,Z1121⟩,⟨Z2051,(R (R Z7030 u64 64) u70 70),Z2051,Z2051⟩,⟨(R u107 Z3041 107),(R (R Z7775 u64 64) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z341,(R Z4806 u8 8),Z341,Z341⟩,⟨(R u90 Z1353 90),(R (R (R Z5563 u87 87) u102 102) u124 124),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R (R (R (R u45 (R Z2312 u41 41) 45) u46 46) u47 47) u61 61),(R (R Z7326 u16 16) u80 80),(R (R (R (R u45 (R Z2312 u41 41) 45) u46 46) u47 47) u61 61),(R (R (R (R u45 (R Z2312 u41 41) 45) u46 46) u47 47) u61 61)⟩,Z3498⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4963 u124 124),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z5819 u102 102),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u113 Z2557 113),Z7415,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3773⟩,⟨⟨Z997,(R (R Z5232 u87 87) u124 124),Z997,Z997⟩,⟨(R u43 Z1789 43),Z6874,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2816,Z7584,Z2816,Z2816⟩,Z4096⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4624 u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1159,Z5444,Z1159,Z1159⟩,⟨Z2093,Z7078,Z2093,Z2093⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R Z7793 u64 64) u94 94),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R (R Z4856 u8 8) u124 124),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1394,Z5676,Z1394,Z1394⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7349 u16 16) u80 80),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3598⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z5003,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u63 Z1587 63),(R Z6747 u64 64),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨Z2646,(R Z7452 u64 64),Z2646,Z2646⟩,Z3858⟩,⟨⟨Z1021,Z5272,Z1021,Z1021⟩,⟨Z1858,(R (R (R (R Z6923 u16 16) u70 70) u80 80) u94 94),Z1858,Z1858⟩,⟨Z2853,Z7637,Z2853,Z2853⟩,Z4236⟩⟩,⟨⟨⟨Z185,(R Z4740 u8 8),Z185,Z185⟩,⟨(R Z1224 u8 8),(R Z5473 u102 102),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u43 Z2214 43),Z7163,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3328,(R Z7836 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R u43 Z522 43),(R Z4885 u8 8),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1431,Z5721,Z1431,Z1431⟩,⟨(R u113 Z2506 113),(R (R Z7370 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3656⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5031 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1626,Z6789,Z1626,Z1626⟩,⟨(R u113 Z2708 113),Z7476,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3882⟩,⟨⟨Z1042,Z5317,Z1042,Z1042⟩,⟨Z1890,(R (R Z6945 u64 64) u70 70),Z1890,Z1890⟩,⟨Z2878,Z7673,Z2878,Z2878⟩,Z4332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4412 u87 87) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1104,(R Z5365 u102 102),Z1104,Z1104⟩,⟨(R Z2018 u47 47),(R (R Z7003 u70 70) u94 94),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u62 (R u42 Z2958 42) 62),(R Z7736 u94 94),(R u62 (R u42 Z2958 42) 62),(R u62 (R u42 Z2958 42) 62)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4787 u8 8),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1279 u26 26),(R Z5537 u87 87),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u43 (R u42 Z2245 42) 43),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u43 (R u42 Z2245 42) 43),(R u43 (R u42 Z2245 42) 43)⟩,Z3434⟩,⟨⟨Z593,(R Z4944 u102 102),Z593,Z593⟩,⟨(R Z1490 u61 61),(R Z5780 u124 124),(R Z1490 u61 61),(R Z1490 u61 61)⟩,⟨(R u49 Z2529 49),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3739⟩,⟨⟨(R Z984 u87 87),Z5211,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6850 u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2784 u102 102) u126 126),(R (R Z7538 u64 64) u94 94),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩,(R Z4036 u8 8)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4560 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1134,(R Z5409 u124 124),Z1134,Z1134⟩,⟨Z2057,(R (R Z7035 u64 64) u70 70),Z2057,Z2057⟩,⟨(R Z3073 u64 64),(R Z7779 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4816 u8 8) u87 87),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R Z5581 u87 87) u124 124),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u109 Z2316 109),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3517⟩,⟨⟨(R u109 Z657 109),(R (R Z4971 u87 87) u102 102),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1575,Z5843,Z1575,Z1575⟩,⟨(R u49 Z2579 49),(R Z7425 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3813⟩,⟨⟨Z1001,(R Z5250 u102 102),Z1001,Z1001⟩,⟨(R u107 Z1815 107),(R Z6880 u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2836 u87 87),(R Z7601 u94 94),(R Z2836 u87 87),(R Z2836 u87 87)⟩,Z4106⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4656,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1164,(R Z5451 u124 124),Z1164,Z1164⟩,⟨(R Z2097 u102 102),Z7111,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),Z7798,(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨Z455,(R Z4864 u8 8),Z455,Z455⟩,⟨Z1408,(R (R Z5684 u102 102) u124 124),Z1408,Z1408⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R Z7355 u16 16) u80 80),(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩,Z3614⟩,⟨⟨Z767,Z5008,Z767,Z767⟩,⟨(R u63 Z1591 63),(R (R (R Z6770 u16 16) u80 80) u94 94),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨Z2660,(R Z7456 u94 94),Z2660,Z2660⟩,Z3862⟩,⟨⟨Z1027,Z5280,Z1027,Z1027⟩,⟨Z1864,(R (R (R Z6929 u16 16) u70 70) u80 80),Z1864,Z1864⟩,⟨(R Z2862 u64 64),(R Z7652 u94 94),(R Z2862 u64 64),(R Z2862 u64 64)⟩,Z4256⟩⟩,⟨⟨⟨Z189,(R Z4746 u8 8),Z189,Z189⟩,⟨Z1240,(R Z5478 u124 124),Z1240,Z1240⟩,⟨(R (R u43 (R Z2225 u41 41) 43) u47 47),(R Z7171 u64 64),(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R u43 (R Z2225 u41 41) 43) u47 47)⟩,⟨Z3352,(R Z7842 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4898 u8 8) u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u90 Z1441 90),(R (R Z5729 u102 102) u124 124),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u113 Z2510 113),(R (R Z7375 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3680⟩,⟨⟨Z906,(R Z5039 u124 124),Z906,Z906⟩,⟨(R Z1647 u64 64),Z6796,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2725 113),(R Z7485 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3886⟩,⟨⟨Z1076,Z5323,Z1076,Z1076⟩,⟨(R u109 Z1930 109),(R (R Z6962 u70 70) u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2882,(R Z7677 u64 64),Z2882,Z2882⟩,Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4498,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,(R Z5374 u102 102),Z1108,Z1108⟩,⟨Z2032,(R (R (R Z7008 u64 64) u70 70) u94 94),Z2032,Z2032⟩,⟨Z2999,Z7742,Z2999,Z2999⟩⟩,⟨⟨Z317,(R Z4795 u8 8),Z317,Z317⟩,⟨Z1292,(R Z5546 u87 87),Z1292,Z1292⟩,⟨(R u43 Z2249 43),(R (R (R Z7311 u16 16) u80 80) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3462⟩,⟨⟨(R Z614 u80 80),(R Z4952 u87 87),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1514 u94 94),(R Z5792 u102 102),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u113 Z2549 113),Z7399,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3760⟩,⟨⟨Z989,Z5217,Z989,Z989⟩,⟨(R u42 Z1748 42),Z6856,(R u42 Z1748 42),(R u42 Z1748 42)⟩,⟨(R u63 Z2789 63),Z7557,(R u63 Z2789 63),(R u63 Z2789 63)⟩,(R (R Z4040 u8 8) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4580 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1146 u70 70) u94 94),(R Z5421 u87 87),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2066,(R (R Z7056 u16 16) u80 80),Z2066,Z2066⟩,⟨(R Z3078 u64 64),(R Z7783 u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z386,(R Z4839 u8 8),Z386,Z386⟩,⟨Z1365,Z5659,Z1365,Z1365⟩,⟨(R u109 Z2323 109),(R (R Z7336 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3545⟩,⟨⟨(R u109 Z664 109),Z4991,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u63 Z1579 63),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u113 Z2605 113),Z7430,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3825⟩,⟨⟨Z1005,Z5258,Z1005,Z1005⟩,⟨Z1837,(R Z6886 u70 70),Z1837,Z1837⟩,⟨Z2840,Z7609,Z2840,Z2840⟩,Z4206⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4696,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1205,Z5460,Z1205,Z1205⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7136 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R Z7814 u64 64),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4871 u8 8),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1413,(R Z5699 u124 124),Z1413,Z1413⟩,⟨Z2478,(R (R (R Z7361 u16 16) u64 64) u80 80),Z2478,Z2478⟩,Z3620⟩,⟨⟨(R Z775 u80 80),Z5016,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1604,(R (R Z6777 u16 16) u80 80),Z1604,Z1604⟩,⟨Z2677,Z7464,Z2677,Z2677⟩,Z3873⟩,⟨⟨Z1032,(R (R Z5289 u102 102) u124 124),Z1032,Z1032⟩,⟨Z1880,(R Z6934 u70 70),Z1880,Z1880⟩,⟨Z2869,(R Z7656 u94 94),Z2869,Z2869⟩,Z4268⟩⟩,⟨⟨⟨Z193,(R Z4769 u8 8),Z193,Z193⟩,⟨Z1244,(R (R Z5485 u102 102) u124 124),Z1244,Z1244⟩,⟨(R u107 Z2229 107),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3372,(R Z7848 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u107 Z558 107),Z4925,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u90 Z1450 90),(R Z5747 u124 124),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u113 Z2515 113),(R (R Z7381 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3707⟩,⟨⟨Z921,Z5193,Z921,Z921⟩,⟨Z1656,(R Z6805 u64 64),Z1656,Z1656⟩,⟨(R u62 Z2742 62),Z7502,(R u62 Z2742 62),(R u62 Z2742 62)⟩,(R Z3962 u124 124)⟩,⟨⟨(R Z1091 u87 87),(R Z5330 u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1950,(R Z6967 u70 70),Z1950,Z1950⟩,⟨Z2887,Z7682,Z2887,Z2887⟩,(R Z4360 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21606 ok21606)
