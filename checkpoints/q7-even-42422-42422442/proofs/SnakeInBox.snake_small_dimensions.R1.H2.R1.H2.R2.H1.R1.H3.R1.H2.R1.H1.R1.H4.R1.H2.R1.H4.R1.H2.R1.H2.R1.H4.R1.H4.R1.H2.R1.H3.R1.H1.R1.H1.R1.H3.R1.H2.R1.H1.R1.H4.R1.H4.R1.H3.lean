import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s31086 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304812884139) (lf 6715425577628246376478) (lf 130304812884139) (lf 130304812884139)) (node (lf 1663051) (lf 9372063005305799114848) (lf 1663051) (lf 1663051)) (lf 9150666052578913616040)) (node (node (lf 13624270987) (lf 3506553) (lf 13624270987) (lf 13624270987)) (node (lf 134702859493557) (lf 8264952085320225423400) (lf 134702859493557) (lf 134702859493557)) (node (lf 14027448521) (lf 846767998940528654) (lf 14027448521) (lf 14027448521)) (lf 1080995317913796814)) (node (node (lf 3691241495) (lf 1008900885470511148) (lf 3691241495) (lf 3691241495)) (node (lf 136902151184565) (lf 8855446056262632734764) (lf 136902151184565) (lf 136902151184565)) (node (lf 1007711) (lf 936849888300892216) (lf 1007711) (lf 1007711)) (lf 17114800375)) (node (node (lf 8412526040113757855906) (lf 918844288233209928) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115691421857) (lf 8855446061760190873654) (lf 106115691421857) (lf 106115691421857)) (node (lf 7315726437) (lf 8560145027595900534826) (lf 7315726437) (lf 7315726437)) (lf 140204310388927))) (node (node (node (lf 1409359877) (lf 3457353) (lf 1409359877) (lf 1409359877)) (node (lf 7449600015) (lf 9150404802561591132190) (lf 7449600015) (lf 7449600015)) (node (lf 100344827939109294114947084) (lf 11140751398) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 68727060930667)) (node (node (lf 43432789794823) (lf 3506559) (lf 43432789794823) (lf 43432789794823)) (node (lf 34638307680295) (lf 9371810772940340330536) (lf 34638307680295) (lf 34638307680295)) (node (lf 942163) (lf 936836693356052500) (lf 942163) (lf 942163)) (lf 16175194349)) (node (node (lf 1261056277933621256) (lf 1008905283517022260) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 106115557138605) (lf 9371765743541136310324) (lf 106115557138605) (lf 106115557138605)) (node (lf 1810525) (lf 13154648132) (lf 1810525) (lf 1810525)) (lf 13872496543862660726840)) (node (node (lf 1035927981061849222) (lf 1135019269370642508) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1613893) (lf 9371846814931498893376) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 1044938479991849016) (lf 15906676901) (lf 15906676901)) (lf 3293449))) (node (node (node (lf 13221798021) (lf 3318163) (lf 13221798021) (lf 13221798021)) (node (lf 3691405331) (lf 9298059819944828796958) (lf 3691405331) (lf 3691405331)) (node (lf 8707854109071898083468) (lf 765699906710355976) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139104127639725)) (node (node (lf 1319055) (lf 918821190502735902) (lf 1319055) (lf 1319055)) (node (lf 9076653869361651925158) (lf 7527082324569524437036) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 679959) (lf 828752502127525924) (lf 679959) (lf 679959)) (lf 68727329415221)) (node (node (lf 105014166282395) (lf 1008906378532118582) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823350956087) (lf 9150503893848021368884) (lf 69823350956087) (lf 69823350956087)) (node (lf 778271) (lf 101166076067876) (lf 778271) (lf 778271)) (lf 1007723)) (node (node (lf 12416524455) (lf 1144037459110920227) (lf 12416524455) (lf 12416524455)) (node (lf 6912794631) (lf 9150666030031676768320) (lf 6912794631) (lf 6912794631)) (node (lf 9076870068535266164902) (lf 15570796648) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490077))) (node (node (node (lf 4899020805) (lf 3178861) (lf 4899020805) (lf 4899020805)) (node (lf 64324987412501) (lf 9372062969021915398174) (lf 64324987412501) (lf 64324987412501)) (node (lf 44535523156041) (lf 129751499767816) (lf 44535523156041) (lf 44535523156041)) (lf 1957999)) (node (node (lf 10403094675) (lf 878300894658461736) (lf 10403094675) (lf 10403094675)) (node (lf 35737953542185) (lf 7600923344060025405484) (lf 35737953542185) (lf 35737953542185)) (node (lf 1108007568620961942) (lf 103365502828586) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 136905641205941)) (node (node (lf 319523) (lf 927848738507571264) (lf 319523) (lf 319523)) (node (lf 140200686117023) (lf 9372080995515052818484) (lf 140200686117023) (lf 140200686117023)) (node (lf 843877) (lf 1071960076548161574) (lf 843877) (lf 843877)) (lf 139104664527037)) (node (node (lf 876587) (lf 8264898036627138740254) (lf 876587) (lf 876587)) (node (lf 99135754527523827993837576) (lf 9150593979034708475980) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 136904835915945) (lf 3359023)))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 1335429) (lf 1335429)) (node (lf 15906218149) (lf 7600869293167915466782) (lf 15906218149) (lf 15906218149)) (node (lf 13758980235) (lf 9372081028500401651824) (lf 13758980235) (lf 13758980235)) (lf 7449960491)) (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 103915996881045) (lf 7084369471799921393704) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709085556937) (lf 7674674275065304383502) (lf 123709085556937) (lf 123709085556937)) (lf 1974385)) (node (node (lf 12282224791) (lf 1116999921515298860) (lf 12282224791) (lf 12282224791)) (node (lf 9150449853405433594024) (lf 9150666019036560490540) (lf 9150449853405433594024) (lf 9150449853405433594024)) (node (lf 12765696389844770111562) (lf 12349341752) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 16577880247)) (node (node (lf 1368103) (lf 1008916280780783688) (lf 1368103) (lf 1368103)) (node (lf 12953559225) (lf 9150666024534118629430) (lf 12953559225) (lf 12953559225)) (node (lf 7852630117) (lf 9002839868166017318962) (lf 7852630117) (lf 7852630117)) (lf 1148553160883421374))) (node (node (node (lf 2483134469) (lf 3359055) (lf 2483134469) (lf 2483134469)) (node (lf 1417385) (lf 7527136360068471586846) (lf 1417385) (lf 1417385)) (node (lf 130306155323589) (lf 129754989428819) (lf 130306155323589) (lf 130306155323589)) (lf 68727060930661)) (node (node (lf 13892706443) (lf 756691603313459230) (lf 13892706443) (lf 13892706443)) (node (lf 93696104703966975552176150) (lf 9371864816135868874792) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16443285653) (lf 90169885884436) (lf 16443285653) (lf 16443285653)) (lf 16175177937)) (node (node (lf 19059081228) (lf 1080971125033140276) (lf 19059081228) (lf 19059081228)) (node (lf 105565801316524) (lf 8265006135112823734324) (lf 105565801316524) (lf 105565801316524)) (node (lf 8389369933) (lf 13959954512) (lf 8389369933) (lf 8389369933)) (lf 1121531563521933528)) (node (node (lf 57727112241189) (lf 1144027568137027662) (lf 57727112241189) (lf 57727112241189)) (node (lf 11953940561512599404548) (lf 9150503900445091135552) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9003074085041038983332) (lf 8707800052675719594040) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3293453))) (node (node (node (lf 2617319431) (lf 3473761) (lf 2617319431) (lf 2617319431)) (node (lf 133602945179827) (lf 9150503881753393463326) (lf 133602945179827) (lf 133602945179827)) (node (lf 100948774286038799349235726) (lf 10738532360) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 139104396091565)) (node (node (lf 1155209) (lf 1008895937332641822) (lf 1155209) (lf 1155209)) (node (lf 9076653868811560468630) (lf 9297969755648862617644) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974871) (lf 1062939682751217700) (lf 974871) (lf 974871)) (lf 68727329300533)) (node (node (lf 105014031999119) (lf 1080963973643788342) (lf 105014031999119) (lf 105014031999119)) (node (lf 516151) (lf 9150512901047276126260) (lf 516151) (lf 516151)) (node (lf 1826975) (lf 12617809956) (lf 1826975) (lf 1826975)) (lf 17114816755)) (node (node (lf 12416524453) (lf 1117024662070427760) (lf 12416524453) (lf 12416524453)) (node (lf 15503843527) (lf 9372062987713613070400) (lf 15503843527) (lf 15503843527)) (node (lf 66527500754985) (lf 16376103028) (lf 66527500754985) (lf 66527500754985)) (lf 3440927))) (node (node (node (lf 13490004103) (lf 3375473) (lf 13490004103) (lf 13490004103)) (node (lf 64324987297813) (lf 7084324435803647606824) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843434569) (lf 103364831576076) (lf 62127843434569) (lf 62127843434569)) (lf 7584211023)) (node (node (lf 1220629) (lf 1008898681950724136) (lf 1220629) (lf 1220629)) (node (lf 8120639541) (lf 9298023798844391161900) (lf 8120639541) (lf 8120639541)) (node (lf 794713) (lf 1062942981286101034) (lf 794713) (lf 794713)) (lf 16980549813)) (node (node (lf 1368227) (lf 1008913531800387648) (lf 1368227) (lf 1368227)) (node (lf 1144019871287656606) (lf 8265006136212335362102) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1990885) (lf 114360350015526) (lf 1990885) (lf 1990885)) (lf 1139548161054572732)) (node (node (lf 1053936882281627786) (lf 9371702681051725103134) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128106595147973) (lf 9372026965513663807564) (lf 128106595147973) (lf 128106595147973)) (lf 136904835899593) (lf 3326259)))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 1335431) (lf 1335431)) (node (lf 8707709974640019669132) (lf 9297969747952281223198) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 12617777235) (lf 1679437) (lf 1679437)) (lf 15906726059)) (node (node (lf 5167489029) (lf 3473789) (lf 5167489029) (lf 5167489029)) (node (lf 9002857885867424759972) (lf 9371765736944066543656) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101206733) (lf 1071960074937548814) (lf 15101206733) (lf 15101206733)) (lf 62129722695761)) (node (node (lf 3825393685) (lf 878301994975412276) (lf 3825393685) (lf 3825393685)) (node (lf 1116998273120764072) (lf 9372080991117006307372) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1810587) (lf 129754989854828) (lf 1810587) (lf 1810587)) (lf 9372063017957968363702)) (node (node (lf 6912532487) (lf 1144024267454660680) (lf 6912532487) (lf 6912532487)) (node (lf 869299194305118368) (lf 9372062982216054931510) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7852564517) (lf 1071960077353467954) (lf 7852564517) (lf 7852564517)) (lf 3227907))) (node (node (node (lf 10000343173) (lf 3490127) (lf 10000343173) (lf 10000343173)) (node (lf 1974445) (lf 9150449838557864919070) (lf 1974445) (lf 1974445)) (node (lf 121509793800333) (lf 1062972120357503038) (lf 121509793800333) (lf 121509793800333)) (lf 68727060930605)) (node (node (lf 113810124955787) (lf 810737553727979550) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015777091751) (lf 9298167911833444024360) (lf 105015777091751) (lf 105015777091751)) (node (lf 134154915709076) (lf 101165002326036) (lf 134154915709076) (lf 134154915709076)) (lf 16846332147)) (node (node (lf 156136825323532) (lf 1144021519816441908) (lf 156136825323532) (lf 156136825323532)) (node (lf 1135012671898681516) (lf 9371810779537410097204) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15101305037) (lf 15839002732) (lf 15101305037) (lf 15101305037)) (lf 1121531562716496056)) (node (node (lf 57728185999397) (lf 1117015860944044067) (lf 57728185999397) (lf 57728185999397)) (node (lf 15369576645) (lf 8855365002464456196160) (lf 15369576645) (lf 15369576645)) (node (lf 16040927463) (lf 936856487249707076) (lf 16040927463) (lf 16040927463)) (lf 3408153))) (node (node (node (lf 13355786375) (lf 3162467) (lf 13355786375) (lf 13355786375)) (node (lf 1089970077883973778) (lf 8855446048566051340318) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 131405666967751) (lf 101164197019656) (lf 131405666967751) (lf 131405666967751)) (lf 130307497500845)) (node (node (lf 1319049) (lf 1116979577059827742) (lf 1319049) (lf 1319049)) (node (lf 3825655861) (lf 7527091331768779194412) (lf 3825655861) (lf 3825655861)) (node (lf 2023641) (lf 828753601639153702) (lf 2023641) (lf 2023641)) (lf 16712114419)) (node (node (lf 8191210140627843072142) (lf 1144021519950659638) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1040447) (lf 9150593965840568942644) (lf 1040447) (lf 1040447)) (node (lf 1585320401457348696) (lf 846774597621006374) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 14020088513050675347548)) (node (node (lf 128104447385737) (lf 1135043458626453624) (lf 128104447385737) (lf 128104447385737)) (node (lf 40136939708425) (lf 9150593976835685220424) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500509225) (lf 127557308317776) (lf 66527500509225) (lf 66527500509225)) (lf 3195173))) (node (node (node (lf 900812293645844612) (lf 3178869) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 101716973740197) (lf 8264916056523206393896) (lf 101716973740197) (lf 101716973740197)) (node (lf 62128917192781) (lf 846766899294666764) (lf 62128917192781) (lf 62128917192781)) (lf 132507192090831)) (node (node (lf 12147925139) (lf 819749701120606252) (lf 12147925139) (lf 12147925139)) (node (lf 8120639529) (lf 9298059827641410191404) (lf 8120639529) (lf 8120639529)) (node (lf 1843417) (lf 828760198708920370) (lf 1843417) (lf 1843417)) (lf 8523817079)) (node (node (lf 29140078370853) (lf 1116998268757737507) (lf 29140078370853) (lf 29140078370853)) (node (lf 175926223028280) (lf 9371810780636921724982) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990887) (lf 846777896424374314) (lf 1990887) (lf 1990887)) (lf 2089087)) (node (node (lf 59926403964965) (lf 7379472335485979164702) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595131529) (lf 8855446074954330406990) (lf 128106595131529) (lf 128106595131529)) (lf 136905372803241) (lf 3424567)))) (node (node (node (node (lf 1335443) (lf 3342661) (lf 1335443) (lf 1335443)) (node (lf 4228210703) (lf 7527091324072197799966) (lf 4228210703) (lf 4228210703)) (node (lf 59928820162573) (lf 130852622024787) (lf 59928820162573) (lf 59928820162573)) (lf 16846250155)) (node (node (lf 13758472325) (lf 3383707) (lf 13758472325) (lf 13758472325)) (node (lf 9002857885867424645268) (lf 8265006128515753967656) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16174948553) (lf 765699907515662356) (lf 16174948553) (lf 16174948553)) (lf 1657386792662138960)) (node (node (lf 1261056275651919880) (lf 900818886352986164) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 172631513350194) (lf 8264961099116549947444) (lf 172631513350194) (lf 172631513350194)) (node (lf 2056395) (lf 1062953976402378814) (lf 2056395) (lf 2056395)) (lf 66528306077753)) (node (node (lf 819747502366670982) (lf 1008918473160097859) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 614467) (lf 8265042170506912530496) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 129754318340146) (lf 15638241477) (lf 15638241477)) (lf 3350935))) (node (node (node (lf 11074117765) (lf 3359067) (lf 11074117765) (lf 11074117765)) (node (lf 1974465) (lf 7600959365160463040542) (lf 1974465) (lf 1974465)) (node (lf 8117504253868195217548) (lf 1071984262045827155) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 110016382146554406048989228)) (node (node (lf 1171597) (lf 878301993499017246) (lf 1171597) (lf 1171597)) (node (lf 105015642841255) (lf 9372062974519473537064) (lf 105015642841255) (lf 105015642841255)) (node (lf 974937) (lf 114359142055956) (lf 974937) (lf 974937)) (lf 1126035163149394098)) (node (node (lf 1288081174635470870) (lf 918841538581725238) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 4362592287) (lf 9371846808334429126708) (lf 4362592287) (lf 4362592287)) (node (lf 16980353229) (lf 846770199440212004) (lf 16980353229) (lf 16980353229)) (lf 8389615723)) (node (node (lf 11342766245) (lf 1135030259721961507) (lf 11342766245) (lf 11342766245)) (node (lf 8412634141899923931268) (lf 8855446067257749012544) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 1062963873886077008) (lf 16040911047) (lf 16040911047)) (lf 3375389))) (node (node (node (lf 7305658333200028598407) (lf 3178857) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339638579221) (lf 9150666011339979096094) (lf 31339638579221) (lf 31339638579221)) (node (lf 8781650092566125297806) (lf 12617580552) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8855504637150434525356)) (node (node (lf 936836692953890952) (lf 1144021518340046878) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 66524816023607) (lf 9297978762848117375020) (lf 66524816023607) (lf 66524816023607)) (node (lf 1826967) (lf 1071947981517602854) (lf 1826967) (lf 1826967)) (lf 139104933028069)) (node (node (lf 123708011454623) (lf 900827140743299136) (lf 123708011454623) (lf 123708011454623)) (node (lf 69823216672799) (lf 9298239976024551850036) (lf 69823216672799) (lf 69823216672799)) (node (lf 8302034753247350751392) (lf 101166210285606) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 1711436585663037532)) (node (node (lf 128105521160329) (lf 6641584558137745408030) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259970569) (lf 9372062992111659581512) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205353373736) (lf 134155988795496) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3162407))) (node (node (node (lf 5033271307) (lf 3408249) (lf 5033271307) (lf 5033271307)) (node (lf 99517816152213) (lf 9371720700947792756776) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178595533) (lf 1062952875548573708) (lf 132505178595533) (lf 132505178595533)) (lf 140203773485263)) (node (node (lf 188435) (lf 878307491996762156) (lf 188435) (lf 188435)) (node (lf 106115288719529) (lf 9371864818334892130348) (lf 106115288719529) (lf 106115288719529)) (node (lf 16711950553) (lf 1071954578587369522) (lf 16711950553) (lf 16711950553)) (lf 8523800679)) (node (node (lf 88255274414894044026257412) (lf 1135012670153392192) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 175926223028280) (lf 8855355989767643299894) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925283) (lf 936852087995236394) (lf 1925283) (lf 1925283)) (lf 14093884494345342271550)) (node (node (lf 11611234469) (lf 8855211861385427648542) (lf 11611234469) (lf 11611234469)) (node (lf 8560226109437932765320) (lf 9150666047623862812768) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 9150666052579048063144) (lf 3391803))))) (node (node (node (node (node (lf 1106053) (lf 3375425) (lf 1106053) (lf 1106053)) (node (lf 130303739125901) (lf 7084360459103108497438) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302231115) (lf 9372081019704308629600) (lf 5302231115) (lf 5302231115)) (lf 7449976939)) (node (node (lf 11476885643) (lf 3539321) (lf 11476885643) (lf 11476885643)) (node (lf 101716973625493) (lf 9150395800859894513704) (lf 101716973625493) (lf 101716973625493)) (node (lf 132506252353743) (lf 846770197963816974) (lf 132506252353743) (lf 132506252353743)) (lf 1144046262788374734)) (node (node (lf 10671546515) (lf 1008900880973979692) (lf 10671546515) (lf 10671546515)) (node (lf 136901614280873) (lf 9150593961442522431532) (lf 136901614280873) (lf 136901614280873)) (node (lf 680011) (lf 1062950677867495480) (lf 680011) (lf 680011)) (lf 16712130791)) (node (node (lf 8412490009117514285188) (lf 927851487487967304) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575609) (lf 9150593966940080570422) (lf 12953575609) (lf 12953575609)) (node (lf 7852597349) (lf 8781695107665167712298) (lf 7852597349) (lf 7852597349)) (lf 1148555360443678942))) (node (node (node (lf 2483101701) (lf 3490121) (lf 2483101701) (lf 2483101701)) (node (lf 1360121175145234446) (lf 9297978755151535980574) (lf 1360121175145234446) (lf 1360121175145234446)) (node (lf 130305886871749) (lf 103366441721912) (lf 130305886871749) (lf 130305886871749)) (lf 62129722712141)) (node (node (lf 5301723143) (lf 3539327) (lf 5301723143) (lf 5301723143)) (node (lf 93694038668630720082395158) (lf 8855355982071061905448) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 679955) (lf 1062937482922655764) (lf 679955) (lf 679955)) (lf 16175194345)) (node (node (lf 10671579283) (lf 1008905279020490804) (lf 10671579283) (lf 10671579283)) (node (lf 139101174472885) (lf 7379562419573154644020) (lf 139101174472885) (lf 139101174472885)) (node (lf 6510321741) (lf 1044949473497514064) (lf 6510321741) (lf 6510321741)) (lf 13872496542763149099064)) (node (node (lf 1384489) (lf 1008919579315667022) (lf 1384489) (lf 1384489)) (node (lf 55530505183301) (lf 7600977398250670227520) (lf 55530505183301) (lf 55530505183301)) (node (lf 16443547845) (lf 1071960077756121144) (lf 16443547845) (lf 16443547845)) (lf 3326217))) (node (node (node (lf 7231862348606289805445) (lf 3375457) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7717969971) (lf 9371846796239801221150) (lf 7717969971) (lf 7717969971)) (node (lf 1695823) (lf 828750301493657608) (lf 1695823) (lf 1695823)) (lf 130307900154029)) (node (node (lf 14027071631) (lf 918841536971112478) (lf 14027071631) (lf 14027071631)) (node (lf 9076653869361651925142) (lf 8264952087519248678956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 974943) (lf 103365100175396) (lf 974943) (lf 974943)) (lf 68727597867109)) (node (node (lf 105014166282391) (lf 1008913531129298998) (lf 105014166282391) (lf 105014166282391)) (node (lf 4362592287) (lf 9298077846437966217268) (lf 4362592287) (lf 4362592287)) (node (lf 1843423) (lf 936852087592583204) (lf 1843423) (lf 1843423)) (lf 17114833147)) (node (node (lf 11342766217) (lf 1144037461594194016) (lf 11342766217) (lf 11342766217)) (node (lf 13893181639) (lf 9298239982621621616704) (lf 13893181639) (lf 13893181639)) (node (lf 1908841) (lf 1071986466303623276) (lf 1908841) (lf 1908841)) (lf 3522845))) (node (node (node (lf 4899282953) (lf 3309933) (lf 4899282953) (lf 4899282953)) (node (lf 31339638464533) (lf 9372080983420424912926) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750412365) (lf 720657313635139596) (lf 53331750412365) (lf 53331750412365)) (lf 62129856897103)) (node (node (lf 12013707411) (lf 878307491728326696) (lf 12013707411) (lf 12013707411)) (node (lf 4362543157) (lf 8265006130714777223212) (lf 4362543157) (lf 4362543157)) (node (lf 1777753) (lf 855777398426681386) (lf 1777753) (lf 1777753)) (lf 16712114357)) (node (node (lf 352291) (lf 1008911876090232867) (lf 352291) (lf 352291)) (node (lf 140200551833759) (lf 7379562420672666271798) (lf 140200551833759) (lf 140200551833759)) (node (lf 106994141370981130044981282) (lf 1098981674312433702) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 139104664395965)) (node (node (lf 94569476931722) (lf 8855193846986918133790) (lf 94569476931722) (lf 94569476931722)) (node (lf 99135754527527676485877768) (lf 9298167931624653324364) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 128108608430249) (lf 3457327)))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 1597573) (lf 1597573)) (node (lf 15906349229) (lf 8264952079822667284510) (lf 15906349229) (lf 15906349229)) (node (lf 15772278987) (lf 9372081032898448162936) (lf 15772278987) (lf 15772278987)) (lf 16040960235)) (node (node (lf 3020005387) (lf 3391869) (lf 3020005387) (lf 3020005387)) (node (lf 134702859460773) (lf 8264961092519480180776) (lf 134702859460773) (lf 134702859460773)) (node (lf 132505178579145) (lf 855787292823371790) (lf 132505178579145) (lf 132505178579145)) (lf 62129856946281)) (node (node (lf 12282159239) (lf 1135001675037114412) (lf 12282159239) (lf 12282159239)) (node (lf 1116998273120780468) (lf 9372026947921477763116) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1827037) (lf 104466222415934) (lf 1827037) (lf 1827037)) (lf 17114783975)) (node (node (lf 3691323431) (lf 1080973874818842696) (lf 3691323431) (lf 3691323431)) (node (lf 106115557171361) (lf 9298239977124063477814) (lf 106115557171361) (lf 106115557171361)) (node (lf 7315693637) (lf 101167015591986) (lf 7315693637) (lf 7315693637)) (lf 9408965512754617893054))) (node (node (node (lf 4630618117) (lf 3408207) (lf 4630618117) (lf 4630618117)) (node (lf 16174653609) (lf 7600923336363444011038) (lf 16174653609) (lf 16174653609)) (node (lf 114912724033677) (lf 1540179) (lf 114912724033677) (lf 114912724033677)) (lf 62129722662989)) (node (node (lf 10671480967) (lf 774708756708950046) (lf 10671480967) (lf 10671480967)) (node (lf 93696104730989123407757334) (lf 8855364989270316662824) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134155184308420) (lf 846767999343181844) (lf 134155184308420) (lf 134155184308420)) (lf 16175145169)) (node (node (lf 156136825323532) (lf 1116999922052169780) (lf 156136825323532) (lf 156136825323532)) (node (lf 138551351550132) (lf 8855301945472603127860) (lf 138551351550132) (lf 138551351550132)) (node (lf 761933) (lf 1062977066146562152) (lf 761933) (lf 761933)) (lf 1121531563521933496)) (node (node (lf 57728185999399) (lf 1080987063388209187) (lf 57728185999399) (lf 57728185999399)) (node (lf 13758963909) (lf 9298077853035035983936) (lf 13758963909) (lf 13758963909)) (node (lf 1892455) (lf 127555697705016) (lf 1892455) (lf 1892455)) (lf 3326221))) (node (node (node (lf 4764803079) (lf 3490145) (lf 4764803079) (lf 4764803079)) (node (lf 819754100241744018) (lf 9298077834343338311710) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 100949364644900102929465358) (lf 90169080578056) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 132507057627309)) (node (node (lf 1319053) (lf 1008893184392585246) (lf 1319053) (lf 1319053)) (node (lf 1515577) (lf 9371756731943835041836) (lf 1515577) (lf 1515577)) (node (lf 103367511432038938879508502) (lf 1098968479770247204) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 13724918087124272316468)) (node (node (lf 8191075032088930599054) (lf 1080971125167358006) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228309023) (lf 9298086853637220974644) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 104464611000356) (lf 1843297) (lf 1843297)) (lf 17114816747)) (node (node (lf 11342749833) (lf 1135039060579942512) (lf 11342749833) (lf 11342749833)) (node (lf 13893165191) (lf 9372081002112122585152) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642313) (lf 130854635290686) (lf 66528037642313) (lf 66528037642313)) (lf 3473695))) (node (node (node (lf 11342520453) (lf 3457393) (lf 11342520453) (lf 11342520453)) (node (lf 11363446580124630417428) (lf 7379472340983537303592) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 62128917192783) (lf 855771899526365196) (lf 62128917192783) (lf 62128917192783)) (lf 8523735147)) (node (node (lf 172051) (lf 1008913530189774888) (lf 172051) (lf 172051)) (node (lf 4362543145) (lf 9371810775139363586092) (lf 4362543145) (lf 4362543145)) (node (lf 8120901705) (lf 1071950180540858410) (lf 8120901705) (lf 8120901705)) (lf 16443547829)) (node (node (lf 1400995) (lf 1080969471201902627) (lf 1400995) (lf 1400995)) (node (lf 139650863194270) (lf 8855301946572114755638) (lf 139650863194270) (lf 139650863194270)) (node (lf 1876163) (lf 8781695105466144456742) (lf 1876163) (lf 1876163)) (lf 1139548160517701820)) (node (node (lf 128654337392778) (lf 6641602572536254922782) (lf 128654337392778) (lf 128654337392778)) (node (lf 128107132035271) (lf 9298276018015710412876) (lf 128107132035271) (lf 128107132035271)) (lf 136904835899561) (lf 3424565)))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 1597575) (lf 1597575)) (node (lf 4228210727) (lf 9371756724247253647390) (lf 4228210727) (lf 4228210727)) (node (lf 44535388921869) (lf 14966816928) (lf 44535388921869) (lf 44535388921869)) (lf 16846282987)) (node (node (lf 5167751181) (lf 3506557) (lf 5167751181) (lf 5167751181)) (node (lf 9002857885867424759956) (lf 7379562412976084877352) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16174948557) (lf 12617629710) (lf 16174948557) (lf 16174948557)) (lf 13577312605488510992464)) (node (node (lf 3825393673) (lf 864790095440904244) (lf 3825393673) (lf 3825393673)) (node (lf 4228276267) (lf 7084369478396991160372) (lf 4228276267) (lf 4228276267)) (node (lf 1827019) (lf 130854501482606) (lf 1827019) (lf 1827019)) (lf 2039929)) (node (node (lf 88859811120682653817520134) (lf 1144024269602144328) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1597507) (lf 9372080996614564446262) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 12617924658) (lf 6778560549) (lf 6778560549)) (lf 3252619))) (node (node (node (lf 11074084997) (lf 3539279) (lf 11074084997) (lf 11074084997)) (node (lf 1581225) (lf 9298023791147809767454) (lf 1581225) (lf 1581225)) (node (lf 130305886822541) (lf 14966833214) (lf 130305886822541) (lf 130305886822541)) (lf 62129722466349)) (node (node (lf 927828394254614662) (lf 810734798842003486) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105015777091735) (lf 9371954888128416448552) (lf 105015777091735) (lf 105015777091735)) (node (lf 134155184144532) (lf 936852086518841364) (lf 134155184144532) (lf 134155184144532)) (lf 16443662515)) (node (node (lf 156136825323532) (lf 864791194952532022) (lf 156136825323532) (lf 156136825323532)) (node (lf 1564735) (lf 7527172400960118521908) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 15973220462) (lf 16980386013) (lf 16980386013)) (lf 1121530463204868280)) (node (node (lf 57727112224777) (lf 1117015863829921888) (lf 57727112224777) (lf 57727112224777)) (node (lf 13490495621) (lf 9150512907644345892928) (lf 13490495621) (lf 13490495621)) (node (lf 16577798375) (lf 1044942878306795588) (lf 16577798375) (lf 16577798375)) (lf 3424537))) (node (node (node (lf 11208351879) (lf 3228003) (lf 11208351879) (lf 11208351879)) (node (lf 1089971177395601554) (lf 9150593953745941037086) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 131405532717199) (lf 882808890184990728) (lf 131405532717199) (lf 131405532717199)) (lf 139104127393965)) (node (node (lf 14027071625) (lf 1116979577060089886) (lf 14027071625) (lf 14027071625)) (node (lf 66524279136309) (lf 8264961094718503436332) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777815) (lf 103365234393126) (lf 1777815) (lf 1777815)) (lf 136905641320629)) (node (node (lf 8191210140077751713934) (lf 900825483422728227) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341855) (lf 9298167918430513791028) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457315920) (lf 846777896155938854) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1711436586065756268)) (node (node (lf 12416524425) (lf 1144050657881211000) (lf 12416524425) (lf 12416524425)) (node (lf 57729259986953) (lf 9298167929425630068808) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807456308923179341512744) (lf 129756331606096) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3227941))) (node (node (node (lf 1138699) (lf 3277173) (lf 1138699) (lf 1138699)) (node (lf 101716973740181) (lf 8855211866882985787432) (lf 101716973740181) (lf 101716973740181)) (node (lf 62128917192777) (lf 846770197829599244) (lf 62128917192777) (lf 62128917192777)) (lf 140203907735783)) (node (node (lf 12147925125) (lf 864785690750451747) (lf 12147925125) (lf 12147925125)) (node (lf 106115288719541) (lf 9371846803936382615596) (lf 106115288719541) (lf 106115288719541)) (node (lf 1777865) (lf 103366039699506) (lf 1777865) (lf 1777865)) (lf 8121147495)) (node (node (lf 88253503491431971867082756) (lf 1116998271643877440) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 175926223028280) (lf 8265042165009354391606) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892547) (lf 8560118005998136262698) (lf 1892547) (lf 1892547)) (lf 14093884496544902529118)) (node (node (lf 59926403964941) (lf 7527046288075924013086) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107668971721) (lf 9298167932724164952142) (lf 128107668971721) (lf 128107668971721)) (lf 132506789159081) (lf 3506487)))) (node (node (node (node (lf 1597587) (lf 3375433) (lf 1597587) (lf 1597587)) (node (lf 7449600043) (lf 7600878300367170224158) (lf 7449600043) (lf 7449600043)) (node (lf 59928551661581) (lf 1310803) (lf 59928551661581) (lf 59928551661581)) (lf 15772246187)) (node (node (lf 13758734477) (lf 3408255) (lf 13758734477) (lf 13758734477)) (node (lf 1499191) (lf 8855301938875533361192) (lf 1499191) (lf 1499191)) (node (lf 16175079633) (lf 801728704534691860) (lf 16175079633) (lf 16175079633)) (lf 1657386792527921232)) (node (node (lf 1261056277933637652) (lf 900827139937992756) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 172631513350186) (lf 8855256909476329340980) (lf 172631513350186) (lf 172631513350186)) (node (lf 1663131) (lf 1071961175657136190) (lf 1663131) (lf 1663131)) (lf 13872496543863466164312)) (node (node (lf 1035927981128999074) (lf 1008918479804039244) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1614019) (lf 8855337980866691924032) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 134152364916786) (lf 15638241445) (lf 15638241445)) (lf 3514795))) (node (node (node (lf 13221601413) (lf 3391835) (lf 13221601413) (lf 13221601413)) (node (lf 131954281644200) (lf 8265042151815214858270) (lf 131954281644200) (lf 131954281644200)) (node (lf 8707800064226900869260) (lf 15838576723) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 139104396091627)) (node (node (lf 10805698697) (lf 864780749256523806) (lf 10805698697) (lf 10805698697)) (node (lf 105015642742935) (lf 9372080988917983051816) (lf 105015642742935) (lf 105015642742935)) (node (lf 729111) (lf 134150351650836) (lf 729111) (lf 729111)) (lf 2007157)) (node (node (lf 1288081174635470862) (lf 927848737836482614) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 8523358271) (lf 7600977391653600460852) (lf 8523358271) (lf 8523358271)) (node (lf 794719) (lf 93469494558756) (lf 794719) (lf 794719)) (lf 1024123)) (node (node (lf 101716168335525) (lf 1135030262339436640) (lf 101716168335525) (lf 101716168335525)) (node (lf 1630279) (lf 9150593972437638709312) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 1098992670905106512) (lf 16040911015) (lf 16040911015)) (lf 3391773))) (node (node (node (lf 1122313) (lf 3211625) (lf 1122313) (lf 1122313)) (node (lf 64325255864371) (lf 9298239963929923944478) (lf 64325255864371) (lf 64325255864371)) (node (lf 8781650092566125265038) (lf 9002947931467330224136) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9298240007368015970476)) (node (node (lf 3422724115) (lf 774711505823563816) (lf 3422724115) (lf 3422724115)) (node (lf 3825655849) (lf 9371765739143089799212) (lf 3825655849) (lf 3825655849)) (node (lf 2023623) (lf 11141382182) (lf 2023623) (lf 2023623)) (lf 16980582645)) (node (node (lf 15101075617) (lf 918839882200645667) (lf 15101075617) (lf 15101075617)) (node (lf 8523341855) (lf 9372026952319524274228) (lf 8523341855) (lf 8523341855)) (node (lf 1013431976714764448) (lf 855787294433984550) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 139105067245805)) (node (node (lf 1400875) (lf 6715371534432717832222) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 9372081006510169096264) (lf 57729796874249) (lf 57729796874249)) (lf 136905372803303) (lf 3375401))) (node (node (node (lf 11476770955) (lf 3424633) (lf 11476770955) (lf 11476770955)) (node (lf 134702322573461) (lf 6715425583125804515368) (lf 134702322573461) (lf 134702322573461)) (node (lf 14027448525) (lf 12617613324) (lf 14027448525) (lf 14027448525)) (lf 140203773452495)) (node (node (lf 253975) (lf 918841537910636588) (lf 253975) (lf 253975)) (node (lf 136902151184567) (lf 8265069181109560524844) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711885001) (lf 11946688562) (lf 16711885001) (lf 16711885001)) (lf 8523800631)) (node (node (lf 99517413531813) (lf 1135014321366990912) (lf 99517413531813) (lf 99517413531813)) (node (lf 21475369016) (lf 9371864823832450269238) (lf 21475369016) (lf 21475369016)) (node (lf 1990851) (lf 1062952877561839658) (lf 1990851) (lf 1990851)) (lf 115457101795695841518534718)) (node (node (lf 12684992683) (lf 9150359766565317345310) (lf 12684992683) (lf 12684992683)) (node (lf 8560262138234951729288) (lf 9298240000213807661152) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 8855486620552901755048) (lf 3440955))))) (node (node (node (node (node (lf 1138821) (lf 3408193) (lf 1138821) (lf 1138821)) (node (lf 12684992677) (lf 7379508364282998194206) (lf 12684992677) (lf 12684992677)) (node (lf 13893214411) (lf 9298276037806919712880) (lf 13893214411) (lf 13893214411)) (lf 7315742795)) (node (node (lf 13624500363) (lf 3187075) (lf 13624500363) (lf 13624500363)) (node (lf 134702591025317) (lf 9297969753449839362088) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101206735) (lf 846774596010393614) (lf 15101206735) (lf 15101206735)) (lf 1144046262788341966)) (node (node (lf 12282159251) (lf 1008913530458210348) (lf 12282159251) (lf 12282159251)) (node (lf 136902151184553) (lf 9298167914032467279916) (lf 136902151184553) (lf 136902151184553)) (node (lf 1007699) (lf 1071957877122252856) (lf 1007699) (lf 1007699)) (lf 16712130743)) (node (node (lf 8412526037914533249156) (lf 1008916274136809507) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115691389089) (lf 9298167919530025418806) (lf 106115691389089) (lf 106115691389089)) (node (lf 7047258181) (lf 130853293113386) (lf 7047258181) (lf 7047258181)) (lf 1148555360443547838))) (node (node (node (lf 4630585349) (lf 3375437) (lf 4630585349) (lf 4630585349)) (node (lf 1360147564766511142) (lf 9371765731446508404766) (lf 1360147564766511142) (lf 1360147564766511142)) (node (lf 112713566560397) (lf 936849883133509688) (lf 112713566560397) (lf 112713566560397)) (lf 62129722712109)) (node (node (lf 5301854223) (lf 113262784528419) (lf 5301854223) (lf 5301854223)) (node (lf 93696104730989123407855654) (lf 9150503887250951602216) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16443449493) (lf 1098966279941685268) (lf 16443449493) (lf 16443449493)) (lf 16175194321)) (node (node (lf 10671579275) (lf 1008913530995081268) (lf 10671579275) (lf 10671579275)) (node (lf 139101174472877) (lf 7527136372163099492404) (lf 139101174472877) (lf 139101174472877)) (node (lf 8389402717) (lf 1062963872007028816) (lf 8389402717) (lf 8389402717)) (lf 136905775456441)) (node (node (lf 31338833174565) (lf 1117005970372755534) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681079912863791333380) (lf 8265060184905422045248) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 12617973816) (lf 16443547813) (lf 16443547813)) (lf 3195149))) (node (node (node (lf 1105927) (lf 3408225) (lf 1105927) (lf 1105927)) (node (lf 92487031301390908245950482) (lf 8265060166213724373022) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 61028331806735) (lf 936836692550746120) (lf 61028331806735) (lf 61028331806735)) (lf 139104396091621)) (node (node (lf 1712271) (lf 927848736225869854) (lf 1712271) (lf 1712271)) (node (lf 9076626847213796245654) (lf 8855247897879028072492) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 974919) (lf 855774099891798052) (lf 974919) (lf 974919)) (lf 68727597867061)) (node (node (lf 105014166282383) (lf 1080963973643681827) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523358271) (lf 9371864822732938641460) (lf 8523358271) (lf 8523358271)) (node (lf 1827023) (lf 1044938478649671716) (lf 1827023) (lf 1827023)) (lf 16980599027)) (node (node (lf 15637749927) (lf 1144037459110920259) (lf 15637749927) (lf 15637749927)) (node (lf 15503794375) (lf 9372026958916594040896) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642343) (lf 15839232108) (lf 66528037642343) (lf 66528037642343)) (lf 3359007))) (node (node (node (lf 9740205152082650513412) (lf 3342701) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 64325255864357) (lf 6641602578033813061672) (lf 64325255864357) (lf 64325255864357)) (node (lf 62127843434573) (lf 765699906978791436) (lf 62127843434573) (lf 62127843434573)) (lf 69826572574799)) (node (node (lf 12013723795) (lf 927848736896958504) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023605) (lf 8855301941074556616748) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510288969) (lf 882798996190953514) (lf 6510288969) (lf 6510288969)) (lf 16980549861)) (node (node (lf 417827) (lf 1008911880586788928) (lf 417827) (lf 417827)) (node (lf 105565935550622) (lf 7527136373262611120182) (lf 105565935550622) (lf 105565935550622)) (node (lf 1892581) (lf 12617826342) (lf 1892581) (lf 1892581)) (lf 1139548161054703836)) (node (node (lf 128654404575394) (lf 9150341752166807830558) (lf 128654404575394) (lf 128654404575394)) (node (lf 99135754527527676485861384) (lf 9371954907919625748556) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 136905372803301) (lf 3162419)))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 1138823) (lf 1138823)) (node (lf 103915460010125) (lf 8855247890182446678046) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893197963) (lf 1004407179904008204) (lf 13893197963) (lf 13893197963)) (lf 16846266603)) (node (node (lf 5167489035) (lf 3416479) (lf 5167489035) (lf 5167489035)) (node (lf 134702859460757) (lf 9150404808059149271080) (lf 134702859460757) (lf 134702859460757)) (node (lf 14027432137) (lf 882808890587643918) (lf 14027432137) (lf 14027432137)) (lf 62129856946257)) (node (node (lf 819742003734659206) (lf 1135014320024813612) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1116994424628740264) (lf 9298276000423524368428) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1810635) (lf 114361827065936) (lf 1810635) (lf 1810635)) (lf 17114783927)) (node (node (lf 3691307015) (lf 1117002671837872200) (lf 3691307015) (lf 3691307015)) (node (lf 12953559201) (lf 9372026953419035902006) (lf 12953559201) (lf 12953559201)) (node (lf 7315693605) (lf 855787295239290930) (lf 7315693605) (lf 7315693605)) (lf 3162371))) (node (node (node (lf 4630683653) (lf 3440975) (lf 4630683653) (lf 4630683653)) (node (lf 1581229) (lf 8265006123018195828766) (lf 1581229) (lf 1581229)) (node (lf 130306155323533) (lf 1540191) (lf 130306155323533) (lf 130306155323533)) (lf 62129722662957)) (node (node (lf 13892706439) (lf 878296495940796446) (lf 13892706439) (lf 13892706439)) (node (lf 105015777091763) (lf 8855446054063609479208) (lf 105015777091763) (lf 105015777091763)) (node (lf 120960776175764) (lf 97866467393556) (lf 120960776175764) (lf 120960776175764)) (lf 1085498367919587536)) (node (node (lf 19059671060) (lf 1135006070465789987) (lf 19059671060) (lf 19059671060)) (node (lf 138551351550124) (lf 9150449850652492824628) (lf 138551351550124) (lf 138551351550124)) (node (lf 1024093) (lf 1071984265401319528) (lf 1024093) (lf 1024093)) (lf 1121531563521802424)) (node (node (lf 57727112241161) (lf 1080987063388209219) (lf 57727112241161) (lf 57727112241161)) (node (lf 125907840344261) (lf 9371864829330008408128) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449944167) (lf 134152767569976) (lf 7449944167) (lf 7449944167)) (lf 3424531))) (node (node (node (lf 9597689991) (lf 3514795) (lf 9597689991) (lf 9597689991)) (node (lf 1089971177462849698) (lf 9371864810638310735902) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 100949364644900102929432590) (lf 7674674271766769500168) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139104127590605)) (node (node (lf 14027071629) (lf 1008913529518686238) (lf 14027071629) (lf 14027071629)) (node (lf 35737953558581) (lf 7084369473998944649260) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827033) (lf 11007164452) (lf 1827033) (lf 1827033)) (lf 13724936101522781798452)) (node (node (lf 8191210140627843104918) (lf 1116999922186387510) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341879) (lf 9371873829932193398836) (lf 8523341879) (lf 8523341879)) (node (lf 12986944728738600517712) (lf 127554355527716) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1144052860663513322)) (node (node (lf 15637749925) (lf 1144046257687216240) (lf 15637749925) (lf 15637749925)) (node (lf 8486430125394151096454) (lf 9371864833728054919240) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642281) (lf 134153170223166) (lf 66528037642281) (lf 66528037642281)) (lf 3490079))) (node (node (node (lf 13490004101) (lf 3482023) (lf 13490004101) (lf 13490004101)) (node (lf 11363716797751741530132) (lf 7527046293573482151976) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 53331750395977) (lf 1062937482385784844) (lf 53331750395977) (lf 53331750395977)) (lf 8523735119)) (node (node (lf 172037) (lf 810742501865848876) (lf 172037) (lf 172037)) (node (lf 66524816023593) (lf 8265042159511796252716) (lf 66524816023593) (lf 66524816023593)) (node (lf 729161) (lf 1098971778305130538) (lf 729161) (lf 729161)) (lf 9298276040563618513076)) (node (node (lf 1466531) (lf 1080969474624847936) (lf 1466531) (lf 1466531)) (node (lf 139650796011678) (lf 9150449851752004452406) (lf 139650796011678) (lf 139650796011678)) (node (lf 1876131) (lf 846774597889441834) (lf 1876131) (lf 1876131)) (lf 9335178535360133824700)) (node (node (lf 1417261) (lf 6715389548831227346974) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 9372062994310682837068) (lf 128107132035269) (lf 128107132035269)) (lf 128108474212521) (lf 3359031)))) (node (node (node (node (lf 1204363) (lf 3260741) (lf 1204363) (lf 1204363)) (node (lf 2886000655) (lf 7084369466302363254814) (lf 2886000655) (lf 2886000655)) (node (lf 59928551710733) (lf 114359947386960) (lf 59928551710733) (lf 59928551710733)) (lf 16040943819)) (node (node (lf 9887797121270128132100) (lf 3539325) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9002839869819446395028) (lf 7527136365566029725736) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 132506252353737) (lf 8781505941087655018510) (lf 132506252353737) (lf 132506252353737)) (lf 1657386792662171752)) (node (node (lf 3825377289) (lf 878307492533633076) (lf 3825377289) (lf 3825377289)) (node (lf 8254906419) (lf 7379517383576880857140) (lf 8254906419) (lf 8254906419)) (node (lf 2056415) (lf 1540256) (lf 2056415) (lf 2056415)) (lf 66528440393785)) (node (node (lf 100616656707719) (lf 927853686511222860) (lf 100616656707719) (lf 100616656707719)) (node (lf 565315) (lf 7527172407557188288576) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 104465550524466) (lf 15906709733) (lf 15906709733)) (lf 3285391))) (node (node (node (lf 13221568645) (lf 3359063) (lf 13221568645) (lf 13221568645)) (node (lf 16174817449) (lf 9371810767442782191646) (lf 16174817449) (lf 16174817449)) (node (lf 130306960629901) (lf 13154017348) (lf 130306960629901) (lf 130306960629901)) (lf 68726792233005)) (node (node (lf 9597722761) (lf 819741997224189982) (lf 9597722761) (lf 9597722761)) (node (lf 101717107859607) (lf 9372026945722454507560) (lf 101717107859607) (lf 101717107859607)) (node (lf 729171) (lf 12617678868) (lf 729171) (lf 729171)) (lf 16577880243)) (node (node (lf 1302559) (lf 878307492667850806) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 9150485879449511854132) (lf 4362592311) (lf 4362592311)) (node (lf 1810637) (lf 16375873652) (lf 1810637) (lf 1810637)) (lf 2056315)) (node (node (lf 57728185999369) (lf 1117015860944044099) (lf 57728185999369) (lf 57728185999369)) (node (lf 15369609413) (lf 9298086860234290741312) (lf 15369609413) (lf 15369609413)) (node (lf 15638257863) (lf 13154877508) (lf 15638257863) (lf 15638257863)) (lf 3473689))) (node (node (node (lf 11208417415) (lf 3309923) (lf 11208417415) (lf 11208417415)) (node (lf 1482805) (lf 9298167906335885885470) (lf 1482805) (lf 1482805)) (node (lf 8781650092566125297862) (lf 936852085713534984) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9298240007368016167116)) (node (node (lf 1712265) (lf 1116999920575774750) (lf 1712265) (lf 1712265)) (node (lf 35737953558569) (lf 8855256905078282829868) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827015) (lf 855775199403425830) (lf 1827015) (lf 1827015)) (lf 16980549875)) (node (node (lf 12953329823) (lf 900825489529700416) (lf 12953329823) (lf 12953329823)) (node (lf 4228309023) (lf 9371954894725486215220) (lf 4228309023) (lf 4228309023)) (node (lf 123709622460577) (lf 7674674288259443916838) (lf 123709622460577) (lf 123709622460577)) (lf 1711436586065756252)) (node (node (lf 15637881001) (lf 1144052856904466556) (lf 15637881001) (lf 15637881001)) (node (lf 57729796874309) (lf 9371954905720602493000) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751456828358694338600) (lf 130855843250256) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3309861))) (node (node (node (lf 1006739467) (lf 3252619) (lf 1006739467) (lf 1006739467)) (node (lf 103915996995749) (lf 9150359772062875484200) (lf 103915996995749) (lf 103915996995749)) (node (lf 114912858317001) (lf 936852085981970444) (lf 114912858317001) (lf 114912858317001)) (lf 132507192058063)) (node (node (lf 98966046916740) (lf 864785697394393132) (lf 98966046916740) (lf 98966046916740)) (node (lf 101717107974313) (lf 8265060173910305767468) (lf 101717107974313) (lf 101717107974313)) (node (lf 2040025) (lf 855781796473192498) (lf 2040025) (lf 2040025)) (lf 8121147447)) (node (node (lf 88255274378863047984037892) (lf 1116998268757762112) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 175926223028280) (lf 8855337975369133785142) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990891) (lf 101166478721066) (lf 1990891) (lf 1990891)) (lf 14093884496544902398014)) (node (node (lf 59926403915789) (lf 7600833264370896437278) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443769540) (lf 9371954909019137376334) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 136904835670185) (lf 3522871)))) (node (node (node (node (lf 7158066364012550996100) (lf 3408201) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449436175) (lf 8264961087021922041886) (lf 7449436175) (lf 7449436175)) (node (lf 100344827939109294114947140) (lf 1826976) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 9224444023324234301610)) (node (node (lf 918828891447050372) (lf 3441023) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34638441930803) (lf 9150449844055423057960) (lf 34638441930803) (lf 34638441930803)) (node (lf 8855446076609906966728) (lf 828750302298963988) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 132507192107241)) (node (node (lf 10330573028832359645192) (lf 927848737702264884) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 172631513251882) (lf 9150404814656219037748) (lf 172631513251882) (lf 172631513251882)) (node (lf 2056347) (lf 12751994942) (lf 2056347) (lf 2056347)) (lf 13872496543863466164280)) (node (node (lf 1035920284480454790) (lf 1080976073842098252) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1630403) (lf 9150485886046581620800) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 855787295641944120) (lf 16443613413) (lf 16443613413)) (lf 3178761))) (node (node (node (lf 11074183301) (lf 3490139) (lf 11074183301) (lf 11074183301)) (node (lf 1466419) (lf 8855337962174994251806) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132620) (lf 15972810835) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132507057873101)) (node (node (lf 1171593) (lf 878307491057238046) (lf 1171593) (lf 1171593)) (node (lf 135802505322663) (lf 6715425585324827770924) (lf 135802505322663) (lf 135802505322663)) (node (lf 680007) (lf 765702107344224292) (lf 680007) (lf 680007)) (lf 68727597867123)) (node (node (lf 10551960982613777367054) (lf 1008906378532012067) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362592311) (lf 8265060178308352278580) (lf 4362592311) (lf 4362592311)) (node (lf 778319) (lf 97867541135396) (lf 778319) (lf 778319)) (lf 1040507)) (node (node (lf 92919941079177) (lf 1135030259721961539) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302198343) (lf 9298167925027583557696) (lf 5302198343) (lf 5302198343)) (node (lf 16577781927) (lf 13960183888) (lf 16577781927) (lf 16577781927)) (lf 3440925))) (node (node (node (lf 2751537159) (lf 3309929) (lf 2751537159) (lf 2751537159)) (node (lf 29140480991253) (lf 9372026940224896368670) (lf 29140480991253) (lf 29140480991253)) (node (lf 8781650092016033906830) (lf 114358336749576) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9298226494919463764140)) (node (node (lf 10109185075051545919507) (lf 878296496611885096) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 66524279136297) (lf 7379562415175108132908) (lf 66524279136297) (lf 66524279136297)) (node (lf 1630359) (lf 801734202898137130) (lf 1630359) (lf 1630359)) (lf 139104933028021)) (node (node (lf 123158188531870) (lf 918839888039215168) (lf 123158188531870) (lf 123158188531870)) (node (lf 106115691372703) (lf 9298276004821570879540) (lf 106115691372703) (lf 106115691372703)) (node (lf 1013431976714698912) (lf 936852087726800934) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 139105067245757)) (node (node (lf 368683) (lf 7084306415907579953182) (lf 368683) (lf 368683)) (node (lf 99135754527527676485877828) (lf 9298086866831360507980) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 132506789404873) (lf 3506473))) (node (node (node (lf 10403045515) (lf 3449251) (lf 10403045515) (lf 10403045515)) (node (lf 103916265447589) (lf 7084360464600666636328) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709085573321) (lf 129751768203276) (lf 123709085573321) (lf 123709085573321)) (lf 9372026984762366017742)) (node (node (lf 188423) (lf 927848737165393964) (lf 188423) (lf 188423)) (node (lf 136901614297257) (lf 9150512896649229615148) (lf 136901614297257) (lf 136901614297257)) (node (lf 761931) (lf 103366442352696) (lf 761931) (lf 761931)) (lf 7986798647)) (node (node (lf 125906229469349) (lf 1144019869408149568) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115691421881) (lf 8265069186607118663734) (lf 106115691421881) (lf 106115691421881)) (node (lf 1990819) (lf 1071960076816597034) (lf 1990819) (lf 1990819)) (lf 140204578889967)) (node (node (lf 11611234445) (lf 9297933719155262193694) (lf 11611234445) (lf 11611234445)) (node (lf 8560262142083443769480) (lf 9372026976508780085344) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 9150634525732254580904) (lf 3506491))))) (node (node (node (node (node (lf 1204357) (lf 3440961) (lf 1204357) (lf 1204357)) (node (lf 11611185293) (lf 7527082316872943042590) (lf 11611185293) (lf 11611185293)) (node (lf 15772262603) (lf 9372063014101892137072) (lf 15772262603) (lf 15772262603)) (lf 7315742763)) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702591025301) (lf 9371756729744811786280) (lf 134702591025301) (lf 134702591025301)) (node (lf 16174948559) (lf 846777894545326094) (lf 16174948559) (lf 16174948559)) (lf 1144045712696983758)) (node (node (lf 10671546503) (lf 1116987276527599660) (lf 10671546503) (lf 10671546503)) (node (lf 864792845495992488) (lf 9371954890327439704108) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1007691) (lf 1098979474886524984) (lf 1007691) (lf 1007691)) (lf 17114783987)) (node (node (lf 8412526040113556504708) (lf 1008916274136809539) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575585) (lf 9371954895824997842998) (lf 12953575585) (lf 12953575585)) (node (lf 7047258149) (lf 846777896961245234) (lf 7047258149) (lf 7047258149)) (lf 1148555359906676926))) (node (node (node (lf 1409392645) (lf 3391821) (lf 1409392645) (lf 1409392645)) (node (lf 12953428137) (lf 7379562407478526738462) (lf 12953428137) (lf 12953428137)) (node (lf 130305886871693) (lf 114361826435152) (lf 130305886871693) (lf 130305886871693)) (lf 68726792478797)) (node (node (lf 10671480971) (lf 756691601501478942) (lf 10671480971) (lf 10671480971)) (node (lf 93696104730989123407855638) (lf 9298077839840896450600) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832672917) (lf 10738630676) (lf 14832672917) (lf 14832672917)) (lf 16175177961)) (node (node (lf 86871821664394) (lf 1080962877555081268) (lf 86871821664394) (lf 86871821664394)) (node (lf 139100905971885) (lf 7600923348458071916596) (lf 139100905971885) (lf 139100905971885)) (node (lf 794717) (lf 1071971071261786192) (lf 794717) (lf 794717)) (lf 136904835801273)) (node (node (lf 22542605918217) (lf 1135020368882270286) (lf 22542605918217) (lf 22542605918217)) (node (lf 11953940559313576148996) (lf 8855355995265201438784) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15369543845) (lf 104465953177656) (lf 15369543845) (lf 15369543845)) (lf 3244301))) (node (node (node (lf 1006706695) (lf 3440993) (lf 1006706695) (lf 1006706695)) (node (lf 100617462112403) (lf 8855355976573503766558) (lf 100617462112403) (lf 100617462112403)) (node (lf 100949364644900102929465414) (lf 1062937482117349384) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 139104396091597)) (node (node (lf 10805682313) (lf 1008893184392323102) (lf 10805682313) (lf 10805682313)) (node (lf 9076653869361651826838) (lf 9150395803058917769260) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 581655) (lf 936838893184614436) (lf 581655) (lf 581655)) (lf 66528306044981)) (node (node (lf 105014032031895) (lf 1080963977066709046) (lf 105014032031895) (lf 105014032031895)) (node (lf 69823350956063) (lf 8855364995867386429492) (lf 69823350956063) (lf 69823350956063)) (node (lf 2089183) (lf 1062952877159186468) (lf 2089183) (lf 2089183)) (lf 16980599019)) (node (node (lf 128105521160359) (lf 1144037463741677664) (lf 128105521160359) (lf 128105521160359)) (node (lf 13490512007) (lf 9298276011418640646208) (lf 13490512007) (lf 13490512007)) (node (lf 66527500755017) (lf 15973449838) (lf 66527500755017) (lf 66527500755017)) (lf 3408159))) (node (node (node (lf 11342520455) (lf 3285391) (lf 11342520455) (lf 11342520455)) (node (lf 64325255864341) (lf 6715389554328785485864) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750412361) (lf 828750301762093068) (lf 53331750412361) (lf 53331750412361)) (lf 8523751535)) (node (node (lf 801725406134829203) (lf 1008898681950502947) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 3825639465) (lf 9150449846254446313516) (lf 3825639465) (lf 3825639465)) (node (lf 8120967257) (lf 1044928582776586282) (lf 8120967257) (lf 8120967257)) (lf 139104664461493)) (node (node (lf 1351843) (lf 1008911876090257472) (lf 1351843) (lf 1351843)) (node (lf 139650863194294) (lf 7600923349557583544374) (lf 139650863194294) (lf 139650863194294)) (node (lf 1925349) (lf 104464745218086) (lf 1925349) (lf 1925349)) (lf 1139548161054703804)) (node (node (lf 1053936882281627786) (lf 9297915704756752678942) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912455614661) (lf 9150666036628746534988) (lf 114912455614661) (lf 114912455614661)) (lf 132506789388489) (lf 3309875)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 130303739076749) (lf 9150395795362336374814) (lf 130303739076749) (lf 130303739076749)) (node (lf 8634004080183119200394) (lf 101165807853624) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 15906726091)) (node (node (lf 3020005381) (lf 3441021) (lf 3020005381) (lf 3020005381)) (node (lf 134702322458773) (lf 9297978760649094119464) (lf 134702322458773) (lf 134702322458773)) (node (lf 132506252353741) (lf 1044938477173276686) (lf 132506252353741) (lf 132506252353741)) (lf 62129856913489)) (node (node (lf 1543675913) (lf 819754099167117364) (lf 1543675913) (lf 1543675913)) (node (lf 1116998273120780456) (lf 9372062976718496792620) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 2056413) (lf 127555966599272) (lf 2056413) (lf 2056413)) (lf 16577781943)) (node (node (lf 6912663591) (lf 1135017070347386952) (lf 6912663591) (lf 6912663591)) (node (lf 12953526433) (lf 9298276005921082507318) (lf 12953526433) (lf 12953526433)) (node (lf 7852564549) (lf 936852088532107314) (lf 7852564549) (lf 7852564549)) (lf 3187075))) (node (node (node (lf 4630814725) (lf 3457359) (lf 4630814725) (lf 4630814725)) (node (lf 16174817453) (lf 8855301933377975222302) (lf 16174817453) (lf 16174817453)) (node (lf 130306960629957) (lf 1827004) (lf 130306960629957) (lf 130306960629957)) (lf 68727060930637)) (node (node (lf 13892837519) (lf 810734797835231262) (lf 13892837519) (lf 13892837519)) (node (lf 101717107957927) (lf 9150593959243499175976) (lf 101717107957927) (lf 101717107957927)) (node (lf 134155184308372) (lf 7674674278363839266836) (lf 134155184308372) (lf 134155184308372)) (lf 7852679219)) (node (node (lf 19059671052) (lf 1135006070465912884) (lf 19059671052) (lf 19059671052)) (node (lf 138551150149804) (lf 9298023803242437673012) (lf 138551150149804) (lf 138551150149804)) (node (lf 1843421) (lf 15570567272) (lf 1843421) (lf 1843421)) (lf 9187586568371679461560)) (node (node (lf 31338833158153) (lf 1080987068958376032) (lf 31338833158153) (lf 31338833158153)) (node (lf 112713432342661) (lf 8265069192104676802624) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274535) (lf 12752224318) (lf 7047274535) (lf 7047274535)) (lf 3375385))) (node (node (node (lf 11208302727) (lf 3539297) (lf 11208302727) (lf 11208302727)) (node (lf 8929043885775664726162) (lf 8855364983772758523934) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100949364644899552838074382) (lf 8560117987306438590472) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 139104127590573)) (node (node (lf 1712269) (lf 1080971123556745246) (lf 1712269) (lf 1712269)) (node (lf 31339772813353) (lf 7379517379178834346028) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777863) (lf 765703206855852070) (lf 1777863) (lf 1777863)) (lf 139104933028083)) (node (node (lf 8191210140627843104910) (lf 1135014320695902262) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 516127) (lf 8855446060660679245876) (lf 516127) (lf 516127)) (node (lf 12986944728738600517712) (lf 134151425392676) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 2072701)) (node (node (lf 128105521160357) (lf 1144046259834699888) (lf 128105521160357) (lf 128105521160357)) (node (lf 1646665) (lf 8855446071655795523656) (lf 1646665) (lf 1646665)) (node (lf 62129453998121) (lf 114362363281476) (lf 62129453998121) (lf 62129453998121)) (lf 3522847))) (node (node (node (lf 13490266249) (lf 3506545) (lf 13490266249) (lf 13490266249)) (node (lf 103916265447603) (lf 7600833269868454576168) (lf 103916265447603) (lf 103916265447603)) (node (lf 62127843418185) (lf 10738565132) (lf 62127843418185) (lf 62127843418185)) (lf 140203907735787)) (node (node (lf 434197) (lf 878300894926897196) (lf 434197) (lf 434197)) (node (lf 8120705081) (lf 9150485875051465343020) (lf 8120705081) (lf 8120705081)) (node (lf 991321) (lf 11409817642) (lf 991321) (lf 991321)) (lf 2023543)) (node (node (lf 1351717) (lf 1080971125838446656) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 9298023804341949300790) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 97867943788586) (lf 1925351) (lf 1925351)) (lf 1139544861982818492)) (node (node (lf 24741897609229) (lf 7084324430306089467934) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107668906181) (lf 9372081008709192351820) (lf 128107668906181) (lf 128107668906181)) (lf 136905372803273) (lf 3408183)))) (node (node (node (node (lf 1597579) (lf 3293509) (lf 1597579) (lf 1597579)) (node (lf 7449436199) (lf 7379517371482252951582) (lf 7449436199) (lf 7449436199)) (node (lf 59928820162629) (lf 122609506451536) (lf 59928820162629) (lf 59928820162629)) (lf 16040943787)) (node (node (lf 13758472331) (lf 3359103) (lf 13758472331) (lf 13758472331)) (node (lf 9002857884217955877012) (lf 7600923341861002149928) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101206729) (lf 738678309751390228) (lf 15101206729) (lf 15101206729)) (lf 1657386792662171728)) (node (node (lf 1261038683465875464) (lf 900818886352863267) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 172627486720042) (lf 7527091336166825705524) (lf 172627486720042) (lf 172627486720042)) (node (lf 1826971) (lf 936853186835775550) (lf 1826971) (lf 1826971)) (lf 66528440295481)) (node (node (lf 127005875314855) (lf 1008918473160097827) (lf 127005875314855) (lf 127005875314855)) (node (lf 581699) (lf 7600959383852160712768) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 127555295051826) (lf 16443580645) (lf 16443580645)) (lf 3293443))) (node (node (node (lf 10000375941) (lf 3424599) (lf 10000375941) (lf 10000375941)) (node (lf 1974441) (lf 7527172388865490616350) (lf 1974441) (lf 1974441)) (node (lf 8707854109071898132676) (lf 13959323728) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 110016824881924623630630956)) (node (node (lf 10805698701) (lf 819741998096760862) (lf 10805698701) (lf 10805698701)) (node (lf 135802102669479) (lf 9298275998224501112872) (lf 135802102669479) (lf 135802102669479)) (node (lf 729159) (lf 104463537258516) (lf 729159) (lf 729159)) (lf 16846315699)) (node (node (lf 1288081172555022350) (lf 900827140072210486) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 532543) (lf 9298059832039456702516) (lf 532543) (lf 532543)) (node (lf 2072797) (lf 846768000416923684) (lf 2072797) (lf 2072797)) (lf 8523849851)) (node (node (lf 10920940896786378440712) (lf 1117015865977405536) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 13758931077) (lf 9371873836529263165504) (lf 13758931077) (lf 13758931077)) (node (lf 15638257831) (lf 1044949475376562256) (lf 15638257831) (lf 15638257831)) (lf 3490073))) (node (node (node (lf 13356032135) (lf 3342691) (lf 13356032135) (lf 13356032135)) (node (lf 31339638579237) (lf 9371954882630858309662) (lf 31339638579237) (lf 31339638579237)) (node (lf 8191291231262545068174) (lf 1044938476770623496) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9298240007368016167084)) (node (node (lf 1712289) (lf 1135014319085289502) (lf 1712289) (lf 1712289)) (node (lf 4362543159) (lf 9150404810258172526636) (lf 4362543159) (lf 4362543159)) (node (lf 2023647) (lf 1062940782262845478) (lf 2023647) (lf 2023647)) (lf 139104664576181)) (node (node (lf 15100813471) (lf 900825483422752832) (lf 15100813471) (lf 15100813471)) (node (lf 8523341879) (lf 9150666023434607001652) (lf 8523341879) (lf 8523341879)) (node (lf 1013431976714764496) (lf 8560118003799113007142) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 1711436586065690716)) (node (node (lf 15637749897) (lf 6346436652957855711262) (lf 15637749897) (lf 15637749897)) (node (lf 44535120437257) (lf 9298276015816687157320) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205487591464) (lf 129757942218856) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3326245))) (node (node (node (lf 2885787659) (lf 3375481) (lf 2885787659) (lf 2885787659)) (node (lf 134702859460787) (lf 9297933724652820332584) (lf 134702859460787) (lf 134702859460787)) (node (lf 123709085573325) (lf 1044938477039058956) (lf 123709085573325) (lf 123709085573325)) (lf 140203907735759)) (node (node (lf 1237015) (lf 864785690951942188) (lf 1237015) (lf 1237015)) (node (lf 136901614297269) (lf 9150503889449974857772) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101272265) (lf 936846589766008882) (lf 15101272265) (lf 15101272265)) (lf 8523800691)) (node (node (lf 88255274414891845003001860) (lf 1116999922857476160) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 21475369022) (lf 8265060179407863906358) (lf 21475369022) (lf 21475369022)) (node (lf 1925315) (lf 855787294702420010) (lf 1925315) (lf 1925315)) (lf 14093884496544365527102)) (node (node (lf 1351139264859291660) (lf 8264916051025648255006) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 7969930299079227113608) (lf 9372081009808703979598) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 9150666052579048063176) (lf 3359035)))) (node (node (node (node (lf 872488965) (lf 3424585) (lf 872488965) (lf 872488965)) (node (lf 7449403407) (lf 8855256897381701435422) (lf 7449403407) (lf 7449403407)) (node (lf 100344237589254090412032012) (lf 1004407181514620964) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1941613)) (node (node (lf 1171471) (lf 3473791) (lf 1171471) (lf 1171471)) (node (lf 31339772796967) (lf 9298023796645367906344) (lf 31339772796967) (lf 31339772796967)) (node (lf 680003) (lf 103364831641620) (lf 680003) (lf 680003)) (lf 132507192107217)) (node (node (lf 1261056277933637640) (lf 1008905279020367907) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1414197357364789290) (lf 9297978767246163886132) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 1126021967398912154) (lf 1062957274937262148) (lf 1126021967398912154) (lf 1126021967398912154)) (lf 13872496543863466033208)) (node (node (lf 8486322021408760414342) (lf 1117004870861127756) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663171) (lf 9298059838636526469184) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 936852088934760504) (lf 15906676933) (lf 15906676933)) (lf 3211529))) (node (node (node (lf 13221666949) (lf 3539291) (lf 13221666949) (lf 13221666949)) (node (lf 3691421747) (lf 9150485867354883948574) (lf 3691421747) (lf 3691421747)) (node (lf 8707854107422429315212) (lf 720652915320127496) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104127639757)) (node (node (lf 14026924169) (lf 900827138461597726) (lf 14026924169) (lf 14026924169)) (node (lf 7010591510958326464662) (lf 7084360466799689891884) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 974931) (lf 801730904363253796) (lf 974931) (lf 974931)) (lf 66528306159669)) (node (node (lf 88521357615247) (lf 1008906383028650038) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738356211743) (lf 8855355988668131672116) (lf 35738356211743) (lf 35738356211743)) (node (lf 1040479) (lf 846777896021721124) (lf 1040479) (lf 1040479)) (lf 1007731)) (node (node (lf 128104447402149) (lf 1135030264486920288) (lf 128104447402149) (lf 128104447402149)) (node (lf 6912860231) (lf 9371954901322555981888) (lf 6912860231) (lf 6912860231)) (node (lf 15503777959) (lf 1062977068025610344) (lf 15503777959) (lf 15503777959)) (lf 3473693))) (node (node (node (lf 4899020807) (lf 3342697) (lf 4899020807) (lf 4899020807)) (node (lf 64324987412517) (lf 9298275992726942973982) (lf 64324987412517) (lf 64324987412517)) (node (lf 1712209) (lf 127552476479496) (lf 1712209) (lf 1712209)) (lf 9298240007367613317292)) (node (node (lf 10134659219) (lf 810740302842593320) (lf 10134659219) (lf 10134659219)) (node (lf 8120639543) (lf 7527136367765052981292) (lf 8120639543) (lf 8120639543)) (node (lf 2023575) (lf 828755800662409258) (lf 2023575) (lf 2023575)) (lf 16712114405)) (node (node (lf 303139) (lf 918841539252813888) (lf 303139) (lf 303139)) (node (lf 140200686117047) (lf 9372062981116543303732) (lf 140200686117047) (lf 140200686117047)) (node (lf 1013431976446263456) (lf 1044938478783889446) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 139105067180221)) (node (node (lf 352267) (lf 7379454321087469649950) (lf 352267) (lf 352267)) (node (lf 99135164195684672269221896) (lf 8855446073854818779212) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 136904835915977) (lf 3457325))) (node (node (node (lf 11476787339) (lf 3473785) (lf 11476787339) (lf 11476787339)) (node (lf 103916265447573) (lf 7527082322370501181480) (lf 103916265447573) (lf 103916265447573)) (node (lf 132505178595529) (lf 1071944681774759950) (lf 132505178595529) (lf 132505178595529)) (lf 1144046262788374758)) (node (node (lf 450583) (lf 1008900880973791267) (lf 450583) (lf 450583)) (node (lf 106115288703145) (lf 9371873825534146887724) (lf 106115288703145) (lf 106115288703145)) (node (lf 1007709) (lf 855785095008075832) (lf 1007709) (lf 1007709)) (lf 16712130803)) (node (node (lf 6641602578041397330052) (lf 1144021520621748288) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575613) (lf 8855364996966898057270) (lf 12953575613) (lf 12953575613)) (node (lf 8929278100447367282850) (lf 12617859114) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 140204578824383)) (node (node (lf 15906218155) (lf 9371720695450234617886) (lf 15906218155) (lf 15906218155)) (node (lf 8560262142083443753096) (lf 9298276029010826690656) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 9150666052579047833768) (lf 3522875))))))
set_option maxRecDepth 524288 in
private def p31086 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x166474dce9b04753c4e2a387850f12143c3a587490b6212ac2cc857e9e23046c787c12d1e1b3a3c3d84e7f81f639fc09c4f0b9bfa046a784c0fb1d5d3c1e1968d149e03041c1e384e09dfb14cc3b44efb8bca3a6a776c7c51132200c1bb4e458b6216547224eeb8cc21a62370c23f1b251ac63588eed14f2151c3708a7109f214bc2ab849b04751b8637085251dd51b86274853b0aa22114446888b1dd61aec78146d38da61b842bf4ecd8e02151c36786d90e863bea358ceed14f23bf438085470d761ac44eb815906c229c43c2853b0e6a1d0c7668a769d93150475cc34f02711ac637186db14ee3bb453c873b0e02151c76488db11ba299478387850a1e1ac47808eb914cd3c0614d834b1e013c1e2a0833306be299c6f0823f0f9a0c6442687fc9e0b2114446888b1e071cec3aa4f0184aa093477fc23f1b193bf67648d149df71e0c77cc66f0ce615fa77bc2d1054d3bbe29f8eee9deb22644214ea58a7e3a92779c54906ba3bc6084814c9ddf154442188991d4b1f1444b8ea49d7714fc75d4eed8d761b6c53b86e31d962992775c6db14ed3a9e2968ea69dd3150c7624ee7824a029c0a547f5901e1fd2772c375109621344054ee382361ebc770c8991dbf1f1409c4edd89f617bc3984edb90863b6644c88969daf14e4323876a9dab14fc37d83410ee93b4e3178a6c9da314fc37d83590ee93b3e1ad81389d9b14943aa888b111a21147634ea7868e3a9a765c52d0e6e03bc756c12d1d5a1f02764c6db0dc60cba763c4e90aa13b1627a8ec38a5e156a760c7751d7f225c44c880306e93af633387769d7714947408eab111612e444688450aa13ae617d87050da213d41af87310f0a1e242d8851d1d313ade39d8eb58a82040411f834b06321fe444687c702713ace2a18ea29d6322344454eaf8a820ce409c4ead909a224c3aa4eab8a7e1cdc740877511163aa6446889a9d4f14fc39b8e81111622343e3889b1d4b04e426487749d4713e47464ea18f7a04b274fc5b10f053a763aa85511c0f381c4454e9b8e02151c2ed857f0e9619bc3c14e998dbe175c2bf4e978d9e1b642bf4e95909a1f32749c7050e593a46704812c9d1f22343dd4e8d8a66156a745c84b109a22026f2c33f1bca3a261ba8e878f8a3a1644c88029d07151c38087849d031cdc3aa4e7f825a39f63e28e7b91321ee232fc5430cbd39e629b8e7789ea12ba73ac7011ce71b8c738c4f50e5939be092814c82eb00bc0ba4e6d8a6a0eac2564e6b85de13bc08f45bd8b7e16f42704e518c2e19fa721c70d0f091cce0b485bf1c850c260b48309056e13842df8e50861305a40cd83090e061cca734c8811ccf21343db42038b2a17e20f4c61100f6080c0f44e658b7619fa731c0830a3d398627d84e0888316ec30b84410341397e30881e49cb305b472c4e5d8b461bb272dc5b7038a38e22aac4cf09a2155272cc0e304f6214a72bc52f095d39563828e5389f617d43974e5180ae0672727c07f03cd205e1ca841b075110d64208816884f109c21a851e9c9b038c01b80f49c9707f40f446378d1618da724c3c700390e9e1ca83a68c6f180c31b4e4789e61382722c69d0bf5390e02b819e8e6716fc270472b8e5613443994e418c16195a3d2c8870f4938fe1af867e8f1b1e340004e3d872a163c1d44e3b82ce00f41448186885f13cc2574423885e108c28f47e5910a1f923b7c51908791d9e3b3850f0edd21ce02b84e090cf16c42fd48158b6217e23cac39507521b3440a886710e51e3e06d86af02ca204440a878f0f2a1f94439824505be1b2a106c167007208340bf4e3980a60672711c199033600342b781ea90cb059c71147998f3221923ecc8850fb106160b380410b4e0612430c8610c71215e2b1879910ad183e306860f0a3d38de08582c69c6700043658e330f1938a60dc81671c6e060c2b285671c5138de0018005033a15bc0f34e358fca38ce44288709c6318440f34e2f873601042d383b89c5b13d42584e2b8a6a10da714c19d088300340f3443b8882143421d4e27881210f23d4c8410f511f4e0b380410b4e060a30dc8750fa5021630d808503d1214e35982508f271e4c42985629c4b185c0f34e23849609340038569030d197e29784f10ab1196e32d85670cbd1d7e3af820b0cad388644c87c49c3f167c3b24e1d827a132c3e4887d106d386e1bc89df90f621f440345558a8615543c1851908a9180630089df147e173451e4e1990da20824f1c54309ee125c2ac46018c0227942e589e28c03173c2e88a588bff18042b285fe9c2f150c27884e09c2b150c27c855a9c0715147014e1387de0fa42704e118c2e1a02606cc0d09c1383e30c81e68bb337cc0a983ff824a00721fcc3ff099e0fe22ebc6150c26147a2b0c5d90ac2175a706c125010d382e293812b0a9e38263dd8e07911a2112418c403083d1e6e3cd88309c0b15141e1840508ea115a701c3c308b538062a184890a62155a6ffc6b704a11a1630b81ea8d071a142b786829bfb1f1444c87ae9bf71c341b54df98a821cf409d8df78eea37d63e6884d114137ce081812302a537c62cb85f69bdf18fc326857e9bcb15046f24ded8c82193c2bf4deb859a0cd46f4c23f054d379e27782df0e3d379619f8de09bc7378c5b682d11659378e17182d71639378608081389bbf13a42a64ddd81c6093a6edc15f02e9) (ReplayFast.packedGroup 6 0x210c44c88970de21cf47d3c3510ee93e962e583e29f47137426d82c29f4314dc3b64f9f85320abc14b4f9d8daa15fa7b0c53b0a4a1cdc7b04f9b823639a438f4eb99d723e662a184f11d850b064468878857f0afc26f82c09f2f1f0442688929f2b1cec36287549f271f3438d4df79bee04e27a9c70d1ebd3ae6538866f14ea139c29d85270aa2210c44c87c51ea6275c07d8eb89f23299c386835f1ebe29dc39d8755025a03a435d8547095e3e0628787849ebf151c7b24f539f0219bc53a84e70a76149c2a88845111a222c3dd8843113220e44148a6711b623742a4810906ba0544285809f1ebe29dc39d87570eaa04b409786bb0d8a03a453282f3095e12cc26884f3058e29ac0298f53076e29b423684150a1202bc25e844914dd3d7e5338f811de614743378a7509ce14ec2938551108a22343dd8f5f02593e3e17983909f1b1ba42574f8b8de20cec7604f819efe13c42a18f810ab53e263dd888d100a3e127c3ce8506ed3df629d8f7c9f0b0cdc1ba4f8381d204b27c0c52f1eff19bc53a8a710a7629a47becf671ef7212c426880b1de30bbc1bd450b8a22142c7784f79911a3dde3dd812c9d571bc47554e9d8a76139c2928e9c9eeb0a9c3f7c3190fde3dce44687f89ee322643f64f6f9db221da41ac899106a132a7b6c7070e1615fa7acc6bb0e3d12562a1849509ee155a406c80f10193cd644f882f90da20ba769c647092610f2533ca671da63cd40aa89d71ede29c4278866f14ea0b7c7b78a710202150437a8f5910fa1f247b54f658e861e127afc0ef14ca0c8c7aec6e90a6e1da279aca670cde29d453482d91e6a37944eb4f359da63d7c79a4f598cde29d4277887b0f661c7c08d86bb1eb13b4e5338ed313ae3d747b284e30a823db27aecf6f14e2150c7468f5c9e5f15041ac8f2e9edf15043378a7509ce3db62938551108622643e28f6b86aa37827b4c6e91e9d37a637a82d31bd13d9e27385270aa13d7653b85430cde29d42ad855f0a62126c24b8a6d0cb629cc2ff8a6b1baf18bc2e58dd69da73b4c7ae8f6589e229c27aeca6709c6134c268866f14ea149c7ae8f631e4e29e27b1c53b0dea1cf41a68f618eea3b6c2a84f5d8a4e14ec533866f14ea29a416c8f5c9e0f126c2ae4ed39e0e3b4c53c836114ce0d2468e4f078a923d7c5388e8d1e0d3d7e533866f14ea29a416c853b09ce149c7aec551109621344058f5b866a0dd2769ca671eb63b4c5384f5b8a7e19bc53a84e70a4e15444218899112e0d5c29f866f14ea1bd439e87749da719bc53a85491d1a29dc29687370a7e1bd41a68775112e226444487570cbe126c2488ed314e53d5e11f83189e8313ac768c5cb0e413b1629f835b1d79153627284730a993076243845a8f9b13141f146b18a62123c2ab466f8cde29e429f8ec50d6230747a08f5714e213e4396870514ce05644eb83591bc21f3442688a10e7a3b427acc0e91cad3ba62f28f550afd3b3e077812c9d8b3b147748a709d8b3b144eb80fb0cde29e429f85271d8e210c44c87c51d9d3b162a48f571d893c9629f86fb1e493d5e293866f14f214fc76388431132225c7ab8c1d0d6239c27abc66f14f214fc377870514ce1cf47924f558c761d1c3b24ea58b36060273dc73706a604b473d8ea49ea715241ae8ef31cde3d46091801c9e5f1cdc7978de09e9f14dc2574f4d8a4e3b1a7a5c3470a7e199c1bb880311321f1444b813909921de27a4c33b1e893d1e76380fb109e04e43e7c80f0f9d3d16425884d10160dda7a1c531092215627a0ca690cde29e47a08a671e630b5c7984f418d6230743828e709e4b0d5c3ba4ea38a3a1da260ecea31e4a0bec53380ff0cde29e4165853f183a0e2c1c28f3d14e205644eb83591b5d3cfe43e87f0983b3a8c79282fb14ce03fc165866f14f214fc60e8f3d1d8b3b145384f3d8a4e13a4763811b1e77211c79cc87d0f653cde38186ff0afd3cbe6fa8ed09d4729a4165866f14f214fc75189d7068e03ec74481389d473a8c7978f3582ae29c2799c88d11161d5a798c73d1d7d3cbe53482cb0cde29e4796c3451e313b8677088029d4730747514ebf86823afc76a4e859d0a225a751ca69059619bc53c833b1e3229c47518f069e3314fc2938f189e4f151c1b0814d0a3a1e1276fc53b0a9e210c44c80fb069e3b7a77acef50f89327e3a587490afd19be793866f14d21c0435888db09ea1cb418082fb14ca299c11f83491e5e3cb41c2837d193d3cb62a387851e5a1d241264f2f8cde29a417d8a6706920c04532823f0e02236c7978f17070a3cb2797c66f14d21c0446d830105f62994533823f06923c5c796837d19e53cb62a387851b1a1d0c1974f2b806e03d400a809c9e531d2435c4f278cde29a438086b11ce23c9618080ef14c93c8e05784569e4314d42574f1f875612aa78ec47b080a10e278dc80b1d2a04ea78ac401087d3c4e31787589d372134425466f8d621c0427a872911b6237478a88dd11b61ac438084f50e521cb474d8f1306de151c3c1866f06de08ea337c5b10e0219bc2f2857f06ca0ab435c4f1781c6092a74dc6b10e0213d439682cb0e520dbc46d88dd1e260ccc1b183071e2e3a6c290852f14e214ec78cc4e91dca154274dc8dd11b61ac438084f50e521cb41b784af095609cc2cc86b91d353c5e46e88db0d621c0427a87291e2b0dbc28787490956)) (q (ReplayFast.packedGroup 6 0x2bb2801c2eb20063cb458750038a76139c7b38a751096211c579884d10fa018c2e888810f663fbe7f7811e9d13406c4fb83390e86151c78d900295fb3a2457e50138a763d9c425884d10160cdc809501b8a66125278dc5410cee2bec0528f1aa02f09fc19450078dae1b9c77c4f8b8a7e1cf47c542ed96062c1c2e884eb05da1bc439e833b0e4221dc44bc8990a7e225c3ba4a658a863a323e2c53b09ca299437787c505da37867b385d114e11f16532870d0a762b5c19a900713f637843e288991086401480b5007a026202c426884b183a405a532c5470a761e143c183330cee405c421884b113221343e2880b2026390c5328afd93f6401c57e501789ca149c29d8f670a9e119c57e501394ca0b5656b82d51eb529d6293853b1e921542538ce8b0e411fb653a87ed15c6150c29984f90aae125c80987ed15c6150c53a84f90a6629c43a187010f061b6c80b501985ce2afa80bc7650e5216544334a718cde2b7453a87ed15c613e429985430aae2bac538852b09222b7a538c06309f229c45668ebd157e3b3c17380ef0f7a3ce408b4a7189da0b6c07f8a710f5e405644c8897189d404e53a87ed15c6404627c900f8a663fda3f6c66f14ea1fb411d50098a763d34792c8431132225c766c73d1d511fb63f68aeb09ea1d0c38088f911ea3b3474184e91e4a1cb41b282cb20111fb63f68acd09ea3c92806c5270a763a446ef4f258e0a149c75e8abf1d9e0b9c07787bb111a1ec408b86db00c61ca42f78adc9d7b1c1436e82f70e591fb616d87ec9d530d4429f8ebc989f1cf479247f98df6313c7d38ea90ff1402e2938fd18e7a3bbe1a98eef09763f3e25c8df6989f1cf41a68f5694eb19bc57384ef05e229d457185331f9e402c8068aeb0e863f444f78e43061e150c3378ae705e2055c2ae89e315ba17fc03180d5189d40365738fad8a7e1cf437887211f5a21da805c66f15ce29d457185331fa23c1c4f74fa98a8613c42ab4f078a86055c7834a7585e213bc7d48aeb20162b948048a7513dd402e29d82f109de17347a6884b108e213443e88810f661c842648a70a0131d0c293853b1c862b3407f8a710f621ecc446887d0f76211c767854f157e402456f8463183a2b82804c5390c8e1ba43b24f158d26111c30f8f14a00f029409d50058a8e19dc801c7830f0e1c341b24f238a920f0c2408f22a0030b747ffc6f50e413ff60578ae09c8715241b18e42983b152433b80af0f06136c60e4fa78e7a14fc7d34ffb813200727d7c73d0a7e3eba7fcc4ab1e3e0ec432c4ff78a863fd624d85569fe714ac7f8cfed06e13fbe26487209fdb04b44ebce8f10091fc63e4887d0fe2275a78dcf1b06e13f462778fd10f6a21b441084ef1f9e14cc27885430aae117c24b848515ba2b840318feb877a0f8a7f4c0e91fcf13d45344fe58e021cb27f1c47108e611ac56f8add1c0a2b827f0c5110ed93f7e3f38797800221043cb4fdd8a4e3d1e2a08f469c4b05ac7124fdb81f6046a7ecc7d307f13f5e29b8fd59f0612ba7e9c54106b23782625c1b518953f4607d82f114e129d6273854101f60bc453a4f6b8a823daa70cc3e31c321ed2718c5ff1a5d20a644c8828824305ac7184117824212ec08b4fcf8a6617342e88ae5092a2b727e6c35713ad3f2e3808ecd1f931ca47948efa9f8f1bec7e2c0ff1f87062c7ad82ab1ee2200a7e0c4ff02593efe08d8fbd9e72201a7dac2ed1f693eee406837a9f6b14ec7b38f9190962134405837a90d721b44354f4f8a72191c3b24ee38e06176c3944ec189c21ca42f783cc9d7303fc79e4e798a721d9253cc5cd0e4129de1d884aa94eb29c43d9887d108e3d32538c11b023e03a40778063157e2b74537c537085f1ba42174a698db63d3a3f6c6fb06ae062c07f84e905561fb444c87af023603a40778abf0dba39e2532c2ed06f1275e0c582aa91b711fc70147e390da1f8a337c66f14ea3ae446d8a6902b2275c07d8a6514ee14b42788a671f2229e2533c73b0de23b02532c8db1d7229a40ac89d70a8203ec3378a7509de29c41c08a6706463d4c5328a7905d203bc1a98ee294d329a43378a7514de275c7b2c33905de3ed2537ca6914e2236c2a18a67065a29bc53c870d06c63d927dcc6f10e6e0d145354fb38e3e0b06160888a94e3236c75c8a6714e229e47d9815906be3d4c4eb8a7701f614b42788f919d921f1444c87b911123e427d9ca690cde29d41778fb313ae3ede19c8fb581f63a1e1ba8e871d5d3ece534833714e229e453383631b5d3ec675888049f5714b40778f9b9d9e3c3408d4a7191b63ae43378a750de229c40ac89d71f0303ec7bfc73d1d830d4c6fbc53f1bed29ce2778f9a94e329a4537c66f14ea29b629f873d05de3e2a535c53f1d81237635d876891b73ae4533866f14ea236c46e8a710a76139c7bf8f8107020e2c7d58a790a8e1c347a987890f0a29dc330850f0e6a149474e85510d76210c4228899111a20a441c87bb11163e443ab84d309e604b409782c714d603a42dd84b3193e0ed4536862f082a11b453985090cee12f42238a6e9f5f15444218fad9132225c7d34f8194ce3dfc3378a7514e23eac53c835f1ea629dc29284e70a761544422888d11163e5453282f30e761eec3868547025a3a7407486bb05321f4c7c084b281e303cc078801c9f5729c43378a751f53139c29d85270aa2) (ReplayFast.packedGroup 6 0x4e62a08138a08313a42a7c53b0a9d3c7e27985351e3d1de629f87789bcf1bd46f34a778a6e29da74fc5471d3d3d0e2a18f429cdf15247374f1782da3c5a746c5471d1938f60168e3c9c9f05ac7274e5585fa395271cc1691c71214e0b688529c1f05ac7074dff82da37fa342c16b0d09061e0b381868303059c0c0418382ce060a0bfc16702fd067e0b4819e834305a40d041e382d6078a2aec5430ab9156e2a1855a8ab3150c2ac45578a86155a0cec1690339066e0b4819a833305a40cc440f873e103a1dcc39b0771115e2a284568abf150c2af43cd873a0f320f5c16b03d507960b581e483cf05ac0f344598a8a116222ac54508a9116e2a2845a88bb151422e478b8a8e1e2a3c1c5470f051e1e2a3878684a305b4128425382da094a127c16d049d092e0b6824a849b05b41264ddd82da37720a8c54902a1052e2a4814a829b15240a6414f8a92053a3c2c5470f091e262a38788891313dc2444e838e863a0a81fc35f1ea53ca63838f2883d305ac0f44e5b82d2396a042c16b010938a60fc8e289c0313dc7004df38a9237ca663c5c303660fe43e98cc69dd31cb43958ee30dfe3ba281ec4fb0bde1cba77dc74b0e9219cc77d86d30e55054e2a48152a077196c3178d02a0730f142704c6195be196c3178c609ba718bc6e9502fa06e2b841fe83fb091a0e848178adea06f0f0c24083fca06b196c819c62f1a613ff62358ffd1fc540c656f8ae1205f18bc201841c9e7703fc6efc4e90a76047c79d8ddea05b101421e502b89f640a62f78728a04f03fc1554a778dca29da74fc70b1d3d408637286d51df13d3637886f515d62b34789c7431c8535560c58d549e2318ec7b64ee78a8a0f0c2704ec786ae3d8275ccf730f8d37862a48ee68913150c29884890ab1309e29d82db1d71222e2968f028aa314b429d8551108a1eee44687bb10ff14b409646b18a861ac23dac2d515d214b43378ae70f6a13c42798ae315ba212e29d8ec70f67212c423884d10fa22043d98fee8f6f14ec7a647b595ce19bc17882d515d2309c6f08ae50b9a1ed441090210a5e13bc29680fb0f6e1aec25780e91e211ede277852d0e4621e4440888d109a222c3db811b01d239b47898ade904314bc4f147b595ce19bc6f08ae50b9a309c56e852f00c613bc178887f0992131408f87b50f6e21b4426882111020f843918ff587421aec25544958a5e12526f0cde10a8e309c2978ff4984f2b9c277866f05e20b545748ae30a763d344258847109a21f444087b31fde2b746138ae50b9a1c842648f3d01d20cb47368adf0cb640963178dc4984f0b545748ae715c614ec7a68845111a19bc425884d1102211c43e87b31fde2b7444587bb1086226441c852d09320cb439d812d025e1d5c0748e6d15be105420c8c270a11408e05380ab00393fbe27782f100c617447f7407d80fa049a40dc5091036226441c501f8a761542801c4e720053b0e39d8e9c9bc32b9c3378aeb0a7e1bc417884ef1d8613c42798ae31bc22b72761cae715d60b54574901f1d86299c810c15713dd299e07d8a6690ff13bc17885d11cd21c84263887f110221b442688210f6e0f8408b83a101d212b2734c4ef05e2018c2e8811f1cd21c8280fcae709de2bac37882d515d22b8c809c3511ec1403e37887370a5a1b14801c71f10f2223444587549d87150c7614fcb8c16124432c4fc784fe0c1a16ac2d504753f162a080fb02713f0e2338fea9f6b11cc34c4ea582ce3a927b4c6dd0e593c6e19b837694d314ec7c88f4c91df03a4257481f8e8e1d142bf42e188f610da16ac2e109ea0b5234ec87d103d0bb679d811685c30b54176870105c217bc7b442e18cde1fb416a82ed05c21d0c74183330e02151c3c18a690d3a390c8078f1b13ed1a763f682d505da19bc34e82e18e861c042a3878305960b8439686dd0d9e1b6447688ef1df129a62a582ed05aa1d0c38085470f0619dc3398e8314d2390c75e815d065233f415982ad09c20e741e680111f9529a616a82ed0d3b1c0434e87290e621b74183469d85aa0bb43a187010a8e1e0c34e8a690dba3dde29b876494d30ca41838da485db0b543f6866f05da17bc80d82eb14d22c1c7da8f7715a53ed619d8fc694d30bac2f78f2d1eee2b6c19a8a689eef1c147b4c6db0e5129a62f780ff0db61ca43778fc285db0b543f6866f05d60bb4534900f160d29a63f682d50cde403c5344eaf911a03a47bb4a6986760bac576806314d203a408b8e898f6621f457ec80706e90bb62938f2d15e6018c53480e915dd0b5616a84f305d91f164eb837085db19bc3f682d505da1d0c26884cd0f061e1419987c509e20bac5818fc51e36390c4fb42ed89e60bb23e1c80f0f850bb680184f105d92bbe787811685ab1fb433782eb15de406c757874305aa2c0c7448e431f890b56757874305d614ec2938fb505aa40144fd833915f90b563a18e4305aa201444687bb1d9e2b1c3748fd69d5f406c1758eaf160e3e2c5814eaf85d63abc5878a7589d229d2757c5270a763d9c7c58845111a1eec0968ecf01d23da45654aef8cde1fb41759013203e1f148078aed13ee13b403180fb023e37f475747c58e863ed43e28aeea03f400c80782eca02719bc3f682eb203e1d0c7219013203a2c0c7e2cad3066e1bd47e250138f8a404c577501f8cde1fb480182ed203b14cc78342ed85da))) (q (q (ReplayFast.packedGroup 6 0x1a6e02684c701fe2b34767887f157e2ba437185371caa2b7427a87051d9e2afc37184ab0e5e0e842e183dc80c31074283875680a3014457184e9009a08dc030887d208221144138c8900b613d40268ae50d36044c07f8acd05fa1c146578c451b521b6c29b84ab0e5e1664725c03f07711a6e572806110fa410442288271912212443588471e722b7c02d804d02360b2c6d48add01821a6c1dd83d3077a2b84775845a8d370b2c820884910d6211c34e88451d1e210c29d84f51d9e2afc3718e4b0b860f741d084ab0a6e1a6c5744e4b9db21cbc3778701106a2bac28286670ee536a627a85f507fa392c26d8ae90db61cba644c04d01d203bc08a8fe7157e0c0c11b8c4595d22b7c572865b0c5e36a2030c87d00b601346228add09da018243ec4f50a4e1ed2030c4f500c21ed674c8ae280c3013402d8c4515ba018402f8535182e104447b88f30a9641040ae88431052348c73f811301fe03e456682fd0e0a1ed4644887d00ea000600080949cff01346228add0a9605746919041108e3ce434e88451d1e14d460b84f502363b3c55f86e309560e841ee85c305961b8c3954d2387760ef457080af198f101422b4ca18cce0d5c3bc4c618c3e10f2622c3ab0661305e27a80e901de3c54257481d81f63b223f6c665088d1ed604f80af028a2b8422686610cda1e2457543318bea0fe2000c0010f4d04ce1e183f480a313d474c404d8fda2ba429687b509ea19bc1988add00c613b4026845f00a2121c24d8ae115c60ef48208f3b108e2b3434e8f390e0a0f8c2e1873105960bdc08b80ef157d014663087ed0cde1ed4574852d06622b74031804d09da2b942e7881d07423c04663404d98c219bc1988add00c61fb4574852d0f6a13d432f8ae3182e119c2368ae115be14d4202804d0872348c25680890f6203a47478132809b318432f8ae306622b7460b846715c211b456f84050cde018c1db8c4900e201340288456982f318432f8ae30cde0cc456e80630fda2ba429687b509ea305c6228f3b159a1c1476f8071006200d479e8ca098c30cc456e84ed0cde018c3f68ae90a5a1ed473f845f01863184243849309362b8456f8ae302ba100c1de90411086211c414869d1e72111c1ef83a11a46144479d8acd0212054c1b1866d15d53cee16d8f3a98c339fc069833115ba13b433780630fda2ba429687b515ca173c40e83a118c23c0622f85350922348c5718f39108e410240ec45f07ca207434e8827108e153c5718491090a40c273fc66f06622b7403187b509ea1fb4574823b1e023a64571815d08ce11b45708adf015e14d4202845908ae198433b83cb15d61cdc3db8843108e3b6479c8e7f076e348a780c33115ba19bc0688f009a4713d42558d2309593cf607784b11e2b1b8c55f4f0180c63172770c031006a12b276fc10b00a21382740c5350aad19d61da84aa86631fb457483310cea12642468e5f95ca331e81a8ade8ceb0cc43da84f50cde197c5718e5f0bde331c02d80690f6e34bc69488471e723a0456f846315c20f0c1fa87d3199a06a466d80bd033a19d47014e8189ea39b478f8d2381d21b8c80c8116998f197c571866f07f240dc1d58ae115be118c6228cc71a45397e32f8ae30fda1ed45728e811a522b942388fe315be02d472f4e818cbe2b8c27a8d2908e211ac56f8ae107560f0c1fb469b8c5e1a6a198c7ed15d214b43da84f50662117c24c8481091a125c5728ae115be2b8c201862f2082211474788271d6210741d087570eb23f046e9c6bb078f03a425843318f6a13d43f68e9902ba15246e980d10bde13d474c8ae311f20ff41fc903709ba136c1e283c707562b847608adf08c612a43718abf066203bc6594dd38f6a13d474c815d15c61fb45748ae51d023ff40638e5f15be196c6e94e998a5e155a740cae50fda2ba429687b509ea2b8c0ae8ffd0f6e2114424882710d6392c2e1869b0c5e032c72f8ade9cff23d447c87770ee60ccc37d85d902122b3273dc1050039397e29a83ab1e3e10ec21c859d080e195a725c3f9206e0e841d590309c4714f478a4e0b8da23a626fcc5252005226660e9004911b14b473d48878a763cf2442c53b1dc11e562a08e7e8b1f163c3ca478f84b61e3a2ecc5490bb121f629d8e0a90f71bec7e6487589d23b7a436c4e71ec5217e2968ece90ab0d4c6fc41758b2605d2428c52d1d01213629d8f6690831524780483f82d6388a31bc5810c6d20f60b58e5e902f05ac725480f8b16205a220c16b08811d7e306875e8277150409d45538a76154a122c16504890e961ca83a487530e541d4417982be05e2224c53d08911dd629f8774826f150409b413d8a8204f23bbc53f0eed1dce29f87728ef714fc3bd444f8a7a113a226c53d0899111e29e8446889714f4225417782be05da0b9c15f02e51ffe40787fe906f213441b47c1909a1f02411c84d1045000643a80009027221c40947d1910e1f423efc86d0fbd132e43e84ca81bb21f406e483b90fa21ea3f5c87d0fd51e464468790904f223441347ad91321eb23fbc8990fed1f8644c87e09003200442f4819900220623d0c8410f41158e44285628f1b22143c6456390a2158a41cc8550ac5142641f8508906f20f428447ad907214223c8c83b0a11132e41b84ca81bb1eb406e40018f2200027bfc6f11efd064e0b081928a9b14ec2a650438202) (ReplayFast.packedGroup 6 0x403e263811ea01b022421f4fff8e1a0d8c3c54f599eb212ba70cc6f11c313ff600780f49fc71b8c181872c9f4b1aec3964e99905e1f2a73dc2e90236397e264871e9c3319943b94de1880e15fa696cdef080e10da691c70904921ae262ec5070ee531361d983f6988738847e94c178afe102c338845495d713bc174900e95d31cdc573c6f10ee52b9600a80f495c7131c38c811e95c31cf456fc6f10ee92b76336877891df1aec47744538bae114c2074acd85be3ffa55fc3c308ad27be07f82df023d23e63788f6091eb0ef422448f38b3a195a440c4070a3d21be0858e7a80a33a5409e404d80a2117c775804c8c6f13e42ab404d809a08dc31b479b81f604da38bc3ab07f118de57184e900a22b947f18ffd013e27bc07d85f58a4e407c4218e21026d0446037811082333b6c80f411189f617d481b40bf9e6a111a028ce19017e126c572849715ba044457385cb090a2b8424880510c6e14cc08c82e9157e13c43748e8d188a12ac57585650ace1664332867d1a59046602880bf1c32124456f849715ba126c572848515c213b40888ae70b9618dc38b81190a7a100c08d84c1099214ac2788e8d15d61c8439e883711011c5e1de84030f5e20a4223866515d613c474646379c3202fc088849b15ca125c56e8ae70b96121457083bd09222b7c2018ae90c5e19a42238693085f1e6c43741198936124408c80e90a6603bc6918abe8223386405f849b09222b7c0288eb30cb62b94759903315d102fe05f88f2821f149c09640bf982e3864028804d11ea23e4087805b00ce01ac03780bf1bc22b8c2748e99108e1a7456e81111e72210c29d811f05d22afc31b8ae90232121c57083bd07c61c5c38c88350a0a3a7208cce5f15d1044623d849315c22b941de8fa4821f014402680ef157e0464088810f01fe31746214119982e2b8c70c842f189a03a407680eb01de2afc08c900c885f03bc55f8e99108e1a7431b8115085d046657185271c32305c74c88471e7220ec4228827108613a429d804d05960bd408f8acd085e0464574501982060072806c051022a3422802c6f11ea31cdc3ba4de181ee03ec4f78de11ea2052a60bcae3182e4032801cfc10ea93f5e42285271ef1388e3348e22982f2b9c02680e91fae0b2c0778abf09ea3f9c60b86e30a6a12c4801806f1c5e0cb414c5003982e14d40748fe71fae0454028804d046e2b7c5748ae50cb618bc6234fd781d2014402680ef157e3f9c60b83030a6a08dc56f8ae520762ba27c6c6e909653d9e20284549e7b19a4226455f89f2157a764c73d069637da70cc0511a51317617a8acc81cf040c073463789de03a429b86e90c6e12cc27983a115ba0f7c1f283bd0b962b842438ae4989b0cb462c405181ae014247bce19023d23ce8068ae2906312cc71782988c6f03a407784af0dd22afa217c74f0d36211c79c869d108a209c42188290a4e13bc47b88f3023603a407780ed01d610bc29b8abf15ca1ba424c8487092612cc56e8ae115be0e8402f83bd1062100c04683dd083a111c3cb88630c6d046641484ef11ee23cc37a8de70e421aec36186bd0b86046456e805f0b960f4c1ec85c715ca20d424384930a062b8456f841f083a111c046860307a31e5c41c411989e612642588ae507ce40ba028c05115ce13bc79e83d1189a055c29989ef01f6317416f82e9159a2afc7b38fc50f923ce408c80e91a4713c47c64c5d989a0f440288ae702ae27bc07d84ef18b73b2408f4c4d87a2014457384ef009a23d447c8ae302ba1a6c42188471db23ce462682df159a042462d81190992317405d806700d61764199836315d61cf43ba4c5b80a22b9c5718c4d05d22afc16f8acd05961a6c423869d02ba0f4479e84ef009a23d447c80e90a6e1ba425784b3099e13cc1d08add07be0f941de8d230e322b847178c5b015e115c14a806700d61034123801c989b1a6c4238f390d3a149c1e88f3d00a22b9c277804d1bbe045c26380ff01d203bc5668abf05ea1ba429b84b3189a0e8403783df15b90f4677583d09f9b3f1474a88a11f53199c3bc4f6786660d6c7a98aea9ec71c343c24f4d89ee155a764c7af1b9f388476443d1809a08dc1e84cb987a620d21e8cae30d36211474788430a76057402d8f3d00a22b9c2778ae51ec6045408982e9157e3d9c56e85cb197203cc7a68c371ba220d41e88d231b9e16641dc4f678dd22b8c29384f31fad3d8e34d88471e7220ec4228827108620a429384ef085e046c26384c90e3e1c8435d85c30b963d8c56e83a109e63c7c81b8adf15c2100c20e868b088d10be29b84ef01d203bc76f8abf085e2b727b1c5c30b960fe456e4f3d865a36f271bc1951c6d3c06780871a9dd714bc7d44edf90763b7c77583a10d7612ca78ac0410b4e061a780c4c507b93bae2e587229dbf1a7441d85cb07ba13143904e9989de154a73fc7430f0536a68108782995f100c223487d8f621ed6747885e80a3035c028469b8a4e4102028c4f50f6a32bc43e805109d2410442288471d1e1a7479c8da90d3604626d4c87d2082211c34e84e9195e014427a804d01d203bc60b8abf0a1a1b8c25883a11b522b741ef83bb077a317457080bb08ad36a603785f507fa136c3974caf90fa014427a804d05960bf456680ff1bbe1ed2028c0d700a1322627a872b095612bc2f58e4a988b12ac25780f30771)) (q (ReplayFast.packedGroup 6 0xe3466a4e1f8a6e1b9470f84aa9f37139c17480fb1f3535d61898cee99ab335419287430f0e44f40ee8cee9a7735d412b8d3aa1cf439c390513d8c2e079266accd5064a40fc7af84d114ca0c8c89e8ad322ba2af2538c4e70b9a29c480f515d8a4e42a4767513d871239be16f8d08861b08cc1864cd5a27a0c941918e83207e335456b823f158d33567418323207e3d7c26f8325227a33548b98e6f047e45728b9cb1d1cde078c0ee838919be095c12d8259197a33b48798c9899ab40fc7418323227a3d7c2688a6522e20c943a1838922e645e467f8cd5163a0964293879499ab33fc8ba829f04b233548a5800d22b945e61a79172a2ef072c0bf51758a4e429a8b9ca0f047e28828b8cb51047e2e0a89ed03f064644f467d516f8032006c7b6516d815e1a028b5c5a1030145a6273901ea02b405480f516783ba35fa8b2c5370c8a1b943b2515d958e078c1a4915ca2c7112c27e854ea2c30d24671515f81d243628aec1dd19c502c626e8103020e02c422b515b8a46153a8acc3611e21455e29184710a9d02c6058801ca2ab1aec76151538d763c7a8a8c3491b5d453e01e84b2a29b00f402084ac8afb15cc2bb86808adb15b4004857d01ea1bb4257514b83421c2c2dd878aa13b40543db45f3875617ca80ad015108539b684e901e9b531dac6d4876894e70ccc7ee42a989e63c7c73686bb01d229ca0b0c16102ca0aa28a4c86b0d2d0f4e2e383d2a28f14942a7514582b63e628a1c4ef02354506283844694e71bd45394f5989563d64257513f8716156a89ec24d0d6e1ad43c2513b895e12ac0718f59807e03d2785c6f509de3dac3e48f0b107603a47ac509586b242547e9513989ba041c22b840d003944de22d845909ba44d628d8152a1b313cc7365023806e00ec25640bf8cda0ef420180bf0ef53c4689290229b531d0c7888da8a047408c1ffd12502a2053c08383fe90733db43c445038cee2d2a20fc4e9203d0f4e236852509d214ec6ef811b00420f4c02f83d9106a140c251841f083a189c86c8838a26720043eb51318a3210da897cde707973a2c3db40ad879602b422b512d80de0fda895ca0708c62822894c21f055517ce03785f291bb148446e51278df63d82892c12302060532891d0810749039e09180e6a243093435b86b30ed1442e39d910aa23f03ec868511d8a72194c3b5511b8ba601943d0885ca23321143db511781fe43427cdc0ef0a4e3e6a88ac1230a3d444e07f8886a223118c887c403089544362778e7aa1fb149c4364de99bd243f47b550df81fe437a80cc10720311fb62378403077a1fb22aec5310ab9442e11f834b0fde37a2880c74322014426819855b1e4f13442698f26a067144428783612066441e1b08784a20b13443c2448f8a62123a881cb5b0b962ce2880c76906fa3d7a2aec4910ab943fe317873b0ead37a60808de8881f103c28f50fd9d2a1fca87dc6c51d8537a61a58de8a1f3149486d5043906e224a785c1011e16410a30dc61b0f4d43de31a87568be717cc24c83f8a1b71b1486d50f58a4a21b2879c03d21e316940c34dcb8cce372a877c3511a390fce07d8f0b1f890fae1f983eb09c116d62da85b309c142c62cb90b0a1db37246c9825f1a91225e44b854e86db15242a3836ca1d703fc08d50e99d36153a873ce8b0a9d439637886f5170d438e277883b1e721c84264811aa1c300140f350df81f6288286ec4830ab91fd63fa88a294e703fc539448f891e15727b7cf6f189d436e7d98f94a1b302343cb50d78a5a04ba442c33f020222141ba50d585a23eaa869d0c7108943460778886a19f1fa43cc8638a14703bc85150cd869e1e5276ec2fb0e0a3b7244bc8971085432e3e087fca19314e43238436a18f3a3c76750c5847a3ca2861d0510899430642190bf9db23e9a85ec4fb0bde0fd277dc7010f0a3bec3c44fcd86b63f3285dc88b1d621f1a85cc2f10cdd3a4e17d8e92a16f3f4c74a88a106b21bec7d450b581de0ba444350b381f63dfa858c5950ecd188631083d0a15f158c40850ad869e3f72748ce910f6d42ae43f90a99c121eda853c34b0f2942967b58e2110861eda851c2d10235428635d909f9076379a84ecc431085426e1cf851ea13319dc22a50979c42411242ac6f110a942566fa87789d9303ec37d8ec89d8f1bec7634ea98e6e3aa2849c5b1193d424617d908f8f0a1e247f287310e961d242d885970afd42361a588431c42410a845c039030d42263788fa68bdb178c2f6857ea10f210c842ce211039420e0c180030339420640c87d6a0ff19ec33c857ea0fb167c1dc507b879a138283cc73b0f5941de09b87cb0cd220bc22647ff86321ffc44a48838f9e220a83ac12d20e7382480f50719d36407a837c6470c8a0ee2836c4db07f941ae1e18454a00721147478eb120053c0629a8f21095a1aec1d08f00a0d320ec34e8f00a0cf224c74d9040a0cb19dc3c14f118c8a3c42831c4030f5941861de8caea0bf174480048618ac62182302c6050f59417630f843ea0b71d0c82cc7010f05415e074887ea0ab1bec7a850538bd615fa79ec3bd1e7941464178848a09f182c32c504d8d76222a825c363029941262f8872aa08f20bc44f8778a08b0d4c7e2503b80760ee281ac4471e6a1dca819c4df029940c617a8d08a05f0424386836305852b8e27686bb09660e841f28ae307bd) (ReplayFast.packedGroup 6 0xe74724527385d20b7c589527181d2423a86ec86f24823b9a7fac5cb16451c8e41d869d0e463fd41ee431f85de13bc3788347063d108631984208aab19dc24190dd0aaa155a937c4bd0f2149b63868782a4d70e84934c6bb23d9499e7bf8b30a4cb1bd416c871ea4c716542fb4fdf9fbe091287bc52921ed49861a3833f170d497e2408e02a4bb172c2378698a4b71194052910e827b1194052813d1d32443a92ccf7f177d495e20188290f5a495625e8caea4a70ce41a98bbea4a319dc91547ff8ffe3c0a927c56b0af61bb2388c5730af61c44904474d8af615dc1cf874ca49b15ac2b985f6a3cb15cc1ce8577073e4792925c2c7057e1c2412852498d3e1e0a923c2e905be2c7a18fc71f221221da0b2c16302ca0c7a922c03d22fd31ce6398290a487038c12852418e1e1c246f6523f8332066c02a85bca47b1ba4418523b85d248e616f8b209f2713ac2e5846f1f2548de37880fb1cd148d626884d30585340e1af8f629947328c681521f8dea487a26ac5a5040e1352651cca3022a311a919c2bf058e041412852318e1a1e22917c54120f148b6231915aa2ff16840c3509f8de20d6c8bf488fa13e223a915c48708b148a616f86f510763cfc6f382a70d7608f41494385870a3452913c5450786391a912c6f11cd1225e1a88896a1ef1cec87b522386a62b82910c4631761487e3788b8c9cf7139c80f884710763ce473d521d815e053a054c3c3015120c625784f31061486e0ee831a9ff313cc7fc517fa2fe1dd290cc523083d485e16f82e916350b06160871c86e70cdc33483730d3221ac4044c338de2199c1a28c32a21f19a48874fb19f620dda90ace9908910a5e11e82969c2f1c3c1e48e16a42718bc3a95211868e3f126fec33901f63f146fe8e6aa41f13bc1778720a41b100c1de9204a4171bd43788b70a4130e74270520182da05a4162462b867248021d1c46f0c560e8c20e471d8e3a12e43914f358cca1de479a910ea40f120455f52058de21cf43329034a40718bc31a89f88ab312142ac84cf09a6115c28d814aa4030cd419d8a24a3ff149c7364cd58dea335287fc52921fd428e07f90a29da3139476851d18c224742650c6fb19412b362778acc93df13bc4f74fe389ea3f8a06ec4a301b947f619191f09dab1cdc76a5177806645da8fdc07f03c5412e27c8fe482eb0424825415f82be05d28fcc1ff1079203e015880ea21338847e2508f89e2423a879c15922110a3e14790f28c6f14cc31b4a7789e629da8fbc73d23eb0cec56f51e186321ff47b98e9511364782383c70b0e0e327c77c878688a7119c1de84468103147c0408452a3e7100c8cd51e787360e742b9856b09e6479a8f8c6dd0ecd43a68748892a3df02bc22e51ed89e214bc25551eb87360e7c2988491086d47a61cd839d0ae615ac27b849723cf0fd41fb806f0bf11d363a6851ea3cb19fc22e51e38396060a8c0d181135d47861a9877523bf132409c50c9892643228eec45f217a43248ee846308da260a8eec99508ce2602864c39b073e43228edc487073e0e7484c51d98c920c9c3b350bd87360e7485e51d7839a13628eac4f50959434e869869aa3a7042416351d183fe196240bc07b102d46661779142881b05ec14840a98152103422b460da33219543068782826711fc099508f8a5e12b2829c5e120a51d6627c8701211d1d4e3a984ff0eb13c2e1a582df1e1545fe27f8f469edf13bc7b78acc9d0b0d3c74250838b6e06e42cd90829d0b151c2a4834906a2289260fc1e303ca001460f4c3386f23a143bc436b86de151c2a4836b186530c601c917e983f159c0c14c0d80f6078a26cc59b09ab00e40c144cd983e135426b84d9099a30c460651cf8b6e066a8e6c00d03cd472e2db82b1033507462cd81d0a3931e9404a41d183a2471e0198182a38b1e843ea51c38ade1962618c1f5186147061a58a34a37f1abc06d8244a37b16ec0cd51bb80a60662301c6030c71013e027819ca373013c0cc51b7809e46d62db819ca3670d444f44f6986023da2619c337186546c61b582c2a35f0ce47ee4eef8a5a1cec77751ad8386013c2dd819ca35701240c945ad8b5a174a8d4c6430afd469e293812a8bb71cc439685db0da50a962dd8e3882e700a40b942a3854a132415151a58046376a8d1c61103fe393a8d0c0291bb5467e07782e7110d46763368776a3370ef42338448a333182c32a519789ea14dc36d84aaa32b16542ce8728a28f13948a3519389ca154a8c8c0532295463e25b84c7231b153c77a8138a31704241ae815502a141a627585cb20d1411e33287ed0df6411a8c4c5271dca407a1f8c5eb0e5d00d601a859907e20ee28c3c2d11705452627391490aa546164358848a2934524424517b8b3e168c3b34db98a7219343b54d7b806201c26a3c4570d0131e68bd8d4898e70a64071825298e331e469c8c7303e231c269cc1f31a7131e663c8d4703de35ea63acc751af207cc6dc5183802e002c04e5181936e172c4c4517f8b42060a8bec7431eb945be8b6916f131611c44c0516f88e611b44ce516d935e262423489a280fb14dc03e4f5f862635fa66ac2dd14e101f61168f5f0e861e1c66a876b0c16134470f916f0e16136c2a386a10cb21a0423d84050a3e115c8b6807ca2f731ec0f78d7ea2f316940c04d3983ea34e28bac03902fd45ce11f8d8a99ab)))) (q (q (q (ReplayFast.packedGroup 6 0x220c5dc42239eca05cc09585ed14fa08a437482551a5a0bd48568bb90b960d3c7708fc50e1a01340ee8223227a33ba111c7c71ee63a3c0ee831b1f8203a479084cf09a63d9c11180a5175d29f627780fb215a2a64178806318b517b60958f6502e61c4c2f685f3091a436478f91e70dd23ae42f18a7c9d73002400c80f48be742b45cc45ed82e61d0c0958f65259a45942f985ec91ef11bc90648999efe2eda095cf9902550f963a18898825723dc09580fb1eca49640b987b7108e211474783e51eca3ae40878f93046e48968058bc487cb03ec7b2925901f63d947ee90b507ca0d6c59843e581f61edc4228e8f1eca05cc97e810f01d229ba095c8f7244a13bc7b290ad174a0f9459482e901de04ac7ed43e582e63d948568ba50a56433437482550a6e13bc07484af096613441d0834f1f8a1f2441d869d246e2ee42e5846f07ba13141f281150e4148de09a8d2d250d3e4e2368f390d3a20ec29b80e925ca04545718f92825714ac3d88e8f258a04aa912cf6525fe05cc8568ba517322ca42958a6f01d2433247bc0fb1eca23dc97a83cf246e14ac9808a99244a2efa980cf6525db212c8058aa094fb1c4c53e502181f6221c92983f291ef05cc7b292ff25ea408427780fb25da172c8568a99174a39a4178806308de131447b52eda5da2ee2810cd2d20414bb63a192ed1fb94bd67b292ff25ea05ca97fc4ef01f60ba407790d11fb62e943d8852b218d4bd627790ad15322e6459482f125ea29ba976c3331ec64082966c1731eca1c4c8108d2d04aa0ba496650218e260c3c9768d089a5b1d0c8b2870d0f0a1e0c1998fdd12d2259459490211a463be22f6cb9912b225547ee83330e0d178e29c848d00de3c7c1d586d507f2178c69685ec8e0f1c1c3c252fd9efe2e82770c45f08f63b845d752fb876e12ca97cc47308e22e5297bc467176129f61888a7d1a1148de5d68b95246e2a5297ac0e920ed4bce1a9834b16e129f617482f114f94bc676c909ea5df07c467052ed85e20b7c54452eb94d64ba696c8374a5cf0d0c2aa4df19d3e498c6f88764a5cb11cc27585371dbd464e2399192a5c711cc2a951939086464a441c8831e813ed62e58fb4a0e341c440552e18a72026c3299296a5bf00f40bf52dd9a4637bc3b64c49989233340d38cdaa5b705b40b482c8a5b3201496bce8f1f814b568c28698a5a71ba472b52d18d76395a967c0ef07e54b36684823706213e863748fa0a47b14dc91e52cb86860fca960ce211e114a961998f52a51f1d0c7a750318a1e1e122cfc59f0b3a12aa3f8c10106aa1fc47b54ee1877a029477041739eca05cc8568bbd0aba40c283bc34f07e540c67b2817320622f0c8568bbd175603ec32f8485176a0d3c09e503182e63d9485690311779417e23483bd014a41da0b9cf9902e538c643f8dcf9e1a3f6a247c59f0cad05ce24790ad01f63d945dc8dcf1c62117c23d848d175e2e641de92c10346104468a832b065a09540f6809b02f631bc666802902e61f543d4809500ea41da718cdcf215a1c4c2478f6517723454196809b0452082c54c843b0b9a0eac7184dcf9eca42b42478bb9174a03ec87f8dcf1111206e20087ac891f417c247905f103642b407d8f6516d20b7c37a82a9173239a4952505fa062206c8568f65174a417c5b44f978a5a3e5a82fd2cb1ed612643e48b991076417c952481b9036123c94752b7a1b20a1c78f528fa15a3d9494782f1254b08dc54c528f903642b47b285350e76124c2968541251e2ca49528a9905ea303c67e881d065a1f1c04d864b256e1e42952c34f0f2a3f1407487c921b220ec79c8fef1731206e40d90318936197a40dd0ad1eca2e947b290ad10353e5e31a92af1f2e1d5a40dc52d09de150439d881b103a1f1c3e48e8f1d624a9434e90d710fe222c3ab845f0932106c08a871907ca2e6240dc73b0a5a03ec2a0928f16524b2c22f8499090e2e645d78403103640c454c481b89de39a42e88063097e206c7f552cb8e76150495287c71039331e23d8cc69aeb35d467d52c989de421c94c52c78d7612c2962c093258708a402652c18e2617fc69792bf8b96174454d52bd86963d1a854d0a921ad4aee2b78656a57312341d584389e8f14947a352b7880210f275cc0fb1efe2eb23f1ceb90635088e3e387cb1ee61f8c18b8223047a0624162505f89d6417a95ac37713ae04ba959c02302ed4ac62b18870a55f14ac049812ea55b08f418c52ab892610ea954c18b19b54a9e2e383d0a54b14b47478eb1025e1d5c20a8419182a1e42951c6eb076a12ca94bc40508f610f28a6c0e921c53bb63188d2a9dc319a494b4751883a49ac3a8404387663b84811914d0085155677681388907155433b84830a1a143c22a84db0f0541862309060a543139c94c4e4988d21a62034c3ab09e6392403483f6a53f20b4226529d85de0fca94dc73b1f621d5294cc525203d4a5e34c842f0899397e25d8e5e9cbb12b472e84aea52b10540975293868604ea030c52900c14a467cb812ea51f03ec2778faaa51b1f0c41947238b9613ac41d8723098a3d02945c36f0656345281cc70f20714a260528448a50f1d0c942c3650f094a0e2948f02a50319ec33c927f8dce1b5c2bf527d89063baa93dce9f0bed11f627b847d0aad386e70d871ea4f31a741ee52778b962b3272bc4f11cad49d62628cae9c93) (ReplayFast.packedGroup 6 0x5b40b482be8b0b161498e53b58a6a0eac21b53b39b8e35fc10b8d649d8b0d6c7628df502710bb6176901e9dcb3b943db53b181de1b1488653af81d2395a95dc56525754ace2c892b2a5e313842eb92f0a75b0d1c39b8a6b2757132474353a989da43aa730c619227a1e0a2d9c5b30b6a384c27a85fe8bf317ec2fc87051cc14e9e06580b902954dbe27a853726dd4e96057918aa74736946a481a51ac941ae6e487191b813a960e68ea48ce319c483553a1859a37929cfc20522ed0c26184923ea34316340fa91a0a73b20a476c8caf098a1dca9cdc2fb0e0a0b0a9ccc2dd0fe14836296920ca72f11c48205395869e14b439d8fc50f8e3a3c7b98eb121ae0c6c0f98756a7271fdc9c450f789ca11b487b8e079c0e456a9c8d38d1141404e27386f12025478639e835323c14e3e07790aaa71b3a6c3db538b8a5a4cb297fc34f24364bfc3fe53898e76486a9b5c73b063147c61bf83891b4d3d8632491f091f3139c47c46f9868a19ae39b852509d24dac80f8f611086211442786f90dee3b64758880d0eee1d5c3aa83750cd6162417192b10d954bce19b92f2889f1e4441784bd089d4e1e44580e9047a1aec14a538580ba0f4270ec541077a029470e80bea7070b647ad4ebf8e6e3afa9c0c2ef18654dfe37d834125d54df6766937b91464de64068f1aa6ef015c0ce528da51a3b3a9bac21d063541c629284e920e24d3a9b9c6f521f11ffe39d87fe8233139c08c91f6a6e3199c3bc536f8ed21cac39685b3103d4db607f82df02353afe16b8ebea6d71bc41778a6aa6d337146a4936783e235fa9b2cf6d1cfd4d8e231915b2656210a9b0c7010f114d7e20b83d707494d760f681e2a6b71aac1f585fe856b134c15a868ca6b3342c1898ce086130ad418447338c9610ea346c733033e015427046038d1a180a9abc6af048905de2c38176a6ab34541bf8d1ca6a7042462e93518a3a054a9a7c2d71eb54d361a38794a1d70b5c875534b82ae20827a6c4971e994d261b0807ca643048c0a54f338c5e14b439b87ed1e6620aa90ac4852641463e05283430276463c90a4f3588ca3cd26bacd751a39163e357858ea68f4d1c131825d1b154d1e658825719594d166a48cb504ba364a9a1cc5907b236d26eec27b1bb94d06295852d17c5439e27390e693c7055c4f1533f8de21bd4590533d99fe337c1898cf09d17139c2e5854d1d161c6a6e5c3511b954596359824c9f3b14dc8b28f9d0ec94cee00f8064a67316042d783db0d22174a8c8c07f03d5452e8a59191020e054a1f1c4ed098e044c1f1404389e6010a979c843109e1fdc406831906ea08f4979444b90523b64225533789de0bbc38f53358a5a3a3c758887f25a23c0a999c7b9111221fc44592d181d24b427c7c35d1f1d42461af870d09ea424293aced9105219b493a8772a66316f483d4efd8e863bf2997c36f05de378a30cc61903c94cb60778794a3e30c9c8f8532b8a7a148c83153298a6e1d0c3b24cbb997636b41318d4ea64f038407a4fa9868a3ea2992c33723110c36186830a98bb1c343c5444b889a112c2628c5ca6471c340f586190f054c86057855902ae1434288845709ba052a70ec5051c394c7e00f858108364c761ec83a48abf126c2af531b85c60dd287cc4e721f13bd67b58ef525414c66293901e95c703a408a8ae2a62f0b341b8502186ca3a0a25bc7cb204220bc25b844ca62b14948205313908a3ac4988c525244119d636f84f50ce94c3e1718fb6a21f1194887455982ae1562760cee31d813c062758f008adb00642b642a985be0aa205fc461017d44e60819138a1ab03fc86a448f891e10e230ec4070c394c362928f0525314c2636d8f1ea5fb13d436d8e928bbf040497e43f598864c221e2c5df078a0fd284cc0a52131477e17182d116dd1de67108ed923be1de2985c737059a3afa984c84320814c1e1cf839b087d4c1639b87568c87190c33f5303814a2dfa980c7011fca1ca42f8830680a301448ce488585ae2212028c8a1014a01427c9c5d70cfd21ee16d887a9daf3b5c7c98b9a9daf11cc76b52ff9d2a3f1297ec6fb1bed4bde27a8f20a4eb118c93a45e78e7e0f42054c481015117762f385dca5eb3e5459252f385960b0a2eec5dd0afd155607d8554810f1024043464d8c9a41fa978c5b90d014bb6270801107991a4e2e58692a5cb11ec966c40508b14b16329876ca4b303ec8cc52378e76149494c92259c0e1d5a910c73b241b18c43ab51a7846e1f4a8a6c3b709593b7e27385cb25c611cc423914d1dbd458e1788a7098c302246304475880a11d483550998f061e143308333204204ea83ac70d06be1e22810c7cb1c4220bc4219162a00f101423c9098a003121c84c4ed38a723b4a7c9c47325ed3dfe2938ee1a0e6469a76bc46b172d34b61e484e098b700fc1fb4a7d8a4e41d244cc4712441220e828854e8e2b3ca477c45ed8b9a4002111c7431dad05ce3a1928f200e1e0a095c12b0aba088c2778f6502e617b459482e901de40822f6c0fb0f6e42d442192f1166105ce11180fb02563d940b986e91e3e4bf492c82231eca3f749798f650446149c97680fb0f6e210c277812b0a820bd411b9225183634d468484730e2a34a441a847b077a2262111c2231eca13bc8568b2905d203bc83b444788d2111a111cf650bda29f411190ad16d208dc16f86f51ed6)) (q (ReplayFast.packedGroup 6 0x7b42d384d923c6310226cc5d509b2337a2eacc47197a01040f685a7030e09f467044d9a606311c65e81ed0b4e1752127cc47197a07b44078c41049e072466f84d919ca169c98185d59c76338226ccc47197a093c0e68ce70372333c2d7880f0b0207240d1861f19c231041ec802519be098461f8ced0e3209d62ea885b1026319a130c289193209d41d3424f988e32f430f81ed0fa633942c5824f19ce166c75284d9030631a4632803d0516106c64c8ced04ea38f2127cc47197a07b4127803d02fe0a24670424f901e31046238cbd03da1f4c67283d9004a162c30f8c990f1e31a4632841b263e20443ec908b000e09d48bc818119da15a46318b330327098466e824f05360abc66780490b5e06b40c94b33966614d47e44c639932318c6204275851609d2845c17f233609d613a8cec8f1f1f4c672858b007213540bf8ced074e338413ac27504fa33743c78cde98cf00941ec83a6901f311c65e81ed03a2339c2c0861f22ee478c2d285a719da33940648c6918ca09d4144827d101d311e0f88cee987f07b48bc828f0b4a43c48458033187e311c0e48ca303e64d62631c11519bd30fe6318c3f039204546334c69a53a31a2688d2ef1a21203e64c8cdd19be1e3c4074c47988e07cc62051e38066478a9acccdf2607045464c4cf3a6b233ca953c1c90e554a7668881f319c149d669a8d2f0e3234228cdc28b21e146665bd8b7f867a0b5c772480b90163c6a57ec9d71e35293657e8a4d09de2dfc57e8a4d23362fbc1b7919917192dfe1a1929c95fb0cdc177919b17de2dfc5f2853313c640748cc8bcd17d2172c8718afca3370dbc93a919b17c949d699a88051de148be17190d08f531ea404a521f8fa612c2405d38d1015466e7be8baca33303a407792d31689453e99a8804a10342040af50c19cb61caa7ebc03f264d3f26020914e9f5f05d428e8ffe9a4740642704b898e7a1dda5c0c7011f912dae7e0877496371d146914a1f8a6e3f9c36d91970eca00fc211907c897b287c07484bd1fce2e240778b1b25a62e045c58f7d16d52e360ae812a9717287c0778b1b097a0c8c07492d31702149c7f38b891eba1d0c7d74b75a18245a250fc9491702287c8a28b6a943f25245c08b75143e2de60ab8f9896eb0d0c4a48b81097a14cc5bc8b8d1e9a2dd427683f3253a0b2c1718b8916361b748254b7992922e0425e8b8b143e03ec1a381390f8e1f247478f3923322e2431b849116f23186295812c97171dc44a48b81242a055c9de4ad5868e3f724a4cfd70f6d25161a8921a897b12f42978b8b128a25240ad815716d6287c07d8ad5171a1c047a68eeb16ea12442768c1b16360b8c7d54c1b8a5e13c437191ed276e311256ac52d275a4d3417193d51635252625e852f1c2a25124a3c0fb068e37da4a2c4bd17123e640ad815716d63d9450f44bd97162e0427489470a6a2de494c88451d1e12f44a28b8d12924abc56a494997022e245bc8949143e46bc5b58b8b21f62c6c19084e9253221147588e8f10862de4296873b21ae1d5c20a8c2b245d25265c48b8112920ccc1b08b6b16ff0bbc772494997162e042749299108a3ac474788430a22143c29d894892970bbc6d249498a5a1cec86b8757083210543d68785183630dc26f80c38186054a25ec4e92532213c40688470d3a21147588e8f108614d45bc853b09ea252c3718945171a4f6c5b591af143e12f4165837a897b13d437193db16d61c0439793cf0b8614d45bc850f0a1a14b43c586610e76435c3ab84190836105492b87ad16fe12f479193c2928b13a494c88430a22143439b894516d625248058a1e92933b640aa927516fe02bc0a5814f09ba0ccc90f845c928b25244a286f8928f251c5bc8b81171631845c484e92532211c34e88451d623a3c421853b0a5a25244a2873b10fe435c445875701d203ac076808d0d761af436184150832106c31384af0f5a13cc25e8b7507ba0f7c02f92a698c32e045c584e9253221147588e8f09ea21fc477888a928f2e045c5894712974e3c58d494798c22e045c584e92532213c40688451d623a3c4218829080a2dfc204851b0802251c4a59303143e4f7c5b593e317120bbc772833327ca43645ba919b013e054c269914d20314f9607980f1203202ac0a953e38812146c4a3894b279603cc07890190156054c9e7c33306ed4c0e274840501f64c0c2fa4c61971631845c084e92532210c71093cf170213a494c88451d1e3ac49ef8b6b10fe03a49e58b8927c30bbc99253df8a5a055468a832115aa1cec43f90d711161d5c07486bb03ea12cc66682330fa54f7627a86e327b70c047f253d981d24f2a630cb8b16362e042968c6108be434a630cb1b01de2e04274852d253221147478eb102523f046304e5f85de397c8cc53d788be3baa9eac4f901d214bc9e9c6e3095d4f4623b8eeaa26f198489b53cf903a287a9e6c0f300854f2e37192f6a7931c0472953c782b229929e2c0f1095d4f0e1ee8b74a783388409c53bf8f723a3c76c88450eea12e480f53bd8d062dfc3368d32a43f19843bb4faf971a139c90f8fae9f4f1cf47d393bb86a2226c7b9921a98c331843ab53b983ba33822ebc5d720a54ede2cc872881c313ec7734069875e146c288848d21b24ae40709327012e01a407843af8a36144424683af013210e256ec35115b946ce1a791b2a63b) (ReplayFast.packedGroup 6 0x410c376903f13521aec7e589a509ce1bc417483cb0e3d410e12a839b0016006c821853701ea12ca821cfcb134a0e6c8f689a321f6269a6c4c2551f962694169823f2086269c92786c5208e3622821cfcb134a37a446293492085411e7e589a505a61bd41cd91ed134643e44d385370956134488090438ff226a2688c54309f24822661cd1119853f2e1cd919709ea269c7e586e323da12c44d180e9215540363828fd69f9740344d1839b232e269c27a8fcaa01b0e6c005801b200703d48474fd78a9204249044fcb8a4a24741cd800b003603d49638ace9f930e6c93845158a2a13827e1c4e51f853ea63348bb695df018c577471989de0ba438c4dcf9b9e04a277fc20505153bde2cb85f89db709949594c8989f21ca2538c52714e213244434acf8f6e03bc80149f583f2478a455c73d15be3b6c8b448658736465a3f9c4e9224d0b5633782d5053622ac0aa83ff25510b5633782db06c20ccc337818b02aa27d407f886505aa0aac3f98e9b1f321edc583486586c227d4337818b05362b3c6ac829b06020df44328aca959f152427a923e93eb0ccc337818b0df6313c44e8f3f204d22ae33782db02d2062c1a48d591ace0df46b2426196f20982217c89f105e418216ac6fb0dea2c3a130cf9902b62bc4217826111560b5219fc6db0ed10b56026853305aa3d9456b86371e9a124456784ed232e1b6c7f38c8901d200fc16583f320fa4ca419f48ab809a1fbe16b8fb684c32bc42998ef71f3210bc4f6815b0a862bc41e788ab13fe1d0c4fa826113f618dc38084910fdd09864fc8743079e27b402682d70a661c4c2e58df11b56098418549f595e23e6421789ed02b622ac4ff85330db23fda455c04d0a6622ac4fc8ff709f229b44fd48ab868222ac4fd8637092212144f9904713e922ae37a82d91e8221dc76c8fa8867f0cfc1a38ada86d30da43158d1c8db31344943442f95e23bfc21786d90b4e40fc3a18e4324da22ac7b2804c9be31d0c6f848ab8a66150c3a18127009a27e478d880910d622ac77bcf4d13e122ae45586610e86172c34a86990c3e11a43b5876513ea4a041944aff8b960dca217c6d9228a01342998f4d15e6169c585842f149a1cb62488eea885f0bbc2178aff242a3edc4ff46d99f921b6458792fd1f921b6458784f90e0a0b5417e86db0e591b6681f8f53009a0ccc77b874324da1c3481f85330c6e13e475e83291dfa1dac36c92491f953f267898b0f1d67055c7594faf89e24f1a7c7c4f91d793e1e1de84690cca45045734b1b8dae2c6a77fcea514da2bc47528f9916f23bfc06b86369dff0d1477bc55513f53a1e07d82e31d0d3a968a2804c9b530c8c7c74d638e0a17c417e8730961b0cdc6d74af192162bc256cc34f1a3927f628d84369217242c85689fc830f00140c34ac987d238ba485cb0d0a4e1edc4228e8f1d9e2b244858ad919730bdc588c7051ce52c363db88431db22c3465c9089162132e658684e919724f840264cb98466242c56c83630e1a2c3429387b7108a3a3c7678ac9021213a433782f1264a013417982c7160b05548c582a51f5d242e6b1890b13fa4294582490b92162bc66b18b049217242c6338ac89217242c0ab815519722c12485caf11f322c143db8843109e3b64406890b269e0132578caf11f322c12578caf119732dfc0264af19f322c143db884301e6149c65c8af109e60ecc25886bb0dc644bc5864cb99db232e4586884b19b932e61808ea4921b03fc37a8acd197227ba485c90d121645646d44ea589ea1b8c7f28da89cfb4ac43664e3b82b23e626f5c0ff047e3bda6eec61f201936a66278b10885f0ef4230866924ba10bc6574d63a28a01347cc815713fa344e1a1855499cb19946728ae699db410c87f4ce5a40a49bc44d4ce19f0e1dda66fc6671a253376119866e8abf055c2af40bf8df60d5c05f4c898db6465c39583ed1911333e1b19230997b21cc9984139821e39f409c4cab8d663772145c28b22f1326607f887a98d33dc46f542758a6e465c36d8fe70e5639c41cd8599007e3ae426b87030dfe4c9c2bf881f04e9319e16891168ae315c43878c6584a20b0a631c53709ea1b6c7744585804a1612623c6e926513106009801b021a482261fc70126c2424c3c24c1b869e4e2a432c23f1aa2093478b88650d6632ac69b82691ac5287e15891bc8fdf465c7f38c1b1fae287a151c7ef05451c2e0cd91bd0e1639fa599c151029e137c28e910687ff066c8dd81990ae6000c1ff4127802e006c093909a94ff45ac8bc876690230d6c1f9480fa2f23f240bf47e582aa05d23c7c3351dfd1c6607d8faa8bab1dac14087648b4f126c77545618a6e1d0c6d444d989723dd21d3c52b265909d6307876484c33d7413f92d2849f182c35088f28327166481d41818d221c641ed81b50ac100b60ee8ce104c2337c26c8ce5049e311c65e861f03da09f461f81c919da09f42c583cf02fe08340c08003000e00f40198c650aca15a42cd8c991882106c673802d10221f643f2819319da09d40d68ccf033e0a6c15791bf19b909d678f8a7e84c31364672858b049e0f3c6238cbd03da09d4670826102fe00f40198c99022a310213acce103461364672858b049e0f3c6238cbd0c3e07b41308c3f1d4a4e7c0dc8ced19ce310466787190b5e09d2016c02d074d09861308289005a326226ccc47197a))) (q (q (ReplayFast.packedGroup 6 0x25ba43dc1570ab91a6e24d81570cbd0fee2bb801703d6094c4bb84ef07f61a6c49a86f505be229407f8977126a1bd434481470aee15cc00981a10d0221ea452c68904a625dc0a391e912d211ac29390e690f719a4344853d249a25646c18d6b18720ef4234821509964a7a34dc3fb0d12094c0a38577002e15cc34d83cf249a07ac34086691b06077496147718a96057234dc68904a625dc277895923d21dc434d8b8d11791dc60a382530d1247a44b4846b0aee25dc2b9897f0cfa1cf43328ae71baa22842468e9b22b6257a34dc1090a920e743868e4687f7094c4bb839b073a170c2e5895900de0fea343c36326a515f639d839b0a5a423c8f680e90d763ab21fdc4f307f515ee1b18e4302124d421c0d0991185094e1b5814704a621941c089c70af61a6c869884512623a3c096839b01d20f4a2bdc46708d6264c47289ce87030e041c9c00b00360e4c9ee80f4879708fc65643938e02151c1cd84f5095a143c3c2910706be31021c0c253072625fc1c9836b12d2051c432838112b213ec47287b7108a3a3c75883cb12f615f482d43cb873621fc6e9888a87030e6c233869b21a6465c27a8845122a25ec74783ca84a70dac1c9839b04a625a42748381117a229449a834d224e465c4bd43818726094c1b5838112d10f2e371905709610e061a984e91e8e3f1471087cf1086228c0a388d70aa624ec1e542538ee215cc2bb8687002e051c336835106d6004c12980b310f615ec64a8381192115ee2bb801703d602946c281dd0af521ee33682530aee005c0f58ceb18fe0774052857b845a22b2129c66d06a205542bd825301fe23822bdc35d1a35094e0aa866d0af6006c2b9801304a6068443d88e11a0a33e414f8cd891c30d4439e89432722467243dc2cb060a0c0443d894321a2244243dc3510df62b7444e8f3f1bd621ec47049a584c633c2432c5270a5a21924d1c70125091eee3dd889a932b0cec46b498388c64cac42193149277051c233845f23ba42f44c743cb8736465c4e5439387260f2a48ec4f90d61239624c90bc91af1cf43328776879724ec1e588d706d629d443248d78736465c4ea48658736260a1e5c91d0a920dac1e5810911f90f2e1cd852d10ca0f2c4a1895101d20cec4728eba90cb3afc83889c687270e4c49d886511ae247648e88450f6e0dac466493b87360ce449d836b1fba260e8cb89be92c34134825493b9e121f1c48eceb11d1e0e6c43f888b01d2239635d8e2c918b0d8c741471f85d60dea1e5ce9112850e4e38084f51fae151c904839b232e0dbc005801b079603d4195839309590f2e27a87010dc639d47f184ab09623f1c1c9c50f1a2a050c3c2436b8736002c00d908f23da056637180f4828f0e6c0a3896106d60f2c4d48393134a13e43808fc90e3e23147eb893b05ae3d6c4028e8f10fe056238fc3cb13520e4c4d2814712c24c3c7db891d059639d21c9c393118a0f2c4d4836b028e25847e4871f134e23943a6c4ef27063ef4875471f86d63f240a38961073621fc3de883b1e7247b435d8e5e872713bc0a3896105de0dac1c989a71f9238c2388cf0f1fb50e4e09a83cb13520dac2a1839287970dac0a389610e9a1ebc38888c5079626947e4925887970dac1e589a709f2051c4b08711118a4c3c764891d1d7a24ea388c3cb134e0e6c388836b0e3e24ec3a68877073649a46f3471f86d61d3443b814712c20e6c0848983134a0bbc37884ef24d21c7a4c1c7051a211d361b5814712c23b643a688c50e7a0cec8fb8c4f0eea269449d86ef09f23f5a3a6ce21028e48444b043cb86d60e6c005801b211e03d41cd836b23da1aec1e586e3134a214437884ef1f650f2e1b5814712c20e6c17182ef123a269437191ec86d70f2c4d4814712c2268c1b58ad511890dae0a3896106d60f2c4d4874d134e268c274929910863b6476a893b0e6e042447e91f5134923f627a87052411229627a900c8e9b0f2c4d489a30f6e210c76c814712c20e6c8fb8711a32e26921e5c9a3079626943a688a50e2203fc472cf13127522964d184e9028e25844d39299109e20341e58ef113491d361e589a5028e25847b288c48e23051c4b082ef073642d4443891d01d214dc7c643d389ea1b8c25843cb93461c040a38961079623141e989a720e224ec27a8fd687a70f2c46284e9028e25843a18e831c860ccc8c482d712750f2e0a391af12c10e4e2998b7482b3465c4d341479f9626940ac893b11ca269c2968147118a0d2c77a89a31f921e520a3c54911ca269c39d8fcb134a056449d86f5079624741cd82df01fe0e4c44389a321e614bc278908f23da26a43a68711051a0a1c1a681471b390e4e27788a507360e4c0748fc9134637e43db86bb0d861af44218845108e12cc258882710763ce429a84f30e4226541e9898291cb23944d185430a6623f44d490f316eb1d0c09348fd9f96269447289a309de056449d82df069a3f241f98e3b118923960ac893b1f96269447290fd135123961e5891d064645f20accfcb134a05644d1852711ca269c81f89a90de22dd2472c1591346149c7e589a507364a8476188450d763a3c43f80e9096212cc27985351306265442590f711ca089c47e4159879624741cd91ed0dd2269c2968fc91f32056486688c487970e6c005857b0036095412883cb2006268a1e5cd89127615ec7e5856b04aa) (ReplayFast.packedGroup 6 0x14d429384e708d6153c423869d22be263c2e58fc3022a3b7a3bac5350e761dd21fbc54707ed125639e8e18823313dc0098147022604644678833269212544e7483389ee051c08989cb0e7620cc3d9899c9067139c1cd922d095a21123d9c5350eeb1edc3d988448233149c273839b073e402c98c89cf108621147108e8f1d623dac5c5903f13961cec86b84ad0eae022408c899c8227005c089467d81d2049e35d8286822715dc27b89af0026094c0a385730eea049c33e89c70e7a1bc43328e19113a0e0434e883b09de051c29e924d230245b44c48c391fd61c841de811309951dd60a3801309ee1dd412989bf0e7614d44df839b073e15dc2b58833086e10e444bc09b0cad20ce29689af08be12349269181131220cc04d80cd085a3bb44824833877a0e6c1cf843f0c3e1d5c4448891105221ac71147b38a5a0e6c1cf8e8f1d6204bc6ee87568eeb15dc4d7856b1336100c232852b0eea271c09389bf0caa18bc61d819e8eeb14f439e8ce489ef08e400941278a8e4d243a18537024d12562938494895b3ac474785270e76435c9b18757083630d224ac6f122d2210c76c8adc87ef4d245ba41198a6a417200bd1450027046400b80130eea0fdc2798495109a149c422884f1d1e2034096938301d20e6c25684b10a6e1aec761894e892b0fdc279839b092a225c4a143f79efa12541fb870d09e60bbc7eb8fb711990fde3d9849907360e7427b83f700b629b46fe934b11b11dd600981191efa094c009801723d204640a3839b09e6479c246899b080614ac4198f65119a225c3ba8942912f1d349c180e9100e42842584833935e004c08c81470a7a15dc2b9867d138e1cf48fb8665113630f43c847b394da271a3bac70d1fad1dc637a82d9066a386a290c33525690e0600584f307360e021fdc39b00160e0600d8537070212b208cc01704a60e6c08c89b7211e47b407486bb0e662744143c52d10fe1f0c44a8f02823313cc1cd800b0036046407482870a6e0e061fd84aa850f13a42a889d0823313cc1cd84ad0962148429b86bb0f6e3c144e8401784a6051c1cd801702320e0429b8775050e26dc4c6846b09ca4b8c4228e8f0a4e434c096877112550a1e0a382530026005c08c83810eea0a1c8c0916d05de0dca143c14704a61dd4273846b0aa6051c1298775108a3a3c14380e9021d0a1e29b839b09661aec37488471e7220ec29b8e5f01de0a1a3bac5370736262c4e489af09d6119c2a988451d1e149c869812d12521dc60748f8c8703046400b801304a6051c1c0898b139226bc4e584671ef6451a1c0c253028e0e044db898d13a211ac8a3873b0a4a211475890ff0eae48844cf861f121214d404d93068703094c926839b0eea14d41c0873b0f6646046e082ef0ee20a1c6d5828104fe12ca3d9c52d109a3b0c42286bb1d1e22923bac253249a051c24e916f186e37448c085cb131e260439d89828ee3493412a86c5249e376474e918087030bbc4df8edf131d0a1e17789251dbe246a08cc25300260e6c005801b02320e0484791ed01ea0a1c146894a8e670e6c005801b0e650e061cd800b00360e04399d08f23da0fee37480f4870327441c0894d0e1a0e044a684f1266a3f5c3e38f0911a90e0616b914f1eb5067e39d853d080633b208cc253002e004c08c89cf14da272208cc01304a6051c08c89d326f6265208cc013023229b47b288d88233005c2bb85730cfa051c08c8253249a264c2e581571a5d046633281571a65005e2d3801304a6051c00b8989131a21344218e2102320fec45f411993122634293811913262134427880d270624dc3868f1302120d8c4c7873b25e5005e0098253028e067c2728467002e100c291922d1086213c414880d23e6418404f866107024f844e9934f129a463c34388d4870348b44218ed90e7a0cec3ba84bf26c5005e0a382530026067c23384e50e66005c4cf89a10a4e4c9408c82d9149a24e43a1870d1e260e0200bc577002e07ac1cd90c9092617f4196877112151cce272873b0a4a451c4228e8f1d621d5c30f87328ee307746bc47338736435c04492ab264a0bbc4cf419f80260e6c0cf899b2192124c4df873b0bfa241439988890fee0cdc90d47338a5a1cec1cd839f0eae187c71545fd8926026c399419f84a6051c009846108060ef40cf88cd251220cc3e783fb814a4a4a0cfc9b705de067c7dd8832833f29b44e3846108060ef483084490cc2027c0cf86871285067e17786f5066a4e0c07f88031ee244a2009c3fb04a6067c4b4801312b217b624b8eea802725dc471800b0ae615ac00983cf0ba2018c2fe807118bd067e1298147033e1dc429385ec8ee325dc233846b08c625644b7895f219225ec8a98ec28bdb25dc4bf82dd8de21cf42738896833f094c4bb84e707f6238c0a3839d0a8e067c4b7846b05ba149c2a78847107617b449a81090e1a1dc472389588ee3051c4b7846b09ce1ecc2a942ed90763ce47f7419f833e0b7645e877112ed067e47189770ae6004c16e895909320bc417690c91e26257c49a819f061e118c6aa42ed92b225dc273839b073a25ec29284f307ee016c7618dd305d90b76471897708ce174416e897b228e211c34e80631f850b762b58573079e17f447189770ba2004c7898935033e062c16e830f1aad22b6052879a8ee31dc409548a59f0612ca1fdc3fb046e)) (q (ReplayFast.packedGroup 6 0x145407b8f4d02ae2e7c82f8a32867307ac22f833906da3bac22f874b0e8614645fd846908ca2f4c5f188fb276a3c7c04d88f286db07ac050807f0e864f5c5de8bf30c12140c1b6460982aa156652a8503937626fc07780fb09b220745c287c921223ce45ff844985d2450a1b6ca55015e260a19cc45f03d601fc775874304722ef20f5d15d01431d0c0f5807f165e14740508a1102aa1f9458f83490672342a050c1eb0e8601fc597851906da2cdc07d84ed01422c7c1a5914516a62384239846716b22d2c800867709b61e22050c743014248c43a183a308e6119c2818b588747149c43a436d8a1e3d341a7874316a601fc59785270e8608b45788fc50f2a1f1c0748e8f21b24abc5a14339845a0cba0f5c74300fe2cbc3a1836114220ccc7ee80a1a28a2d4a03fc74300fe07ac050880b16a5028603f81eb0e86143c050815713c6156470a8b3716963c1c3a1851d02ea2c7c5ae82d916b211a457f40a180fe07ac3a187350a1e28442d38b5906721504497892d1e9a2cdc7e287c70f963bac7478f73104e20bc22f8491090a0c6c5a18b4b0a56100c83083bd0cc604b4097879108920e8c30480eb01da01d425080a107a10ac67d8875683d707ac158874306de0cac16b8da5061a3e1427a836c856301fc0f5833705622c643aacf450f6d0db63c78804856307ac3a1836f06560ac4159c71305de23ba158c1eb00fe1d0c1b7832b0e6a0ac458e830b1bc60cf46ce877f1862368a158c50f09f2155c06b8e1483d70ac419b81eb00fe0acc507836d0f8e3c221b6c52d0e921d0c2878e8f025a03a47e28e211cba210c27184f125322d42159c33700fe0acc7b282ef1dca4cd450542b3866e20141bb42ad82ba34520f5c3370e860dbc1958daf14e20dbc2878c3a839f16f41b6407f8e860dbc19581eb066e01fc61a82b3060e0ab416587010e6a0dd44028eb10a5a1d5435d84f50e52073c87642b3855a30d43a1836f06560cdc538807f13960acc6d749cb85fa1c0428789cb18770d8c0ae84f9161b035c2ab49cb8a8e0b2458689ca855b30d43a1836f06560cdc3a4824d055a36ba03fc3370e860dbc19582e300fd30e643f90cb26d501fe6d2807f061530de2788e5c961b14740848b0d02a52e2e1958cb4961b1c345c5400b8036002c1cd80f523a919c625784ab0ce20e6c2cc8eb9187d23be1858da48f1f14b439a850f1d1e3ac409688ef0ea907ae61a836f0f1e2c341b2833305961d0c0f54b0d86de1d0c1958b0c986b1d0c1b7832b05c63692618c33719fa0dc40608803190e1fdc9ba43a786860e9a4e5c9cb02b92e2e16482a52461123e247865a8f1f29c43c783630a3a2dd60848b338182054a4e5c30909f20c423c7c74314e21e3c199877f16661d24126836f065608fc4e58d9096671d0c599815717092cce1718ee48f1f1d241268a710e860dbc195878f05c6055c5348b8494e31d0c94549d5843e085c64291911ad9272e19a823f1b1a0514642821d262e0c5c4e4c7f710050ac63a1833706c60dbc1958dae83d70cac03fc74b1b5e3694158877f1aca371c9d9821f03d601fc64949a9997a0b1a4d3c23f1b0d0806100883c934b06ec50f41bd8b7606740068684809f06f402745d38b0e06a42d785d2933b26745d649a18aca159c33f499f87aa36f24ceca4d17d926566fd8364931f4f2472a830304990ad626f82b4931b05548ac4173a19205ca0afc02f02bd262e277936c931314b4982498386c22cca4c0c70d1cc1253e2c5935e8b270b4c9b943a98b260ea24a5c1af1db519c63808c888817102c33841c7838e472a49dc527268124de8f280128ab302bc2ac4935840e475a107c20f186119d629a86749263476c009492b9c7215bc727492980263b0248dc53925b9245607f9228921714f492b48fb8a6a4ae2144c289007a03d21d4c02f0751238e14f8d9490e742ec7b5436d86da068402a887291c3149c8c6428b8516487a0afc5932246057a141c03d050605fa30dc8e10c364682470c0290832025246bc5352299233e29c832e918747ec46148cd8b1a4692461c14f117f04940f148a5950229ec84e8a86912f09744d2482d86fa44923f9c10924951ece68c8ce90426335a3bcd125049633d226cc23f06960404168932d07e613fc26c405186b601423bac0fb1d89051e2bb856b028d15f62e686988aa720b444e8f868a631bd407f883489ef0e6c005801b01ea493c258449581de39ea0a3d1eb112e051a225c53102ae385220fc35b0ef1094e2e78fea82b30e6c005801b09ea14d425581590a6a47520a3c39b073e1244298843882330d5c3f941138a4e22b47108843083d005e19983748027051c129811309ee272400b89b708d6004c08c849511aa4d244e9866509d2154c4218ed90896313c04f918b1299125608c801304a6044c27b89c9028e005c4db852708d64104805884313a6388481f8494895b1ccc4db44959ed6253208cc253022627440a381190afa26da08cc73b073613a43db8845095a1ecc4cf4113828e004c08984e70a4e0464235854f1086211476c8e8f092a1dd47678527073604b4074853707ee12cc37489308eeb051c08980130232149c273846b0a9e21147588775114a488487f822d11f522963ba852709ce11ac2a788451d1e2684957822d121520ce1788a708eeb149c273846b0a9e21147478775025a) (q (ReplayFast.packedGroup 6 0xd3c50a40818102054a2c5c4fb0e0240a21efd1ed1c96395a1d2c4ed0d3a3ce480783de8057162c01583a48e931d2454482df15391d2616b82ef15191b3e2c381b31bb519c62b291c28bd31b3c35c45a98a7210f2247c02d18da33a40f78cc8879713d4270414d8a6a40b2050c36102aa487200dd38d1125002e00d87490e86143c0058eb901421c341af92db263a134c17d8e5c8143002c0b581670036028429687350796243c1a4914512423d1c3db88b1108621141b087f71d1e3ac49c4812f1e061d5c47680890d76187c0a6838d04210f2e0058eb9003602849c7816d0a1e03bc1e5816702da24fc2789345195244fc9a3424d88e62b8c76f400b80361d243a1800b065e0e341c4837f03f6089c085824d1ae90c4e1898d3a88a347c46a582571b29002e00d800b06660e1c9aa801a82171d24386923320ea16ec0ce800f0216319217cc52d2522222a005c01b045a0be4228801b01421d2c3a185190a1e0794005838f01ae032c247843d0bd216a45609025158917a63a581e50a1e16a433782e71b4916a64078c708017002c00d80a10b521d2c0f293b88b5316a44f5938f228a27da2d4c34f1a150db62788f5885f308cc00d400b8b52006c1b087490e961474287854705f21c049b0800b21220db4126838f029e464467942f98b52006c879836101421d2433882f90e1a17a2338c01b0a3a0e3c0ba830c85f3006c1b087890b5202843a4851d0ce20be49199243235a1bb66d28cb5022a3162338d0f306c21d242f4c24d0ce2089c2f446718e9209341b0874b03ca18366d78f5f1b2517a62f4860d1b264e3c8b8460da2a22c722f4c5e91b5e36946c9829d05e229ea2f4c2e91b4916a600d8743065e0e340fd801b06c21d2489282511ae915b625d93c08a1308fc151450380063ff2228c23900350a8e1a4818b05450b06160888a87cf350412c8d3c84db11c470390fe82df48849c98888818717fc6e0407f849a364a00dc07f0036030c380874306560284287816f09f2155c2cb826d165612443068b2484db143c7fb416f803601fc59480c30ce20282072c62f1771006e03f80a10a12006c0728b690a0605ba0cbc197058d05be42f87b91c4214740ba881d145903969c780a08037030c050885f0f8622544b0807f018602842878e1510be1ef41b580e501de1fac00d84f90a121c042a3816f139613844998c9f0b724d84199938b02ae28520b7c2cb00fe0284287885f0f72388428480f71f5613b40b78f4d16c505be0848f4d103a289a072c0c30a1e13e4380856c8037143c27c85570e02151c0b6823d1bfe30e4007801b01ca0ccc270875926c20b2c2dc845104da09ac64f83cd0d7605bc8ca85e907ce16a2306c60d204914262848749053609343a1832b0dc1142606180a100fe1424594867189ea198e3c791188a13030c27c850f0aae385403f87010e860cac050852d0ada1d0c39a8157093612442428a03165618345928b270a823dac31784030f9e30a4284459f800a2b92061c74306560284296807f0a3a146439a850f0b3e1bb426984e309e619c40778b2d1652198c591853b108621144238d1518563a3c758879110763ce40ae812f0eae243404484150c3e2c4c592843d06c6030a338c07f0142167c29686708ddb1d0c03f80a10b3e14b43a4850f1cba03a4338c12d1d1e21143318671271e2eea338c0a10a5a04b43de8f3900fe14743628ec308921c644c580f7145a2da40ba83631665198e59692a11651167e2d38743014214b403f87490a1e167c5958eeb186e03a409687c3112a43fc2488b248b3f143c2788557090a167a304c8930f823b3a2cfc50f0e8601fc05084f10aae156c19587350922167a2d9c85f0f7a3ce441d93b08b3f055c296885f0f721f0c44a85b30b3e2ecc38c8a2a8b674bd45d4459f8a7a100c61587ac8b2f13d42b6c1eb0dbe1ca22acd2250a9d140e28e815d06c62dd227bc5b30bf50e2e6d3838b1b5d0be61af870d05f241d20a6c51d0a1e053489284d31eb107ae2cc8597095502860f580a082b7319c51140a189ee0284077815b0e8615648a28a5509b22e141af93610a062ffa2acc4f70142056c03f8743177a1d0c51980fb0a1e15645e3936109f23d3419985571fee2e7c9968491090a2f0c295905f17b91566077850389de0ba483b44f782b6028403f874322ba13dc1958bbd199e140c3a187490e96151c1268b6f23be08fc6c88d8706161c049b084f9028627540e78d508a071d0c3a4851d0a1e38540ba824d16de477c18589a689ef43cc050815b22ba0d843a1936117fe26ec4df80ef0e96146428790750f1220e45c284d10b3e262c3d88e8f1d9e04a449d8089076a10fa17cc1090592054c16182f905490db628e850f09ea39c439885b11c15056e3a181eb00fe056c5de80a10efe15643a1851d02aa1f945c28339847e0d243bc415b80fe1d0c0ad8eeb228a12145da415b8a1e13c41b687430e9230dc27b859f0aca3e6419c877d0cc2028403f87350a8e110c28184a90a2a15b40ad8baa8adb13c428c850f1c0210fc81180f5001e037c83d45158a56242c3dc8ece8a0715942878f590956003c06f83b120f513de28787430ada13dc3be87490dda327c7ac85b901be14521b6cf9902b6143c3bf84f10ce21b7c0058f990efa01fc3a487430a3a151c4bc8e0b20fe3be42dc8bb51786) (ReplayFast.packedGroup 6 0x1d5c56689ef009201dc36186070efd30fe92d8e9911592cce87f9379112905d608483631c861474599817485bb11c416e4c3d8c662bc241cc839113530ee1ad8e1c905f226c44f8791105e4952227c53f080619b48ce889b089e227a61bc8890cd2242a61ace8f255d30c628685190ed110860498420985342fc3dc4bf78fee2512398c5b10e610e1e1c38dae82df14b40b74bdd8fee2b2a5bac1dd1afe44f430c905895ff1cf49dd8ecc95cb0d74571c3511b5d1566292873b0ab127264e4921a956f2adc0ba4995869e4daa45fc6fb1f4d070e0ee81c28e0f1ea43f346e78de2458a36bd2ad0525187618b8225047a062416442238b121cec9c4936b06364d5c0f090ce82e7088c193928f0dae1b9c3a185472192191c29c81730e0e3be47b68995080e187445f851e95b34e244e48f1a95970d2490d4ac585ca0dea560d08d10992ade28e8e42954b025c7fd49a38682268a547c2fb02120d7438282c727363bcc09181511b52214c8604a8d86b64dc2542c8a505ee3bea53dc2cd066a46247ad84bb097231a44014a718e761ce24f2c5cb1f5920966df8d4503ea31da15ec35d1e210aee15d82bd19791d4633287370a5218bc201939d104a22243a8425389da018c12949db8cce19a45fb43a9a1020ea224ac527092927561718f2c939719bc4ddcc591a9206cc6e049a798f637140f98d7e93470b5c78c48f1809a23c45bf89008e2b1c549b2425b84b6362c69e82651b35260e69a8269194d096e12d8d4104be36b24b0d17f21e21d9a499c003001a0272497c0490b5e446a416c39f105911561ce839f08aa004a0f4c07b03d2383c3b5492da1c2060a2b0c9310ac1248629b87450daa1da2416c39d105a004a48ac59f002a001429b8f5911ce13cc83e490f869e0d4452b48e188da238247dc015000e027215fceb9057d099e1338cca91e72b0c565900b13d5238e1a48b86905b121c22b44d981de136215fc81f1f390a260f181e5001a00542b78575033a094415f41c3805a33a20a7c75903ba053c1c683250646070c1bf8ce3107a061c6068d19198a07d463541c3869e0d44509414f9f5e0c8c9a4882d029e0d740e18b5f16a2427458e41c386464d240a7835d06fa4cfc7d39349071a0c8c7378b20829f0c8c192838d105a0e2489293490386053c0a881250212078c4798d1c838720b419291fb06460e341c49125269200b468e88f303863bcc084924b264e0a2401b8e5b11c6123a0e1c32523f60e241c6912526920c8c47981090ae2492c72d81c31946238e3b0927511c523ce125933d06a248e45af48ef815e48aa0a5c1e323f6020c0a548ed8de23e9a416c38d064614dc36d84f504ea20b47ac48e78a6e12ca0c3c1e503c6159c0c348e386a22d7a35bc6b71eed0f9e9a383e71951237e07d919e91634abc704922c914f32ec453826504ce32a2453ccb104d235023f1c7e31ed5221e0428e6303c50e2e1a8838a8fe70ba407784ef1b9d1c666958d1f07aa3492207c59f264e103a19cc38d1a610a161429178851703a4446410b82160c8468a410b82160dfc68a41fb8a724b12085c887044e0e44102832503f61fcc14585710672042c8d987188217042c7b14719a3e2352c228826504c6373472c8cb686732b644ec428b87220a2c46f8a7b15061c641a4912507fe47c46b3824b11c50a2e1458a8d0e3244941258d7485170e441458ab706920b4c8f8428b9f320ce414547f3910e089c68e88a5114e1c142b891b302161e122b8d125021205443f985711c7122a60058d02914f0d441a48a90914b1c040058784910f0e2468a4861891a194c21d47bb8b122182271c7bb189d0a2e14584e313c121ce1a4938889c7138c4ed47e58a4a43fc23890668e730cd47ab89c9262d138e63384e920e227644ee84e313ca4f7476389e889c703fc292873b114e22a437a92a11d860b7c4218845108e1af436188871ee21fdc7478eb110763ce407580ed21ae1d5c56689ef06920c6c15580770c0e1f2a145c739026a0a2c2718aaf0a5a0d2c3f2879490733dcc9b547e591d2239c37a852d06961cec08088730d7a1b0c88488770f5e1ee444487571ed61f1c3e48f731e7e4dac18d82410c0e0b7c4f78acd01da435c15580770f9701243bfc5af07a1138e39c8135051614941a5810102723dac07487c71c423a3c7588843025e4a84292873b1116407c98a87570d76138c20c8f2115491ce609a828b15164b24546428b8e720a2c5458eef15221c043bf8a7b00161e14199938a8eff3bbc9ee8a90851704d414587388efb1aec439428b86960a2c95e877c85170d2c39d81010efe3dac75a81390f8e22940748f7306024dac11e84f50dc60a4c14a832105151dfe7648ab28efb4e2c9ee8a808e731ce43bf877d0fde2a623becf2f02020d2c09c80e920e22a8438092850a1e1df23bfca8b235e2a223bec4f527a51ce63be8a810a4a3f4439c8a868efb3adc12a8a8b0a5a3f4454887398016268a38cc7130e321ce43be47198e3213c42978a7b1e16276238cc7cb0efe1c644ed477f85a614b437a84ef21b51df63be8a808e731ce43bf90fb0f97279c6f48a8e8eff27645428ef514f51df65458ab12216278239cc9e515062a3475b8ab685c3101417046058e7218143ab47799e722454074898a84b7095c12d8d4e8eb30dfc03e461b83ea186a3a5c3370692)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a42030c00f00d20184405893b17fa300c5aa85b517c90186034800f127613d465c809123322dfc5c984bd0f6e11c44228e8f104e3ac4030409180d232e46b5406981220dbc3a184f50a6e1b6c7f391971fca1da41cd827f00d10246380800f0a920dbc0488a8512620634005832b114a4a2c82c8143028a324c27a9301039e1b4436f8d651df205ac1dfc2151afd0e9610a8d64831b1c0427a86e30b161ca42f28c450a1e1a8c82c4091801e0244405893b031a0e941248b4e874b2ccc5a98249866e1f120c6cb3d17c6028e0778986812313d438085490dc60244084836311fa0bdc96d84e1198a0b0c39785bf00ae346c124898f0bd6327c1e6907f18b90246405825512761a5c05184bd067a2fec4d689ab05ae03fc7c2873b100620147b887f71d1e3ac49b5831b025e4a0c3ab82410486077c0f080910b121b2c438878d0ac6063437e82aa81471b8c27a893b11e226e44de8b851e36325416b89d710062014403852101d203b40758af1104e023425784b10a1a0e840518bf3015e481c5e9846f074a018c1148ab0814720a420184650cd2443c1b9841d195e242c05185810c460efc2f348f19276339234bcb7717c62f7c4cc89970c51018690986bb0c5e01843ab43c788ae004a030c0611f820e841e345d785ae0bac54545b58c1243fa139c62f0d2d003e225800e82471d1c7f386db09ea3d6475c80df103e3cdc2da872880d33ae40058e430e023c5c3c184f50a9239c43948f591e520c1c09185d6801f0dbc00780692192056436d8fe7261213d433a8f4f1dc603a428c881f1da6270c4c880890a4e1394770406980d209cc478498583ba2c1a478c8f10a4e26143db467da1b219f478f4985908a3ac4757898525ed23c6601833716aa14b43e2471785c63fc2139d3cb0dc603a478f8cb9129209ca339c8532275111e339844701de35b2223c44722ba2c82339cc03170e29c45aa44fd8bde1c5a223c2d7222509ce5c38bd5067a13b463b40698cea13d44988a850e0215241b7827300164c0494588a520b2307436881430ce63be403492ec84e713d4498870106de4f2c3718e7304fe09cc1188b8111e203c60b59166801f003c1b78fe7261213d407481591292152419b8bd51e3613b4401880518ee1fdc4148e8f170e04b47e08705021213f490d84e1160e0eec97080f082b313d47f386db0a721d0c7f28ca3202e1da2078cbfd17aa2fd43348446801f03c46bc81590a4e1edc4228eb11972003c4c2c6bb11033de40778f0316c1003e65c84f50e0a152408484e10a6a3c7c7ac8729001e048c2da8d6707990566601898701d203bc9e58b5480d314d433a815909ea43641d583c51d7215fc0348880924703a448fc6bb25ed03c60ac80f1123e002c27a8e430f6e21147588e8f0a4e248c35d8f7901de2dfc4458b1e9247149c29a8fd4923f0564078800b1246390c1b7832b130a247c65a498581d24c9c63283af1309248e0ac80f10016390c0ac80f1197a2e2c48fc0ef16322d3c48f89230c522d4a5c5c36f171532f62a4853502b203c4005851f080e19d427a80e91d72319465e86d1095215fc4c283c5891a0f1265ecf1f130903c627a870127961b8c0748f1f197a04946c1854902120d8c96d8cd701e2065468d4cbd81d21c0465e8d83929203a44c28c64997b1524084836319ae054c0578cbc98cb2e144c3c52d15f9261663284ed179e261c5e989850c5135e66b585270f6e2114747812d01d203bc9e58d6d96fe2c826b5c9c1138a300c5fe8629170d359e2a480af08f6321496685b91f25355e90d90cb255d355667084bc8a7b14f48314d518a223a8a2edcf370bb5353e52a8ebf14391b5e7b98eb10dad31a65c3818b15651ea63d488628daf1b5c634817b0659352e24380af259934ee76484bc8daf1cf419d86d7025934ae37d90949a3f1fe425e46d781d21b5a206c3270819194629c8f1c875b194421d843d075a378268dc4e10b7a4dda688cf370e5d34169be8c0299f31fe45a94ce1868a338496c837699eb338425e4cf39d7e2802676c66709790b36166937e99c3199c1a28ce099d714e465183290ed133a60058e4291b719dc46d4ce5866e1cec15846518ca246a2656c17b1959336619a8b82995b0cdc6564cd782120d8c3868cc504e60b22665c157156d1e762b1879c88ef11dc8164cc9815e44d47914cc784de0b22662c70d06c6474a65dc36302120542542c70102120d8c96d8ccf150a19dc0094cad9e36200c40287f71d1e3ac46344223882a088a635ce8f1ee63ac46354ca981aa10ea632c2d718ca43aa651c6531cf132567f6934e991302bc9724c85815e331a34cc5cf0d312bf657e812c84a711a41294c7f89223a02229c66908a51f1617187c51d9d1a5e238869698ef0b5c74490ea856318bc1584c6d91121d5a635c17b18d34dac9c3887e852f05ec14b45c98b924e12633c2e3259d319619a8e88905f100c232852b0cce14fc766873d105d30de61b90fe93af0dec4eb92ae98831ebc3d88ed91d1e3f0470c477f8e860c9c057867b0cf2054c6f6927f1fc118a607f82d70a5a1cec19a8f5b0e72200c4028f710fee3ac49b5831b11161d5c12186070c521b2c43885630dfa063c155474d8dea03fc29682ef0e763d6c19a874d1eea200c402880701da03ac1218f710fee3a3c758883b1e720aac18d90d71116) (ReplayFast.packedGroup 6 0xfec207800f16fe29d45c8440f87f6003c6008b8319b21cf437d82d714d50fee19b8755001e0fec0ba840e84471cec19b852d06ee4a6c95a8803100a1fdc3d68e8f1d624dac43f875701b6088a207c00f17060b5c4d9805906de0f7c7ad8b51100a3a3c2078bff0dd247640b98b03255e2f82207c00f067a016456c823116050166405800f00b20fee6898a5286d30c9c6f68fa080b3202c007836f066e0da402c8b5105c603bc1b884fd1fe2200c5c184ff0fee04243868363063208f416182c903820c421b4cbf926fa300202cc00f00b22e0c19b83630212347472180c126a1016600783690e8601646238f5d0402082c112ccef03ba2c0a02cc059001e0cdc16b8371100e3ce41b487430dd214dc2a48141188e3d7430783271ff22c0c5e889d727522f84074842311cd06266d18d71043a321a02cc3371a3a003c1b486e905ae0a6c19b836f01a2030402c8b03064e08a41878d9c80b30cdc0078371100a3a3c40187f70fc214dc4d989b7159607744eb8fc117c203a447384af076e133c26884d30bb21e2402c8661031208921efc0ef09f90da60078bf9136226d43148bfe868302bc92f43318a561c4215fc12d25821ee20acc52f1dd63d342cb849107bd003e01f800e821f01bc198403f9f32004606b8eea801f003c008810f09ea14dc36d8fe7232e3d54771839b007e05643828ebd031a40ac83782be82b30dbc0ae836f20420da2087c011001e043c1248158859b384c27b415986823f9c75c9197073600fc2cf886f0db614dc27a913b06de0b340ac80e90e0a494c743836f16aa107416591b082b33f9c75c8158859b3f9c0748a5106de23242f381599fce465c01f839b0db614dc27a854720b61d0c99481591c3e413c320907d122a4374207410f801e00441a082cd1fce03a408785e91fce03a41fd85d6859b17a47f380e9059a118c7648d54859b287450582cd14ad17a68cb839b1fce1b6c29b84f50e02416c3a193290b2e1ca43058e9f1e2e17a475c857e868309241a045e799c2295a1a0ccb90bce0d042f58f4b0be117ae3f78b8686833f9c0748a1d0682295a2f3c7431fce3d7413f8e74827329cc4524011801e17ac09c80108a43004c243845488c72e1c9d08b54831b13d436f85e50e510436009854511f90046008810d031a188c8d785e7068e3f143e48f390a424eb45a980ef265a319c08b893b09da016c2318bd28c470f3435d91af0bce3a9c1a38e8716a5179e1a18622831b00440c685e70cd63cb417582e313b119ae5098a6309d20b8c7c892988bcf00442f3446188c223d20c6c011021a0f3435d85e70cd606344ea8a108cd7149c5098acf14c5179e505842f14ad043608685e715aa03ec442922f1641188e5aa938b1805179e930878d27161f12086c10d0bae179c679930b0c45175e5098a7b144904e665c800f0bd604e48d785d68c4722dc45a86f88baf00442eb8a630bcf268c51145d78022175c77282d7144a22dc45a866a8baf00443154139801e17ac008810d0272179c3778fe30bad179e93093ab0273188c09c82d7170e1cdc4a34139a75a37945c3410d9a9e295a008c36f0bce24c4380854709ea1b8c65c87291dc6179409c801100320434494867706ca4d8209ccc9f2509043e0878e8f108a4c641a184bb02711f1658c8f2f16a91e365a993a117091ce63348e488bd7003c2f585e68daf457450646cba2ba281a2f5c80b0bd51a5e9ec812c8bd7344c2f546238fde2e122f8c7ef097917ae65c800f14aa231c4658a510c5228722f3c36f02ba4a2a245c6db0cea122a2dfd14f1e350d0637d834105ae4baa2dac4ed21a9158e27a86e3278913f619a873925b24c5a245c12319d5118e24584fc828b118c0a2911087670ecc258400f96f2003a223c6e3188a07ac03043fb8676149c39e93bf025906361a28eba801f063400740918e0a13d404882c2831b29d40c643098a223f520c6c18d06123f9c75c80e909ea0fec36d8537068a107416582e31dd233845a74309861213d475e43099fce03a427a83fb0676107416582d7127e1cf46318cf4831b111c0c6842f16a506361a2818d0d763ec4428418d861213d41e6818d0a430b8c1758a80831b1cdc296853f06ea06345358803100a03a407784bf1d1e3ac47908b3d21ae262420a87ac879b1c1417e8e7086130cec1e68b190e7a0c22223ccb9088e3cc45c24447867614fc29687371d7e111c2eb8375031a29ac401880501d212fc3d68e8f1d624f2c0978989082a2dda223c52d0dc60dbc1818fe30dde3d4444d8e8f0dad10be07782e3068a1076974818c879b1bec1a082d71d7e4bac07480ef1fce2d4a184c0ef05c606365358375099212e47df40698cda10bc8ce400f96f2003a030c70505ee1cba007c00f00d201840c682499fce03a44a4418d9fce03a45f2852b09ea04b47478805269e2e1c75e8b5505c63e12048c2c905fa0c22030c069001e018404884f51276111c0c6824914d20b8c1758a8684931c142f882fd0e5e1aec3db88451d6222020c6c24916a902460348061031a32e411b87b7109e0cdc4068ee505ae02420c6c00f00d224ec030818d18061cec7cb81cf84622c1a0c6c6e309ea15245f287b709d22dfc422884716f63a3c34e870502120bdc09684e10e5e40f407483bb0b8617c45e684b115520e8403183e0828b414482040918e3e)) (q (ReplayFast.packedGroup 6 0x3b3c08b90e302523f0407c80fd0d761b1c35f852b003e0c6c5bb81df03c24a3c1e885c509790a5e00884ef05de005c00786f507be03fc9a783351006201c7b8883b1e720aac16c89ef035a17fc19382968bff08a454040db80220bbc00b85ff170a24f44a083370a5a028c39d8f851006201440387f71d1e3ac441d8f3926d60c6c096888b01b64d5c35781df03c203b436187e70fd21e5c42b80fd0de639ac907805d0b8a2a2c11584bc8bff004427782ef0dea03fc9a783351006201c7b8883b1e720aac0b082d913de06b41148017002223a43a68ab0852f13bc177836f01fe4e0c19e8803100e175c63b8f710ef21aec07482a7052e0c3a184d10506110b6637a82d90e4117c63348739077a11a443487f71052450490d45ed8a7211ec816864d1ecd17ae91f8d588bcf33e45c24557802602bc41689368aab2b4c3fc8ac2885f02e464943eb866e2b621d3c74103c20c6a1b9c52d1f290d9639b920c868f0cb46d741f7812618cc0fb434387d617da18fc53525f50b8e6638cc480b317fc3008dc0802f004400b938100b10afe40f836880b3004400b82ef05c60c7c3a7805906860afc5268fb7074e275c4f4822904c10afe171831f00b20d0c008801705de4b4c07486e91e3e10bc403837a80b3004417185a7063e0afc43d8a4d0a560bbc96980e91f1204b200bc4db002213bc17782e3063e4b4c07485a7002e0d0c9658a5c802f016400882ef063e0b8c96980f301d2169c39982bf139a2934295812d1d1e20140ab80171e21016600882ef063e169c171805910f63edc52e434380b20d0a15fc059057d0c7e2f6831e86631bc4201866508ca31048a184c7195e40d496b882a863f136c198831f05c613c42978555068e004218fc4db0b4e0cc418f801105de0b8c278921502ae197c746845f22060dcc5a6431f8662004417785a705c613c42978365141a0c7c5ad8555961a3a321b2c3310b4e004417782e309e215540ab8e8c8663004417783311866004419885f105de1cb42d382e30a5e003c2ab8df10bd6179c295836501de00441778f5306663fc21b2c36f06160d9419b8da68bcf3d9451b455780220cc42f880ef05de179c217c4ef1e720b5c7ed85cb14850cc62f880ef0e5a169c2ab842f0661155e2f8801109de1cb42d382e309e214bc2ab84850e860f7c25e926d1ea619841998c67148e28f4527852b251a4182198c01109de0bbc52e83311499179e2f380108be31cb417184f102ae3a342178011149a14ac7678e8f100a2b122f5c4f10a5e0b8c2ab845f00220b94007836f0b961c8c6d5880706164a9498d45e7900e2b122aac55516b5175e1ba89df266d103e04b840e8b7f026c430407580ea186a2cbc1ad26710f9611c83e48aab3e2c008454580461b3a015c41b005514c6012894e881711fc205400f8e26003a27ec4ef121913de36d936e87ff13bc298416982d20ffa171c2e31f31136e5368010851b43641468f1e868f3d94509431f802213bc18f83470d764ebc1f9442989b61c2460b42e38b4e055c00882e30e5a055c00882ef0b7e3d9452589d715e20e9c7b2822913cd0e9e17785cd0e3e0b5c40342e38b7e3d9452d42d79076438c968871c857f1ba47cc852f09e2150c3a18c471dfa387c1938659209e183c0a0878680b33bac3748c47085247b2008c2e3057e003c02c83a709ee169c2788a2114b20b5c7ad88031db2328453080111d190e9e02c85a7074e13de15f800f21be4b9a1d3c2bf001e23444698a2114b218a452f437783d617da1a2c0f311ad0afe15f872d00b10afe17182bf001e0d146898a5e868b003c1a28d1314910d161a280591e120dc699a87c6868b0d1402c800f14b20cdc2968377100a3a3c758812d25a2484a1a2c5a700b10b8e5bc8058857f016427882bf18fe016215fc4f7068a016400782e325a603a41a18a6117da14ac15f43438dd247b496980f30a66311c7a6907c85c7016427b85a7068a13c402c8533001e0d0c1d382e3141e2d0461f8557090a2d22171c2e301de0dc21d3c00f074e2d5a1b8c00f06e2200c4028e211d1e3f146308a48874f003c5f383a714b113de1a28059001e3c4c27b887b17d913de295800f068a016478984f716be4b4c0748afc89ef0b8c07783371fe50d1627b84fd001e0d1402c84f10d62151496980e919c2155452c4545801e0d142cb8ce11e9615122cbc00f14b23a1c5ab44fd80b221ec27bc4fd09ed156e2428eea89ef016400784f719c23d2c07492d30a8b03bc50744f780b2169c0078be714b214ac9a680e925a613da27ec05909e2016429981570ab513de0778b5688c73de4415434386660d0c7a98a6088c31fe45c1441d8c924ca2207c4931c4d0fee2a2870f1a590cee2018460844727241bc405987f6003c231880b0446103c14d83fb001e0164600833b0e7a10741758aaf09ee08ac58144f793923c6a20ec00f07f6300439e833b136226d412a8375083a29ac401880701d203b407584c909721bdc3fb8f3914de047c18d831917a2017c0ef8fde84470fec007822308c7118c53a915d16bd118e1fd800f180210bc5a8422387f6088c3db8f490f6e213c406884509d2003c6058337264a2b6438f82cb161e31ac55c422384aa003c207829b07f601643448c0117fe0cec56c8b0304460b2c1758cad155d088e39e833b0a7e29ac25f8222881f) (ReplayFast.packedGroup 6 0x13bc17486c502aa09145fa873b06e6436c1608889097e43942e5853d057a3bcc5ea83af17c9073e0e78aeb045e2c0a122d3a521ca436a0a6c6670cda2d1a08dc00f009a091413f8a2d029a003c08d8ba516522ef45df873701de14b415381090e0a489c5d7828710fe1aec3dc83cd0a7a2a6426084b505ce3eaa153c14d001e2ca45de8bbf16d21bec077800f06ae0a9c1118baf1e7e044464c8a98854f1bec33682a6829b003c594800f17322ef42da8b69001e2ef4077852d050e1aec1e68a9905ce2bba08dc00f177a19f4007823116522ef40078b99013613b45dc8bbf09ea43545b48109023611ec057814d07f6190c966411b801e2e6427690d516d21c1427a80ef175e1994153887d0992046c1658fa5050d0a5e1dd83bd190a2eba13fc00f009a09fc5198a35056228a42d38a2f052e156c51542b1801e280c1588e01144d0ac60078737123a28bc04d852f0a5a0ac451584770c3e0aca158c4ed01de003c33282a7099221f408d82e70452277213fc4f9001e09fc5978b310a5a1cdc90a81571e86157c5938b2516561194332862f273a31b213fc27f09f2003c158921502ae3d0c2af8bb5175620bc5e142b190f609fc1588689242a055c195868319bd0ace3048756856314bc4f18737001e157c5d38b9b242a2ec41a88068854f1cdc3b987b511350a5e232875084ff003c5e584f9001e48540ab8f430abe2edc5d68bc50e7611943348514848b003c1228b79177a2ca45df8aeb177509160078a03146628d45758a3084471ef444e8b6a83c31fe450e41978aaa2c1a094cc0108c22d4203fc92100fd03e623f8429244d005e007801681b71a0c6e340a396d21fe45df4017942a28d43fc8a02802314b4755400f9a2600447be81e102521d0c3a78017001e03e44fb819705360dbc0ae80a304fe036a0f0c017001e03e44fb83eb14a9065e405819701f20044277801706de231c4658a1d067a31dc3b880e90d76078452a85370db212ba0f0c74d0021065e07c801105de04a43158ee4825304a407cc80b01f10586387819681f3028c07c816103c2058478980f883c3003c1b783370489058600b801105de0a5c1bd88051d1e200c3fb80f902c2077449f894304460cdc9c492af09fe3f0418b8b8516ee04bc074823d0dd229bc9478f2101123ca45b984bd099e17b42e585f116f9058600882ef052e0dec403883b10061fdc7b8825509de1bd407f833d02c2088c1d385010a0a07841cb84ca852f003c00b80f904aa004417788ff12060cdc1ba8803100e3dc43fb883b074e0784569800f06de3c4c122c363068d078619b801109de0bbc37a80ff0e9a499416c82a70556160c357818f1cf903e612a801105de005c07c833706ea200c40288070fee3a3c79c81e10536136c11181dd255e0fac4e089c5149a13fc39f8fc1062e300c09780eb01da09143748f1f01161f9c5ea879701fa017c73541e1866e004400b82ef06ea201c79c883b100a3a3c40180f909b6088c9578b87149a140428282a909fa2f52051c80b014503e6007801709b62c1a06dc9811c8605749dc40a3814603e40f0836f001e0ca4005801701b6282c56183631ffe077419b913d1aed036e07783370e2e237406d40a380220bbc7c4800f00220bbc00b80a316a62b0c39d82228147003c00882ef014603bc5788fc104470cdc11141e186de003c19482b30021020653b84f320720afa007c081002e0ac4007832706de0ab2094c017025104fe43792268253136c52b400f802e0dbc040815d00220bbc0078d0904520c4206dc01101de0a5a040c0111efa036c00b823103c2333c1588129002204243a183630a6e0c9c37481fb01023e8430f86610e1a4b6c58d82ef06f6200c40487e10fee20a443583350d2a173419b8369027e342a1b4c66102124b6c58d8327066e18746ce8c8b05ea08544758d5b0b760da2040c54901010cd619387430dd207ec3308549135e2f7c3bf836917e216e48308e47179d0786094833700220bbc1588379100a3a3c4018ed9064e1ba47ae87670e6a194c56f8a4d0a5604bc68a8c2b185a1eb406b84131b7904a640580db05623c4c07cc017066e004417783751006201440387f71d1e20ec79c84db16aa27044e280ef1d9e112488690e3022e04a47e0852b01f203f435d86c70d7e007c18d8be503be078478f83d10b8e2f5213fc25500220bbc684827d050209fc1378ccd1a6a329c67d85910d5e03ac3668e3504890ac640580db002e00442ff82b11eca0f7a158c23101b617fc19a873b00223d9429680db05de005c1b785d702ba294468483371f0a0bd4158880713c2291441d8f391fde19f451d45ff81b608c419a8011002e0bbc2ff8c0318662fea2ffc52d04aa036c14d81ed00220bbc00b833709b61cec1ba8bfd1006261c15887f725364ad407580ed26d60c6c35e824503be1c1a19ac01706de0cd4005928b1c86057219ac01700220bbc19a80a301de300c6708bfa866b0cd45a945d782ea036a171c10906c61c3417143df82ea295219acfb916a90a5e17783750bae201c2648f390891036e00884ef05de4c9426d801105de005c007836f01b60a5c5c383370e860dd44028e8f0a6e0cd458c83270dd207ec5bb852b025a03a44188229061d0cd600882ef066e0dd44038f391076201474788030fee005c4a0893d09b62e1c0778449221a))) (q (q (ReplayFast.packedGroup 6 0x1cf40f092ff14a507861ae90ee82b3097c0b88ab11d962aca034c017020a05640518069071209d2034c06907120e3468440a38146005a0acc4f101460e345324105820a005a094c1ed029e0cba091c3871a2904160f68328814707b41974091851e352200bc0170122028c0828ac30237003c7524105801e01340778123020a2b4c859888d03c22c0a082c28704c1028e007804d228a2c1a048c0170a82024408280a3228a046c5a88f810e7a3b248229097097e2c643e387b911124bf45a9852d21ae223442887570f22105435d81288237005c85981048147056400b8091020a451407781230146046c27a8b8506a60a5c1738ab11ac609145fd40a3802e0244082914501de04d448780a3052d056600b8287020b0244082914516a904160489145020a046c6018c1b002d041600b8091228a03bc09a8c0105d216cc487810482370c9408d410587e6065c27783251815024600b810503d602440078b29050e2ef40ac80ef001e25a44b2835b048a0a5c5dc82cb18c50566077800f17760ba41ad82968123003c11180910562056459742b18e6e003c04880fb0b4e3b14595409181de088c00785a702b202441228bc2852f03ec3ca83f309fe3f3a122c0fb06b63b1427f87948123088c29784f90a864e2c42f83330f8622540488850844703ec007824501de169c1ad80fb001e1e547e284ff0f9e37dc45186f10eee199c5e0410583d6005c0078bbf1662088c5e4810502b22f2a082c00f1662217c3dc8e2104462f242d38bc50f862254297938b066613e42a188ad176e0a5c3a980918d760db489d810501210a5e30f862f175a026c23b422381de03ec00782e90b661fcc8a18bcb01121ebc3d885331c423a3c096852b175a194c23b88ad176d07ae00b800f03d6088c5948b6901de048a111c00f04460a5c15880e901de3f9c59742b1801e048c5b785330c6e40447a68485097a2d8c2488b6716ca14ac23187ec852f003c7978b13050f0d6c9c5422381f6003c1118245a4ce2cb2111c00f01de09140918b6d09de20420f5c017001e2cc426c8b7083c34bf457841979b4a0e146d74123822e310c3dc8fc082374bf413a8fe7232e1b6c1828f17030a43b208bc3590bbd017e84b9332802f017c00b9145022e282c5aa8ac3064a2b941928549124a2c6429b811b061a465c36d917b02461da208dcda504ea0b7c5a8411780be005c8a2811713ee0c9408d92fd14a60ba40cb890f1b5d065e1c18da48237078452b411780be005c8a2822d160e045c1ae8ae3071a2a3c58182e906a247c208bc017228a08b40cb40a385ce0ba41138aae80d30ba48c3401780be003c00b8b2914062cc4299853f1d6648540ab901d13c62cb45938b2b164613bc3788665077a172c234855310761a747a0868307c630642654017801e013402f8017145a03bc0f580a302120b2c2a4800f177e045c17e87050db62a6408d8ba50a5601a45d7922715de2e62034c3510e7a003c4178069177240ac5cc411b801e14dc4b4848a822f03bc0f582cb001e2efc5dd8311022e2e94295811b175e088c2438bb9050e12045cc42878de20ac47a04223815e1cf43788ecf0f723b645708773066644da08dc73d0a5614fc08d4117801e2eec29b8bbf12d22594329809b25c2178c5d78117173107ae2a4800f0a6e07ac17382e905a22a645dd8b6909ea3f9c8cb86db0e0a042489d8e55058a0fc414382c283d714dc2a480a30212088c27a8fe7232e1b6c382913b09c21cbc16282c307d207ac143c2bb25c2392a111c00f177e03bc5dd8223174a14ac3788c291d9d088e29b800f0ca6026c9708baf022e2e641d585be822f13bc0078297022e3b4c2d4843f1772117c1d085530b9649e208bc73d0de213bc20083510cda3eb411190351e720f6c08b40a3801e028a00bc0ef001e005c1438b79146a003c45d88bd059613c42d38a2f02b20c4451882b30bc601bc514852b066228ac81b85c305ae3a82159ca31145e289c27682b282b31c1436d815885670b2c4f242b1a18e21e208dc40302350a9e333866d17610a1e0078b79146a14cc00785a7145e3d347758275144e12442428a31145223dc515411b81de3b3c3dc87bd0f5a3ce42609142802f005c08d8eb3061509161748de282370d9c08d83510ff2003c6d382e904ea2db208dc0ef001e2dc4168823f0489017e08d914500be08b45614129967a049e07492f680bf046c8a2812900be2954601812705f6179a093cc030bce1c141ae8109058608f4077873d024e0d4418c8f7311363b345fd8cb71cb24122093c5e715620b9c1ae838b0ae1017e094811b228a017c52b812703c1017e02f822d01de065c084835d0e0a0bec161823d04ff0d4461c412789ea03bc0938e9284d7369406ec38f1a29017e07781550e7613d413f8bfd00be2e1c084835d0e0a0bec28591250ce60b0a02fc73b138a270429680ef01fe0b4411f83490a121ffc7ab8f7515661aec36086c90ff61ff43fb86ef098612e425f86fd060a394c3f58f3901ba1f0441b888917aa09ac08e813100f21d5c011805f0c4109fe2a4827f02120d7438282fb1dba4e944d4427f970e0b4411f8509048a0c14559424599623c5c6c54129823645140948a5514ae2bac52941298252073e1168af08253073c1228aeb17f204a41ae93a50d06372a122c1cf0a5a270c4e38c0117fa) (ReplayFast.packedGroup 6 0xf6c54982311fb107ae0f58d7e843b06d46e041eb9b8e345410e81ea855f37146bf800f003e35240f882c50b76066c1888121143e0aba162c00f1afe37146a481f1009a0b141084311809a08c454d42af855e1832162cdc704f308742174213837a41d441f41f986a22efa0c0c5b7236a015c1b440db8aca159c8e6819c80eb166c2fc405b9aca084c091401f80b608cc00f405b9b8a003c00f827918f6016c0e5807480b709e463d8d6501b637046e2801f00b606020d3c6910589016e0e48da518b2003c0d181a71afe07e4026809300b60b120d3c00f03e64b0a0c0c27918f6003c6e2801f00eb01d46a440db801e371400f81cd1a9209e4061cc7b00eb07d4961404989ca2382015c743223900a628889fc803f09e46e28d6518f6069c015836d0052352400f822d0cde1f4c1b781f3012635fc1bc80490c622a9c55d843b0cce11ec06d404998f608b4337809315460aec21d401f9b8a00a46a4800f15362a6403a81ed03f235fc03b8215192602f40628c591b7a007c024841923921e7a03ac04d06de18c454f4029801e07d401491a10cde1f5411687a115362a640248c59017a035464980751b790126024806508e60b12015c1a7001e09e463d8d651b8a0db41bd80c3153600ac62c831101aa06046e040c398f6371411683830cdd00ae00f800f15362a6454e80c3070a1e7c3d28813005636d43e981ed03f235fc03b8215012a324c23880c51b790dee1b681a7001e09e463d8d651b8a35240fa91a10cde1f543d0822d153a030c1bd838580924cea061c00f079e4afc061436d834e003c13c8c7b1b8a0db46a48231047201343e9809325562a521b6c1f506d9069e6b2837b034e06b46a48dc10b3634540608c93043e371c18283be86f70afc62c43118b360c441bd438383e6307c6bf437b93ea4eca1bcc701045a39821bad1e303a2169439543738a1e1dba1b7c7670dba29fa15ac00f177109e613c82fd1aca371c05c82b484f302e413c8d6486db08c4337436980aa17e219ac1a90b760a948de819d06be1c3402b87850a32184c6a341a98b621a0c33f89a10c2a2afc43341a5866a06a46d081a51a8906ae0d58db307b6314a0d5c3d507ae315a0d4c335035606a469f4359833606642b2800303050d1e30c8782867b18643c343359abe34dc0d88d528663059c79b85db0da609c435c43258da239c20f2c1ed03c909766c78d4304ba32ca188c59b10290b662a48d22856740640a942b19302110214fc5b70e4e0aca13cc3bf1925081e6bf80b5843236ba012c58108220bf46bf81630c0e0c446a48039040e00940d184d502fe1f4c6e48db5072a02d462c91ad1aca16bc16c40b5835a06d46b28da5134a09c4306402585fa35fc0128c59235a359410a80b4804b0c446a4820708220094158405b8b5e165c42c885b0fb2204c8d58585022a0a7c6da8cb51b2609e478a402580b616ec0dc819d0fa601146da93430b0a009440c87a300c90c4617e8d7f0c0e07c41888c59235a0ac61588d648623160420885450faa1f5c21a87990b0a18e46da8691085636f2182c1f90c2e24b2158c2fd1afe0a1c15842fd8c2e205a16cc1ab1b4a0a0c1388cb51b2638f435790ae83d3396c0f44221844236ba15ac21f192502d605a8c9283ab369408a8cb483271a7c82741818d2236f20bcc68b0b59057e6a48c59185e057c6da8179034626ec0d381af03260fbc1f48d651b4a16dc15a8e47056e48fa0bccc59004623343ea87d70f4220040bc85650b32168c6e08dc907b61a442cb818100ca35946d2804503aa06720bccc5920760f3c0328047085d057e6a4858d18b2008c61783d7082e14c40af8435034626ec0d381af10c61f546b28da50c0605e42db8dc7056a1a8c8e7819d055e015c77b90ec85af168410491e2858b0aec6de42bf81a2345215ec21d1b8d0aee06b8d1485671c9434642b1842a324a14bcb6903162a62143c0c11a2909d69a18dc083ab068c0ea81d3039207046e08c591a9235942c391a52266174a122c6831b8e088e333866917e907ae0608c9283d3087464940e581ca2ef20f0c2f31b4905662949304826328a43178a32824336946a493a3035e46b462c40a381462fec61e8be281cb03945d240a381462c043178af4812300b43d940378ad215d432b402f989e0d3441c4017802e07b403481050e9e30bc09081310b3e140c75c8537007e24940488f2b006e10445528961264e038c6a48d9302b210cc2138db50eb600bc2c78dc882b307b46e281e926cd04c6090810500d200fc5aa803f001e2ca411c8b4f1fce2d443788d1502aa3f345054121820a01a400b81ed01de32d42cf8537012207a48b3409183da31ec09081ed1b8a1d9c0fa8090824349146a481ef024104160348017020a04c48a28b5316aa07b411c8b4f0cce18c46e38dc513423902098c105001e00fc5944105820a005c03480ef196a00fc2cf81ed046604c407a817f01c635240ac8d92826307b401b803d18f635240fa81ef1b8a04860908d7e820b005c03480ef196a00fc0f6800f177a2efc2968aeb0e6e2eec0828bb90c6248346e28893248a196c3e08d490cea195c3088d7f03de04c2082c00f01de32d411b81ed153205c41738d4905063692051c6310c6a2f7a034c01703da01a4051814f065101a608280a3071a01a47cc92fd0712005c68482e91802)) (q (ReplayFast.packedGroup 6 0x196079804b89e60eca010ccd5159a49dc4f7898b07fe1714010804b0f3a01920cfc529033d02d611c8321016a2bc4127827709d21edc4228e8f1d620ae44848907161227ec4c6826d10fe222c57b82bd81d21aec18f42b986422bc43db88471e721a744228e8f0a5a1cec761887f04021aec07482bd02aa0ae213bc0b50642093c01f8901120a27dc0aa8361131a230c07983611aea09dc15c42bd93f2480c4f9828d0a6a09344f8424f864202d457890ad01f614b4190803f16021cec40e87c71d1e3ac409790ff0eae022457a861f051a14d4576929720be2bea113c0af190a13740a842038c62080691292a0816b02d411c8201071a0c841018a5f06c2230c55b81dd22c22e3a101c38d06fe080a100c38d0402149c1138c0510ea11c42398beb051a2f5a113ca7304070c8411383890466070c95d820324ea1bac127875f0f0d089652d8a2324ee2902100c239007e0774190838d040229541b08ab7118645845c24201807e07745fd8bff064203ec97f881d09fe1f1c74792af025e2f8c044828d0a6a2f4c2e5905f17e64a5c95d820124c6339a05ac22504720a54190873b055e077497f8a5902aa0d8455b88c3016a338a14ad2a1108a3ac474788430fee14b41908ec30e76435c43f86bb0eae07cc074831d071208f414a838d0466307c67742b9a0663c9c257422584720ae401f8bf90c620c841c68d310402089215cc2b9051a0e341bf8321044e00b46ba8d3104de09dc95d926324e90aee97f8a5085730c8401f865b01460ce215bce09255d0ac629a92a2822b093408a87cd1d150abe98987b6854f2cac7fa8b2c850f3c344c542799626262c596426b83da0cb2113d13d0679088654f82db16dd087627780ef05d20fca10cc00f178d084e0078bc2840f003c51941fd903610f20f5d00520aa2db20f4cbad189e2d920e3c73d06350716232852d0e7630da0e0c00f144d06f6552843a836b49cc6f141a785e20b6c5b6419d854e3ea20bfc17f23822dc20bfc35302fd066e69d8a2e827f02a409f417f869a28520bbc6f5204d057e59a8b4904a62a0a0acc62f02b103e61d880f881670d44227405ba10a4cca023cc3516c9000e1438053000a08ec62c82bb1b7a016c6e083db1926011c029800303da08246a489bb0a8a4714059405b80a6001411d80030b2a324c61781ff1afe09e41d24053850e001462c800f1926014c6b281c51b82016c6e382bb1b7a1a3c1ed84451736380c5d8405b80a635940e28dc10372352462c80230382369464980470346000c0bf815f1afe016c6de83db00ca1e7c3e881771296086413182571b9236bc65a8d93057232aa0afc1ff0561016e0678c7b000a003c0f792c2800b08e402d8003046647e46bf815f1cb600146a489bb017208b463d81ef0cdd057e00191f91afe324c15e823300b6000c30581bd02be081a0c0c0fb09d217d2059c0032676019463d8023041e352202dc0b30006468c02d8d7e81673594029cc93000647e41df4005837238e42b785a10412001411c8656800b06e4104916b06b20bcc71c85a1030600f4002820f0fa6014c0598647247902ce33880c10ca236a40594075835601d20bfc60b1cc9057e2dd8e3f237904860078bc081b70b7c5b440c3801e2eea05ac349097901d66db8c5507b236c202bc00f12c901560819320803f0e741cf83c6801b00c47fe8d7a8007007c0018e291a92000c00f800d00aa16ec02b8227046a0ac472840579b8a000c02a82fd18f607d405a40558466007c0e28dc11b8a000c00782370186371c345800f03fa021405c80cf192636f422c84451761003600f8003037a007c0018d491b8a371c006821300ea01546e0868b04722ad43368aab00ae31ec0fa82c480af07f44958085019e116202ac01f000630bc8e78239030208b406d402583ea31ea006cdc7003e000c6a4800f1b8a009402a868b0cce370455091b5239e003499140559b8a003c54d80550d5a015c085c2310099015e0fa80cf18f501566e3800f1cb646d43558c9300ae36f422d8445152d009600f8d4903d636946e38025057e26ea012ce5b038e08846494003804a000c3448dc5185e007c0dc82af034e3702012c0550466009205ac00f258501566bf8dc51a9207c40128055058901d66a4821d003d00966bf8dc51a9207c4001800f003e013410880251b8e46b404d80cf02be36f202acd7f003e01546e382a5024202d464940559afe3714001801f004b1a2c0f48dc08007000c11980748007015403a8d7f1b8a30bc00f8239021616ec0ce819b055e000c6e08025045a19bc0bf82f3036900960f681f318f60094499410b803e35fc03a80550472371c135810b01ba06d611681b4855f166c13cc181239d06d66d290831b8206d462c91e306ea16948358b0884d7371c6e28d7f03e609e463d40559afe37146a481f100ea30bc00f826b1b8e16ec8d682a5033a066c02a82af062204844dd82fb056e4d6c19a431180ea35fc6e28d4903e20b16116866e855f1a8c11789ca84d737140f8801f043a042e337810b04360e1a10ec26b03d706bc0d881ea80eb007c03a81b900ea37146bf800f1a9207c496141eb9b8246dc62c4075855e35fc00f81eb0b7646b4152819d0336324c02b805500ea369405aca1f016901d662c800f185e0b1454d807504390b1662c800f0d461a946e08dbd036a) (q (ReplayFast.packedGroup 6 0x4a6442288471d621a7479c9311161e2be42a8828d0a6a093457941199792139c3db8ec304da15444238bad0d3a3ce41468535049a2e8207ec00f01fa04740a4817f023212f20bfc11915fe0c8427486e30aa209b40938ad082930c8401a814902cb2c2c39d84e91f2e4c342a8892317d1052619080350a4a13a415787b704da4c344228af90d763a3c093812c8287402c517411d806a03f408e8143097904760a4909d0a4a13a43db826d108a04745b24149978a149427487b704da21145d6811d9d1e1a5a07ec0fd006a149408e8321029205940bf886d0979063680589f882ff139c190873b0a4a09b487a817f05724c4444488931db23a6c9118ae70a9a286450d866108ea285a0bfd00b13d905960b2817f189e226c4508eb11d2a4c447e98a5882ff402c5104165a01627ea0a4c3210292139c0b2817f1dea29720bfc32109ce05fc0b2cadb02ca28920bfc73b0a4a080c77a89fe82932c3c1578c06823b00d407e817f023a07ac4508e9511f22db47e98a30823b2f245b88ef5146903f601a80fd0a4a047425e8149064206dc157818c84830bc453c41b7855e2b6a0c6c66f0dce2b5a0a4ca8916e21b9c5b6411d82920c8408e82d482930c3c1a483671b4e069c3a44143a13a2f12098c5cd1edd03f607e811d055e12f208ec4e925321cec5ee884281fb08a4119804c816b03ac0984035801e00d2022c34b0fc500d601a93dd016900d6022803f006a03f465c8bba81fb00d402280fd19722f1a07ec0351972011407e90ad146103f6292803501fa0d8c17187b7108a3a3c7588f030d760a9417e407389ea346a01ac0fd007e090401a8bbd023a00fc0398bb90a5a00fc5168b6906963dac3ca87c701d23ac49e590ff1749047607e824100e600fc01a80fd177a090401f811d17721c0427d803f12d225941468841174a050c0e28bae82873c8c054850d0ac504765cc805d97722a642e7806309da2da416d80ff052e0d240db87db0fba3dc473388230556047426280e907c20e841e94035806a01745b790a5040d017601a805d048101ce38086e309ea063473a858b1f8e09bc13b405d89d24a644228eb11d1e1494380887f1e064a1407486bb0a1e39da025c3490e76210c42287f71d624dac1d38f030eae090c3dd4035806a090438086e309ea1ca2000c73b0a4a13a429d87b72152210c422884706223a3c7588f3910fe3c0c3ab80ed01d61624000826d0832023420a8a9b097a25ac79d907900ba1284719400189620e6c274895d152a2d944ad80ff023e01740318b951082012c00e8073000100d601a8e75048102c62cc839b01d2151c3c585b110ce384c1f6804b203202c470880a71c1900d6120828104de03f47e3827d0e4e1c042a3814912f625e454f8b81279612bc258829f0a1e166401a8e9f0f0a17ec62481431c2505261378fc701ce0a0439381490bca17bc13bd3cb09620e6c1dc8009170105267e387270e02151c25784b10a1a143c1cd85991d3e41643c285fb1c260fb4420804b07d2052422b8e110d0215e400e8e0d011242a2120c0fd008a2a745e3873b007e2eec0d38b6d01fe13a4292897512e2309c3db80ed01d6210c42288471ee21fdc7478eb11e720d240c582a306360e9c86b888b0eae047c155824300ee162402e86fd07a1077e37184f500c106862ec80a700390646642868081fb03f405a82ff1ce9059698c8843108a38847588f6b262212f207ec2290659011600780450e2602d401f80fd02a728b401f824e81fb1c4c05a8045007e09dc0268bbd0a5a151c07e836302120b8c38682291532346c17884f31732174416086bb05da1ef40a940fd807e1c4c05a804504ee01345b486f501fe03f45cc8e6904522a62098c3491086211c7b887f710763ce41d3831b03be05da07ec03f0e2602d40228bbd04ee01345b4828701d20b1435d80db0a8e0a342798ba5095e14347918baf038a0ad41158297061e17aa022c00f008a1c4c05a80fd215a081a07ec0450a4e139c80f88471e7220ec4218f710e2609dc57880b50a8e03f45b7810905c61c341148a9f1a36212c2798b9e81fb1bd41a489ef01fe2b3416f82ab035a08a454f4045a542213c4068ef1008a1c4c05a8277009a149439d82012542211474790d71d861aec01f815d108614ec127822913ba212c5138f1f026228a45178419082a126460a9078808b14ec29292a110860c444228e8f10fe04bc01387f71d861b0c35e873b0402139c12a824105d20ccc1b1816526d60c6c07593570c0e01dc3f387e90f2e215c02280fd0b561bcc0c883c10342308441a42e984821c4c29292a1108a3a3c76186bb016a09dc026830902120b8c1148153854a0ba40a942a5854a333a184c713016a4a844228e8f10fe03a4292812f1d62210c39d820104ee013429d822915120c3c178884b16c643645b290ff0832105425e907909323092120c53b0a4a4a844218311108a3a3c43f812f004e211c79c883b0fee3dc476186c30d7a1cec100829b06120ccc0b2936b06360904303807702ef2b344f782df0f9605da188c399093e41e2184d2a1108a3a3c76186bb0e2602d413b804d05be08a418782fd01820d2467f42fd8a4a0ba40a984d309be198c3c242e98a3a0c22143c28710fd0b16447888a829744f40a584df068d0ae6292931108d643a213bc1ed016a0cb2127c1351719) (ReplayFast.packedGroup 6 0x69e17581a6836b4cbc0da4129802204a2034c01100d105e62c08178848713ec1e2420d80223e7a101c6ff064907de00888ce83d700447ae41b780220a4a0c8c01105310636008829082ff0044197417780220ca20b9c0110655052e008820c828b0044617414180221de208ec011123503b60d6892e81b7148c0a2408f89ea111a040cb1b01010176180801101d21b8c14c403582aa3454008c03f006a0044191800f064e013402b815903ba01740478173174a4abc3dc8e210fee20745168f1316d20d2418b823d188e1d84322863b0e29023e02e803f006a0044191800f064e013402b8159177e1cf41a8894525fe355c7b98a2d174a226c0478bbb0de21dec56e86611a962eba02ec01106460c9c007804d006a00fc0ee82b502962e941468011007e00d4191800f064e01340ee82b502962e9429c80ed0e86151c443803f006a0044191800f01da04740ae87431c860c9c02681dd056a052c5d28b9900ba2eec06d85cb0a7237c45b483490a8e36046b98141202e0a042ea84230965047601f803500220c8c0078327009a077415a814b174a0a3408e414ba55e07dc3ef87be823b003c0088323007e00d45cc80ed056a0c9c02681dd00ae056408e8a2d069e3f1497f80fb0f8e13fc82f8e8f1ee604bc5d786e9062e0224862817e823b004429c800f064600fc01a8b9901da1d0c15a8327009a07740a58e4300ba2eec6f885cb19cd03b601f8011064600d415a800f064e013457f8bbe80bb004429c8743064600d401f800f0dba416c02e83030eca3f94395863f099e3a7c0c84035801e00d2047c6dd011d03ae0168d18806b0634075803500220c8c193804d007e05dc805824f023a0f940db80ed176613a4458411d849204720bbc1771451063607580110c8e00d42938323064e013401f815d0f6e2114747812f01123b4c04281c282ff14e494b85ed079237ba075c03500220c8c193804d007e03ac12480ed02ef0adc3db40eb802214e401a803f0646149c12487b7108621144238e211d1e04b4374828d01d2239c1d08177049e03ac5174177903a28c208eca35049e2f22075c0eb144d023e29c86470926103c7a7851d06e6026480c93a68117149c0c640358116149c01a81b70f6e21144238e8f025a03a400885370dd212bc2688a6f0646023c62386a11cfd023e5e48ba105da08dc550408b82fe06dc293801106460c9c026853b0f6e210c42287f71d1e4abc09680e90dd214dc47384af0736133c045808f12da2f145e08ba710960edc6428a9b176207ac1de84bd07fe1414565408f8116149c0088323064e06dc0bf87b7108a3a3c09680e9009a4abc29b86e9095e133c47383a1025e0224423869d108620a43fb80eb1752023c6428b6d17662b2c283845281d711cc79c869d049a41a2047c0111636133c1cd8323179225cc5d485ed076e2ecc0f5811c8117149c0088323064e06dc0bf87b7108a3a3c09680e9009a4abc29b86e9095e133c473839b14de03ac097808b011e212443588471e7220ec42187f71ee22e845ce8b9b12aa254c4ab8b95076e321476b8b970cd245242be862d0c4a2a4c0f58b6306922b2c39f817683d7134c268836305ea38dc91a8247034105fe0db801106460c9c0bf804c836f0924008418d9fd204b201ac01106460c9c026873d006905fe7d38aff0de22f020b0c73d1289056600789688293003c5b44127801e28d2076ca29049e2ea2008c011046203b419640fd83c6123a076c239002100d63db8bf710850046008803f01fa00d40768bbd1a0a2fea076c03f01fa00441908af117f600d457f8c02802300d401f80fd002203b40078bbe81db004401f803501fa1cec1908b0701da4bfc52b40ed802200d401f80fd17fa0c84583873b1386271c906888911221fdc3ef8155130a4e2418e81f70666238c11e8be51e220bcc91a8344802303f401f80ed002104660078a2c81db03b407e8119007e14b4528835306422c047e2879514ce1f1c0748bf91d1e4f2c9578bde82330c8407680fd007e1cdc57f877513ed03b601f80fd0232004600782b5065a07b40938bbb001e00fc4b189670e6e09547668351113622740088e8f1ee63ac441d8f391e7e1af4361887f21ae0c640e383a702b203b4075807702ee1c1c9ab4127824e226c7664127801e00fc7478eb110fe056407493cb174904660aa835126a903f601a811901fa049c0078bca824f046407e90090425046607e8119006a30241908af1024e23b46024127806a03f408c8c090602427458884bc823303f401a8119029242b45314119806a049c07e832115e2152408c8c0b0a4e2134422884702aa3a3c41d869d255e04b45f780e9051a0ac429a8bdb109649dc23985cb1dbe2aec5c98f011a5234bc165810906ba05842688342824f03f41908af1006a052429386e309d241cc957812d024e2fba0a4c0fd02330c8457f8af081fb05240bf811909d24a644218ed901fa32e4844812082ff0c840a4811901fa14947e88cb902fe296414a818c82ff03f408c8149064232e40bf9013161105fe07e835d02120464190852509d24a644228eb1260a05540a891fb00590596792854c829304642748f25253104761298a9c823300d408c811d001e2f141908164823b00d408c800f178a0c845858295180d04660078119197203f208cc03502320c84274826d261a))))) (q (q (q (ReplayFast.packedGroup 6 0x84023800102aa00d41b09125049608e43db8845114a0c34274934900e601e40258b57167e485c39d8c0f26c501e618685270a762d745a19247080633c467f8c0f062a1e42025d34909d201cc235815506c2449412587b7108e3ce4452800b0a9601e4040849d009644bc4c582df0d7603a46788cff09e612bc150851122963342025c04b1681020668b8cf7053a340203cc04b162d0086000803504721edc4238f39008e0d844528155044e004c0108b57097a249c897898b057a2632010c155006a0d8411380010f6e211c41d8047114a0c349a48021163e2d745a5924724ee11ac680848d166d008633e87b7108e3ce441d88451d62210c1b088a502aa149c29d8079010244bc93b82df0d861af448c8917181e1814010408182aa0d8411388470d3a2294119815e80f3211c79c869d108a3a3c58e8b151d8621fc29a824c80e72d2c5a3826d1675012e0cf84b504d9011e0008ce9006b000402580470f6e210c3fb8035001e0584085404b847200d2023c00f008d00d60008035001e012c8ae8b2a8097003c8048047a2ba2cc201ac001009613a43db88471e7200d425e90a300e500d6000815500961edc4238f39108a3a3c2748527008e402401a90a3061a2d7c91d8d08808f1edc4228e8f0116011a025c04702aa00048c593a5151e027c025807922ba2d6a03cc7b710863b648ae908916ad012e34187b7108620a4804915d169a19a423580db1a4e11345a2848d077a2ce2023c1550096011c25e800122ba01ca023c0010a4e1edc02388451d1e457418690091a1200d416f8b5e8097055400093a50d061edc69988451d1e012c8ae814d16b5012e4ed885f0cce19a45a640478f6e211c79c84e90002011c851804b00e742745ad404b8f6e211c79c84e921462114758909d16c2154487f888b01d2247c5a240478f6e211474780010a4e12f480480359d9e2c82000c001006a012c023801104520c3c0d3404b80963c4c03980010096003c2938035008e004437487670ca601e44be895d12e60b744b640798a6e155c00886e90ece194c327861f0f6e21244358c31021215240078081188a133c03c8bc517922e8497c86930cc247bc0ce40798f6e210c76c852706a23b3445581208097012c039c231008d012e0088035008e0004039854b009501ce3db88451d62210c76c84e903da149c29d811d0d1201cc39d90a90aa2222c01387571856162413b8605082a01e43d4863880e7003c10c90891795012e0018ab7017615ea000c047006a000402586dd1ec200440078fe7232e13d414680e901e60e6c039897d16e2444c61382cb154205ec206820304de1ad40fd85691ca60ee2039c7b710863b6484e8ecd0979012e00080471ec215240848705232e077c0868599059900060008cb9008e00d42a487b7108e3ce4274800f0dc613d4115923f00962dbc1108a9f213a03fc08f8bcb00c6162c5cf404b8d121edc4228eb1108613a40f680110a4e14ec007873b21520c442a8875701d24f2c0398b6512b6012c0c78d6480e714ec0ca4001806a01cc00080470a921edc4228e8f001e2f0c27a86e30022149c007812d01d24f2c5d5847101620c0c0bd819081632dbc54f923f0316334c06b8d5c80031edc4228eb110861fdc274804703da00d400885270e7642a444585510eae022435d80e90c3e13d43c793cb095e12c428681a10e0200040b6823d26d60c7419981db042205ec13880b10e5d000600784e90aa203a49e584f50f6e2114758888b0d761c4c12a81b701ce0b2c181800083433b6429d800f03d20656615841504ed01ce3db88431db200d4007819517863b340398bca832b04242a481a080e70bdc6628705021215240ca807283431c1417b87b7108a3ac4274888b0aa21aec07484f503be0f2c258819127962b22023c20d051a00d4007804d05221edc42288430fee068400881bb048e3a3c007804710e60a1a123c00f009a1edc4238f391076210c29d853509260a4c1238085181a20f421e42938fee003c5b7821915960aa428284fd173d091e007804d0a6a1edc4228e8f10861fdc2748293001e21cc5b641bb806a0a4410681a1052a0d8c386800f009a1edc4228e8f09d200440dd8247050e3a3c007804d20620a4a0ddc295001e1edc4228e8f0a4e06ec11b8a9f0432212c096915f173d0a5630c913d1ffd06ee29a87b7108a3ac474788430fee13a400881ba8527154476190d70e7603a435d82010966469c69c41bb86c61c34084800f009a149c2a8930d21ae1cec0ee80e90d760c743ab84b3047a34e481782c903761f4a148c011006a003c0268b750419091e0078c351751011e0078046841b08340d0800f006a013411b87b7108a3a3c42187f70a4e4abc09680e9048e43640b0899c848f1edc42187f70a4e003c0b08aa11742212c5e4420d806a003c0268cb90f6e211474788431db2149c00792af025a4f640f442038dba0c0c3a2874704de414c0be8d1083a31b8c101872b03a209ba0d0c011023b152c15f8002821b1b7472a87050606480429b9197021a077c04783b50bc2207c08e4195860640bc1238cc5032a0d8c3828109240204340ef86e3034206fc079820c851b1d0c0f54287a55e2eaa0d3cda5034e1d22140c155072109f61798cc504662c1213bc52d20f108062928200833b1a240ce426f802231ca129c01f2271) (ReplayFast.packedGroup 6 0x69c8c589f6834f003c0268011069e048a0d0c00f009a00d40d089f716060bcc0088155046642e467e41a1813e2c0c1a7800f009a1e6c42a87c7160e3a3c7b98eb106be01f4578887f26d6222c074823d0d7601da09dcdf50275067e9a48016833b1bd47684197801e2e920c7c00112c90636007896c8253025c20485a88143028464e411da2ba23ca01ac03504660004094854b023904a6116801100b214dc40792fd071a40fc0c6837f02510636293854b031904a611680110a6e203c1c681291a3a33340b891b2831b23cc337818d0f6e063c660884504d23de20cac35d0501063e3378495031d06460168718831f000446f89fa831b0b9c1788ac68317333469881f518dd05ee5af8b5b16724cfc745410d813614d40864095897a02545564165951a464a087c3ab091a043a0b1cb9314c60d547ee8a6282c31cdc82a8ced0eed057e50e809513c104fe24091e680cb019409f415b8e061cc20a8d03f002d05362778240827335346d581af18bd04be1b88fc4825b016408a411f9d1e3ac444586bb1f0606da08ac0691a2903ce37a939881cf243c68e40dd80fa005a06dc001002d031e18080168177115c22c83c91ca102d68c28272812b32641ab87f520a902365a785b317f5016611c8001004e023403c8a5f09ce01645258a5b22ae211474792af039d023604690871099023603c8027180a01645f584710745009e05a873b215a016400085270a7602542738ec321f6080495085510d861af450386271086211474790d7004e023420a841904ee128c25f84c121f622cc45780bb0466276205dc2f11bbe172487340b5a15a016404a80bb0022139c2a892a1108a3a3c86b80270a76149c42183111d861af4361873b0402065400088c1016a286205dc095215a016411c873b0402000405d822d240502ee39d82012542211474790d710861fdc76186bb09ce15440748077047a0c740f98001045a27ca04ad0ad00f201640008a490fca08e452c407980364f740058d0300f2036c00d93dd027101e600d805900f21cec9ee800b20b2198438080bb20ca0254000852722ba1edc8958a091216210a04ac0010d9501e69ee88a5066613d403c86bb1fca0b2c1be819680f3222c986856d1111006e856801b0002047c531401b8036016403c900b0a9605348ae92bd164101e6805873b09ea149c29d80791dba3a4c35d888b05f24c3444984b509ca3a6c41b8bcd0826410203cd00b00f213a48ae8b5b04da2d1203cc2fb0dc613a43db8551108603a403c401b80b20254063801b0002149c274915d01e5031e2a58011060232e4002822f03a1025604a80bba2ba000450387e51419025637183011972000427487b70aa2210c07487f71db206dc11e936b01ba0d24512408b997e0964660408186be229202cc23900b101de17981b680b3022c2738151018e022c000805901762134423883b00ee288c154822480ef000452d853506be0bcc03b84f321b20eac78f848d01d209ec4198fa3225a279a03bc84d108e3ce434e88451d1e000452d8527148204b423985cb1dbe139c08a40598116139c29a800100b2020442690fb0cfa056c761405980221cec04584e70e2614d420880010a4e213433e8ec30aa2080442286bb01d2187c747812f01124a5c03b823d036e0bfc02c407789ce1544293884d108a3a3c0978027109221ac29d884306221fdc76186bd0d861cec100800126d60c740b1807703e6181c04a87a70f56086c3c987990c723ed42e28a3908d6039a063c08b09ce054404580010a4e031c52d8a630dce08cc4f340c78e76139c29a8001018e020442690fb1d3a19f40adc551108e281434e8f390499031e39d854b0a6a149c29d8011000a30ac42682011a2a210c30f80d3018e07f20a8d08726310536008811d9a2a0344002408b8472022c08e90ad0002297c52c82af045a27ea08ed3dd114a0ccc7ee93dd023a02ea045c2390115047e05d909d1972288a00dc4f51d261aec00d888a8117047c0458c0b180e19f45ec84e508e61564318822d161d022e08f900b0002149c52f867d0115047e08f90ad00020474531411fa016000408e900914b50476274855112464c32086c3ab1e3e090c24686d10759042e56b8e6d161d03ce50090151425039e96a901e81bb0d448938ea90979036e000815b142102ee000915d142102c616f91128143099464b408b94b2059451f408180021b5a03cc1b70fee08f44ca4073918a17a2025c5730aee19fc22a404782da059c0c6403587120372010cdf304a100068ae8021001e00043db88471e7220ec4228eb11086012c59680350a76011c0da830b162609e48978acd01d21aec0398079164e19dc1f288ef0802020203cc00f0f6e44bc35d88451d1e210c29d8079164a4abc201804d083a02060078b2f02e6308c13b4079801e44bc35d928f09260aa40b98b2308ce367a039c00f16560a9c78f84f3164a12bc87f8537165d012e010800f00021edc4228eb1006a002c1248b2f0096222c35d8e4309ea4c02025c00f16561edc4228eb11d1e2cbc445887f21fe1aec07492f7164900868ae8001008e00d41b088a5061a08e40aa91252692092c010804b014202bc288851b024a054479184d309ba1174342807316ae485c99e40738f6e211c41d8073163e2d7493b8b3680e713a403991551eb101ce1368b408097)) (q (ReplayFast.packedGroup 6 0xb41c6804b1a61009e013805d845a002c0a7817e80af214c453402780ae009c0258011045a05fc47d825110a61ada02bc04b00f1009e025822d0016009c02e8011045a0e2479583e6804f0e241bf8057045a02140258011001605fc3b1875d004e08cc0f182890106147c74284cc80af08b4025817f0a6e18643b2404b845a196c3ac805700960e3401f837f01cd015e025822d0cb64d24034404b845a196c005915d029d00c60188c5a803300b469240098096003c48980570a96059c00c800902da13a407a80ef0002149c45d815d1936325c12b8710811333bc66681ef18dd01de6668cfb04be34d202bc03f00ae012e0258389009601dc116800b029e05ac0b3816d04b61d841bf8451011234f46b781f11b3102260b58167062501de026804b845a03c400540498092012c8a28b4e80970124025807716b201fe1169395001501de0008a0d20162d6c539807c809700045064049801e2caa023c50f2261009e1168c0c803f003c594401380ee00040258035003e009c1cd801301d2239c35d8047225e22e2023c047003e0e6c00980e911ce1ba40258077006a009c27391ff1f362442023c01f0736004c07488e70dd21aec1c080770a4e000402580350a6e0fdc0238027009223647cd817a8027007c1c0804b00ee00d401384e70a6e0fdc023807f2632004c42389cf1326254441d927680ff01dc000804b006a009c05888b88027012c03b8035004e139c116800b003e004c1cd8f7f23fe02240498651127101de013801f0a6e012c1fb8733138e0186378822d1f4e002a025c01f0096003c45e80010e660562025c01f004e1ccc1274047804e004c93e8239049e0e74009839f2002155c11c8060803f003c00f882d013e1484330839d00260e7c8008557008e009c4bd897f117a2ba41ad813a803f007c0238027009215dc2b9856b0caa012c2fb800f12b225ec4af8dd712dd012e024813f0025007e00993d10a6a004c1cd839f003e11ec21c401f8096011c0ac842d003e027c007800100ed012e29a801307360b82023c04700b208b400585770ad619748c1803f137e266c31a809318f9011e02c822d00260e6c2bb839d0ad614d402382e10096195c8038114808f004c1cd839f0aee15ac29a804680f308b4005838d0315009e024807f13a201e405a8027136d02d68a2807880ff01242568537009201e401a80010a4e0fdc4a688d513a60fd4695845f0cc2115203cc049001e25da030c00f1179012e06680b7003d012602583930092004c030847b00f218dc0a340798026018423d801f013e0e74642807880c30e6c8cb8060809701240258049018a24da030c36b0026018400f809f015e01e6007807702b101861b5815910ca0124009848100c2027c057800f00ef060445e406182b2004c1cf839d08ba1984007896f12be25644bd80b50a9901262d389310aae003c0308077047225a445e835b01f63bbc0244077801e24c411c897e809325ec02490c912bd018600788e50472256202ec38d091d0136116817e808f4c1c21c84790cad00be1088c710015006e3a1833e8017003c026807f0236041400d8901001601a45838047002e01e45788737005e27dc371811715a622348f080e9047a01da017c52d0036046c0058017008e2c1c02e8ad3189e00bc44d823d023d017600d800b002e011c082807f001e0134382835d02120b1c37180c700ba13d43e981bf00c1031e007804d06ba011c03f870502120b0c11e801b0236002c13f8b0680f30e6c8bd84f6808f006c005807f001e031c026401b801e013403f807909ea04141cd801b0db614dc085801106023da48fe917b1aa2011c26b860f1e6d042e007804d00fe01e4000811b023901e601a93dd0bd201e2082c07f001e0134082800b232e01e2005c00b001e01349ee807e8017046c03f800f009a1c040058ac31152441c56984d913ed041608d807f09ea465c0858151160e041437184b1095603a4578811b033e22344fb419f8a22046c578800f009a3bcc2718ad282a301fc8cb81a6821701fc8cb800f009a0164007804d02aa01fc8cb8af109ea046c58389f7020a1b8c14584b080ff042c0d0807f020a046c0d0815100fe042c007804d035e2b0c581910b15e101fe0d0810b001e01343a7826116062b0c0cf807d207e0ccc56982d300fd067e0d0810b002d05460d0810b001e01340cf81b50e9e09840a88ad2836b06840858105033e042c007804d001606d468189ec836b0684085800f009a43cc0d7c8a915a5067e0cf800f009a042c0d0829b020a06bc08d89f706c206dc892817f04961b820d7cac321e627aa0cfc1a10216003c026874f04c2067c4fb41a18216003c0268001006a06840d789ed13d60b4c0da81bb0ff227fa0ddc9eb13da003c026807d066601fe11f91f100fd06d6007804d006a00044f6859315e106be0d0800f009a00d408581af1f362af20d7cac10343003c02680350002042c56b8ac713f60b4488f410b8342046c0d78b030002149c4fd81a7051a13a408541af823606840d78ad305be06d40db800f009a0b54007804d05fe34220dbc00f02aa01320dac1a1023606bc569800f009a27dc16f86f50fe233720d7c00f009a06bc02c8001051a2b0484e89fe835f000442688431db206844f681a7051a427c56d41a7801e016402641a182360684007804d006a) (ReplayFast.packedGroup 6 0x148c9cb406588d23cf2030c28d00e5006e29b801a80bb00045dd405785ca0b4c029c00116d100561198014809f003c00f8011007e04ec02581190db62ef49c58333114a01a2025d15d003d011e67480da808311bc5cc403993063332014c689001e00a201ac00f012500a644c846b1745007e008803f0052017400f4029a15a000402e8011001e280a003c001000d009e0078a98800f001c02c8094800f009c0148743000e21ec0158db9006703ec001402990f6001c01480bd000500a6003802710f601842bd8029237a16ec02780528053052400e8349001e05bc6b28051052d009e0038027005211ec0578405190a02b41e480bb0cfe01043098535006900a601380070d05009e013887b000e004c0078001177e00a40348dc6805319843328c89175d009e09a8233004e000402b40078106001c29c8647092608dc059843b008e13540a5876c800f124c11b80b30066001c9d3820f0051001e11c800704d608dc059849325560b5c35380d907f2055c007800115322e6403180cc806708dc05982390926059c26984dd09be041c0818109016206642d0863d00660b5c35386a1017e00f401c85c1002201fc62c812d061e0752020c097024a021a003c535000d007600780011779001e0418237003a001c0198493016602e421d40338b420234040401d846e029c055849302ce007408d8041006603f421d80bf002208e435380c11e0e003c1fc80011b6a343c4cf8b98806b152488a8167003a046c01a40398a32143c01c8035808210e2009c013009600d425e90a50026012c0008035097a427452e4013801e019400980010285002e086800a827708b4005402b8056002a01bc1ed006d04e60f6819282474b84005410b83da303207ec5fd001503ee0f691e281ef07b478a40f583da1862078c1ed21e103ae0f6883c81cb042c00540e383da420a06fc1ed183d03760f68e24817f07b48b540b383da1f4a042c1ed010902760f68e0e8137082400540998416002a04ac205001502460ff800a811b07b40c1408b83da08ea041c23100150206325800a80fb07b404e405f83da195a02cc1ed02ed0146114800a802f194c005401380b2003c0258045178a005c0098bc31f1e3acc0cd4013802612f47978a2f00a2112c5d340519e5e28bc90a8bb102ae1cdc05f88211735004e39b818d0a861c1429781df0dc647b402f808f13c6004c7098a2f176203dc028405f8896017c51740798136002a02cc04b008a048402c8065801e2f1202ccf9909de1bc40ab84f10a5e3bac63f8f4d090a003c5178ba717362ec407d8c3a80974514022c2b500962fec02284bd0a5a1cec02c813500c22ff48c593a500ae027c5f880b317bd018602284bd00b20ad413e82b50096011425e808d01022fe202cc2b500962fec39d822d0576002a02bc05900c1011602b82b5045a002c0258bfb02fe1cec1a481dd1a1601140aa8a5080af0ad4116800b00962fec39d81dd008a22fc528836117f9012e15a804b066601f41a88bfc80970ad402580110245012e02582b50092015c5fe88a906c212f426c8a5080af012c024873d1a3e0ad4116800b06ba0aea025c0dd0569009e00a822d004e012c14785a5238e1bb2025c22d009616840c187d3007a239a025c0150ecd009e11682830fa60a144734015802a02540138389045a002c0a7807904b5005600a86b30aea02540138389071a08b4005814f0022020c2cf81e70095005604a802707120e34116800b029e00441289243002a020c3b080fc804f1d641bf8065071a08b40058011007e303401380570ec2459401a890f01d5015e02b802701c608b4008917507120e340058083029d009e02b822d181a009c0fb801122ea0e241bf838d0016053c04580df04b600440048761094a12a436a86e5016e144c203807f0b7a0242045c22d002245d41c4838d0016022c0a74057845a009c04c801122ea0e241c6800b029e03d40458011004e02641c480f5045a45d40058057029d01961c6806500220024013837f013203c2013c239004d01961c6822d06fe230c1c4838d00220dfc032822d001602540a780e50ec2096a072c38d045a002c2478095845a00443e98eff25be239a032d1250ae2092a030d14500d201846008c0314ae005c180815504722ff40328233044e0654341822302d231a46b04065845a03940054061847208cc116800b228a0184032813915fe025209cc22d00160b2c0349145032a2bfc5284061845a002c8a2806100cb2bfc5fd4061845a002c00b8069228a07840af809502aa0d944448ed902c20ccc113824480b3018402c401380260192086c013021903e600980f8825b004c198411f80260b6208ec0130565046e0098aa4822b004c2ee410b80264902082c01310dd03c60098f1081cf004c74b407f802615fa00ec0130039016602c91451806000401a816280b301640968155228a01fc52b40e5866605ba066c1ab18a901e63b08078818f04e406381b103663142063cc4b1a8102de21f80cf086d02d60648ca88163004c0de40a3801e28a2050c0a3045a003c07240939dae2e645d784691771020e041809304c6099a049cd0704d23302045c093112e022a049cc9b193a095c64b408381423292026c04d02e5012e1c6822d0112002a012cd49004a3712016c22d030d009e013822d0022061c1c6822d0016))) (q (q (ReplayFast.packedGroup 6 0x31e0028b64818700145d340bf800a2e92056c0051761027e0028bb6813700145b34093800a2eba048c005177902360028b28811700145164081800a28ba039c005142901b60028a0280d700145df404b822a01b402585170a2201aa036c4330c7a1a840f2806d016606e409f406d83ca050a025c237009501ae046801e80c31ba4038404b89260184059804b004e01ac0a28423004901ae040817101e10186059804b0286012c0758372809710c42198061081e08dc05980cb013a012a032c4dd1a350186212843102c2147a02ec005031d01560028001177d00f6007803c80871c340848ee6807b0014021806100ca0154518805d092e126c248800d024200f44178bc880ab00140218061014a019422f806b0cd2048424d8499092601540a7803d0a4e1394441833a80d700140218061014a019422f806700aa126c2488121187e00f2033c527096e04dc25d84c72186153a032ceeb000a010c030805500ba044c518404380ca121402180b680cb001402a804300ce0e8c518406389e601b46264043a7ae0014021814f08be015423684e508e600f4090800500ce28c498c88431c42018c04f879a80c7001420292cd24a2198420f8bc8808700140338a3100c604849eb805508e200f40328e04806300c40214067800a485402e4063800a018c02a901b090608645e4835b27162cb400284831792406c10c87370152042c29793cd022e2db4082807280c7018c46d8065813e0602031c00520162f22030c005001e2eca02ac005018500f600280cc806f000c02b80d3016d00b6002812a801b2de40078005001a009c0ba814f01f2018a006c2370019008600282ef00c900360078061001a000c0688cbb000a03e48dc80fa801b002400e804f005a00343188050801b001401080ef00c2049401b8051000603540688055000a0434027800d017e0c1c020809306c6089c0c9403783ba03ac0964021800a03bc0868061001200dc010808a806f001402880910136009c01b868702fa0b3c02940379c8a061c8d680c680430014077810d00a20774075803701be0b440298363004240ba016c061007a03f4002805d0af600b4032c2df00a500f6002804f06060544001808700d6019c01e4061815e001404f8009003a1cec027814f006a052c3348065105620a475888690d3202b49068050801300140048b790e86053c72180610a6e07ac0b9810d0306003c0028053009e017411f85cb1b2d05ce3a1817324f500263a181eb001205da0a5c0050295018e03180fb237200e20a7c00f007e053a0cdc6830265053e002814f0be60702013c00f000a00fc05689dd215a009a0ccc5331e990076002801c829f00140a7418d800a06320cac0050115064e0028001032d05860658160822b032c02b405f822a0fc402f4075800a003c97c4035806a00168a280048023004403a40bf802202fa0c6c011055906260088c74830f00440d240978022025a0c2c01104e9006e008801a83070044890417f802230c20bec011031100ae008802a82f700444124177802215820b9c011216105be0088c8c82db00446da416b80221db20b4c0110ed5059e0088c90805f00440174163802230420b0c0111825057e0088c8082b7004466941598022323a0aac0111af904ee0088c8281bf00446b84095802231ea043c0111b8100ce0088c92805b00446d24005810e00b4008813b003e0324002402d80220254016813b01be05f411a8032812b004404380950275021e09d80eb0022021a0a9c0eb002d054602e85cb029f00045cc408982ba02220a5c00f00022eba0a3c0111a1902660088c2e802f026400b4143802231e209fc011276504ce0088dc6825b00446bf410d801e000459440178022005c03c802e80070044001410b801e25ca083c00f0692014a07dc0111ac903c60088d4881df00446e240b7802236f204cc01122cd01de0088d0e80e300443b3405780223452026c01126d1012e0088cc28073004462c40258022009200fc011134d005620380b680230044077801e802300e400880db0096013401c801119d2005409d830a809b007c00a813b007200fc00880db19d2003c025805d00ae32c478b80fa809700e400880db00c2013201cc015027600e400a813b007e003c038804b02a501c600a800f027600fc0258bba80b3035c0e1404f8002011200ac059002a013201ec1d900e100e60968039007a3f9c0264039807e057400f804f1fce041c01c404f807e057466681a309ea007c008810b1a42465c1358099009e0ea4698807708363934637403d802200f408680f1009d04b601f815d009a13d400f80110db614dc8cb913b030a01da053c0a70135049604d81c90115046e268906c822b167402fc61100bd04360e692a6821712a4253913b00ed041e135804e808311c40204103866e07e207ec7011fc503ee00780db00020174817814900ae45ca07cc001052d0126040804881b304ac09040cd801e2ea205fccb31a86095412e826910a636ea05cc70501c102c6059843a815b000454c407d87b221743d0838480f701ec03e40ab908601a2053c1cd0115025e348868f1b850256012810b26d1023604280f51cc64d72043d1670275020600782390102169c5944081801e08e400090ad140501fe82d8fe502b619e40734073881613cc91383fb0e1203e408a813280d3) (ReplayFast.packedGroup 6 0x3c02880f8803302bc903851b090202a41e1800f00ba018c08e4003801600f400c85cd004e005c00a800300190066005803d159a002200ac009001600f437a801700021a2400780551942199c44e889f107621ac00a8019029e00ec09f84eb0d261c6c30f80a10d7601c200cc00f002e002402a800b007a04c401380038d1201bc00140158012005c00780551942227441d800b007a00548a98de6802b002400b800f00aa328444e883b001600f437a814f00423d02005c01700020024007800b00aa328444e8f3f002a32640854015802e002c004800f00aa328444d8eb1001e015400a801d06ca0142005c01700320034007805d0d12006c012801f032a002a00fc01d0002007c04940258036007400b80010032024c006810f003f07140c94019801a13ec380800f00ba02bc24083c31e460384286803104a5005e004801906aa3f7400f800900320d540808017001e03f405f813d012600ac085811701e600f4012905b0e1619e433d80e702fe336c06080d7009635a2015c009003204041aa801f001e02fc09e8093002e04947b5803d0f921c040888f39029e13b48518fe30119009600f800f017e00640048f6b004a1f1a00fc0090032005c015801d0efa007c01e802b003a14b497b80e9214d007e1aa8f6b0f923884421884d1076003c10e9277011a053c95b81408033002408c8019003e1edc423912f05be20ec35d819d00b5007e00c8119001200f400f8027001e03fc613919f01d24f2c036402b802200aa00fc00f020a0144344801f00de072c01a40198232028c03488451d62005c00480190a4e00540138cd5003600f2012ceb1003343fc00e40178012005c09381192722328200bc009216e0d540078fdd00d50026007803901a600240968053002e00940638a8d0155002601c8009003214cc01689e3004900e6004801903320064007812d00a6030c0124017801e04b40298025002e026c00c80110245002601f80390012009400c80c3025900e60048025029e003c069802d02ca04b2016c00f01a60d6c0168491090a031c04d813d014a132479a402d8032003c0698637007a04347e64009801e006400480d300a6053c7599215007a026c27585cb021a154c1de846910761a7438d926b07b90066007801d0032014c0ab9215013600e4016855d018d00e6007801900a6485404d8157003a12240e280c6805b003c0a7800d1e66034a00cc113004a00647ee812c8033044c012812f0039005e2358669014a019a00ac0510023005c00a8011005a00640c4402d802e005402c4017802e0b5c00f4017802a00440a180cf016d005607a853701d605a2008c0110046015c0a7845f008a11bc234803b009a18dc00f9215007a034401640118046117c039812900ea004406e8015007205ec04b8048802b117c03981290022022429b80650876005440b401180ea117c0398057029e005c02f81cb0022032c0c8806500e1004600b814f0a6e00441b9806502d5017e00b80b3016a017a03ac45f00e604a403a8017039a24d405840758a6e02740b440738046054c16b809880cb1ba407b405780460654037801e809b003c066404ba40e00ee0a7807508de04da00cc0cb003100e6064801e8067008c009401d801e00fc00e8121215a0242012c00f00e5008e041801f01a2015a00fc115004a008c00f80330d521a9c02f4033807200ec00f8033014e008c02f804b018a01fa025c5a1029e0314246815f23a204e409d821702cd00ce00f85a10076008c019804d00be035c025814f091a04e40ad821f042a0552026c0a7003d00ce075801f8066000c011801f00be013424b814e809b007c025c023030900ce011801f00be1a94077803b00720214040816d010e025407d813300fa05e200fc01f0076166c0e6830501f604cc10f8077006500ee714803b00b2008c071805e807706e4011819501c61aa402f4023804601940258237016602ec01d807b009902ee032823701660096011802481331cb400140238046019601f800280471aa43538023010e026405b803907b6053c08d84f3046e01941fe4029805204dc2328093801e024a044c539013a05aa011c023029e021c01c83db016d02160438039035a03ea011c3cf00be1a2404182370166021c0788039004603ea040c3cf030a012c71740238b0e008c076407f82b20f640b740778182015a016c02d0145017e1fc8106806b01140a780c9017a0354068805103a6075c03b80890316051c2e58085006a00f422b80bb0e02133c03f805e80b73c7c0a74045807e011402d804f0102004c061cfdd024a0ccc741803c80b7004c02d8081001a4d2c027405b82560124061805b0e76150409a8529008a037c90c84e9246e058c42188450f5a3a3c94a405b80b604aa024c72d009102060078080815b003c0564049801e013c040804501be13a48ae80d914fa4f6402440c3801e030a083c011029d0016002810681130014044413f800a0542020c0050081040e0028102814f001405340d9800a036207cc00501f1014e0028052814700140514119800a0462003c005000d00a60028028826f00140cb412d800a0522093c005024d04ae0028212824b00141274121800a081a08bc005052d044e002874a821b0014905410b800a2a62082c005117503f6002896481bf00140ae40d3800a2dc2066c0051745)) (q (ReplayFast.packedGroup 4 0xc09180bf00320d040a78023009e199c7668041113e21ac00a8699001200f200cc0330002000c00580930206003c02a86611712227c43580070022048c05f8109002a00f438280e1029e010434c80098012009a00ac0db001e00040088123017e017408480610c3e0394913814f00821a4a003c00f001600040498003003a14b4011804f002a00f400c80550cce2ba444d8f731d620d9408190ff0266071c9828193000e076c30f8079005d00660848016802b008c00a845f006d005e006836319910056011804f002a00260058001012604440288aff0011005600187050046013c00580010126042401380af01c2053c00680090b9e199c04381a90265002e0118045001611ac01f80368017002c01e803f001e008c02286690886000c0cd8175024a022a005c023008a19a4221819b0046005400185490886003427d800a802b00fc0c6400b82121c346678e430a1e14749784009801e003402a40038006008c0224003807e000c00b8015001a002c01e82a90011001602880268007005c00a800d0006198433483410295000e00b8015001a003c02e8003015e0f0c0548481003213cc031925f0f02047a001c029000621dc4148017032600040498caf098e14ac2018879104e10847b88009001600f437a82df00360014155401b802e) (q (ReplayFast.packedGroup 2 0x2e2457f889b113a3ac441d90ff003a3e3c01e86f1029a0012006c87b000100260018001000e4f4493e84f1001a004c0848e170a5e004401e847d0012053a008c52f0022023a006c0430019004608480b880130ddc2e58086800f011c00140018002000c084800b0126005c0078055000e004400580010126) (ReplayFast.packedGroup 1 0xfc0c6800b00120004001869b0159000e005800f0012000400180051996027a002c00b001e002400680cd000e000400183510cce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31086 : (runProg 6 (evenMask 217) (s31086,get4 s31086 0) p31086).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2220 := (m.upC 42 0 [46, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [18, 63] [40] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h29 h30 h64 h72 h76 h78 h87 h88 h93 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s31086 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1130,Z5235,Z1130,Z1130⟩,⟨Z1890,Z5867,Z1890,Z1890⟩,Z2680⟩,⟨⟨(R u65 Z233 65),Z3863,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1346,Z5347,Z1346,Z1346⟩,⟨(R u72 Z2082 72),(R Z7086 u30 30),(R u72 Z2082 72),(R u72 Z2082 72)⟩,(R Z2836 u87 87)⟩,⟨⟨(R u43 Z531 43),Z4350,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1452,Z5499,Z1452,Z1452⟩,⟨(R u45 Z2304 45),(R Z7356 u16 16),(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R u107 Z3031 107)⟩,⟨⟨Z931,Z4592,Z931,Z931⟩,⟨Z1654,Z5698,Z1654,Z1654⟩,⟨(R u49 Z2523 49),Z7607,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3255⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3656,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u23 Z1168 23),Z5255,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1967,(R (R Z6397 u64 64) u128 128),Z1967,Z1967⟩,Z2736⟩,⟨⟨Z318,Z3885,Z318,Z318⟩,⟨Z1371,Z5381,Z1371,Z1371⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7182 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u88 Z2870 88)⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4450,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1556,Z5597,Z1556,Z1556⟩,⟨Z2329,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2329,Z2329⟩,(R Z3077 u64 64)⟩,⟨⟨(R Z988 u87 87),Z4644,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1731,Z5760,Z1731,Z1731⟩,⟨(R u113 Z2555 113),(R Z7736 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1266 29),Z5283,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1995,(R Z6766 u16 16),Z1995,Z1995⟩,Z2769⟩,⟨⟨(R u88 (R u72 Z387 72) 88),Z4221,(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨Z1408,Z5435,Z1408,Z1408⟩,⟨(R u43 Z2218 43),(R Z7297 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z2953⟩,⟨⟨Z753,Z4495,Z753,Z753⟩,⟨Z1579,Z5629,Z1579,Z1579⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7452 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u88 Z1020 88),Z4705,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u43 Z1804 43),Z5783,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨Z2626,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2626,Z2626⟩,Z3456⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3810,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1317,Z5311,Z1317,Z1317⟩,⟨Z2050,(R (R Z6880 u64 64) u128 128),Z2050,Z2050⟩,Z2787⟩,⟨⟨(R u65 Z437 65),Z4264,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1424,Z5466,Z1424,Z1424⟩,⟨(R u107 (R Z2241 u105 105) 107),(R (R Z7323 u16 16) u30 30),(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,Z2987⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4564,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1608,Z5652,Z1608,Z1608⟩,⟨(R u49 Z2490 49),(R Z7536 u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3202⟩,⟨⟨(R u29 (R u23 Z1057 23) 29),Z5203,(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨Z1861,Z5829,Z1861,Z1861⟩,Z2663,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1134 88),Z5240,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 Z1925 109),Z5871,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u49 Z2694 49)⟩,⟨⟨Z247,Z3873,Z247,Z247⟩,⟨Z1350,Z5353,Z1350,Z1350⟩,⟨Z2086,Z7131,Z2086,Z2086⟩,Z2840⟩,⟨⟨(R u107 Z557 107),Z4360,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1461,Z5503,Z1461,Z1461⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,(R u107 Z3041 107)⟩,⟨⟨Z936,Z4604,Z936,Z936⟩,⟨(R u88 Z1662 88),Z5702,(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R u49 Z2527 49),Z7695,(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3680,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u72 Z1239 72) 88),Z5269,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z1981,(R Z6585 u30 30),Z1981,Z1981⟩,Z2745⟩,⟨⟨(R u72 Z330 72),Z4191,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1384,Z5396,Z1384,Z1384⟩,⟨(R u106 Z2201 106),(R (R Z7201 u64 64) u128 128),(R u106 Z2201 106),(R u106 Z2201 106)⟩,(R u88 Z2882 88)⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z4456,(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R (R Z1566 u78 78) u93 93),Z5612,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u45 Z2337 45),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3099 u128 128)⟩,⟨⟨Z993,Z4672,Z993,Z993⟩,⟨(R Z1756 u42 42),Z5765,(R Z1756 u42 42),(R Z1756 u42 42)⟩,⟨Z2574,Z7755,Z2574,Z2574⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3761,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1284,Z5289,Z1284,Z1284⟩,⟨Z2018,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2018,Z2018⟩,Z2775⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z4234,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1412,Z5441,Z1412,Z1412⟩,⟨(R u43 Z2224 43),(R Z7303 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2964⟩,⟨⟨Z767,Z4499,Z767,Z767⟩,⟨(R u29 (R u23 Z1583 23) 29),Z5635,(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u88 Z1026 88),Z4712,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u107 Z1827 107),Z5787,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2637,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2637,Z2637⟩,Z3463⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3826,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1327,Z5317,Z1327,Z1327⟩,⟨Z2055,(R (R Z6923 u16 16) u30 30),Z2055,Z2055⟩,(R u23 Z2797 23)⟩,⟨⟨Z459,Z4295,Z459,Z459⟩,⟨(R u12 Z1429 12),Z5471,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z7328 u16 16),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,(R u106 Z2991 106)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4572,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1621 u93 93),Z5667,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2508 113),(R (R Z7556 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z1093 u93 93),Z5207,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1866,Z5834,Z1866,Z1866⟩,Z2668,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1146,Z5245,Z1146,Z1146⟩,⟨Z1943,(R (R Z6257 u16 16) u30 30),Z1943,Z1943⟩,(R u113 Z2714 113)⟩,⟨⟨(R u14 Z265 14),Z3877,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1355,Z5362,Z1355,Z1355⟩,⟨(R u72 Z2090 72),(R Z7142 u30 30),(R u72 Z2090 72),(R u72 Z2090 72)⟩,Z2852⟩,⟨⟨(R u12 Z568 12),Z4424,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R Z1465 u76 76),Z5508,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 Z2317 109),(R (R Z7366 u16 16) u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3047⟩,⟨⟨(R u23 Z955 23),Z4618,(R u23 Z955 23),(R u23 Z955 23)⟩,⟨(R Z1674 u128 128),Z5706,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u49 Z2531 49),(R Z7702 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3686,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u72 Z1243 72) 88),Z5274,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨Z1987,Z6616,Z1987,Z1987⟩,Z2749⟩,⟨⟨Z341,Z4202,Z341,Z341⟩,⟨Z1391,Z5410,Z1391,Z1391⟩,⟨(R u106 (R Z2205 u105 105) 106),(R (R Z7256 u64 64) u128 128),(R u106 (R Z2205 u105 105) 106),(R u106 (R Z2205 u105 105) 106)⟩,(R u113 Z2924 113)⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u30 30),Z4468,(R (R u14 (R Z696 u13 13) 14) u30 30),(R (R u14 (R Z696 u13 13) 14) u30 30)⟩,⟨(R Z1571 u78 78),Z5616,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u109 Z2357 109),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3103 u128 128)⟩,⟨⟨Z1004,Z4697,Z1004,Z1004⟩,⟨(R u106 Z1771 106),Z5770,(R u106 Z1771 106),(R u106 Z1771 106)⟩,⟨(R u113 Z2602 113),(R Z7776 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1305 u93 93),Z5303,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2028,(R (R Z6847 u64 64) u128 128),Z2028,Z2028⟩,Z2779⟩,⟨⟨(R u88 (R u72 Z396 72) 88),Z4241,(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨(R u12 Z1416 12),Z5446,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u107 Z2229 107),(R Z7310 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u106 Z2975 106)⟩,⟨⟨Z775,Z4512,Z775,Z775⟩,⟨(R u29 (R u23 Z1587 23) 29),Z5644,(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7513 u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3179 u64 64)⟩,⟨⟨Z1031,Z4724,Z1031,Z1031⟩,⟨Z1841,Z5808,Z1841,Z1841⟩,⟨Z2648,(R (R Z7836 u64 64) u128 128),Z2648,Z2648⟩,Z3489⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3842,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1335,Z5322,Z1335,Z1335⟩,⟨Z2063,(R Z6937 u30 30),Z2063,Z2063⟩,Z2816⟩,⟨⟨(R u106 Z495 106),Z4322,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u12 Z1433 12),Z5479,(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u107 (R u106 Z2269 106) 107),(R Z7343 u16 16),(R u107 (R u106 Z2269 106) 107),(R u107 (R u106 Z2269 106) 107)⟩,(R u43 Z3005 43)⟩,⟨⟨Z894,Z4577,Z894,Z894⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),Z5671,(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R u113 Z2512 113),(R Z7588 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3211⟩,⟨⟨Z1102,Z5213,Z1102,Z1102⟩,⟨Z1879,Z5843,Z1879,Z1879⟩,Z2672,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3641,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u23 Z1162 23),Z5250,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1959,(R Z6281 u16 16),Z1959,Z1959⟩,(R u113 Z2725 113)⟩,⟨⟨(R u72 Z286 72),Z3881,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1359,Z5377,Z1359,Z1359⟩,⟨(R u72 Z2094 72),(R Z7175 u16 16),(R u72 Z2094 72),(R u72 Z2094 72)⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4435,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R (R u29 (R Z1489 u13 13) 29) u30 30),Z5593,(R (R u29 (R Z1489 u13 13) 29) u30 30),(R (R u29 (R Z1489 u13 13) 29) u30 30)⟩,⟨(R u109 Z2325 109),(R Z7373 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3067⟩,⟨⟨(R Z983 u87 87),Z4631,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5756,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2551 113),(R (R Z7729 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 (R u72 Z1247 72) 88),Z5278,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨Z1991,Z6677,Z1991,Z1991⟩,Z2757⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z4208,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1397,Z5416,Z1397,Z1397⟩,⟨(R u43 Z2213 43),(R (R Z7282 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z2942 u105 105)⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4484,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1575 29),Z5624,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u109 Z2363 109),(R Z7414 u30 30),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u88 Z1016 88),Z4701,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1780,Z5779,Z1780,Z1780⟩,⟨(R u113 Z2613 113),(R Z7783 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3451⟩⟩,⟨⟨⟨Z139,Z3793,Z139,Z139⟩,⟨Z1310,Z5307,Z1310,Z1310⟩,⟨Z2046,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2046,Z2046⟩,Z2783⟩,⟨⟨(R u72 Z401 72),Z4252,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1420,Z5452,Z1420,Z1420⟩,⟨(R u107 Z2237 107),(R Z7317 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2983⟩,⟨⟨Z813,Z4556,Z813,Z813⟩,⟨Z1591,Z5648,Z1591,Z1591⟩,⟨Z2483,(R (R Z7530 u64 64) u128 128),Z2483,Z2483⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z1035,Z5195,Z1035,Z1035⟩,⟨Z1853,Z5815,Z1853,Z1853⟩,⟨Z2654,(R (R Z7848 u64 64) u128 128),Z2654,Z2654⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3859,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1341,Z5326,Z1341,Z1341⟩,⟨Z2078,(R Z7005 u30 30),Z2078,Z2078⟩,Z2827⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z4332,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨Z1444,Z5487,Z1444,Z1444⟩,⟨(R u107 Z2274 107),(R Z7350 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u43 Z3016 43)⟩,⟨⟨Z908,Z4582,Z908,Z908⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5683,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2517 113),(R Z7599 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u88 Z1122 88),Z5218,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1886,Z5863,Z1886,Z1886⟩,Z2676,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1131,Z5237,Z1131,Z1131⟩,⟨(R u45 Z1892 45),Z5868,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u65 Z237 65),Z3864,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1347,Z5349,Z1347,Z1347⟩,⟨Z2083,(R Z7098 u30 30),Z2083,Z2083⟩,(R Z2837 u87 87)⟩,⟨⟨(R u107 Z551 107),Z4351,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1454,Z5500,Z1454,Z1454⟩,⟨(R u45 Z2306 45),(R Z7358 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u107 Z3033 107)⟩,⟨⟨Z932,Z4596,Z932,Z932⟩,⟨(R u88 Z1656 88),Z5699,(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u49 Z2524 49),Z7624,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3658,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u23 Z1169 23) u24 24),Z5256,(R (R u23 Z1169 23) u24 24),(R (R u23 Z1169 23) u24 24)⟩,⟨Z1975,(R Z6533 u30 30),Z1975,Z1975⟩,Z2737⟩,⟨⟨(R u23 Z319 23),Z3886,(R u23 Z319 23),(R u23 Z319 23)⟩,⟨Z1381,Z5393,Z1381,Z1381⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7184 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u88 Z2873 88)⟩,⟨⟨(R u109 Z657 109),Z4451,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1558,Z5608,Z1558,Z1558⟩,⟨(R u45 Z2331 45),(R Z7383 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3078 u64 64)⟩,⟨⟨Z989,Z4656,Z989,Z989⟩,⟨Z1743,Z5761,Z1743,Z1743⟩,⟨(R u113 Z2556 113),(R Z7738 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3359⟩⟩,⟨⟨⟨Z87,Z3758,Z87,Z87⟩,⟨(R u29 Z1267 29),Z5284,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1996,(R Z6769 u16 16),Z1996,Z1996⟩,Z2770⟩,⟨⟨(R u72 Z388 72),Z4224,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1409,Z5438,Z1409,Z1409⟩,⟨(R u43 Z2220 43),(R (R Z7298 u16 16) u30 30),(R u43 Z2220 43),(R u43 Z2220 43)⟩,Z2957⟩,⟨⟨Z756,Z4496,Z756,Z756⟩,⟨(R u23 Z1580 23),Z5630,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7455 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u88 Z1021 88),Z4706,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u107 Z1815 107),Z5784,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2628,(R Z7791 u30 30),Z2628,Z2628⟩,Z3458⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3816,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1321,Z5312,Z1321,Z1321⟩,⟨Z2051,(R Z6901 u16 16),Z2051,Z2051⟩,Z2793⟩,⟨⟨(R u65 Z440 65),Z4276,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u12 Z1425 12),Z5468,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2242,(R Z7324 u16 16),Z2242,Z2242⟩,(R u106 Z2988 106)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4569,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1617,Z5663,Z1617,Z1617⟩,⟨(R u49 Z2505 49),(R Z7537 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3203⟩,⟨⟨(R (R Z1089 u87 87) u93 93),Z5204,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1862,Z5830,Z1862,Z1862⟩,Z2664,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1136 88),Z5242,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u109 Z1930 109),Z5872,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u14 Z255 14),Z3874,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1351,Z5358,Z1351,Z1351⟩,⟨Z2087,(R Z7137 u30 30),Z2087,Z2087⟩,Z2841⟩,⟨⟨(R u107 Z558 107),Z4362,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1462 u76 76),Z5505,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2313 109),(R (R Z7362 u16 16) u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u23 Z941 23),Z4608,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1663,Z5703,Z1663,Z1663⟩,⟨(R u49 Z2528 49),(R (R Z7696 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3682,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1240 88),Z5270,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z1982,(R (R (R Z6597 u30 30) u64 64) u128 128),Z1982,Z1982⟩,Z2746⟩,⟨⟨(R u72 Z331 72),Z4194,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1385,Z5399,Z1385,Z1385⟩,⟨(R u106 (R Z2202 u105 105) 106),(R Z7206 u30 30),(R u106 (R Z2202 u105 105) 106),(R u106 (R Z2202 u105 105) 106)⟩,(R u88 Z2885 88)⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4460,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R (R Z1568 u78 78) u93 93),Z5613,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z7388 u16 16),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,(R Z3100 u128 128)⟩,⟨⟨Z998,Z4693,Z998,Z998⟩,⟨(R u106 Z1768 106),Z5766,(R u106 Z1768 106),(R u106 Z1768 106)⟩,⟨Z2575,(R (R Z7762 u64 64) u128 128),Z2575,Z2575⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3762,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1301 u93 93),Z5290,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2020,(R (R Z6792 u64 64) u128 128),Z2020,Z2020⟩,Z2776⟩,⟨⟨(R u88 (R u72 Z393 72) 88),Z4235,(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨Z1413,Z5442,Z1413,Z1413⟩,⟨(R u43 Z2225 43),(R Z7305 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z2970 u42 42)⟩,⟨⟨Z772,Z4500,Z772,Z772⟩,⟨(R u29 Z1584 29),Z5636,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨Z2435,(R (R Z7467 u64 64) u128 128),Z2435,Z2435⟩,(R u109 Z3145 109)⟩,⟨⟨(R u88 Z1027 88),Z4716,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u107 Z1828 107),Z5788,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2645,(R (R Z7816 u64 64) u128 128),Z2645,Z2645⟩,Z3464⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3829,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1328 u30 30),Z5318,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2057,(R Z6924 u16 16),Z2057,Z2057⟩,(R u23 Z2802 23)⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4296,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u12 Z1430 12),Z5472,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u43 Z2250 43),(R Z7329 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u106 Z2992 106)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4573,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1622 u87 87) u93 93),Z5668,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2509 113),Z7558,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3208 u128 128)⟩,⟨⟨(R (R Z1094 u87 87) u93 93),Z5209,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1869,Z5835,Z1869,Z1869⟩,Z2669,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 Z1159 23),Z5246,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1947,(R (R Z6260 u16 16) u30 30),Z1947,Z1947⟩,(R u113 Z2718 113)⟩,⟨⟨(R u14 Z267 14),Z3878,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1356,Z5373,Z1356,Z1356⟩,⟨(R u72 Z2091 72),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u72 Z2091 72),(R u72 Z2091 72)⟩,(R Z2861 u64 64)⟩,⟨⟨(R u12 Z573 12),Z4430,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1477 29),Z5588,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2319 109),(R (R Z7367 u16 16) u30 30),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3052⟩,⟨⟨Z960,Z4620,Z960,Z960⟩,⟨Z1678,Z5707,Z1678,Z1678⟩,⟨(R u49 Z2532 49),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3688,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 (R u72 Z1244 72) 88),Z5275,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z1988,(R (R Z6628 u64 64) u128 128),Z1988,Z1988⟩,Z2750⟩,⟨⟨(R Z352 u87 87),Z4203,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1392,Z5411,Z1392,Z1392⟩,⟨(R u106 (R Z2206 u105 105) 106),(R Z7259 u30 30),(R u106 (R Z2206 u105 105) 106),(R u106 (R Z2206 u105 105) 106)⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),Z4474,(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨Z1572,Z5617,Z1572,Z1572⟩,⟨(R u109 Z2358 109),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3104 u128 128)⟩,⟨⟨Z1005,Z4698,Z1005,Z1005⟩,⟨(R u106 Z1772 106),Z5771,(R u106 Z1772 106),(R u106 Z1772 106)⟩,⟨(R u113 Z2603 113),(R Z7777 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3769,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1306 u93 93),Z5304,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2038,(R Z6849 u30 30),Z2038,Z2038⟩,Z2780⟩,⟨⟨(R u72 Z397 72),Z4243,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1417,Z5449,Z1417,Z1417⟩,⟨(R u107 Z2230 107),(R (R Z7311 u16 16) u30 30),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2976⟩,⟨⟨Z776,Z4553,Z776,Z776⟩,⟨(R u29 Z1588 29),Z5645,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7522 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u88 Z1032 88),Z4728,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1847,Z5809,Z1847,Z1847⟩,⟨Z2651,(R (R Z7839 u64 64) u128 128),Z2651,Z2651⟩,Z3491⟩⟩,⟨⟨⟨Z194,Z3847,Z194,Z194⟩,⟨Z1336,Z5323,Z1336,Z1336⟩,⟨Z2066,(R Z6962 u30 30),Z2066,Z2066⟩,Z2818⟩,⟨⟨(R u106 Z505 106),Z4329,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1440,Z5480,Z1440,Z1440⟩,⟨(R u107 (R u106 Z2270 106) 107),(R (R Z7344 u16 16) u30 30),(R u107 (R u106 Z2270 106) 107),(R u107 (R u106 Z2270 106) 107)⟩,(R u43 Z3007 43)⟩,⟨⟨Z904,Z4578,Z904,Z904⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),Z5675,(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2513 113),Z7592,(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3232 u64 64)⟩,⟨⟨Z1105,Z5214,Z1105,Z1105⟩,⟨Z1880,Z5845,Z1880,Z1880⟩,Z2673,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3652,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u23 Z1163 23),Z5251,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1962,(R (R (R Z6289 u16 16) u64 64) u128 128),Z1962,Z1962⟩,(R u113 Z2726 113)⟩,⟨⟨(R u72 Z289 72),Z3882,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1360,Z5378,Z1360,Z1360⟩,⟨(R u72 Z2095 72),(R Z7177 u16 16),(R u72 Z2095 72),(R u72 Z2095 72)⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4436,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R (R u29 (R Z1490 u13 13) 29) u30 30),Z5594,(R (R u29 (R Z1490 u13 13) 29) u30 30),(R (R u29 (R Z1490 u13 13) 29) u30 30)⟩,⟨(R u109 Z2326 109),(R Z7374 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z984 u87 87),Z4632,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5757,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2552 113),(R (R Z7732 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R Z1249 u87 87) 88),Z5280,(R u88 (R Z1249 u87 87) 88),(R u88 (R Z1249 u87 87) 88)⟩,⟨Z1992,(R (R Z6697 u64 64) u128 128),Z1992,Z1992⟩,Z2762⟩,⟨⟨(R u72 Z384 72),Z4214,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1403,Z5417,Z1403,Z1403⟩,⟨(R u43 Z2214 43),(R (R Z7292 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2946⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4488,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1576 29),Z5625,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7422 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z1017,Z4702,Z1017,Z1017⟩,⟨Z1784,Z5780,Z1784,Z1784⟩,⟨(R u113 Z2614 113),(R Z7785 u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3452⟩⟩,⟨⟨⟨Z141,Z3794,Z141,Z141⟩,⟨Z1311,Z5308,Z1311,Z1311⟩,⟨Z2047,Z6872,Z2047,Z2047⟩,Z2784⟩,⟨⟨(R u1 Z414 1),Z4254,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u12 Z1421 12),Z5453,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u107 Z2238 107),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u106 Z2984 106)⟩,⟨⟨(R u72 Z823 72),Z4557,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u23 Z1592 23),Z5649,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R Z2484 u128 128),(R Z7531 u30 30),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3189⟩,⟨⟨Z1042,Z5196,Z1042,Z1042⟩,⟨Z1856,Z5816,Z1856,Z1856⟩,Z2659,Z3508⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3860,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1343,Z5340,Z1343,Z1343⟩,⟨(R u72 Z2079 72),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u72 Z2079 72),(R u72 Z2079 72)⟩,Z2830⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4340,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1446,Z5489,Z1446,Z1446⟩,⟨(R u107 Z2276 107),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u43 Z3018 43)⟩,⟨⟨Z920,Z4584,Z920,Z920⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),Z5686,(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2518 113),(R Z7601 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3237⟩,⟨⟨(R u88 Z1123 88),Z5219,(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1887,Z5864,Z1887,Z1887⟩,Z2677,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1132 88),Z5238,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u109 Z1918 109),Z5869,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u49 Z2687 49)⟩,⟨⟨(R u65 Z239 65),Z3866,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1348,Z5350,Z1348,Z1348⟩,⟨(R u72 Z2084 72),(R Z7119 u30 30),(R u72 Z2084 72),(R u72 Z2084 72)⟩,(R Z2838 u87 87)⟩,⟨⟨(R u107 Z554 107),Z4352,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1457,Z5501,Z1457,Z1457⟩,⟨(R u45 Z2307 45),(R Z7359 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u107 Z3035 107)⟩,⟨⟨Z933,Z4601,Z933,Z933⟩,⟨Z1657,Z5700,Z1657,Z1657⟩,⟨(R u49 Z2525 49),(R (R Z7631 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3671,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u23 Z1170 23) u24 24),Z5257,(R (R u23 Z1170 23) u24 24),(R (R u23 Z1170 23) u24 24)⟩,⟨Z1976,Z6545,Z1976,Z1976⟩,Z2738⟩,⟨⟨(R u23 Z320 23),Z3946,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1382,Z5394,Z1382,Z1382⟩,⟨(R u106 Z2197 106),(R Z7186 u16 16),(R u106 Z2197 106),(R u106 Z2197 106)⟩,(R u88 Z2876 88)⟩,⟨⟨(R u109 Z659 109),Z4452,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1560,Z5609,Z1560,Z1560⟩,⟨(R u45 Z2332 45),(R Z7384 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3087⟩,⟨⟨Z991,Z4664,Z991,Z991⟩,⟨Z1754,Z5763,Z1754,Z1754⟩,⟨(R u113 Z2557 113),(R (R (R Z7740 u30 30) u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3373⟩⟩,⟨⟨⟨Z88,Z3759,Z88,Z88⟩,⟨Z1278,Z5287,Z1278,Z1278⟩,⟨Z2006,(R Z6773 u16 16),Z2006,Z2006⟩,Z2771⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z4228,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1410,Z5439,Z1410,Z1410⟩,⟨(R u43 Z2222 43),(R Z7299 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2959⟩,⟨⟨Z758,Z4497,Z758,Z758⟩,⟨(R u23 Z1581 23),Z5631,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7456 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u88 Z1022 88),Z4707,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u107 Z1818 107),Z5785,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2633,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2633,Z2633⟩,Z3460⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3817,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1322,Z5314,Z1322,Z1322⟩,⟨Z2052,(R Z6919 u16 16),Z2052,Z2052⟩,Z2795⟩,⟨⟨(R u65 Z446 65),Z4288,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1426,Z5469,Z1426,Z1426⟩,⟨(R u43 Z2247 43),(R Z7325 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u106 Z2989 106)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4570,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1619 u87 87) u93 93),Z5664,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2506 113),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3205 u128 128)⟩,⟨⟨(R (R Z1090 u87 87) u93 93),Z5205,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1863,Z5831,Z1863,Z1863⟩,Z2665,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1138,Z5243,Z1138,Z1138⟩,⟨(R u109 Z1931 109),Z6072,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2712 113)⟩,⟨⟨(R u14 Z256 14),Z3875,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1352,Z5360,Z1352,Z1352⟩,⟨(R u72 Z2088 72),(R Z7138 u30 30),(R u72 Z2088 72),(R u72 Z2088 72)⟩,Z2843⟩,⟨⟨(R Z559 u76 76),Z4364,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1463 u76 76),Z5506,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u109 Z2315 109),(R (R Z7364 u16 16) u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u23 Z953 23),Z4612,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R u88 Z1665 88),Z5704,(R u88 Z1665 88),(R u88 Z1665 88)⟩,⟨(R u49 Z2529 49),(R Z7697 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3683,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z5272,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z1985,(R (R (R Z6599 u30 30) u64 64) u128 128),Z1985,Z1985⟩,Z2747⟩,⟨⟨(R u72 Z333 72),Z4196,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1387,Z5408,Z1387,Z1387⟩,⟨(R u106 (R Z2203 u105 105) 106),(R (R Z7247 u64 64) u128 128),(R u106 (R Z2203 u105 105) 106),(R u106 (R Z2203 u105 105) 106)⟩,(R Z2887 u128 128)⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),Z4461,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨(R (R Z1569 u78 78) u93 93),Z5614,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z7389 u16 16),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,(R Z3101 u128 128)⟩,⟨⟨Z999,Z4695,Z999,Z999⟩,⟨Z1769,Z5767,Z1769,Z1769⟩,⟨(R u49 Z2576 49),(R (R Z7768 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3405⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1302 u93 93),Z5291,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2021,Z6842,Z2021,Z2021⟩,Z2777⟩,⟨⟨(R u72 Z394 72),Z4236,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1414,Z5444,Z1414,Z1414⟩,⟨(R u107 Z2227 107),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z2971 u42 42)⟩,⟨⟨Z773,Z4504,Z773,Z773⟩,⟨(R u29 Z1585 29),Z5637,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R Z2456 u64 64),(R (R Z7482 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3153 u93 93)⟩,⟨⟨(R u88 Z1028 88),Z4718,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1833,Z5795,Z1833,Z1833⟩,⟨Z2646,(R (R Z7817 u64 64) u128 128),Z2646,Z2646⟩,Z3465⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3830,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1330 u30 30),Z5319,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2060,(R Z6928 u16 16),Z2060,Z2060⟩,(R u23 Z2807 23)⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4318,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨Z1431,Z5476,Z1431,Z1431⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z7330 u16 16),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,Z2994⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4574,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1624 u87 87) u93 93),Z5669,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2510 113),(R Z7579 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3209⟩,⟨⟨Z1095,Z5210,Z1095,Z1095⟩,⟨Z1875,Z5836,Z1875,Z1875⟩,Z2670,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3637,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 Z1160 23),Z5248,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1953,(R Z6269 u16 16),Z1953,Z1953⟩,(R u113 Z2719 113)⟩,⟨⟨(R Z270 u8 8),Z3879,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1357,Z5374,Z1357,Z1357⟩,⟨Z2092,Z7149,Z2092,Z2092⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨(R u12 Z579 12),Z4432,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1479 29),Z5589,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2320 109),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3056⟩,⟨⟨Z970,Z4624,Z970,Z970⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5753,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2549 113),(R (R Z7711 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1245 88),Z5276,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z1989,(R (R Z6649 u64 64) u128 128),Z1989,Z1989⟩,Z2754⟩,⟨⟨(R u72 Z380 72),Z4205,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1394,Z5414,Z1394,Z1394⟩,⟨(R u43 Z2210 43),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u113 Z2934 113)⟩,⟨⟨Z724,Z4476,Z724,Z724⟩,⟨(R u29 Z1573 29),Z5622,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3105⟩,⟨⟨Z1009,Z4699,Z1009,Z1009⟩,⟨(R u106 Z1774 106),Z5772,(R u106 Z1774 106),(R u106 Z1774 106)⟩,⟨(R u113 Z2604 113),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1307,Z5305,Z1307,Z1307⟩,⟨Z2043,(R Z6850 u30 30),Z2043,Z2043⟩,Z2781⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4244,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1418,Z5450,Z1418,Z1418⟩,⟨(R u107 Z2235 107),(R Z7312 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u106 Z2978 106)⟩,⟨⟨(R u72 Z811 72),Z4554,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u23 Z1589 23),Z5646,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨Z2479,Z7525,Z2479,Z2479⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u88 Z1033 88),Z4732,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1849,Z5810,Z1849,Z1849⟩,⟨Z2652,(R (R Z7841 u64 64) u128 128),Z2652,Z2652⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3854,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1338,Z5324,Z1338,Z1338⟩,⟨Z2076,(R Z7003 u30 30),Z2076,Z2076⟩,Z2819⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4330,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1441,Z5483,Z1441,Z1441⟩,⟨(R u107 (R u106 Z2271 106) 107),(R Z7345 u16 16),(R u107 (R u106 Z2271 106) 107),(R u107 (R u106 Z2271 106) 107)⟩,(R u43 Z3009 43)⟩,⟨⟨Z906,Z4579,Z906,Z906⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5676,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z7596 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3234 u64 64)⟩,⟨⟨Z1114,Z5215,Z1114,Z1114⟩,⟨Z1884,Z5846,Z1884,Z1884⟩,Z2674,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3653,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u23 Z1164 23),Z5253,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1964,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1964,Z1964⟩,Z2731⟩,⟨⟨(R Z298 u78 78),Z3883,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1361,Z5379,Z1361,Z1361⟩,⟨Z2096,(R Z7178 u16 16),Z2096,Z2096⟩,Z2867⟩,⟨⟨(R u12 Z589 12),Z4444,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R (R u29 (R Z1491 u13 13) 29) u30 30),Z5595,(R (R u29 (R Z1491 u13 13) 29) u30 30),(R (R u29 (R Z1491 u13 13) 29) u30 30)⟩,⟨(R u109 Z2327 109),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3074 u64 64)⟩,⟨⟨(R Z985 u87 87),Z4636,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5758,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2553 113),(R Z7733 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3739,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1254,Z5281,Z1254,Z1254⟩,⟨Z1993,(R (R Z6705 u64 64) u128 128),Z1993,Z1993⟩,Z2763⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z4216,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1404,Z5431,Z1404,Z1404⟩,⟨(R u43 Z2216 43),(R Z7294 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2947⟩,⟨⟨(R Z749 u16 16),Z4493,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u23 Z1577 23),Z5627,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7443 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z1018,Z4703,Z1018,Z1018⟩,⟨(R u43 Z1789 43),Z5781,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2616 113),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3799,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1315,Z5309,Z1315,Z1315⟩,⟨Z2048,(R (R Z6873 u64 64) u128 128),Z2048,Z2048⟩,Z2785⟩,⟨⟨(R Z429 u13 13),Z4256,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1422,Z5464,Z1422,Z1422⟩,⟨(R u107 Z2239 107),(R Z7321 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2985⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4558,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1604,Z5650,Z1604,Z1604⟩,⟨(R Z2485 u128 128),(R Z7533 u30 30),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3191⟩,⟨⟨(R u29 (R u23 Z1044 23) 29),Z5198,(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z1858,Z5821,Z1858,Z1858⟩,Z2660,Z3514⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3861,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1344,Z5342,Z1344,Z1344⟩,⟨Z2080,(R (R Z7033 u64 64) u128 128),Z2080,Z2080⟩,Z2834⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z4344,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1448,Z5491,Z1448,Z1448⟩,⟨(R u45 Z2299 45),(R (R Z7353 u16 16) u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u43 Z3019 43)⟩,⟨⟨Z924,Z4586,Z924,Z924⟩,⟨Z1652,Z5688,Z1652,Z1652⟩,⟨(R u113 Z2519 113),(R Z7602 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3248⟩,⟨⟨(R u88 Z1124 88),Z5220,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1888,Z5865,Z1888,Z1888⟩,Z2678,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1133 88),Z5239,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u109 Z1924 109),Z5870,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u49 Z2688 49)⟩,⟨⟨Z244,Z3868,Z244,Z244⟩,⟨Z1349,Z5351,Z1349,Z1349⟩,⟨(R u72 Z2085 72),(R Z7128 u30 30),(R u72 Z2085 72),(R u72 Z2085 72)⟩,(R Z2839 u87 87)⟩,⟨⟨(R u107 Z556 107),Z4358,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1460 u76 76),Z5502,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2309 45),(R Z7360 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u107 Z3037 107)⟩,⟨⟨Z934,Z4603,Z934,Z934⟩,⟨(R u88 Z1659 88),Z5701,(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u49 Z2526 49),(R Z7688 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3672,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1238 88),Z5268,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1979,(R Z6577 u30 30),Z1979,Z1979⟩,Z2742⟩,⟨⟨(R u72 Z328 72),Z4189,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1383,Z5395,Z1383,Z1383⟩,⟨(R u106 Z2199 106),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u106 Z2199 106),(R u106 Z2199 106)⟩,(R u88 Z2879 88)⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4454,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1563,Z5610,Z1563,Z1563⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z7385 u16 16),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3098⟩,⟨⟨Z992,Z4668,Z992,Z992⟩,⟨(R Z1755 u42 42),Z5764,(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨(R u113 Z2558 113),(R (R Z7747 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3760,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1283,Z5288,Z1283,Z1283⟩,⟨Z2017,(R Z6775 u16 16),Z2017,Z2017⟩,Z2774⟩,⟨⟨(R u72 Z390 72),Z4233,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1411,Z5440,Z1411,Z1411⟩,⟨(R u43 Z2223 43),(R Z7301 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2961⟩,⟨⟨Z762,Z4498,Z762,Z762⟩,⟨Z1582,Z5634,Z1582,Z1582⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7457 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u109 Z3139 109)⟩,⟨⟨Z1024,Z4708,Z1024,Z1024⟩,⟨(R u107 Z1819 107),Z5786,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2636,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2636,Z2636⟩,Z3462⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3823,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1323,Z5315,Z1323,Z1323⟩,⟨Z2054,(R Z6922 u16 16),Z2054,Z2054⟩,(R u23 Z2796 23)⟩,⟨⟨(R Z455 u105 105),Z4293,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨(R u12 Z1427 12),Z5470,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u43 Z2248 43),(R Z7327 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z2990⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4571,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1620 u87 87) u93 93),Z5665,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2507 113),(R (R Z7545 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z1091 u87 87),Z5206,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1864,Z5832,Z1864,Z1864⟩,Z2666,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1140,Z5244,Z1140,Z1140⟩,⟨Z1939,(R Z6253 u16 16),Z1939,Z1939⟩,(R u113 Z2713 113)⟩,⟨⟨(R u14 Z264 14),Z3876,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1353,Z5361,Z1353,Z1353⟩,⟨Z2089,(R Z7140 u30 30),Z2089,Z2089⟩,Z2846⟩,⟨⟨(R u12 Z567 12),Z4422,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R Z1464 u76 76),Z5507,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u109 Z2316 109),(R (R Z7365 u16 16) u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u23 Z954 23),Z4616,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u88 Z1668 88),Z5705,(R u88 Z1668 88),(R u88 Z1668 88)⟩,⟨(R u49 Z2530 49),(R Z7699 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3684,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1242 88),Z5273,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1986,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1986,Z1986⟩,Z2748⟩,⟨⟨(R u72 Z335 72),Z4201,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1388,Z5409,Z1388,Z1388⟩,⟨(R u106 (R Z2204 u105 105) 106),Z7251,(R u106 (R Z2204 u105 105) 106),(R u106 (R Z2204 u105 105) 106)⟩,(R u49 Z2902 49)⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),Z4463,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨(R (R Z1570 u78 78) u93 93),Z5615,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3102⟩,⟨⟨Z1003,Z4696,Z1003,Z1003⟩,⟨Z1770,Z5769,Z1770,Z1770⟩,⟨(R u49 Z2579 49),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1304,Z5294,Z1304,Z1304⟩,⟨Z2022,Z6843,Z2022,Z2022⟩,Z2778⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z4240,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1415,Z5445,Z1415,Z1415⟩,⟨(R u107 Z2228 107),(R Z7307 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2973⟩,⟨⟨Z774,Z4508,Z774,Z774⟩,⟨(R u29 (R u23 Z1586 23) 29),Z5643,(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨(R Z2457 u16 16),(R (R Z7488 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3158⟩,⟨⟨Z1030,Z4720,Z1030,Z1030⟩,⟨Z1837,Z5807,Z1837,Z1837⟩,⟨Z2647,(R (R Z7822 u64 64) u128 128),Z2647,Z2647⟩,Z3467⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3831,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1334,Z5320,Z1334,Z1334⟩,⟨Z2061,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2061,Z2061⟩,Z2815⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4320,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u12 Z1432 12),Z5478,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,Z2999⟩,⟨⟨Z883,Z4576,Z883,Z883⟩,⟨Z1625,Z5670,Z1625,Z1625⟩,⟨(R u113 Z2511 113),(R (R Z7587 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3210 u128 128)⟩,⟨⟨Z1101,Z5212,Z1101,Z1101⟩,⟨Z1877,Z5837,Z1877,Z1877⟩,Z2671,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3639,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u23 Z1161 23),Z5249,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1955,(R Z6272 u16 16),Z1955,Z1955⟩,(R u113 Z2720 113)⟩,⟨⟨(R u72 Z277 72),Z3880,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1358,Z5375,Z1358,Z1358⟩,⟨(R u72 Z2093 72),(R Z7173 u16 16),(R u72 Z2093 72),(R u72 Z2093 72)⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4433,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R (R u29 (R Z1487 u13 13) 29) u30 30),Z5590,(R (R u29 (R Z1487 u13 13) 29) u30 30),(R (R u29 (R Z1487 u13 13) 29) u30 30)⟩,⟨(R u109 Z2321 109),(R Z7371 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3061⟩,⟨⟨Z971,Z4629,Z971,Z971⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5754,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2550 113),(R (R Z7726 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u72 Z1246 72) 88),Z5277,(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨Z1990,(R (R Z6669 u64 64) u128 128),Z1990,Z1990⟩,Z2756⟩,⟨⟨(R u72 Z381 72),Z4207,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1395,Z5415,Z1395,Z1395⟩,⟨(R u43 Z2212 43),(R (R Z7271 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u113 Z2937 113)⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4480,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 (R u23 Z1574 23) 29),Z5623,(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z7402 u30 30),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z1014 u24 24),Z4700,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u106 Z1775 106),Z5773,(R u106 Z1775 106),(R u106 Z1775 106)⟩,⟨(R u113 Z2605 113),(R Z7782 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3774,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1309,Z5306,Z1309,Z1309⟩,⟨Z2044,(R Z6851 u30 30),Z2044,Z2044⟩,Z2782⟩,⟨⟨(R u88 (R u72 Z399 72) 88),Z4248,(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨(R u12 Z1419 12),Z5451,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u107 Z2236 107),(R Z7316 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2979⟩,⟨⟨(R u72 Z812 72),Z4555,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u23 Z1590 23),Z5647,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R Z2482 u128 128),Z7526,(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u88 Z1034 88),Z5193,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1850,Z5814,Z1850,Z1850⟩,⟨Z2653,(R (R Z7845 u64 64) u128 128),Z2653,Z2653⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3858,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1340,Z5325,Z1340,Z1340⟩,⟨Z2077,(R Z7004 u30 30),Z2077,Z2077⟩,Z2821⟩,⟨⟨Z512,Z4331,Z512,Z512⟩,⟨Z1443,Z5485,Z1443,Z1443⟩,⟨(R u107 Z2273 107),(R Z7347 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u43 Z3011 43)⟩,⟨⟨Z907,Z4580,Z907,Z907⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),Z5682,(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2516 113),(R Z7597 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R Z1119 u24 24) u30 30),Z5217,(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨Z1885,Z5852,Z1885,Z1885⟩,Z2675,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3654,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u23 Z1167 23),Z5254,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1965,Z6320,Z1965,Z1965⟩,Z2734⟩,⟨⟨Z300,Z3884,Z300,Z300⟩,⟨Z1362,Z5380,Z1362,Z1362⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z7179 u16 16) u30 30),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,Z2869⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4449,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 (R Z1492 u13 13) 29),Z5596,(R u29 (R Z1492 u13 13) 29),(R u29 (R Z1492 u13 13) 29)⟩,⟨(R u109 (R Z2328 u105 105) 109),(R Z7379 u16 16),(R u109 (R Z2328 u105 105) 109),(R u109 (R Z2328 u105 105) 109)⟩,(R Z3075 u64 64)⟩,⟨⟨Z986,Z4640,Z986,Z986⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5759,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2554 113),(R Z7735 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3741,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1255 29),Z5282,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1994,(R Z6715 u16 16),Z1994,Z1994⟩,Z2768⟩,⟨⟨(R u72 Z386 72),Z4220,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1407,Z5433,Z1407,Z1407⟩,⟨(R u43 Z2217 43),(R Z7296 u16 16),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z2950⟩,⟨⟨Z752,Z4494,Z752,Z752⟩,⟨Z1578,Z5628,Z1578,Z1578⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7444 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z1019,Z4704,Z1019,Z1019⟩,⟨(R u43 Z1801 43),Z5782,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2617 113),(R Z7787 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3800,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1316,Z5310,Z1316,Z1316⟩,⟨Z2049,(R (R Z6877 u64 64) u128 128),Z2049,Z2049⟩,Z2786⟩,⟨⟨(R u65 Z434 65),Z4262,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u12 Z1423 12),Z5465,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u107 Z2240 107),(R Z7322 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u106 Z2986 106)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4560,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1605,Z5651,Z1605,Z1605⟩,⟨(R Z2486 u128 128),(R Z7534 u30 30),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3193⟩,⟨⟨(R u29 (R u23 Z1056 23) 29),Z5199,(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,⟨Z1859,Z5828,Z1859,Z1859⟩,Z2662,Z3531⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3862,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1345,Z5344,Z1345,Z1345⟩,⟨Z2081,(R Z7065 u16 16),Z2081,Z2081⟩,(R Z2835 u87 87)⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4349,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1450,Z5493,Z1450,Z1450⟩,⟨(R u45 Z2300 45),(R Z7354 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u107 Z3028 107)⟩,⟨⟨Z930,Z4588,Z930,Z930⟩,⟨(R u88 Z1653 88),Z5689,(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u113 Z2521 113),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3252⟩,⟨⟨(R u88 Z1125 88),Z5221,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1889,Z5866,Z1889,Z1889⟩,Z2679,Z3596⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31086 ok31086)
