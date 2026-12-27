import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s26653 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457393) (lf 57349) (lf 57349)) (node (lf 7315234853) (lf 6641602572536254922782) (lf 7315234853) (lf 7315234853)) (node (lf 62128917192781) (lf 129751499767816) (lf 62128917192781) (lf 62128917192781)) (lf 62129856913489)) (node (node (lf 1006739467) (lf 927848736225869854) (lf 1006739467) (lf 1006739467)) (node (lf 134702322458773) (lf 7527082324569524437036) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810587) (lf 130853293113386) (lf 1810587) (lf 1810587)) (lf 17114833147)) (node (node (lf 14295670933) (lf 139648580960286) (lf 14295670933) (lf 14295670933)) (node (lf 17181450430) (lf 9372026976508780085344) (lf 17181450430) (lf 17181450430)) (lf 1925315) (lf 3285391)) (node (node (lf 8412490009117514285188) (lf 123159530176596) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5302214667) (lf 140752454975524) (lf 5302214667) (lf 5302214667)) (lf 16040960235) (lf 3309881))) (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 12819193999) (lf 8264979101420431556638) (lf 12819193999) (lf 12819193999)) (node (lf 1080987069898670284) (lf 1153051256375050252) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 141303419347153)) (node (node (lf 24740957888523) (lf 837768490630152227) (lf 24740957888523) (lf 24740957888523)) (node (lf 1531963) (lf 8855446056262632734764) (lf 1531963) (lf 1531963)) (node (lf 6241820749) (lf 17181425726) (lf 6241820749) (lf 6241820749)) (lf 1711436585663037532)) (node (node (lf 12550627475) (lf 112161729380396) (lf 12550627475) (lf 12550627475)) (node (lf 117111747322053) (lf 1062972116733624328) (lf 117111747322053) (lf 117111747322053)) (lf 16443580645) (lf 3293455)) (node (node (lf 1384489) (lf 918826688060915740) (lf 1384489) (lf 1384489)) (node (lf 59928820162573) (lf 14161428530) (lf 59928820162573) (lf 59928820162573)) (lf 110016824881924623630630988) (lf 3342661))) (node (node (node (lf 10000343173) (lf 12482723875) (lf 10000343173) (lf 10000343173)) (node (lf 167130062749736) (lf 8855446048566051340318) (lf 167130062749736) (lf 167130062749736)) (node (lf 134705007206597) (lf 12751994942) (lf 134705007206597) (lf 134705007206597)) (lf 68727329169461)) (node (node (lf 1171471) (lf 954875282128011340) (lf 1171471) (lf 1171471)) (node (lf 1126004372998013082) (lf 9298239976024551850036) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1040479) (lf 17181868148) (lf 1040479) (lf 1040479)) (lf 14093884496544365527102)) (node (node (lf 999887088878043278) (lf 109963645616186) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 13490512007) (lf 1044957718626762766) (lf 13490512007) (lf 13490512007)) (lf 16040911047) (lf 3260709)) (node (node (lf 7046897705) (lf 1135006070465789980) (lf 7046897705) (lf 7046897705)) (node (lf 130305886822541) (lf 14161674320) (lf 130305886822541) (lf 130305886822541)) (lf 139104127590573) (lf 3490133))) (node (node (node (lf 13355786375) (lf 16107044931) (lf 13355786375) (lf 13355786375)) (node (lf 8929061900174174208146) (lf 8265006128515753967656) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 974871) (lf 114360215797796) (lf 974871) (lf 974871)) (lf 139104664330421)) (node (node (lf 3422724115) (lf 15033171996) (lf 3422724115) (lf 3422724115)) (node (lf 140200686117023) (lf 9298077853035035983936) (lf 140200686117023) (lf 140200686117023)) (lf 1153045214564843680) (lf 17249067201)) (node (node (lf 1466531) (lf 112163608428616) (lf 1466531) (lf 1466531)) (node (lf 128107132035271) (lf 14966587448) (lf 128107132035271) (lf 128107132035271)) (lf 16175145189) (lf 3244337)) (node (node (lf 12550774955) (lf 1080976068271767580) (lf 12550774955) (lf 12550774955)) (node (lf 131405666967695) (lf 1062972121565462608) (lf 131405666967695) (lf 131405666967695)) (lf 13503584177088541540430) (lf 3342691)))) (node (node (node (node (lf 155659) (lf 3342709) (lf 155659) (lf 155659)) (node (lf 130303739125925) (lf 8264916051025648255006) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085573325) (lf 90169349013516) (lf 123709085573325) (lf 123709085573325)) (lf 7584194665)) (node (node (lf 2885902347) (lf 1080971123556745246) (lf 2885902347) (lf 2885902347)) (node (lf 1098977826827436180) (lf 9371756731943835041836) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728715) (lf 129754318340146) (lf 1728715) (lf 1728715)) (lf 17114816755)) (node (node (lf 10805747849) (lf 105564391079976) (lf 10805747849) (lf 10805747849)) (node (lf 565315) (lf 1004384089891045384) (lf 565315) (lf 565315)) (lf 1876069) (lf 3178761)) (node (node (lf 1324080283297005574) (lf 131956428636256) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 13758980235) (lf 1004417077253636134) (lf 13758980235) (lf 13758980235)) (lf 16846282987) (lf 3506491))) (node (node (node (lf 1089541) (lf 3506559) (lf 1089541) (lf 1089541)) (node (lf 16040583335) (lf 7379562407478526738462) (lf 16040583335) (lf 16040583335)) (node (lf 1745107) (lf 90169885884436) (lf 1745107) (lf 1745107)) (lf 1153054011731837136)) (node (node (lf 9887797121270128132100) (lf 1008905279020490804) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11585104751532957909018) (lf 7527109350565335220276) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241755165) (lf 17181474884) (lf 6241755165) (lf 6241755165)) (lf 141304224719085)) (node (node (lf 10478164980977407000588) (lf 131952938975276) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 117111747289221) (lf 1004396184787566604) (lf 117111747289221) (lf 117111747289221)) (lf 15906676933) (lf 3375389)) (node (node (lf 3825541159) (lf 1080956277062172700) (lf 3825541159) (lf 3825541159)) (node (lf 100344827939109294114897932) (lf 116012436029496) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 132507057873101) (lf 3244363))) (node (node (node (lf 11074117765) (lf 12886237248) (lf 11074117765) (lf 11074117765)) (node (lf 167133284139048) (lf 9372026940224896368670) (lf 167133284139048) (lf 167133284139048)) (node (lf 990909030104334484) (lf 2097312) (lf 990909030104334484) (lf 990909030104334484)) (lf 16443662549)) (node (node (lf 1216014781350232070) (lf 1135020368882270286) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 69823350956091) (lf 8265042167208377647162) (lf 69823350956091) (lf 69823350956091)) (lf 2089183) (lf 140204578824383)) (node (node (lf 12953329823) (lf 123157785346106) (lf 12953329823) (lf 12953329823)) (node (lf 8486430125394151096454) (lf 1004396185324437524) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1908841) (lf 3211559)) (node (node (lf 128104447402121) (lf 1135009369000722460) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707800064226900869260) (lf 15839420524) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 9298240007368016167084) (lf 3490139))) (node (node (node (lf 1122313) (lf 17046986878) (lf 1122313) (lf 1122313)) (node (lf 64325255864371) (lf 9371846801737359360040) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510288981) (lf 17181212708) (lf 6510288981) (lf 6510288981)) (lf 17248985321)) (node (node (lf 945853788618653843) (lf 92369580261406) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 12819325087) (lf 9371954901322555981888) (lf 12819325087) (lf 12819325087)) (lf 876647) (lf 17249050849)) (node (node (lf 88255274414894044227608610) (lf 131954818023496) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 114912455598217) (lf 130856850292846) (lf 114912455598217) (lf 114912455598217)) (lf 16175145161) (lf 3195187)) (node (node (lf 129205167038635) (lf 1080987063388209180) (lf 129205167038635) (lf 129205167038635)) (node (lf 8781650092566125297806) (lf 1071986467847127148) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16175194343) (lf 3260777)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 129753983303844) (lf 7084360459103108497438) (lf 129753983303844) (lf 129753983303844)) (node (lf 132506252353743) (lf 104463000387596) (lf 132506252353743) (lf 132506252353743)) (lf 132507192107241)) (node (node (lf 11476770955) (lf 864783498371137576) (lf 11476770955) (lf 11476770955)) (node (lf 1556658) (lf 8265042159511796252716) (lf 1556658) (lf 1556658)) (node (lf 1663131) (lf 15570108472) (lf 1663131) (lf 1663131)) (lf 16846250171)) (node (node (lf 1310856) (lf 123156577386536) (lf 1310856) (lf 1310856)) (node (lf 1663171) (lf 950357387037261832) (lf 1663171) (lf 1663171)) (lf 7047258149) (lf 3326217)) (node (node (lf 1384615) (lf 139654083887216) (lf 1384615) (lf 1384615)) (node (lf 1679437) (lf 140752454991910) (lf 1679437) (lf 1679437)) (lf 15772246187) (lf 3408193))) (node (node (node (lf 4630585349) (lf 13087522846) (lf 4630585349) (lf 4630585349)) (node (lf 130854635782310) (lf 8855301933377975222302) (lf 130854635782310) (lf 130854635782310)) (node (lf 1744981) (lf 104463537258516) (lf 1744981) (lf 1744981)) (lf 7986896947)) (node (node (lf 112711552835723) (lf 1080966172666970147) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015911276699) (lf 9297996781644673400884) (lf 105015911276699) (lf 105015911276699)) (node (lf 16980386013) (lf 17181573200) (lf 16980386013) (lf 16980386013)) (lf 1153060609606975724)) (node (node (lf 1279072873654419468) (lf 105565196386356) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 8412634141899923931268) (lf 1004417075508805644) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15369543845) (lf 3490077)) (node (node (lf 57727112241161) (lf 837764092583575580) (lf 57727112241161) (lf 57727112241161)) (node (lf 130305886871693) (lf 129756532932664) (lf 130305886871693) (lf 130305886871693)) (lf 130307900154029) (lf 3359055))) (node (node (node (lf 13221798021) (lf 14228414548) (lf 13221798021) (lf 13221798021)) (node (lf 11289920812058490978322) (lf 8264979106917989695528) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 729171) (lf 93469494558756) (lf 729171) (lf 729171)) (lf 16980549861)) (node (node (lf 113810124955787) (lf 11543085084) (lf 113810124955787) (lf 113810124955787)) (node (lf 12953575611) (lf 9298167921729048674362) (lf 12953575611) (lf 12953575611)) (lf 12986944728738600517712) (lf 1153061708313116862)) (node (node (lf 123158188531870) (lf 109964048269376) (lf 123158188531870) (lf 123158188531870)) (node (lf 48933166948361) (lf 950363984912433172) (lf 48933166948361) (lf 48933166948361)) (lf 108807456308923179341512744) (lf 3162411)) (node (node (lf 1044928033423917192) (lf 1008911876090232860) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1695823) (lf 16376291444) (lf 1695823) (lf 1695823)) (lf 9298240007367613317292) (lf 3440993))) (node (node (node (lf 9740205152082650513412) (lf 107213926793244) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 31339638464533) (lf 8855446054063609479208) (lf 31339638464533) (lf 31339638464533)) (node (lf 761883) (lf 129753513033766) (lf 761883) (lf 761883)) (lf 1999080)) (node (node (lf 46731190509573) (lf 105563719991326) (lf 46731190509573) (lf 46731190509573)) (node (lf 2089151) (lf 9371954905720602493000) (lf 2089151) (lf 2089151)) (lf 1990885) (lf 141304224555201)) (node (node (lf 99517413531813) (lf 116561923440716) (lf 99517413531813) (lf 99517413531813)) (node (lf 936859236700815496) (lf 14161313828) (lf 936859236700815496) (lf 936859236700815496)) (lf 8855486620552901755048) (lf 3326259)) (node (node (lf 1417261) (lf 6641584558137745408030) (lf 1417261) (lf 1417261)) (node (lf 44535523156041) (lf 90169080578056) (lf 44535523156041) (lf 44535523156041)) (lf 16040943823) (lf 3195245)))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (node (lf 129753983254668) (lf 9371756724247253647390) (lf 129753983254668) (lf 129753983254668)) (node (lf 132506252353737) (lf 129751768203276) (lf 132506252353737) (lf 132506252353737)) (lf 132507192074449)) (node (node (lf 11476885643) (lf 1144021519011135528) (lf 11476885643) (lf 11476885643)) (node (lf 35737953542185) (lf 9371864818334892130348) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510321749) (lf 882809985133166648) (lf 6510321749) (lf 6510321749)) (lf 1711436586065756268)) (node (node (lf 3959676955) (lf 98967589650476) (lf 3959676955) (lf 3959676955)) (node (lf 46734143692805) (lf 14966390792) (lf 46734143692805) (lf 46734143692805)) (lf 7852564549) (lf 3293453)) (node (node (lf 1368199) (lf 1008893184392282140) (lf 1368199) (lf 1368199)) (node (lf 42336231399437) (lf 1004417077522071594) (lf 42336231399437) (lf 42336231399437)) (lf 68727060930637) (lf 3178821))) (node (node (node (lf 2483200005) (lf 12080021539) (lf 2483200005) (lf 2483200005)) (node (lf 4362444841) (lf 9371846796239801221150) (lf 4362444841) (lf 4362444841)) (node (lf 102762974726248130400632900) (lf 11007164452) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1126034063570387122)) (node (node (lf 918828891447050372) (lf 1008911880586788928) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 138001260109995) (lf 8855355988668131672116) (lf 138001260109995) (lf 138001260109995)) (node (lf 1135030266232471756) (lf 130857722298476) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 1153060609204256988)) (node (node (lf 10551960982613777399822) (lf 131953475846196) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 5302198343) (lf 122606285078542) (lf 5302198343) (lf 5302198343)) (lf 7449927719) (lf 3490079)) (node (node (lf 31338833158153) (lf 1080958476085461020) (lf 31338833158153) (lf 31338833158153)) (node (lf 121510062301325) (lf 14161526846) (lf 121510062301325) (lf 121510062301325)) (lf 139104396091597) (lf 3375445))) (node (node (node (lf 2617319431) (lf 15033172035) (lf 2617319431) (lf 2617319431)) (node (lf 102816485367955) (lf 7379562412976084877352) (lf 102816485367955) (lf 102816485367955)) (node (lf 974931) (lf 1044925280483213348) (lf 974931) (lf 974931)) (lf 16443547829)) (node (node (lf 13892837519) (lf 13422362652) (lf 13892837519) (lf 13892837519)) (node (lf 12953575583) (lf 9372080998813587701818) (lf 12953575583) (lf 12953575583)) (lf 141302345375905) (lf 141304359002337)) (node (node (lf 417827) (lf 123158187999296) (lf 417827) (lf 417827)) (node (lf 99135754527523827993837576) (lf 1062965520469164052) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 132506789404873) (lf 3309867)) (node (node (lf 10994520700901422022666) (lf 927851479636181020) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 100948774286038799349235726) (lf 2097247) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 69826438291535) (lf 3539297))) (node (node (node (lf 13490004101) (lf 878294296917508126) (lf 13490004101) (lf 13490004101)) (node (lf 11363716797751741530132) (lf 9372026945722454507560) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1827037) (lf 107763548586026) (lf 1827037) (lf 1827037)) (lf 8389615723)) (node (node (lf 12147925139) (lf 116558836432926) (lf 12147925139) (lf 12147925139)) (node (lf 4362592313) (lf 9298239989218691383372) (lf 4362592313) (lf 4362592313)) (lf 1990887) (lf 141303419248833)) (node (node (lf 99517413499013) (lf 139651667968076) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663051) (lf 1004417077119418404) (lf 1663051) (lf 1663051)) (lf 7315742763) (lf 3178809)) (node (node (lf 24741897609229) (lf 7527028273677414498334) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843434569) (lf 140746615619592) (lf 62127843434569) (lf 62127843434569)) (lf 1974385) (lf 3162479))))) (node (node (node (node (node (lf 90117) (lf 3482023) (lf 90117) (lf 90117)) (node (lf 7315234829) (lf 7084324430306089467934) (lf 7315234829) (lf 7315234829)) (node (lf 62128917192777) (lf 17180983304) (lf 62128917192777) (lf 62128917192777)) (lf 7584211049)) (node (node (lf 2885787659) (lf 1008895937332641822) (lf 2885787659) (lf 2885787659)) (node (lf 99517749035156) (lf 7822230229749414133804) (lf 99517749035156) (lf 99517749035156)) (node (lf 1827019) (lf 134151828045866) (lf 1827019) (lf 1827019)) (lf 16980599027)) (node (node (lf 954862087049461892) (lf 94569274638376) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 140750441922720) (lf 9372081019704308629600) (lf 140750441922720) (lf 140750441922720)) (lf 1925283) (lf 3293443)) (node (node (lf 8412526037914533249156) (lf 131955623329876) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 99740291179273090748661770) (lf 116009617260582) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16846266603) (lf 3359035))) (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (node (lf 16040583339) (lf 8855274911780210950174) (lf 16040583339) (lf 16040583339)) (node (lf 1080987069898670280) (lf 129751902421006) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 141303419314385)) (node (node (lf 42334217805837) (lf 837768491234181172) (lf 42334217805837) (lf 42334217805837)) (node (lf 34638576115755) (lf 9371954890327439704108) (lf 34638576115755) (lf 34638576115755)) (node (lf 8389369941) (lf 114362363281476) (lf 8389369941) (lf 8389369941)) (lf 141304224768245)) (node (node (lf 12550627467) (lf 113261241024556) (lf 12550627467) (lf 12550627467)) (node (lf 125908377215173) (lf 1099000913752653832) (lf 125908377215173) (lf 125908377215173)) (lf 15638241477) (lf 3195157)) (node (node (lf 2751782949) (lf 927833887449874460) (lf 2751782949) (lf 2751782949)) (node (lf 59928551661581) (lf 1728568) (lf 59928551661581) (lf 59928551661581)) (lf 110016824881924623630630956) (lf 3408201))) (node (node (node (lf 11074084997) (lf 12483584058) (lf 11074084997) (lf 11074084997)) (node (lf 1369155863667114024) (lf 9298167906335885885470) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 134705007206549) (lf 13154648132) (lf 134705007206549) (lf 134705007206549)) (lf 13724904574675183108148)) (node (node (lf 43432789794827) (lf 954875284275494988) (lf 43432789794827) (lf 43432789794827)) (node (lf 9224227823600260169882) (lf 9372080995515052818484) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778271) (lf 1153052360450097232) (lf 778271) (lf 778271)) (lf 14093884494345342271550)) (node (node (lf 999903581619609754) (lf 112162668904506) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 15503843527) (lf 1062972117136277518) (lf 15503843527) (lf 15503843527)) (lf 16040911015) (lf 3309861)) (node (node (lf 7046766601) (lf 864793387331960860) (lf 7046766601) (lf 7046766601)) (node (lf 130306960629901) (lf 14966980688) (lf 130306960629901) (lf 130306960629901)) (lf 130307497500845) (lf 3539285))) (node (node (node (lf 11208351879) (lf 16107724912) (lf 11208351879) (lf 11208351879)) (node (lf 1482805) (lf 8855301938875533361192) (lf 1482805) (lf 1482805)) (node (lf 1728711) (lf 127554355527716) (lf 1728711) (lf 1728711)) (lf 9298262528114529304756)) (node (node (lf 10403094675) (lf 16107044892) (lf 10403094675) (lf 10403094675)) (node (lf 1564859) (lf 8265096213702441074752) (lf 1564859) (lf 1564859)) (lf 843877) (lf 141304358904033)) (node (node (lf 1351717) (lf 113263120072776) (lf 1351717) (lf 1351717)) (node (lf 114912455614601) (lf 1728672) (lf 114912455614601) (lf 114912455614601)) (lf 132506789388489) (lf 3309873)) (node (node (lf 11611234443) (lf 1008919572671741980) (lf 11611234443) (lf 11611234443)) (node (lf 131405532684431) (lf 1062977070374420584) (lf 131405532684431) (lf 131405532684431)) (lf 140203907735787) (lf 3178857)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739125901) (lf 8855211861385427648542) (lf 130303739125901) (lf 130303739125901)) (node (lf 132505178595533) (lf 93467883945996) (lf 132505178595533) (lf 132505178595533)) (lf 7584194641)) (node (node (lf 5033517067) (lf 1144003926154002462) (lf 5033517067) (lf 5033517067)) (node (lf 134152566636692) (lf 7527109346167288709164) (lf 134152566636692) (lf 134152566636692)) (node (lf 2056403) (lf 134152364916786) (lf 2056403) (lf 2056403)) (lf 17114816747)) (node (node (lf 10738630792) (lf 112161460944936) (lf 10738630792) (lf 10738630792)) (node (lf 614467) (lf 1004392885984198664) (lf 614467) (lf 614467)) (lf 7315726437) (lf 3211529)) (node (node (lf 1324114368224616482) (lf 138553498501216) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 15772278987) (lf 1044957720237375526) (lf 15772278987) (lf 15772278987)) (lf 16040943819) (lf 3522875))) (node (node (node (lf 872488965) (lf 1335324) (lf 872488965) (lf 872488965)) (node (lf 16040386703) (lf 7600923336363444011038) (lf 16040386703) (lf 16040386703)) (node (lf 1728707) (lf 93468420816916) (lf 1728707) (lf 1728707)) (lf 1153054011731804368)) (node (node (lf 9887797121271134789642) (lf 927848738104918074) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 11585104751532957843482) (lf 7600896326860307644468) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8389369885) (lf 127557308317776) (lf 8389369885) (lf 8389369885)) (lf 141304224653533)) (node (node (lf 1279072873654468628) (lf 138550008840236) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 125908377182341) (lf 9395920908) (lf 125908377182341) (lf 125908377182341)) (lf 15906676901) (lf 3391773)) (node (node (lf 2751782921) (lf 1134999473395925020) (lf 2751782921) (lf 2751782921)) (node (lf 130306155323595) (lf 122609505796152) (lf 130306155323595) (lf 130306155323595)) (lf 132507057873069) (lf 3375437))) (node (node (node (lf 13221601413) (lf 13087801408) (lf 13221601413) (lf 13221601413)) (node (lf 1369155863667114024) (lf 9372080983420424912926) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 1098999269653364884) (lf 140753327358060) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16443662517)) (node (node (lf 1216014782356905994) (lf 1144027568137027662) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 69823350956063) (lf 9371846811632964010042) (lf 69823350956063) (lf 69823350956063)) (lf 1826975) (lf 1153061709118554334)) (node (node (lf 15100813471) (lf 131953878499386) (lf 15100813471) (lf 15100813471)) (node (lf 1646665) (lf 116008409301012) (lf 1646665) (lf 1646665)) (lf 62129453998121) (lf 3227943)) (node (node (lf 128104447385737) (lf 1144016568389681180) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707854109071898132620) (lf 15839518828) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8855504637150434525356) (lf 3318163))) (node (node (node (lf 1188972292462395396) (lf 17047249022) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 29140480991253) (lf 7822338313941447966760) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973385289) (lf 7231979450987862016036) (lf 5973385289) (lf 5973385289)) (lf 17181868264)) (node (node (lf 1220629) (lf 94568603549726) (lf 1220629) (lf 1220629)) (node (lf 17114325179) (lf 9298239982621621616704) (lf 17114325179) (lf 17114325179)) (lf 106994141370981130044981282) (lf 17249050817)) (node (node (lf 88255274378863047984037892) (lf 138551887888456) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128106595131529) (lf 950350791846445092) (lf 128106595131529) (lf 128106595131529)) (lf 16175145129) (lf 3227955)) (node (node (lf 12550758539) (lf 1135030259721961500) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092566125265038) (lf 1099008066416705644) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 17114734831) (lf 3309929)))) (node (node (node (node (lf 1335429) (lf 3375485) (lf 1335429) (lf 1335429)) (node (lf 1062944631225090188) (lf 8264952079822667284510) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085556937) (lf 107761535320076) (lf 123709085556937) (lf 123709085556937)) (lf 141303419363565)) (node (node (lf 13624254603) (lf 927848736896958504) (lf 13624254603) (lf 13624254603)) (node (lf 1458342) (lf 9371846803936382615596) (lf 1458342) (lf 1458342)) (node (lf 2056347) (lf 15838576696) (lf 2056347) (lf 2056347)) (lf 9372081034555501134010)) (node (node (lf 1269787) (lf 131952670539816) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 116007603994632) (lf 1613893) (lf 1613893)) (lf 7852630117) (lf 3178765)) (node (node (lf 11342766215) (lf 139654889193596) (lf 11342766215) (lf 11342766215)) (node (lf 44535388921925) (lf 14161362986) (lf 44535388921925) (lf 44535388921925)) (lf 9224444023324234301610) (lf 3506497))) (node (node (node (lf 1409392645) (lf 13087604776) (lf 1409392645) (lf 1409392645)) (node (lf 130853293572238) (lf 9298023791147809767454) (lf 130853293572238) (lf 130853293572238)) (node (lf 64327403610133) (lf 129752305074196) (lf 64327403610133) (lf 64327403610133)) (lf 16846332147)) (node (node (lf 112711552835717) (lf 1080966172667043898) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015911211163) (lf 9371783757939645825076) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832804045) (lf 129757942218856) (lf 14832804045) (lf 14832804045)) (lf 1153060609606975708)) (node (node (lf 1302559) (lf 113261777895476) (lf 1302559) (lf 1302559)) (node (lf 8412670170696942895236) (lf 1044957718492545036) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1892455) (lf 3522845)) (node (node (lf 3825541157) (lf 900814488306286620) (lf 3825541157) (lf 3825541157)) (node (lf 130306155323589) (lf 130856044576824) (lf 130306155323589) (lf 130306155323589)) (lf 139104396091621) (lf 3457359))) (node (node (node (lf 7231862348606289805445) (lf 14228676692) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12550840499) (lf 8855274917277769089064) (lf 12550840499) (lf 12550840499)) (node (lf 729159) (lf 7231889378995314442276) (lf 729159) (lf 729159)) (lf 16980549845)) (node (node (lf 13892706443) (lf 12080021532) (lf 13892706443) (lf 13892706443)) (node (lf 106115691405471) (lf 9371954898024021098554) (lf 106115691405471) (lf 106115691405471)) (lf 1585320401457348696) (lf 1148555359906676926)) (node (node (lf 303139) (lf 112163071557696) (lf 303139) (lf 303139)) (node (lf 57729259970569) (lf 950367283447365652) (lf 57729259970569) (lf 57729259970569)) (lf 13282160193960348811304) (lf 3195179)) (node (node (lf 127554691580040) (lf 1080969471201902620) (lf 127554691580040) (lf 127554691580040)) (node (lf 61028331806795) (lf 16376389748) (lf 61028331806795) (lf 61028331806795)) (lf 1957999) (lf 3473761))) (node (node (node (lf 1188989886728839174) (lf 105564055535644) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 64325255864357) (lf 9298167911833444024360) (lf 64325255864357) (lf 64325255864357)) (node (lf 1007691) (lf 17181229094) (lf 1007691) (lf 1007691)) (lf 2097384)) (node (node (lf 46732801187861) (lf 109961766567966) (lf 46732801187861) (lf 46732801187861)) (node (lf 17114325151) (lf 8855365009061525962828) (lf 17114325151) (lf 17114325151)) (lf 1876163) (lf 17248952545)) (node (node (lf 95119098552453) (lf 123158993305676) (lf 95119098552453) (lf 95119098552453)) (node (lf 1044945627757707400) (lf 14966620196) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1925227) (lf 3424565)) (node (node (lf 3020251173) (lf 6862945487022662680606) (lf 3020251173) (lf 3020251173)) (node (lf 53331750412365) (lf 8707601867903835865096) (lf 53331750412365) (lf 53331750412365)) (lf 17114718439) (lf 3244397)))) (node (node (node (node (lf 1597575) (lf 3506557) (lf 1597575) (lf 1597575)) (node (lf 12819194023) (lf 7084387480700872769566) (lf 12819194023) (lf 12819194023)) (node (lf 8855446076609906966728) (lf 130851279847436) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 141303419363537)) (node (node (lf 13624500363) (lf 810742501865848876) (lf 13624500363) (lf 13624500363)) (node (lf 1405158271937314856) (lf 8265096202707324796972) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 6510321741) (lf 140750239547448) (lf 6510321741) (lf 6510321741)) (lf 1711436586065756252)) (node (node (lf 10671579283) (lf 102266124582956) (lf 10671579283) (lf 10671579283)) (node (lf 97926681079912863791333380) (lf 1004417075240370184) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7852564517) (lf 3326221)) (node (node (lf 1892519) (lf 1080950779503951900) (lf 1892519) (lf 1892519)) (node (lf 59928551710733) (lf 1044957720505810986) (lf 59928551710733) (lf 59928551710733)) (lf 68727060930605) (lf 3195205))) (node (node (node (lf 4630683653) (lf 12080930868) (lf 4630683653) (lf 4630683653)) (node (lf 7583670313) (lf 8265060166213724373022) (lf 7583670313) (lf 7583670313)) (node (lf 102762089264516544363790356) (lf 11409817642) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2007157)) (node (node (lf 112161729912970) (lf 1008913531800387648) (lf 112161729912970) (lf 112161729912970)) (node (lf 855786745484361882) (lf 8855446060660679245876) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1826911) (lf 134156257230956) (lf 1826911) (lf 1826911)) (lf 2089087)) (node (node (lf 10551960982613777367054) (lf 138550545711156) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 6912811079) (lf 14161133582) (lf 6912811079) (lf 6912811079)) (lf 16040927463) (lf 3178789)) (node (node (lf 57728185999397) (lf 1144008871808172060) (lf 57728185999397) (lf 57728185999397)) (node (lf 130306155323533) (lf 14966833214) (lf 130306155323533) (lf 130306155323533)) (lf 139104396091565) (lf 3391829))) (node (node (node (lf 2617368583) (lf 15033983072) (lf 2617368583) (lf 2617368583)) (node (lf 133603213615283) (lf 7527136365566029725736) (lf 133603213615283) (lf 133603213615283)) (node (lf 778263) (lf 140748494667812) (lf 778263) (lf 778263)) (lf 16443416757)) (node (node (lf 927828394254614662) (lf 13690830876) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 17114341567) (lf 7527172407557188288576) (lf 17114341567) (lf 17114341567)) (lf 1153045214564942032) (lf 141304359002305)) (node (node (lf 1351843) (lf 131954281152576) (lf 1351843) (lf 1351843)) (node (lf 99135754527527676485861384) (lf 1062972117538930708) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 132506789404841) (lf 3326251)) (node (node (lf 10994736881380184383522) (lf 1008916274136809500) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 100949364644900102929465358) (lf 2097375) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 13503584177088541573222) (lf 3162467))) (node (node (node (lf 13490266249) (lf 774708756708950046) (lf 13490266249) (lf 13490266249)) (node (lf 99517816152213) (lf 9372080988917983051816) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810643) (lf 114360618450986) (lf 1810643) (lf 1810643)) (lf 8389615675)) (node (node (lf 14295408787) (lf 123155906297886) (lf 14295408787) (lf 14295408787)) (node (lf 175926223028280) (lf 9298167936022699835476) (lf 175926223028280) (lf 175926223028280)) (lf 1892547) (lf 9482770506746634698944)) (node (node (lf 125906229502117) (lf 116562057658446) (lf 125906229502117) (lf 125906229502117)) (node (lf 5302231115) (lf 1044957720103157796) (lf 5302231115) (lf 5302231115)) (lf 7449960491) (lf 3211577)) (node (node (lf 59926403964965) (lf 8264898036627138740254) (lf 59926403964965) (lf 59926403964965)) (node (lf 62128917192783) (lf 107761266884616) (lf 62128917192783) (lf 62128917192783)) (lf 62129856946281) (lf 3285391))))) (node (node (node (node (node (lf 90119) (lf 3506545) (lf 90119) (lf 90119)) (node (lf 59926403915789) (lf 7527046288075924013086) (lf 59926403915789) (lf 59926403915789)) (node (lf 12396716465226540220488) (lf 81373255860236) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 7584211025)) (node (node (lf 5033271307) (lf 1008913529518686238) (lf 5033271307) (lf 5033271307)) (node (lf 134152566751396) (lf 8264952087519248678956) (lf 134152566751396) (lf 134152566751396)) (node (lf 2056415) (lf 17181261866) (lf 2056415) (lf 2056415)) (lf 16980599019)) (node (node (lf 2080563219) (lf 98967321215016) (lf 2080563219) (lf 2080563219)) (node (lf 140750441922720) (lf 9372081028500401651824) (lf 140750441922720) (lf 140750441922720)) (lf 1990851) (lf 3318163)) (node (node (lf 8412526040113556504708) (lf 138552693194836) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893214411) (lf 14161330214) (lf 13893214411) (lf 13893214411)) (lf 15906726091) (lf 3391803))) (node (node (node (lf 1597587) (lf 3441023) (lf 1597587) (lf 1597587)) (node (lf 16040419471) (lf 9297996769550045495326) (lf 16040419471) (lf 16040419471)) (node (lf 1080987069898653896) (lf 17181032462) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 1153054011731837160)) (node (node (lf 9887652997285959254020) (lf 927848737702264884) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 34638576050203) (lf 9372026947921477763116) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241820701) (lf 127556503011396) (lf 6241820701) (lf 6241820701)) (lf 141304224768237)) (node (node (lf 837756402512576650) (lf 116559775957036) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 117111478853765) (lf 1004380791624548364) (lf 117111478853765) (lf 117111478853765)) (lf 15638241445) (lf 3277077)) (node (node (lf 31338833174565) (lf 954855485616750620) (lf 31338833174565) (lf 31338833174565)) (node (lf 100344827939109294114947140) (lf 1826872) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 110016382146554406048989228) (lf 3424585))) (node (node (node (lf 13221568645) (lf 12482797626) (lf 13221568645) (lf 13221568645)) (node (lf 167133283975208) (lf 9371954882630858309662) (lf 167133283975208) (lf 167133283975208)) (node (lf 134704470204565) (lf 15839002732) (lf 134704470204565) (lf 134704470204565)) (lf 13724936101521842143284)) (node (node (lf 43432789794823) (lf 954876383787122766) (lf 43432789794823) (lf 43432789794823)) (node (lf 1564735) (lf 7822284280641524072506) (lf 1564735) (lf 1564735)) (lf 1843423) (lf 141304358985967)) (node (node (lf 999903581619609742) (lf 113262180548666) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 13893165191) (lf 140752454795278) (lf 13893165191) (lf 13893165191)) (lf 15503777959) (lf 3326245)) (node (node (lf 92919941079177) (lf 1008908577555300380) (lf 92919941079177) (lf 92919941079177)) (node (lf 8707854109071898132676) (lf 15570985064) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139104127393965) (lf 3359067))) (node (node (node (lf 13355835527) (lf 16912769148) (lf 13355835527) (lf 13355835527)) (node (lf 31339638579237) (lf 7527172394363048755240) (lf 31339638579237) (lf 31339638579237)) (node (lf 1827015) (lf 129753378816036) (lf 1827015) (lf 1827015)) (lf 8523800691)) (node (node (lf 12013707411) (lf 16912449564) (lf 12013707411) (lf 12013707411)) (node (lf 12819325087) (lf 8855446067257749012544) (lf 12819325087) (lf 12819325087)) (lf 876645) (lf 141304358904001)) (node (node (lf 29140078370853) (lf 116561655005256) (lf 29140078370853) (lf 29140078370853)) (node (lf 128106595147913) (lf 1826976) (lf 128106595147913) (lf 128106595147913)) (lf 15638241481) (lf 3326257)) (node (node (lf 15772000427) (lf 1080977167783411740) (lf 15772000427) (lf 15772000427)) (node (lf 8781650092566125297862) (lf 1071984268823871592) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16175194347) (lf 3211625)))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (node (lf 130303739076749) (lf 9371720695450234617886) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573321) (lf 97865930522636) (lf 123709085573321) (lf 123709085573321)) (lf 7584161873)) (node (node (lf 9597722763) (lf 1144021518340046878) (lf 9597722763) (lf 9597722763)) (node (lf 12819259559) (lf 8264979109117012951084) (lf 12819259559) (lf 12819259559)) (node (lf 1728667) (lf 17181327410) (lf 1728667) (lf 1728667)) (lf 17114816699)) (node (node (lf 1310868) (lf 113260972589096) (lf 1310868) (lf 1310868)) (node (lf 1614019) (lf 950350789967396872) (lf 1614019) (lf 1614019)) (lf 7852597349) (lf 3227913)) (node (node (lf 10847144904496058220550) (lf 139653010145376) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893197963) (lf 1062972118746890278) (lf 13893197963) (lf 13893197963)) (lf 16040943787) (lf 3350935))) (node (node (node (lf 1409359877) (lf 1597468) (lf 1409359877) (lf 1409359877)) (node (lf 16040583311) (lf 7822284265248361283614) (lf 16040583311) (lf 16040583311)) (node (lf 1990867) (lf 97866467393556) (lf 1990867) (lf 1990867)) (lf 1153054011597586640)) (node (node (lf 81000834017453136196747268) (lf 1008908577555300387) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11585104749883086422042) (lf 8264979113515059462196) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101305045) (lf 129756331606096) (lf 15101305045) (lf 15101305045)) (lf 139104664527069)) (node (node (lf 1279072873654468620) (lf 139649520484396) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 8412670172896167502018) (lf 14161117196) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16443547845) (lf 3440925)) (node (node (lf 7046766631) (lf 1144006672784883740) (lf 7046766631) (lf 7046766631)) (node (lf 114912724082829) (lf 127557509644344) (lf 114912724082829) (lf 114912724082829)) (lf 139104127639757) (lf 3391821))) (node (node (node (lf 11074183301) (lf 13423370312) (lf 11074183301) (lf 11074183301)) (node (lf 1466419) (lf 8264952085320225423400) (lf 1466419) (lf 1466419)) (node (lf 1098995421161226388) (lf 747687701855387684) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 139104664576213)) (node (node (lf 1216014782356905990) (lf 10603446300) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 69823216705567) (lf 9298113878533520130106) (lf 69823216705567) (lf 69823216705567)) (lf 1843297) (lf 1153061709118423230)) (node (node (lf 123708011454623) (lf 138550948364346) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729796874309) (lf 14161182740) (lf 57729796874309) (lf 57729796874309)) (lf 13282160193960349040712) (lf 3309863)) (node (node (lf 92919873962120) (lf 900825483422728220) (lf 92919873962120) (lf 92919873962120)) (node (lf 8707854107422429315212) (lf 15973638254) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9298240007368015970476) (lf 3375457))) (node (node (node (lf 1188989884648439812) (lf 92369915805724) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 64324987412517) (lf 9371864816135868874792) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510288969) (lf 1044926379994841126) (lf 6510288969) (lf 6510288969)) (lf 17181868264)) (node (node (lf 46731190509587) (lf 98966650126366) (lf 46731190509587) (lf 46731190509587)) (node (lf 140200551866527) (lf 8855355999663247949896) (lf 140200551866527) (lf 140200551866527)) (lf 1892581) (lf 141304224686305)) (node (node (lf 88255274414891845003001860) (lf 139651399532616) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107132035209) (lf 116009483042852) (lf 128107132035209) (lf 128107132035209)) (lf 132506789159081) (lf 3277107)) (node (node (lf 15772115115) (lf 1144037459110920220) (lf 15772115115) (lf 15772115115)) (node (lf 8781650092016033906830) (lf 140753327775852) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16175194319) (lf 3342697)))) (node (node (node (node (lf 1597573) (lf 3391869) (lf 1597573) (lf 1597573)) (node (lf 129753983303820) (lf 8855247890182446678046) (lf 129753983303820) (lf 129753983303820)) (node (lf 132505178579145) (lf 114358605185036) (lf 132505178579145) (lf 132505178579145)) (lf 132507192107217)) (node (node (lf 10403045515) (lf 1134999476013858856) (lf 10403045515) (lf 10403045515)) (node (lf 1556646) (lf 7822338316140471222316) (lf 1556646) (lf 1556646)) (node (lf 9224371956932425629850) (lf 16375513144) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2072701)) (node (node (lf 2080612379) (lf 138549740404776) (lf 2080612379) (lf 2080612379)) (node (lf 46734412161093) (lf 122604673761288) (lf 46734412161093) (lf 46734412161093)) (lf 7315693637) (lf 3195149)) (node (node (lf 11342766215) (lf 756691601501437980) (lf 11342766215) (lf 11342766215)) (node (lf 59928820162635) (lf 14966669354) (lf 59928820162635) (lf 59928820162635)) (lf 1941613) (lf 3522881))) (node (node (node (lf 2483134469) (lf 11544059948) (lf 2483134469) (lf 2483134469)) (node (lf 130854635782286) (lf 9371810767442782191646) (lf 130854635782286) (lf 130854635782286)) (node (lf 64327672045637) (lf 134150351650836) (lf 64327672045637) (lf 64327672045637)) (lf 16443662515)) (node (node (lf 94567463469188) (lf 918839882200645667) (lf 94567463469188) (lf 94567463469188)) (node (lf 138001528610987) (lf 8265006135112823734324) (lf 138001528610987) (lf 138001528610987)) (node (lf 16980353237) (lf 130857453863016) (lf 16980353237) (lf 16980353237)) (lf 1153060609606910172)) (node (node (lf 10551960965571011592206) (lf 116560312827956) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412670172895966150788) (lf 1071979316256817164) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7449944167) (lf 3359007)) (node (node (lf 2751766537) (lf 918828887084204060) (lf 2751766537) (lf 2751766537)) (node (lf 114912724033677) (lf 134154579509304) (lf 114912724033677) (lf 114912724033677)) (lf 132507057823949) (lf 3178833))) (node (node (node (lf 1105927) (lf 15033172003) (lf 1105927) (lf 1105927)) (node (lf 12148170899) (lf 9297996775047603634216) (lf 12148170899) (lf 12148170899)) (node (lf 974937) (lf 97867541135396) (lf 974937) (lf 974937)) (lf 16980549813)) (node (node (lf 10671480967) (lf 12482723868) (lf 10671480967) (lf 10671480967)) (node (lf 140200686117051) (lf 9298239979323086733370) (lf 140200686117051) (lf 140200686117051)) (lf 1585320401457348688) (lf 17249067261)) (node (node (lf 319523) (lf 113262583201856) (lf 319523) (lf 319523)) (node (lf 57729796874249) (lf 1044951121959649300) (lf 57729796874249) (lf 57729796874249)) (lf 13282160193960214593576) (lf 3244331)) (node (node (lf 127554691563656) (lf 1135012667535654940) (lf 127554691563656) (lf 127554691563656)) (node (lf 61028331806735) (lf 2097235) (lf 61028331806735) (lf 61028331806735)) (lf 69826572574799) (lf 3490145))) (node (node (node (lf 1188989886728839172) (lf 107215269134364) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 64325255864341) (lf 9371954888128416448552) (lf 64325255864341) (lf 64325255864341)) (node (lf 1007643) (lf 97867943788586) (lf 1007643) (lf 1007643)) (lf 2056315)) (node (node (lf 10182836931262867980292) (lf 112160789856286) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 17114325151) (lf 8855446073854818779212) (lf 17114325151) (lf 17114325151)) (lf 1876131) (lf 17248952513)) (node (node (lf 99517145063557) (lf 131955086458956) (lf 99517145063557) (lf 99517145063557)) (node (lf 1044949476249747592) (lf 950363985986175012) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 7449976939) (lf 3506485)) (node (node (lf 3020251149) (lf 7084306415907579953182) (lf 3020251149) (lf 3020251149)) (node (lf 62127843434573) (lf 1153011673687425032) (lf 62127843434573) (lf 62127843434573)) (lf 17114718415) (lf 3309933)))) (node (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (node (lf 11476983951) (lf 7379535385880762466334) (lf 11476983951) (lf 11476983951)) (node (lf 1008921229322191048) (lf 134149814779916) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 141303419347177)) (node (node (lf 7453250302387237781643) (lf 927848737165393964) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 171528109367348) (lf 8855392013067104190508) (lf 171528109367348) (lf 171528109367348)) (node (lf 8389402717) (lf 129755123646526) (lf 8389402717) (lf 8389402717)) (lf 1711436586065690716)) (node (node (lf 10671579275) (lf 105564659515436) (lf 10671579275) (lf 10671579275)) (node (lf 97926681115941660810297348) (lf 1044951121154342920) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 6778560549) (lf 3162383)) (node (node (lf 15503515783) (lf 864783491727163420) (lf 15503515783) (lf 15503515783)) (node (lf 59928820162629) (lf 1062972119015325738) (lf 59928820162629) (lf 59928820162629)) (lf 62129722466349) (lf 3227973))) (node (node (node (lf 4630814725) (lf 12080144436) (lf 4630814725) (lf 4630814725)) (node (lf 7583834157) (lf 9371864810638310735902) (lf 7583834157) (lf 7583834157)) (node (lf 102762974726248130400632852) (lf 11946688562) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 68727329415253)) (node (node (lf 918828891447050372) (lf 1135012670153392192) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1126004372998078634) (lf 9298167918430513791028) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 794719) (lf 17181802604) (lf 794719) (lf 794719)) (lf 14093884496544902529118)) (node (node (lf 88521357615247) (lf 139650057355316) (lf 88521357615247) (lf 88521357615247)) (node (lf 13893181639) (lf 14966439950) (lf 13893181639) (lf 13893181639)) (lf 15638257863) (lf 3195173)) (node (node (lf 57727112224777) (lf 864790088797028380) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306960629957) (lf 14161576004) (lf 130306960629957) (lf 130306960629957)) (lf 132507057627309) (lf 3424597))) (node (node (node (lf 9597689991) (lf 16107044899) (lf 9597689991) (lf 9597689991)) (node (lf 12550824083) (lf 7600923341861002149928) (lf 12550824083) (lf 12550824083)) (node (lf 974919) (lf 104464611000356) (lf 974919) (lf 974919)) (lf 139104664461525)) (node (node (lf 1204243) (lf 13825064988) (lf 1204243) (lf 1204243)) (node (lf 12953575583) (lf 8265060184905422045248) (lf 12953575583) (lf 12953575583)) (lf 1013431976714698912) (lf 17249067249)) (node (node (lf 1368227) (lf 138551351017536) (lf 1368227) (lf 1368227)) (node (lf 128106595147973) (lf 122606553661476) (lf 128106595147973) (lf 128106595147973)) (lf 15638257865) (lf 3178801)) (node (node (lf 10994736873683535806474) (lf 1080973869248479260) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100949364644900102929432590) (lf 140751649882174) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 13503521126143666995278) (lf 3228003))) (node (node (node (lf 900812293645844612) (lf 864780749256523806) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 134702322573477) (lf 6862999537914772619308) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810635) (lf 127554758180906) (lf 1810635) (lf 1810635)) (lf 8523833459)) (node (node (lf 12147925125) (lf 131951999451166) (lf 12147925125) (lf 12147925125)) (node (lf 141300197744801) (lf 9371954912317672259668) (lf 141300197744801) (lf 141300197744801)) (lf 1892515) (lf 3187075)) (node (node (lf 6641602578041397330052) (lf 131955220676686) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5167996939) (lf 1071972720797663268) (lf 5167996939) (lf 5167996939)) (lf 8255266859) (lf 3227961)) (node (node (lf 59926403964941) (lf 8855193846986918133790) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750395977) (lf 114358336749576) (lf 53331750395977) (lf 53331750395977)) (lf 62129856946257) (lf 3342703))))) (node (node (node (node (node (lf 155655) (lf 3228021) (lf 155655) (lf 155655)) (node (lf 95119232770189) (lf 7822194193255813709854) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858317001) (lf 10738565132) (lf 114912858317001) (lf 114912858317001)) (lf 62129722695761)) (node (node (lf 2885804043) (lf 1080953531370700830) (lf 2885804043) (lf 2885804043)) (node (lf 134152566751380) (lf 8855247897879028072492) (lf 134152566751380) (lf 134152566751380)) (node (lf 1826971) (lf 11945836594) (lf 1826971) (lf 1826971)) (lf 16980598971)) (node (node (lf 2080563207) (lf 102265856147496) (lf 2080563207) (lf 2080563207)) (node (lf 17181450400) (lf 950340894362599432) (lf 17181450400) (lf 17181450400)) (lf 8929278100447367282850) (lf 3350935)) (node (node (lf 1368103) (lf 139652204838996) (lf 1368103) (lf 1368103)) (node (lf 15772262603) (lf 14966636582) (lf 15772262603) (lf 15772262603)) (lf 15906726059) (lf 3440955))) (node (node (node (lf 7158066364012550996100) (lf 3473791) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819161231) (lf 9371783745845017919518) (lf 12819161231) (lf 12819161231)) (node (lf 696403) (lf 10738630676) (lf 696403) (lf 696403)) (lf 1085498367919587536)) (node (node (lf 9887797112474035109892) (lf 1008905279020367907) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 67624193450027) (lf 7379535397975390371892) (lf 67624193450027) (lf 67624193450027)) (node (lf 8389369933) (lf 129755526299716) (lf 8389369933) (lf 8389369933)) (lf 139105067245805)) (node (node (lf 1279038238836817932) (lf 123156845821996) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377247941) (lf 1004393985764278284) (lf 125908377247941) (lf 125908377247941)) (lf 16443613413) (lf 3293461)) (node (node (lf 57727112241189) (lf 1008898681950502940) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114947084) (lf 116011630624824) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104396091627) (lf 3162443))) (node (node (node (lf 10000375941) (lf 13087752250) (lf 10000375941) (lf 10000375941)) (node (lf 167133284139052) (lf 9298239963929923944478) (lf 167133284139052) (lf 167133284139052)) (node (lf 1098999269653364932) (lf 16375873652) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16980549875)) (node (node (lf 1215988393071165446) (lf 1008919579315667022) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 35738356244511) (lf 8265006138411358617658) (lf 35738356244511) (lf 35738356244511)) (lf 1827023) (lf 141304358985919)) (node (node (lf 999903581552459918) (lf 116560715481146) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 15503777927) (lf 950349691261059092) (lf 15503777927) (lf 15503777927)) (lf 1071984270166769830) (lf 3162407)) (node (node (lf 128104447402149) (lf 1080966172666970140) (lf 128104447402149) (lf 128104447402149)) (node (lf 8117504253868195217548) (lf 15571083368) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9298240007368016167116) (lf 3391835))) (node (node (node (lf 13356032135) (lf 16913031292) (lf 13356032135) (lf 13356032135)) (node (lf 31339638579221) (lf 8855337967672552390696) (lf 31339638579221) (lf 31339638579221)) (node (lf 14899888326) (lf 134151425392676) (lf 14899888326) (lf 14899888326)) (lf 8523800679)) (node (node (lf 12013756563) (lf 17046683676) (lf 12013756563) (lf 12013756563)) (node (lf 17114325179) (lf 9298167925027583557696) (lf 17114325179) (lf 17114325179)) (lf 942181) (lf 17249050865)) (node (node (lf 88253503491431971867082756) (lf 123158724870216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 128107132035269) (lf 129757338665068) (lf 128107132035269) (lf 128107132035269)) (lf 15638241449) (lf 3162419)) (node (node (lf 102815948431499) (lf 1008922871206674460) (lf 102815948431499) (lf 102815948431499)) (node (lf 8191291231262545068174) (lf 1099005867393450088) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 140203907735783) (lf 3228009)))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 95119165653132) (lf 6862999530218191224862) (lf 95119165653132) (lf 95119165653132)) (node (lf 132505178595529) (lf 9395699724) (lf 132505178595529) (lf 132505178595529)) (lf 13577312605488510992464)) (node (node (lf 10403029131) (lf 878304193193394216) (lf 10403029131) (lf 10403029131)) (node (lf 12752142502) (lf 7822320301741961707564) (lf 12752142502) (lf 12752142502)) (node (lf 2056395) (lf 12751192120) (lf 2056395) (lf 2056395)) (lf 16846315707)) (node (node (lf 1212552) (lf 116559507521576) (lf 1212552) (lf 1212552)) (node (lf 1630403) (lf 1004396184519131144) (lf 1630403) (lf 1630403)) (lf 7047258181) (lf 3293449)) (node (node (lf 10847144904496058220550) (lf 138554572243056) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15772246155) (lf 1071972720931880998) (lf 15772246155) (lf 15772246155)) (lf 16846250155) (lf 3375425))) (node (node (node (lf 2483101701) (lf 10940039198) (lf 2483101701) (lf 2483101701)) (node (lf 104465014505614) (lf 8265006123018195828766) (lf 104465014505614) (lf 104465014505614)) (node (lf 1728659) (lf 9932570644) (lf 1728659) (lf 1728659)) (lf 7852679219)) (node (node (lf 9887797121271134789636) (lf 1008908577555374138) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 105015911276715) (lf 8855274923874838855732) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305037) (lf 130855843250256) (lf 15101305037) (lf 15101305037)) (lf 9445872513900345131228)) (node (node (lf 10478164980977407000588) (lf 102266661453876) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 7822338331541218279556) (lf 14966423564) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16443547813) (lf 3473693)) (node (node (lf 31338833174537) (lf 810742494416699420) (lf 31338833174537) (lf 31338833174537)) (node (lf 112713566560397) (lf 127558314950712) (lf 112713566560397) (lf 112713566560397)) (lf 139104127639725) (lf 3457357))) (node (node (node (lf 13221666949) (lf 13691805772) (lf 13221666949) (lf 13221666949)) (node (lf 11289668610479358230546) (lf 8855247895680004816936) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 9003002017000365523092) (lf 8560036937906308562980) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139104664576181)) (node (node (lf 10671480971) (lf 11274616860) (lf 10671480971) (lf 10671480971)) (node (lf 12953575611) (lf 8855446063959214129210) (lf 12953575611) (lf 12953575611)) (lf 12986944728738600517712) (lf 9445881521099197104318)) (node (node (lf 15101075617) (lf 139650460008506) (lf 15101075617) (lf 15101075617)) (node (lf 44535120437257) (lf 14966489108) (lf 44535120437257) (lf 44535120437257)) (lf 13282160193960349040680) (lf 3326247)) (node (node (lf 127554691580068) (lf 918839882200645660) (lf 127554691580068) (lf 127554691580068)) (node (lf 8707854109071898083468) (lf 15973736558) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 9298226494919463764140) (lf 3408225))) (node (node (node (lf 9740205152082650513412) (lf 94568939094044) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 64324987412501) (lf 9298113868637915480104) (lf 64324987412501) (lf 64324987412501)) (node (lf 1007709) (lf 107763280150566) (lf 1007709) (lf 1007709)) (lf 2097396)) (node (node (lf 29139004465157) (lf 102265185058846) (lf 29139004465157) (lf 29139004465157)) (node (lf 1564831) (lf 9371864833728054919240) (lf 1564831) (lf 1564831)) (lf 1925349) (lf 141304224686273)) (node (node (lf 88255274414894044026257412) (lf 113263388508236) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1044949476249747652) (lf 122606552809508) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 15638012073) (lf 3309875)) (node (node (lf 8633913990596238000266) (lf 1144046255204073500) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1712209) (lf 140753462091886) (lf 1712209) (lf 1712209)) (lf 17114718443) (lf 3178861)))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 1138823) (lf 1138823)) (node (lf 1062944631225090188) (lf 9297969747952281223198) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132506252353741) (lf 127552744914956) (lf 132506252353741) (lf 132506252353741)) (lf 141303419363561)) (node (node (lf 11476787339) (lf 1135014319756378152) (lf 11476787339) (lf 11476787339)) (node (lf 12752142502) (lf 8265060173910305767468) (lf 12752142502) (lf 12752142502)) (node (lf 1810525) (lf 2097208) (lf 1810525) (lf 1810525)) (lf 14020088513050675347548)) (node (node (lf 3959660571) (lf 139649252048936) (lf 3959660571) (lf 3959660571)) (node (lf 55531042054213) (lf 14161084424) (lf 55531042054213) (lf 55531042054213)) (lf 7315693605) (lf 3244301)) (node (node (lf 15503532199) (lf 774706000279355420) (lf 15503532199) (lf 15503532199)) (node (lf 44535388921869) (lf 1004410480452206634) (lf 44535388921869) (lf 44535388921869)) (lf 68727060930661) (lf 3547567))) (node (node (node (lf 4630618117) (lf 13087637548) (lf 4630618117) (lf 4630618117)) (node (lf 130854635749518) (lf 8265042151815214858270) (lf 130854635749518) (lf 130854635749518)) (node (lf 64327135043605) (lf 17181081620) (lf 64327135043605) (lf 64327135043605)) (lf 16846315699)) (node (node (lf 112159649513604) (lf 927848738507571264) (lf 112159649513604) (lf 112159649513604)) (node (lf 102816351084699) (lf 8265042163909842763828) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980353229) (lf 17181769832) (lf 16980353229) (lf 16980353229)) (lf 1139548161054703836)) (node (node (lf 10551960982613777399830) (lf 123157382692916) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630279) (lf 950340894765252622) (lf 1630279) (lf 1630279)) (lf 7047274535) (lf 3408159)) (node (node (lf 7046766629) (lf 927836086473162780) (lf 7046766629) (lf 7046766629)) (node (lf 130306960662733) (lf 17181597752) (lf 130306960662733) (lf 130306960662733)) (lf 132507057823917) (lf 3293521))) (node (node (node (lf 1006706695) (lf 15033720928) (lf 1006706695) (lf 1006706695)) (node (lf 16308936883) (lf 9371783751342576058408) (lf 16308936883) (lf 16308936883)) (node (lf 729111) (lf 11006312484) (lf 729111) (lf 729111)) (lf 16443547861)) (node (node (lf 113810124955783) (lf 12885426204) (lf 113810124955783) (lf 113810124955783)) (node (lf 1581247) (lf 9372026955618059157562) (lf 1581247) (lf 1581247)) (lf 1585320401457315920) (lf 141304359002353)) (node (node (lf 352291) (lf 116561118134336) (lf 352291) (lf 352291)) (node (lf 99135754527527676485877828) (lf 1044957719029415956) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16175145191) (lf 3260715)) (node (node (lf 1400875) (lf 918844280247222300) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465414) (lf 2097363) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 69826438324303) (lf 3514795))) (node (node (node (lf 13490004103) (lf 113262784528412) (lf 13490004103) (lf 13490004103)) (node (lf 64324987297813) (lf 9298239969427482083368) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608356753915930) (lf 11408965674) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8523849851)) (node (node (lf 10182981059645083369476) (lf 113260301500446) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1581121) (lf 9298167931624653324364) (lf 1581121) (lf 1581121)) (lf 1925351) (lf 17248821441)) (node (node (lf 125906229469349) (lf 138552156323916) (lf 125906229469349) (lf 125906229469349)) (node (lf 1044949476249731208) (lf 1004407181514620964) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 7315742795) (lf 3522869)) (node (node (lf 7315234859) (lf 7379454321087469649950) (lf 7315234859) (lf 7315234859)) (node (lf 53331750412361) (lf 9127264264) (lf 53331750412361) (lf 53331750412361)) (lf 9372026984762366017742) (lf 3342701)))) (node (node (node (node (lf 1335435) (lf 3359103) (lf 1335435) (lf 1335435)) (node (lf 16040419495) (lf 7527109338470707314718) (lf 16040419495) (lf 16040419495)) (node (lf 1080978823360118984) (lf 17181016076) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 132507057856721)) (node (node (lf 1155085) (lf 1008900885470511148) (lf 1155085) (lf 1155085)) (node (lf 171527639564328) (lf 9371900847131911159852) (lf 171527639564328) (lf 171527639564328)) (node (lf 6510321693) (lf 134153170223166) (lf 6510321693) (lf 6510321693)) (lf 14020088513050675347548)) (node (node (lf 12550660251) (lf 109962706092076) (lf 12550660251) (lf 12550660251)) (node (lf 97926681115943859833552900) (lf 1062965519663857672) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15906709733) (lf 3244303)) (node (node (lf 15503515783) (lf 900812289282998300) (lf 15503515783) (lf 15503515783)) (node (lf 44535388872717) (lf 1099000916034355242) (lf 44535388872717) (lf 44535388872717)) (lf 68726792233005) (lf 3293509))) (node (node (node (lf 9463472261) (lf 13087703092) (lf 9463472261) (lf 9463472261)) (node (lf 7583834153) (lf 8265096195010743402526) (lf 7583834153) (lf 7583834153)) (node (lf 102762974726246480931749908) (lf 1310776) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 68727329300565)) (node (node (lf 112161729912964) (lf 1135014321366990912) (lf 112161729912964) (lf 112161729912964)) (node (lf 1126004372998078618) (lf 9371954894725486215220) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 778319) (lf 17181818990) (lf 778319) (lf 778319)) (lf 14093884496544902398014)) (node (node (lf 105014166282383) (lf 105565599039546) (lf 105014166282383) (lf 105014166282383)) (node (lf 15503794375) (lf 1004417075643023374) (lf 15503794375) (lf 15503794375)) (lf 15638257831) (lf 3227941)) (node (node (lf 3825541129) (lf 1008905279020367900) (lf 3825541129) (lf 3825541129)) (node (lf 121509793800333) (lf 14966882372) (lf 121509793800333) (lf 121509793800333)) (lf 139104127590605) (lf 3473749))) (node (node (node (lf 11208302727) (lf 16107462768) (lf 11208302727) (lf 11208302727)) (node (lf 16308986035) (lf 7822284270745919422504) (lf 16308986035) (lf 16308986035)) (node (lf 581655) (lf 107763145932836) (lf 581655) (lf 581655)) (lf 139104664461493)) (node (node (lf 1543675923) (lf 14227767324) (lf 1543675923) (lf 1543675923)) (node (lf 17114341567) (lf 8855355995265201438784) (lf 17114341567) (lf 17114341567)) (lf 1153045214564941984) (lf 17249067233)) (node (node (lf 1400995) (lf 139650862661696) (lf 1400995) (lf 1400995)) (node (lf 110514274869385) (lf 122606687879206) (lf 110514274869385) (lf 110514274869385)) (lf 15638257833) (lf 3211569)) (node (node (lf 10994736881380117200906) (lf 1008918473160097820) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405666967751) (lf 1062972120760156228) (lf 131405666967751) (lf 131405666967751)) (lf 13503584177088541573198) (lf 3309923))) (node (node (node (lf 1138699) (lf 878307491057238046) (lf 1138699) (lf 1138699)) (node (lf 134702322573461) (lf 7379508371979579588652) (lf 134702322573461) (lf 134702322573461)) (node (lf 2056413) (lf 129753781469226) (lf 2056413) (lf 2056413)) (lf 8523833403)) (node (node (lf 14295408773) (lf 138549069316126) (lf 14295408773) (lf 14295408773)) (node (lf 12953567392) (lf 9298240000213807661152) (lf 12953567392) (lf 12953567392)) (lf 1990891) (lf 3252619)) (node (node (lf 8412526040113757855906) (lf 139651802185806) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7181295691) (lf 140751649669156) (lf 7181295691) (lf 7181295691)) (lf 7181262891) (lf 3277113)) (node (node (lf 3020201997) (lf 9371702681051725103134) (lf 3020201997) (lf 3020201997)) (node (lf 62127843418185) (lf 127552476479496) (lf 62127843418185) (lf 62127843418185)) (lf 7584211053) (lf 3408241))))))
set_option maxRecDepth 524288 in
private def p26653 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x389e257841709b5389637b866e9be7169c34286ae9b4714940bf4d89822a19dc166812b1b12368a665c12b1b12207a169c4cb05a6332a3c7c24d05211cd63c7879310421f5c39a87d51be604da711c52501fa06026b5c4291ad538861298e1f85c60a4270ec7cd10421e0c70dc2a91b7309346dc4e19987e311c1398c389c2f1a1c3594d8f9b1e04da403c80b100d3856370866e9c271a2c34485069c2310b43448638889b10a42264e0f89921a3417686d29c1b10a4259844a9c1710a42254e098642111a703c49d097a1f3440984d50c161a72702c51f0b91380e21484469c031f5c3ea4d758b0218446ba4dff822e04aa6fec5490ce10d061a084669bf7132417a86cc9bf312c43594d9d8ac23672404c53b0a3e20226fbc6d50cdd37d61788ca09be7115c2694df185e20a426c8c2531b2137be32486571bdb17bc2f985069bd70bc43664de98c9619642834de78bd61b2a6d0c4271b41379612982ba9bc70be461f4de18cf61a6a2f3c253057d178e2f185e70a0d37762608ddc9b4713046d14ddf89960b640a14ddd89a61f344108da38e6a207c6d14815898220526d2c4ab1b4936be2628dae9bb71f5c398812a86070b641814dd999920bec3ea87d70f25375e2b486729bab0b441814dd381d604326e8c821103d373e25b85b90d6937361728dcb84a60a426e4c7cd1991371e0f685069b8b0b946654da5859636926e1c19b052d3706262814f1b5d36fe16b82909b5f12b46d74dbd8d7e207c410878f05f5205624e8d8d1b4e205422a88170f9e134a6ddc4c51b2536e617782909b6f0cf41ba4db5902e20526d9c4c3058e046409b47bd90321ef421e4db18f9e33226d7c6f709bd1eee3dd88170f4536b634d8ced19911ef640687bc9b5712946d4c42708d210f46798cc89b4f130433b8d8d0d7e205440b88229b4b130433b8d8d102a205c39b88231b4704dc23086be85ab1a3426486e105aa1b326d0c43d0f7a2034396812a9b3f1a6c2698ced99da20526cec4c90aae141c34585e30d95366e21486570b16141a6ccc6470ca2141a39cc7d70e71365e677812a9b2b205c3954d9389621ba426f4d9185d60a426c7c2fb0e6a20843c74d8d8cee1a6a6c5c7351b13208439445d1898a17426c3c65b0cdd05ae01e816a9b0b12cc19084488e8f01bc3a3880f0e11360e2a284669b031a343664d7f89fe140c07382609afb011c05e4d7b8a2e16926bcc1e50a0d35de04880b49aeb147c2e54d738b0e024410581ee85371cf4408877b053534de69b873c831714e40c54d718e7a20443af8240817f026424a40bb8176003c05f4d6f82c235ba3a9c57b1ad9063602d81530ea6063427184e902d2359c6b6475382a61d1c3a4880f10221cec3a9816909ca35b26b7c0e504fe344a6b6c08703b935ae256844a834b15bc338418b82a606940c54d6986120e8c18f43af892a331c1d780bc9acf1da439d479f8f961e7a6b2cd350e75358e1d883c3092935861a080269abf02040524d5d82a607cc0ec4cf58a4215c2404c6110ae11d460278cf48dfb1d4437e8d228e0f1c1c40447e790161f9a6adc5810b9135660918121004d1c5640887149aaf17c42834d55896e1aca6a9c1550a72062a6a8c19103a5353e3a3880f1a9b1d741204d4b8a5617226a4c5351a8f180c2a74d4590161fca6a1cd2504910cd618683c1066935061848519086e0c7a35cc4b508951ac6358847f0d7134fe18683349a7b14ec2b845a38b46090c69dcd370fe11bfe04181dd0eaa1bfc3b582509a731c5469bc8110ebd34360ad8d0c8fef1c1c3fb4d35901e1d1a699c15b00a214c40c14d318fde1692697c7470dfa34b63f1854e8e971bfc3a547e189d61c1c3f043e3861e01941f18541069134ae2bc81da9a53171c2c2c5830b0a1252693c2431a4b1d1c407875c833f141c013819f0529348e3ae82449a43020c0fa81d89a3f1d243b6c8110ea5093e070824e8e031c043b647678ece203c3bc4d1d8ed21c4a68dc30d00a214c41984d19861a014429883328e4f05540c5470581ee1c143934769901e1d421e7c8110ed1001e0ac800704a10f261e7847d07911c663e587189a2f1c5c68ac80b0f39344e31a82609a23056c02885310301343e3f9873f90161cfa2c8c517007205ba04dc591013607ba686c52f0c6a098400881848fbb1bfc3ee84ea9a1716943a8880f0fdd174625684dc8b9b173427785d09a13055c02d818c9a0f208439a4d059a0e34141ff83f112f9341e682896907ea258a682c96f12ea0fe44b04cf780b233da681c4c51a0310a42334cff898a1bcc26f4ce1898e338267ec35d08cd33ee348868f0a0d33e66668147023a009a67bc537031d33d618684450a5a0cd22c5c58b0b121252679c7cf0aab205c3dd45538aaa138c2a94cf18f7a20343964cef8e5633b640b87ce99d71324233445b88c2116c35f4ce9898e0cf41c2840707cd339e3438ce583c20b02671c4c5081a338619e83ea99bf0cf4262840d07cd33762628413095e136a66dc6870d6d33661c283c499af132434686d319ab08941604cd38d1a18dc1304cd18d7e1ce43eb8828857b045c15442bb857a124c15d4ccf8a6a15ec2ee4ccd8236051a2dfc5ad0b7e141a2e0c5af0b82141a665c11f0285180630085fd1965332625e84690932134a663c08f012612525f9c03d00622fca662c15302d5) (q (ReplayFast.packedGroup 6 0x11da398c7d70e611c36405870c8efb202c3be479b90221e6a391c8110e451cf6408873c8fb720443f847af90061eba3b9c80d0ee51e9e40b87a68f5b205c3d647c590421f123c1c8210f051e363c687fc8f971e343f647a18f1a1e823dbc7cb0f6d1c863e587208e1f1f2c387477f8ff61dfa392c7fb0e4913ae40784ea8707203c1c147c9901e1fe238ec80f0e3913ae3ed84ea8f8f1f7c27544778f9211da3e2c7c508ed1e9e3e3847687071e9c1c147a98f520e0a74dc537031f05540c744cf897a133a09bc4c3026d134625e84d09c1300741304d4189663822361c4c10d851bc626286f0807700ec6a0475382ae1d4a689c1611a25343613e8d0c99a70584669418582b606120c1c15b03050cb6186832c86670c341994639885a18e2074c42f01d105fe0ad817e8303056c0c0417d82b605f226fc4c509bd136e26284da889f10a4227444988521122197c30d065d0cc6186833087cf131c1f344e1898a13821a4c30f069107be0af81ee87d3131c1f443e5898e0f921f5c4c707d50fb626383ec8da7132436946cb89921b2a367c4c90d9d09860b08260828b132c0a24141899605020a1c4cb02851b3626486cc8da313243684e9985ca38f2501c68114051b6e16d86da9ae7057c6b9409b82be026a666c4cb19993a5e2b486709d2b0bbc0a3c4cb028d3a4e1c283ca9d2315a43354e8f898e0cf42334e738d7619dc37d869b0ad239ca746c27504ee315a745c06906b53a263c287369d0f0d942334e8385ca0a423dec6410f793a063798dd689bb1314257841309b939d626286f3083213826d1c67715361a6a6a2c6771ce6368a3cec5a51a8a1e72739c63b0ce139b62558dfe9523190454847bd884e12ac3de4e578f82206a713c4c51c4d394e08a812a9c4714942b84deb8dba36026f3c6771b4712ac34d4d9f897a367a3dec69b01e61ef264dc66f0ce6192c6ce4a9b8c7619ba549c6e31b012a46255870289a712f42694a8f82020432540c15b1b45111e481891d088e396a53fc6850d06141a3d2c80d0f49111e3738c9b088d1f562d987d4888f111c395c5690dce19ca318c81701d61cac6ff44479206111c48e863112361b9c53f84c50962136c339866f0aae158430f86470d6a1a1441a88370a0d29fe08b8a911c8e19bc54286531ca62a6c2358a808c631b9c48d8a93053229fc3188e47151129fe234846d151e112c53f4a938dce246c6f38117093e0b24549846d1c8e19bc7398a889bcf379c23686311259379e549867f0c6211546de4ddd8fb237fc399c7970e65207e2588e568fab169c28346ff9042130440f86be8c63045c24f84bd0cfe0b2426987cd0f9e1f5441088170fae1e0c40f872b0f260aa415586bf0d8237fc0968e6902b20384318857b0dfd1dae405876a9b431a041788a0299a31b9c64dc6810992379a5d5c49f0cfe045c1668b799bba2a7e22b845519a12a0e32a866c913f1b9c723487b8d0213246f5443b884e10ea36bc4cb0962052c26f4447923a111c4818e5b0d0e1b5c4964447888e247443d889f120514f6233853d0ae1227e25886e91cbe0b2c48c829905c6326a223c87b123a240c223889f1506388c5424a839ca60a6408a8e4915460b2c7348d8f0f22118440b8dbd0e563952540c63b0ca62a6c44dc4a51b41111e48e887b120639d4234846d153e39b4743889b150629fc3378671085212d435c8e0901fe111c3738a8102fa0d9c1b58cfd150e10045bc8b1b03722eaa736c6550ca62a0a54fc2991cda39245498a9f0852194c25a8e09088e19c454c836719fa15a45d58401154939d643d891d1206392473a8e810cde1b9c7418e8784a6388c742c15b05093a0e11f8a869d0304cc31d86550ca62a0c73fcdab1cfb03ac73dc151021939e63398e778a7a119a73ac49f022a39b4739866f0dce08fc5524e738c76194c3818a9e9ce30c541ab4e6f8dce19ba736c49f022a130c16587351cd139ae079812a9cc30a1473082868e0703cc6d0400b80161f2c38146618d0e1b5a225c661089539a614c82fa9ccf147c28346d785d61b5a6c0c4c91b01399621380eb0879398e3e788170e5604b2730c04d03011f063eb87c08f6320843d84e5f8d0e19543594e5d8d0e179a72dc23f1251396601f80b49b2713140a58d929caf1bb47184dc5898a052c6e246d789921b5a72ac47508de04aa729c0eb01e61ae454d4e5184de04aa35cc4290d7138262148e089b0b10a46c24e4f809602d236bc6d70bd61b3a400c80310011abe25b85b90d5d39362ab866a9c931a1c1738a0389921b54366487b94063914481887b1c46280414c8e49047e282a711c2530caa0a1c1428e230ce1392e2148653096a3822724c6e7192d391e32a866e8d73194c35c444b885212d42254a039406391608f868705d20b0471e821d0529390e25b86b49b1f130c6c74e418852112a66bc2e7023e335c71e4cd1898233426dec4c11b7938fe10f828e9c7b132c08f81469c770e1424a4e3986c6119a717c7310fae206a668ccd1026d1b6e26486db1c5d38de23f8481057d36061738d809c6b03ac0954785902e1e12719c427062a10e2718c4c50832136a3cac7970f291ece40187b29c5f1a043664e2d8cc212d435946f18de212c426f444b8202112a6e3ccfb1b8d133e2368403099d38ae21684949b8f0b8c15f82c104be371a714c53f0ae1) (ReplayFast.packedGroup 6 0x1af422a845d09a23ba41eb4453904e20a43d98e0107ae114c2684f6588da100c7b24ff38ce2043c7f8c0450a460dac1984fef8b0e14ac10485ca9fdb081c02480bc9fd708247e54fe990021f4a7f3c013003e02d27f2c5290a5a1ac27f1cc6903fe307a7f0cc7d03e6318a7efcc6303fe305a7ebcfd718d13f4e7ef8fd3181607ec6044fd383fa3f4a7efcc1918ca07e463f4fdd8a560602679c46919e53f6e1518c849fb305240a14fd7983e07e464246f1829e1bc27eac52f02fd305663081ff18293f4e1028c509fa301240be4fcf998e3b42731c1170e05376e73184d08eeb09e46ed87749f9b00740814fcb8a5605fa7c6c047020504be25480a3025d11c67c68cc4826312b426f4127824e11c4098440f8ada103a7e4c49b09a13f1e0258fc5811a02da7e1c62d07c218927e0c04d089d3efe026805108913ef62ad85e90c5511ce23983d69f7711fc24082c09f73051c3fe8491068a0f9a1c6c38d004d3ede1f48491028d3ed6023804b08913ece28f81d09ee701247b94fb18aa23ebe3e587449f5b12046734dcf8dde373a744ce8905513eae32087f89f533c7c18d411b823603a27d3c4b70b8a1ad27d2c55100de3e8e38787ea9f430f842104f9f807e02da7cec11f19cd3e6e2dd86b49f33078415d4f9785ba05127cac5990cf61a727c9c41909c13e4627f85ca9f1f0b7c36843a989420c541d44f8d8e7e1c5a7c5c59f0d393e1e7c381f303fe302a7c3cf8718a13e260f9820118fd3e1e0fa8c089f0b01347c1c52f03093e062dd82109eff013c69f4f7d86c2119a7bccf7907cd3dee24c843c9ef308b41f24f7782ae07cc0b54f75998232341368c689ecb3d942684f738a5608340c24f71862a10ea72bce571b193dbe04381d89edb0b4467241e983d2141a3b6c76d0ebd3dae08b84ab0259103e19e840f06e9394e24f8e529ed31fdc2d24f67822e04b266cc5b919b13d9637f87cc9ec71cc43c44db19b2a36c23bbc43d0f861ddc13c436f8ad20dba7aac4a51eaa33227b0c25f04a6198a7afc04901693d7604b80268f531f743d44f5b87c2108a7acc6770f793d5e1678f569a97161c6a54f5784a619c41478287050a013429281c703013d563e78d951ca53d4e2f6862a8d9f17ac3674f51881618a27a7c31109293d362f586d09e971bd47904f498dea375a7a3c49909a13d1616f85f50da13d0e1678dca9e831b8470a82db0ce61b3436886590a76384a79fc199004d3cf636686d11c2a3cee339868b0d1214ec29085069e731bac7234e5d823e397279bc119059a19fc5bc4f3580920612799c191039d3cc62938f2f8b02141a796c2df0d993cae16783009e5308ac14a4f279a2e0c6a792c2db1e47384c3664f2185ae0c0278fc7a10e890476294833081a3047406881409e3b045409b4f1b8692119a3dfc8130d2d0ea621c87bf07513c6633d87c49e2f14b41964f158de634c23c5c2a90f162072789c6df0cdd3c4667784d29e1f01ec0884f0d9c02134a2d9c5b90b660cc2785c6531cdd3c2604680b49e0f1a343694f05867a0f92781c56f0ce53c0623983a69dff206c70084d49dfb0dec3e2432f80960cba77dc52d06653be624c846907fa0c5475b4ef78ad619b277ac1471de7033c06a80269de3102c1c28eb89a6315ac3394cd988163362275c4eb1a613bbe2bb87c49ddb1b74339463984be18e22b3c5670a0d3bae2988d3e9dd31ecc3e94ee787e639ca772c5810b953b8e02583309dc3194c7014edf85e60a4276ec1970a8d0c8e32b83231c053b6e17986d29db31ebc3974ed78ade159c1984ed585ea1a343664e658c763992769c6770d79393e1e2808d1c9d3b4602380b49d9f0bbc7524ecd84ae18e2765c4730d7921ee0f582c08db31b6443d47bb8aea142c2a885a50fb61f921adc35b0f7610e2764ce4d1d8f29fc3594ec587120f1a761c5270b913b061c384949d7f023405e4ebb89623aea75ec6f309b53aee37484da9d7317b41f447bf8f5e1efa75bc43b0aaa1f3c2684eb58cee1afa759c2f514053ac629683309a6f331469b824a9d5f0dec1ec4ead8a223312679c4d119e610f23e3c00b0f8d360636c8d809d57148c1984ea989563782753c191046d3a960c882949d47065414a4ea1812202f274fc58d03dd3a760288531030939ce1bd83d69cb7094c1474dad874a11cc34e4da9809e0cc26cec191051d366e36f8d809b130eac24a4d6d8a460cb26b4c7430e3202ba695c33d06dd34860208045089133e6030846699ef0c9c7014c9b8a4e19aa410c4ad09b5205e334836b1c05204634a8e72901f19246cd480d8dba326a381c4a50e05202e24e8dac900712ac6c44735897a1cd23fec4cb19f11fee36e8d9c8ff312646d447f18472396a0b5c51d02d50d0626583408fdb05546b6424f8a2a35a20acc159049d1f7e0d88cf68faf055c690479782ae34aa2c8c1530b2104e62618138831305540c444d7897a135a128c15904a107760ab81dc83b3055c0ec41db82ae076a0efc15703bd0c6e184831a863b0c2418e431f86120c7a0b4c15302d105be0a9816e87b312fc1ec443d884e10f221cc427087110fe213843e89ab12f426a46bf89821afa09ac4c3026904ee261813a8d83130436046bd89821af21eec4bf07b90f5e25f83d687b712fc1ed416d82a605b20b3c15302cd1e2e3cb878a8eef1e5c3bb44778fae))) (q (q (ReplayFast.packedGroup 6 0x21e61628b3d03ca057c265888f10f22d6a447c88f058a2cf40f2815f09920b3444c8b5a911f2c841628485090e3db459e81e502be223c5adc291052a095c0cd85070a4e2d0e28f86709683057c0bc817b058a132c5a18b5b10f22d025adc2c509920b3444c8b4096870b144478b418522095412b819e967f132426588e9122e0b344834b3d858a078c0b88b3d098e132c10e901f03992cf60048171013e08640c881cf208208da59acd6520912cce6b88bae964f127479b4b258e320292591c05b20612c8626284cb02a22d9258dc4991e6d2c2612187610a131d2c39344bb858a0a42153c05700d5063602c903c81171cf43af82448113021c0ee4009a06640bc0f882630012022401781670e761cf469a875f031a0a9c10c8b352082022c59942a7a05e40cc004808904c607c401781670e7634d439e875f031a082c153437380b2063a153c4850992131423c8241048a0bdc2fc84bb17de40ac37d418d80d2054c0f88211041e06345e7904103a20a9c2c09041098e132426282450bf217dc29983730fbe18345c483bb08410a9e0f882450bf2407426584c7011a036c02a8581099213142fb8533031e2e241dd8fa0831b0a9c5e74089801240cc81782630112084410781f1179e06348208bc6831b2c6428881690e7a1d7c26384cb054e14240c6808d203d142626384c507761854210418d8a2205a439e875f048a18345cc8b3f031a2e22153c581098e13242a182a70bed0226004903303e2098c044820b166a4104599851102d21cec69a808b8116087c593408b8a6e063c02d822516490226004903303e2098c045873d0ebe0222045c1690a2e2f2a044c1f10112022c12144bb8bf2131c264858d043e17dc11285330a760dcc3048b43208e2e321b9cb8b208e2d02045c5f9098e13245e58bcf0c1216342fb853b178d02261b98bcf04462eea004d033098e132c59780090122022404580db00ba2c62045c26320662cbc5ad81f10012082c044808b048612ec1b98508811717fc0458b208a132e1c10d8bba89772f2c59e8517209235940b4408b898e13142fc85ff0c06022c211836d17c50dce17c8ba48113082c1318b5b03e20224122808b8c0a17fc5f0408984c607c401781670e8a1fdc3a1870f0122082c5ad8089069600bc0f884c70996091403785ff00aa015c06d8b42811307c426384c509960dcc1c884230bf2090c17b815116ce15d46bd400984c640cc5978b5b205e07c410885090e761d0c69a87690f3e1c3c0048bbf0a3a00f4044808b09760d3c5e183bb06e512ee18d839106e609140378605000a2e64232c57b03b90dce26384c508360a9e2fc8244811701a42638465098a0dc41b983bb0c3e1082044c1f1177e00f428e859516b602240f884bb0c0a0a9c1dd808a897707c4122408b898e132c04542a7898e131426585f90c0a106c045cb99163615ec3a981dd167e01fc80f4089977e0d2c18e831b084e128425d8b950af61d4c0ed81dd000a022c044903d048a18141d387ab0f8a0a9c5dd8b3d044e2e1a004c50904c6012c1e0852906620d2c5918fb10011142613181670a1205a2004c52900960f041988b9b0af60cd4131873b0e821da439281dd000600240808b089647098c1a58fb1173615ec0178b231ace059a7d8c5110c0614d47d8816896470d2c131802f02ce1d0c3a2870f0f962c8c2888f7f8c062f9e29a855096472c8c5cdcb9b06ce2e645abc60504892c8e1a581dd161f0014037400980960f0419a833108620024587836b173500260ee800901ed142628d85110a3a1424014802f00722efc1e0833116121d445f38ff116452c26584836b16ad2d6e0a981f10ec21d7439f876902d6059c0b48003005e00e428484e50a22146c28b8b5b041607745cb8b49173e0f042228f7e96b72d6c5f1504980b640f25f5c05f004d2f7e02d818896b72c845ad8beb17be1114774504780b6063a822c73b208734d40c450418a76131c26485810c2217da81fcd351a4540f629c818ea077021c80250398af61db281bc5b10a0d40d604680daa06740bc5b94e9b80b63a6a817d02f040e2cba818c5390bfe3ffa094c115093e04a280ec4c7098a2434488901d07f616f4489502f96ca40bc0b890332062121c24284c5099605444678f39022a127c48a86771e6e2de448382c5058140ce2648916a063132c474502f82e21314488502d84f6043a64dc65b19353d1e2348f46a057195435b502988ba1afa813c4c50996054252eca6114ba0fcc52d502580de1c343b05023831e1544810c7cb0e9d407e02e80daa03b131c2628911121a0fcc485501b873a00ea80cc0870edb1db41204baf806a059a5bdcb7b175e06dc5b7501784e2319a5bdc1b303822dea80ac0370636345c053501383e640460178cc4a01f14ac1048fef0dde173a687c5172012343c2d2500b8a6a402a806c0832009402e2888fb1201300d4662500786d2346a802c57b048a1db63b681dca003016c8005003848a34e405450018a6e3ffe1228d25031d3ff627184e90b493fee3d087109187020c0ee43d986720fdc1ec48c1918623040134ff9829e04327fbc0d91d313fd601f8fc49fe716042e34ee1896a3b82774c36b0a4601141994c9b820238347f9844c875311ac1d448278a3e326a3d9c46d07ee134204ac0e3012a009a229c46d09ad0f5e1fd85d508a6) (ReplayFast.packedGroup 6 0x38bc34e50b989ee1722281c5030b9142de017816ca16b26144b5831512ed406e090901aa16712a48594cdf88fa337a859c0a302593a2608c83ea8e0b03843824327864e113a06fc0df01c23a223f8c7f1203e244a382c7050edd3e661718f98a107166c34c46979f6a02da1d2c3a521061a5a858c3251a423ed47df80529d133a246d948798222043414a819910f142be28385a9215b0e1c0f68592a157127426950a98f1a1d12842c5eb2109429e1ef8466a14b0e6c34e4dad894e36b2851ce2f025942862f68624a13f16644f44eaf87e63aba783c6131e0d42761038ea0a1370b9c78350998a520cb232fc65f0c9e141a84bc74b0e2d425620684daa127075c15550918b32423e2ce892aa11b0cf420683709ac30c3c6b04f9b8dda3e6a845c191203942267da8eb0a10f1c54385508585e21b4a841c3130c762f4a840c2f10da141fe0f98c68a0fb1f7c02c874693c706444f1507b8cbe193c6f64347868e151a574cae9158e0b2c5694ae9858e0b3457450798b6e14bc10950778092415283acc57190e09ac617478b8f163782831c4ed20c53bae0288eeaa0e701340c15071809a416a837c4ef09e21a4a836c0e504c13ac66b58eb117213e462788f90a0d7161c0f7506982b6057c1074eab86ce3aaa833c0e5052141962958182a0c713dc2e350618c661a4a82fc19905293c6633d867715ad1efe33d8f190f7d41760c8822e9e33130c78c505b8a5606121cac3950f8941660f382c0a0af165410a4197832e074a82ac52f0305414e0f08234a0a30b5c650504f898e0cf4680504d812e08da825cced1bc116ae2d58506a0830b5c17f4b35846e2cd411a4f3382e23cca819c6b50b2a11ba818c05f00f940be1fe896882173484085502d847e2452815c40d1b6d407e11f823d12053c0680f8c4488df11bc78050278686340a80fccbd09b232b280ec2e31cb5278e0b881cc93b3327463f82a319110fc61f883f313b10fc61f883fd13c5406e12c80e8a02f05840ae8292a0270b2c1648a0e8943017401f807c80eb109c25087a680e701cc00080749e33046478c500f85e23a92806c1eb03c202e27b8c2ef0289343e2508f70840b08146875001835a40027cac4a71f29202e320880a9fff0b5c7524fed83ea230a679c49919e53f762c3900e9f6306d48094f8584ea405a1c1c30b0705369608a8da4971314b45c44e5d81223fb20b5c2e51cb9054e0a9816a849f00dc1274eb788d2126475b4f5585023e12716c6871c59384612d8e1088e7175423986c0978703cc7aa47898cee0b2c5bc43eb85521e243c2873910462f0a1c6c3eb07d20d141c6428f84a605dc0ba828e8263053c09842d382920b4a79fc06106be0d2279dca9108ea1ef26bdc11f028133963758bef8caa1ac2183c6f5060d2f8e6498cbb04e631925f0c2d105fd2f4e2568e02979f1bdc25784de978f1b843394bc382322efe16686bf1777118409b4baf856612525d2c46b0e052e7e34386b4973b13245cc4b9b861a0c4425b85b907990dbe186830f06dd2e66215830f08cd2e5e32a8df6851f0a3c0ca81971ab233ec15f46cb8dba1b2a5cacff30b8e160c3654b91895a11225c6c19117170b8c14a4b89888a0cca2b3c55f0acd162629d85890a0d1a8636f8f130da23cec36646998d3211bc3504b87821e2dee599867096bf2d7c5ca4b7785a235ca19ac04b0a520cd22f4c5e90bca141a5b4c19105252d9e29785250ce12d962c9850696c3016c7ff47df82aa1f7a5afc1f316e52d7617b8b2096b72f2c1008b72969f09fc0874b498a5e19c25a2c0491fb92d062928b3f80920602284c5090ea92cbe59781ff16e52cf63868754967315ac37d4b338a4a072c021818096531c3c0354b198e1e1d0a585c4f70b95205e0fa900c8907121c2428ce488f308bc2a185f687af078c013400996322c2c004867104fa36fa004cb1905ae002414a419f86f619dc1eb400980122c2c8168290801300240d08b1906021bd4585817b0a7e15c4334817902b63ce424282f703e2098c241847900be205c1b6836b05223b3412a827b033e2ca41e28215016e008403f85070ae62e9414e87790ef61da43cd81dd173a2e7c5cc8b9720362d22594c1f1098e120c2658479041a41041e382350b8e036c2b9807f16520a745d24b298ef21dec3b4879b03ba2ca45cf8b99172e2d241cf803a962b3fcc11a4b0b963200245bd8b0b05ae0c0417f866902120a2a585cb15037e06cc5854b1596de06d458a48c186da01f20cfc15b03ca078c1038209033e0c3423c8483079a2d3c5978bd3179623045df4b1996ca2ccc0048b3917b62c640848ba5167a2eec1468669050d2cf600481a9170d2c660048ba5037e2c6259ccba503822f1a59ac1e31e7d2cce16280090522409c5b081b316ba09ec0864b2389ce0942460c4370746230244cc57903b9223e2ba85a48bcf121c24285e690f3010403e4009911e002404f8b2110f2083c0b88485090e3db459f8bba911f2c845ed82fd16c921e643c8b21001207c444c82f704c62ccc4478b2296672ccc5bb488f85ee088410d822305fa223a591c2ff16ba088410d8223175e2ce45af8b3516d1226643c8b2105ee07c41048bbb0442086c111888f05fa2ce45b38b5f16462da2447cbef168a2e446a7904890f3078c0f28485090e2c847b68009013e2cf443c8b410431)) (q (ReplayFast.packedGroup 6 0x136626c8d93130913666c88987059237ec41184d913061bcc713866f12e2237c31d84a7022e36e43c544d989b219bc46f863b05de12ac08b878f0f1537ee6c88987059219fc3c288df022e386a26cc67f0d82174c2ea897b05de03647db84d91ee13646429885105e61a825cbc6dd21011fee3fd86890d95050e04a81428427075c10945899e8224d46c88947172e261446f84ab10a62144339866f0a4218ec3258de1232e0bcc6fd85890da1465e7a08935172e261479288df1b22251c40d87311cda03ac086885310a205448cac2f10d413d061318da11e4a255c7a0866f0dba440e4c1823f2205464e11f890e9e833c9446f8985095618ec7a085210a5a3bb433989830dbe260469587cf1b2a36d46f0869b128e395484d82e701d60a54086815104563a62695c4d5220a133c1f78d2b12c93d0633186351be13c964298851178e1b8470a85210db63d0479284f90cc51e2e33d878aa207403c4874f9b9302261424e86771f36251c1648f3711f2381c46f8dd1022e1afc22a82ef2196440a7cdc981130a12748198f9b11bd40ce16588f91d323fdc060897b220a17541fd83db87b61f327cdc6771c0e341c6e886c108b6175478e897b1fee23e2595ccbd18d207ec64244d789ae2efc3e6472f91be1bb4258885310a2130c08a8e2709b625c41f7841112f60dec39789250b763e6c35886851b321ebe2ab86728e5f07c405d80a31656028c25490b30e521cbc3e287af0cea40ca8c8c5b50a0d3ac62568d211d61463e0bd85c30426463605880b3004d3f261f98fc9097e1f326f1cde31881462e12187610e9641228c4c2d103dd2d96215842d0912122c5b25187984e311c13a8c3ea30b2a7c36951838a460cca044c579011146061ce834f063545fe1b3832ca2fb07c42e545fd8bfa0f54202459184ee16428bdc53903462d828bcc017001e01f28bbc209166545d62ff888ea2e717f444751718c5e09428b7c51b04ee00e40b64b1980622c64037516d81921c843ac516b801e078c0c051698a2205b28b3c74f0eb645960c7800503b935863698493028d0dc606c8fb680ef3584013807706e1458e27c826089bf053c26f516181c203d28afcc69186e09ac646515d98060d4c65449698c1a0d544b4515b9a66084258ccb1902a5456625484ab15ed455e6ca87cf09a94556287835300e63fec18d5153a0ca08540be4cef99de39b204ac111021a01740208094a2a3010c8a7c52503053e5e0a48f96821703fc0855073850241ca8a6c057229700ac03751498a1614dc1aa86070aa1451e28787df06361e6c3a4502b8e66049a604d02b1811413682681ee99ab047c3468cd51c1d0a3e167828ea28b06a439351438b1e07ba645cc8b18ce099464a50cb8f9a1e0c3c782a887b71ec46e883da9e7b1ca44098e6d1d5203ac8654ced999233b475442db85b61b8479e51418b0e160c160513f8892198a89ec1b7201144ee04080a898b331640d68c4ca05708040ff8c18981330246324efd9b063c6a765c239121d12fe25f849b1df90f762b7807b20550f6e1ee83db08ba3b2a89cc14b028944de1a9831aa26b082482d51338dba34c23dec46b0f79369e22a8da6a263127c2694139859604e2897c13b021d44b66748f05045608b414a512b9dd20f3254fc5650aba384a26bc1190cfe2a7c26b41399ba2341c09c5129893a1352877c49d21dd33de32b8cf68d9f0b7c3674f7b88d23dea074c12101d110e623484389a1f11ac687428f82b60a3a3c4c49d0f110d6e235835aa24f0e1c2c9504b893a412c855512584fa448e31a8662a2431bac88fc6530cdd2efe08c8dd11a0e19fc5df511d85961754361511b85322452882c4d51992441223acf611c3d04ee7748045066614b43384139827204ec23a845aa23319c488bc6230c3a0f2288ac2e3171a40c414a46c39a0e374436086c308ea2eea889c52f0cc5444610a9065041d30261018c08a21f190484143279f060c9c0c2510d8cee1a726e7c6871b9d442e31d87f8a21319dc36046cf8dca1b3a408c8111bad440e8559102a20f159433850e98dea0c023e3c2e321d2371a2ecc52b02e2172a061c0c30bb21f1a2acc5630ab11d963b282448ab3156428343d981820f62882c3fb12f53d3e2158f4ea20733244c251018e7e402287ed0fd12a143fe65d81f7190543f6201895aa1f712746c640e984ba03a287cc199203943de67c807ca1eb0e141f450f38b8a1ada878cced0d3910e624c8438a1df19ec876c59b0d3938ee2638e3a86530ca422450eb9b0a35bc6a04d57845e08d40cd8d56a1d3066c11b50e78f361f92782c385080e3c12788cd8512d938ae2838cfb1c5504a624f8f110251061e0c385d304650d0e1a1846690f7356443d8026a1cb09d40954dc385c6370a871c09f024d438666380bca1bf14a469f50cd9b7a433417d50dd81ca01340814b89809e2e2286dc24d0525436620184d69a4b34940c450d78f1a1d3a86ac0eb1bfd434e82984469dcf0ce422987cd0f623b9a829c2e320a54346026817ca19f16fc35b501b81f2406a858c0ff21610a5e0b0815d052d43363c88d951ca91cd639a82fa9f33094c7cc50cb8c7635aa864c0f10f8d431e3268638a18b0b8c62050c383560632860cd071b6542fe0b0815f057542f629485271c053b660758e5288df42ec8598ed908dd42ee255859f2166) (ReplayFast.packedGroup 6 0x1bc437688d11a62111a87bc25f0521243e37a890e9b93040422646c38d863722848c1011c5d259626984571b651b5614c8c9689bb247c87b84dd0de21b542e68921125242444b250f7923e39d448e8f0f0fe10c0e37b8302a19712bc26f50c19f7e3e0a755c15d02b6073a20bc8211ad62f4c291804f1d560d9c20b85709b1724841fe891e826f04547298d8b026d3e461b6842499b312dc66c4d558d0635547c84cd18062334285cca9f0ce531b60db8c6c8ff71fec3394ec99dc2194c25a8fe51d91178e32485e2a16f147c30885c8a103015c1a9806f1f46154a83cc3b51d550ebe02583aea0e7148c77150598e1201aa016c02d00e1342629b855120423422322c6950c8940ce3e485dca047154c3f5870f00e53b2e2598eca9ff3069c29b805b2045325629b805b19293f0629b8c949f6f011408e4f9d92ea028c47141f9987607e461c4f9b89fe198a7c9cf71180e07d461d4f89a1ce154a7b8c1f101753d063f387549dfb066477e4f259de61ff278fc71901513c36688844c8d870b2c361445b90461cdc33f845b1b653b6608b90ca9d9b147418e8f1f02a5084e2ca82129d9701447e04e3d9c7a054267ac67319ea19ba1edc3db1e8d3a362ff860917c939ce3418ecc9cd712ac7c54e418cb63852717c65b1c19387625a84948f1304543c44e1b9c5e379a6efc45709a537566838f1c9b7304ac6cbc7291b2a37443e786bf08aa134a230c115059604b43948d071ba23c742308eb49b1b428c6c64d938cb639026c7c5230cd535161da8fc69a5f14bc83982bb1f7609f431a8d33227d34ae297907299ff119c1b2811099a3143c89b4cb58a7215ec8b247ed9a6a1da468484e90fd93256697818e990f16ec3738b9e94070bb450145c78a3e171a628c2f501b235823b3c2690ecd2ce63378b390ce1312e339866f0a42448a620cf87041e2472617c09b0b0e02fc0f74bef8caa3bda5d4c08f016d0b0e0b0815f05852e5e216826095231fc448e89090476256a4c3cd170159261627690b880c30d8c03083489307146c85b498182ba057c119497b8596045433b8dbd12e311846c749658dee312a303c111021a010426286f319fe34c473a847b21ed18063038601195617ec6564607995e32d43038cb892af3e2463281f718a124964928c2e84db09b4134827318a909b662b826d190d24d67c289259d1a325247cc0271ab2416246fc6730a423852429c11515221e3c428c45721821ca23c7c4a51cd51d9e14f876722e11b663d88dd11ce6117435e469b895643b206ac09501aa255c34d8f4312691a6e06a8957012a1b644c082d5130e237c24f82cf05221e3c4c28677121e1bd44c188510ce218ec7b0869b0a5a206c7008d2a90a303544ab80950f1e243c13182cf05221bd44c1829505a623e436c898111be127c08a8199171a097c3ec885310a224942b88dc7091a35647478079021e44140758d96928f043408880410205249606a8957012a1e3c48786f51306237c4c282d5130e1b644c0849f05a623e42b2852512ca133c3e78d951b6a394c74690fa921f0b3c148866f0ce614847b047d989da14fc33186708f1f03544ab80950ee31bac79546f98dee3c8236cc0d512ae053c06a89570dee025406a8dd512ad1b5637c8f9285bf0b7c180414585ae052417f4095928e03544ab8f25130e214c42882d7052209341f588f90292377c04a814487d719fc08c82cd07d516262628e250dee053c7fc84df09c219cc0888d6f08f63df42908e77052607242b842bd8cf60af206fc11f0f1d035606a85891306037c668898681bf237c36a87d90f2a035406f89350ee2243c36c829905f60b1416482cb128e3e7447c47718b12260c06a87078dce34c236ccecb124905ae2dd86e717dd037e36a87cd0f06037c4a382c90cfe2efc08b8e1b11f1037e06a80df05ee05ac17188f902a20b2c620458981aa1b642c489868db31c1c36c80df13020b2481989468e0f1b543e78d9501be260417b88df0e0e23e4397c1511db20432383c707128e0b9414a823f0322243a383c6d50f9a237c33f8bbf022e387447c46d58db2035406f898109aa134c23689650e56260c8828401225a25c22c4c6d50b111b6606f8981093e237a321c4551e19035606f8643130e26144c080d511f236e43c440d5930a190c4c3867701be260446f82ef01aa251c16481170522432c12690ab055211543c288230d7d03561748e3d01b2035446f84cb01be190c4c38f9b1306214c4288dcb126a2e347418295121e097412f821d05323bcc11c89250e0e3bf436c8bb68e0f15a403c8671021e198c02390788db325ec06f8643130e3e6c4c18981130a12744b28efd0f660fdc5d487cf0c4636d46a24643a20613662f58b9681bf364c26c88f90c86261c33f80df130a0b1c08c83eb049a1cbc5b491931305190e06f86d91309037e06f898710a621448ca40df9b26136447c88df0cf60b1c08c8da5100612ac1f58bbf01be09bc8b8862f10261dc488687070a26190a6cdc1710ace073a6c9c9471b2626146cd898709b223e446f8da50c762e34487823f13061bcc3374d9b9b36251a6c9cd9313061a1c258885310a21ba411e823f124a243c5cf85af0d663664760c55f0ce537ee1718ca09b73045446f4d9389b21cbc47c4d919d82141a3c7c2e919cd050e0a581432271136626c8dc5128d)))) (q (q (ReplayFast.packedGroup 6 0x6845c981f501062f342bd84650eb619145838b0d04f644143178b108c8b07d40418baf170916ae5d1824f1e9e16ac13d8b4c8b57093c0ad8f8517263d3c0fa8645162e240c01b808304c62f342d58ba108ca2ebc1cf862f0eaa2e145e0876b0e1a14fc0038fad069601ba322c1bf162d093e28c8b930106098c0ad8b33039607c41278f8521b210dc8768391073e2f345e0846506da187c7d6875520c6201c32250ed810600ec3cc876908ca2f3286cc24f0a320c2486c839f166607c40e58b930106055c876857b08ca1d545a68bc104f60db45d08fad0c5e14cc3ee409d844e0272876c15b1f0a2f3286cc24f1666072c01b8b93010616ae0ad8f8503e21464184852502ae10b42158b4d179a09ec2bd8ba103ba18bc3aa8d150fba0c6c299834b0b5615c2127cb3303e22e4c1278b4d04f64362127cbc9086e020c12787990ed2226286cc2930a4a056c29f8b6504520a4286ac79f0fea1fac7fe8550a18f0e4477550b786963462844c04521bd403628881a70a6e15427ecc6191f413eb628f861f0ae13e1629d8f849f5310dc1d18a949c4f0d4c7134f9b80b206227c2c42d0856147c7974f6d80ae01ba7a7c0eb021d3cee054800500d53b9e7fe854e9d9b14e482490d70bb93b2602d83d51c934124719c74d0e42032268fc34f073e242c2b689609653016486181ab16521d3261acd1b1a56380a492c46b1c6509ce4928f85185209cc61a4baf8af6063468f81dc856b0ad45d746b78df619a435b4e3d869a2d3a6c7c33f06be01841e2432d865a3c5c6c74cd585da3352713c031228d373e018915489af0b1c26b4b4f807a2d3a153c02b054d372e255910c9af71b9c7644d61807a3b326a5c515230133de0ff913c811307dc04449838412352a0dcc1b91305321e2c090b6968b127c8ac468f8d1e431a4c0c20d1689175e2598cf68187175c06148119e9220423e3c9810f8d2cd64c08b34864f12cc19343f1899a0fc2636c46d21b13166256908898a314fc3394c4f8b8231360cd8294973700fc78446398d1e18e25c0c03f1aed2d3e28e8fa902a52cc602583c106ea0472465c51719890ca62598328910322040d181a918b1220644081b318d9220662681c1189d21de2778f9a909f145c808484d8e960622419ccc509c6411a2f3cf95115514062fa8c5089f71ca43c742819c060a04224436f84f609f42274025896a21da00ac5e1002a216a010cd950f1d00561b78014803738f46bd4015804a213c42384fb10c61404169884f09f6218c28085e707e6133400a85d307e63d24773884c802b009442382d10036008406d884f002a08d40f0900d106e20b40518f49083a2cc45cc45018bce0094423884b234220c42808867105a1e246f5886a8a030fcc1868ee101aa3d1c3e78d95105a0454859883705c63eb464344fb8bce213c27d8867033e2e74435419f8936067a27dc5e7109e0fcc0128847099a0c3477080d51c9221ac5a784fb0dd6212a27dc5d5047a1b0c41b80df10610dbe2f3830d1c4e4684418836f10ce3b8406a849908d213ec42585011ac2218c26887cd223a39244354501896e00540108b9b190e02d227dc36f10ce389c2f3850109f60b546e786eb10d6218c2fb88ca86df0dbc440884a86df1274713836f0f9e36d41678dcb107e2e64243830f090a0b544358677002a13cc5c68f6d1066060c41b90ed02ca218c37a8b8086df179c3d9884d06de358426a4e27804a211a1b7c41506dd389625984489b9310dc6194dc181d618ec66142e185c23f626b0c3fb10c5330e2558e6d0e6620746f04c8b990a07dc65e4b7385e635825a7c5e70a0213ec2fc85d50bee108466148cb8baa32fa463c65b1a8123163708f8e84db09b464540259102212c16b8ea50049141637a8d30804b0a8400a8505004a006c46286f505ae3d24337829100fa2d3c13048c585420b5c280850508560094187802109f6006c6758b9923420a442fb80db04c2002488148b785ba3f62455c67b09563dac736869d0066020c0548d1d113122963798e2690ef1a1c43b4893a1aa04322f3c5e7116e22065ae8b9890ef132c08f8f4e8bcf220437585e71e5622aa2f3c8810dd619bc31d8893118a178446384690bce229473188769193072c8a84881912623142f388a5119213cc28286631c4a231c2348f3b10ed179e2f388ab234222045b988c9233e2c9c5ce88ca96e7468444088770bce22ac44988c5094a195436d8e2511963cdc46345e7859e179c5cc4893861a224c44ec65b1b91224e6e088ab059e229400a84f317322e342418893030622740b28b729b833704463830d1dc2232416f88cb164e468444042df8dc20b7a8d0c4cb1731467e46385e1898a2e62242c48b090a119a2efc5df09d217828cecfbf229d466e25a8e02a333028c4bc45ab8b6e16aa8cbc4b109b5464e3c6875aa2cb1614702498384e6260a892c52f224944e611083008f5315e47f6433b876a02da19cc33906761ea289bce0122513b26764830d1dc144b685584551d6939867428e60a20b055429c87e0a20707bc11a43db87f617541ed4095812a24aa778c6e91c8d39ce06c8ef0923f193c739440d8cfe3a2204ac6e9220612c426d88d1220a103448f86f1012a111a882c6f1088e12c426d91050826247c04ace47171a447c33789191236025431d846b1cc54416781841ea207) (q (ReplayFast.packedGroup 6 0x66c10e85070aa6156429791531a66113c04f80b7078a0fbc26a87cf1b2a04b4093811701e62b322acc21112ae24aa2a9c52b0a4e09ca2a3c6810a02005417982970d42262a299c6890d16122c264867321721fec2b38e7719e9143634088e482df10bc5cb415982b2405c2f091951259056646881590c7602546d288eb106a20dc0a1c2ef028505660ac816e88c70b2c215cbbb1d6905be17b866f0de62a420acc159021e19c40e5828b04e624620acc0eb1d9e3c4c0ac809503222e34149824d02dd05667678f1302b223aa1ebc5ff1b95056604a8b8d125a200c48d41578cfe0b2417d8dbd0c861e4a04ec13f02a100ee2ff8244801702740cd803b08c6002c5c9858702be10b421585070a4e0a2a04ecb850a66098c0ac803b0a1a055c1eb81670e7634d404e8d530e4e14dc5f2453380162e4c01d84630c5e14fc299826302b214340ab83d702ce1cec69a87271709118e0ac83d7013a151c5e4855308c615641d18bbc88c710a42ac83910742118c5e04559840a15d45e645538bfe2f322a3cbc902b2055c01d82630a1a0f5c0b3873d0ebe0274746824488c7148c8bf43d780762dc20abc157007702740058b9308c600ec1eb85470aa615622a3c3d70076056404e800b1726118c2a9854687af00ec0ac809d00162e4c1eb89030412151e2148bc9179a2f1474685750a6a142c2a787e50fb61d5c2d290c717790f5e23181f10ab234445a68bcd178a14ac1eb8bbd0066180c0c085470086087458b90811675156e69c82448ab3080c5e445539dba0f5a01dc09f08f600ec2448701079a0564214855303962f245a68bbd074629ac21b8bd10cd22f5a2a9c09f00761c040ac809d17922c5c5e68bbd040600ac28a83a30eae1fcc3fa870d0e323cea01dc15900162e4c0af809f091210b4215847b0b0e0f5c10491770076156c2ac861f1a220f1c58b8bbd17820d3c1cf8a6480772f5c0058b931fde0e444c183d70a7e45dc0ac809d08521aa45c28b17169a2f345e8802b218601643a4874d0f361c3c01d855282b305640d48ba282b305645c247578bfe15d41d185a48c5f057c216842b0c5d05660ac8b7103662e8a0b7c9b11376265c33d82c91d1105660ac81a100162e4c0af809f091210a423d816f07ae043c3ab81e322d6344429783cd17922f445de82031f511d5e215842f00862faa380c489085211ec7758d1906ce0f2a1ebc15f085a10ac2c3852b0a0d05be29f816f037e070c5d6416f8a7e05bc58e81c1162505be27681a100162e4c0af842b085e010c02f83d703010566131800b172605bc04e81a102b22c1c0df8b4a82b3057c04f848d09161224215842f08f6010c02f8027043a086c0f581e322d61b4c0a38b511a2214ac5ac8159079a080c5458a05059a2a620b7c15f085a10ac214850d168e07fc0db81b516aa2c1c10e853f1dd22cdc5a980810a3a05bc3a1871901520564317c5871ccd16c60d68e9a8aa701bc85b8bbc8a1306b484b8e9a82b32d641d18b52813b002c04e8b9282af07fc5b8409d843e088c14a400b801605840ab85090a862e8c0ac828b013a07d41318b710aa62f220acc1570a12150c005816103ae027c216842b04fa05645c34509813e002c0b0815703ae16c413e8b870a1208522d8c09f1746002c0b0815703ea075c131828b041e18bc7c286690b6118be0e78881120516c60fa8b7f17da154e3178d670f51143601a8033168d14267c28670849f1f2c3b2400b80162e820b1c60d0aa5055e0058ba102ae058c13e81f50106075c2148b85179a2f445d181a90a1a2ebc5e28b17049e3ba45de428d976a10dc5d3415782c607d4041826302ae2df45b68b6b08ca06a429c850882af07d401a828d0e7618bc0ab8166851b07d40418d350ed211945d98b8f03663fb4274872682c72d340058ba104c6058c14681f501062f345d18b7108ca359c317428d84fa2f420b1c15d03ae10b421584290e02058c5e2853f038e14941278b650a0e2ef477585b11a21058e005870100662e840fa808304c61d5c23287550e7e1df4146816316d90a3614681f504c618bc5ba82f905391d5e0ae81f5010610b42158bb316fa2f94317853f0e761da40ee85730af2141c28f8be88e0318ec6fe451b89d20772286c50d179a2e8c2328f410a350a8e29a850d0545146e29a82a38382351a0b1c51b02dd05660bd8f2f0429055e0d18b828017002c0b1824d05050276216842b1e61002e5b881590546002c38090da80172e8c0fa808308ca1d543a5800b170a06a46a9400b810607d423287590ba60564151880702f605e4005853f178a07043ab400b82b6020c0eb8157013e1234244842d085610a4217850716ca16c486f8b4d17722ef401980e10612002c02a809d004d201e40381f5120607040df8bc516662c5a403c1a1038e2f143abc603102d1c065dc8229179905660fa808304c62d340ac87010eae0762317c0350366059a2d5c181009a043a127c24f0626027c2928b93091210a423d81f50b560f343178807163e0e8c5868181152a013421b8b06961b027c10a4807813e2e4c0fa8215013e11ec1898489079a10a40c08903009a06fc5a58fa917611d6e68e80a88c5f093c7a78b930a4a071c58b81a10a320c240ad842d085618bc29d85070ae62e1402c8fed0c8b21343aa45ab849e1464184815b1f0a16ac7a7862f838e) (ReplayFast.packedGroup 6 0x158c31643038dee13820a6c14d06052e564138b949747123c24882be8d9b0b6c37086cc83af075c82b4ba1859a41423c9cc97186e1e4c13a8d1319812e5e17784cb1d9e19bc3398295052235bc29f810f19ea0d945eb846697073654736878504de2e0a4b2c7291b2a341c3e789648d9f0b6c3674b8f8cfe0b2476c476f9e3e1dba5c1c11717060ab25c3c6eb1e412e163e687cf0f063654019cdb500652e0e0eb8b5884ff09fc338472f899a04cc39746cb85b61b2a5bfc15116fb38841718b75821a419c4a34b738b5246425b6c25d02a2251a5b5c15118910fb61f6801496b336546da812d0d3a027c82b47aba26e206a36cc7cf22610e961da82188067045c15e84ab1d5239b47b58e5100650a065ac8d1b05010dee2ea8677094e16641bd86d90f56204c1d24b599f7e30d482a8e0a96ab3e1c107890296a701248a746fd8dfa3dba229c3fd08a52d466cc86b0968f36647374b13962631823c9c79319192cee82d8f830d612cc65988376966f016429b8fa4963f350c74d4b1d83ea31f254cca99190929ee53d8c5b037e2fd253dc1b514f52c5e3908762962707cc63d4b11987207cc61d4b0da0fe32121f2c30f06220f9400a4b0b981e080c6494b07812207ba326c64d0a0d2b3662b81f318ed193625a86830c9a1aca54fcd431aa52a7660e81f519052a660fa8c1e95132a2454c81f518312a6663f8a89840607dc605430585ae0c12542c4291c390c16377830494fb2a1454489af14fa2eac50040238026008c0814a958f5e36643374a8b80862ccc7c1866c950f12d474e90c12335113e25a844e94f706cc5fc4a6f803a004405a4a6b801e3f32532c4ef09e238240f74a05838e2a024e6c1911387010c0be48c58bda3d4245ec0191e3517ce2f9909a8e6f231439b8e191ade22f239bc737118b30fc61e826504d2099c6238c391a56309a45fca6d14f2166453d48bd987e30e41388c2691571a1c25b90f2912f244c200890a8e6f060c8c38d1300221c020c1c04d20da13c40c144eb822e1e2a231c4b31c0511661658eb50cca199c22c8677098212ac08a8da508c6118439b8db50f4e372c2bb851304060e6c2754463822a118a44ac49d1f2a100477f488f873622aa43ac6e110e70b6c79648378ece412a33cc6791dde1a7241ac49f1bba3322407ccc71af91cd608c82c70e69201e36e8e908ff70bbc77a47f597a636a46b547bb82960432382ccf11a1d1c0613e90548d9317ec44746c78a2a00dc18d46c58bf61eea0dec511037a3312276c4ed16151a7e015907c8d17005479185f68d1307dc37e80888aa7127c8ab81268a8b045c25590a31d5114ce6508fdb1919143639484571ba90b8601e8d3681531c4c05442db85be019629986c700ca1a342a982e105b6045c25586890916132480b8b9919d6143414a810f0a8a1d94709863b0cae378440d87310f1e0352340cd2b0e0114ce2649017173214ca2cbc5970c7e1a7a2f3d0ef0bcd019603289308a671a0434585328ab3166457242db80ca0b6c346893e85b71a3442186e105b63d1400a455385be019443a88730aa61564340c6810992312c38285328ab31564345c6c9052115662a9806510ea21cc299455380ca15644de887510e61b1436386dd13a60a4434686890d16122c2648cd320da0a5467580190022043c6c1807d06ca141c1b185530c01156603288750d1a270c43982e10d121a2c899856713a619c4339863b0d8e1b7c4e8849d1bc2206c70084cf139a01ec148906d021d0f8e3fa866e85c3124c2ac82e107c5198e29185211c05156633188c50cc6019434088bd117e156436385328e0b124c23f866f0ce614ec407466387c61b143448681092611fc2648e15178e237c29d8663173a405c40743e380ca1a044ae40cf802201f2019c0e100661c148b84065819e0b1403286810d1a0bdc344868b0926122c23f84c9202e2e646758291052a1564286810f19a6360c0a380110a0e0f8c36286dd0ff62a7c1b183230ce24494293821d0c02255c1088a868ff7122c6758067201e01f21f1c6d121720f8a067cdf50dba1b1c36282f70d121a2c346848b0992156480b8b990a1a33ac5b98291052a043c6698d83003a0044283848f08fe403c280821d0fe23cfc0309111016e170c1e2406580ca033a3fac5210ce51e4e1338c36819f1e4c36386c9019d1e4e3c98c310fea327c13a8c8e8feb1a24345848b0992323c1388c5d02b614bc14a8b991b06141a3c9c6890d1a143233ace6d1ec60af2067c4c9202e2e6429940658d1a1a24162850d052e033c34082f70d16124c24584c91732156467586a1052a0a4408781471b06334c283801d0022154c3b286570a5e14846258eed0d8a403c032848f0cea122c23f807d1d1e0d8c6c7821d0c0202dc7e98211153a202c55047658ce2232413945598ab20a42286d06d052112ee1158c72819f033c17b8559097614322acc6890d1a13240b0906d1732465473d450d8a1a15643b286730d8e0a423b2c6890d0211fc3b28525201e453c8ce804d0cc629bc33780f30d8e30c23b2d00f04da19a429086890d02225c44a8ded0a65156614c85588e0334cc297913e8c8701348a7455985e2323a2a3c52b1f65033e2a382f309263b7c8078501002a051c06782970a1a156414a462f9cee0d222acccd300221a34344906d093e1a2c340848f08fe))) (q (q (ReplayFast.packedGroup 6 0x86318800b0036264444986a110ce008466487cf1b2a116c5d58bc3155d116e2528a230ef62852010c2f714822b3c5748abb022a008422d486785ee219c66487cd0f9e36541718b8d120a1b0c5e181390ba6293c060823921a5241650a89fd0f1e044c67382391415219e5208abb022a0b2c3c78d95171a1e447348a708d432644350886691272644710886705ee262466487cf1b2a1cbc47e486793123324360894a8f032a9411c8a788ef319cc148829502de06440cd8f7d19e91bfe80b8b9910c518c6005801b0c621ba436b8ef10ef219bc31d8781022e219433f82c910ce398c3c784550dfe1ca2433c2c90cfe23b4744824d16d22412432c93d12020b1c2424781925e253c47782cb09091de63748ebb098a0b8c5c68673052a066c67a8f7d17ba0be45db46318036129421882f70ef218c43c08cc90f9e36544328151128e043407580e51bfe2da442f48658f9e365476782ef10be045c5c7878f1279217e11f89068f1708fc52b4781929224dc4c681170f1e1ca45df878a8ef703cc6ff4631801619545ae82630ef2006c25282f70c6233243e78d950ef61e0480b8b9910be084c43188ef02a2224a431c2ef05220a5412a886183323c92109c0fd0425217e42f8ecf203d217e11e88ea8f0333243e78d950f9a341c25281150596447409c812d1bb23c74040823f020e0a7c06487210f011fc611f89f28ef718c466487cf1b2a0bdc39789011d9e08fc48b4631894a0bdc3bd878b15d225240a8898d08b618c408647d795d22a3422384758cfe11d23d1c23d15451e2e47d877b9d9e2eba3bcc00b08620bdc3508b7e8ecf08fc4fd46a181be2e343f8421382f20a2a005c00b0426263a257cad5160a19fc7678a4708eb3a24219c24d16d1084e005801b095e3c6423a894b042626420b8c2c902e1084e1648bcd0982045c252842704262fa447e421390c6217c0a141719b4a25ec3b388028017002c2578475003603c64c9894d10ca219c164867f028623fc744824d16d240b2005c6a1095e11d407882c9179a045c80b84c51732050c252823f047a0f5c5f288e902b237fc7b388ed16d2278c799817101d6027c126806900f61524109800b0f1623cc3d18467086e10cc19b835881e3405c2628b990286129421888ef022a0b2c6d2897b08c22f3431d863f047e08f41eb892f0ce2241c14f8159025615bc5b481910ef21dec4f1817101e210dc09d82570ed21cf46628d9b0fae07946294141828233e2109c2c9022e19dc3c28db50556084c6e543d78cee1ca439983d68f0f131480b8b9902851a8600d84af129e045c23a84c5094a218448088530da20b1c49e80eb01da08fc11e810f0d42245c49680691ece2da4799807b001609342a4896d08ce0af43c5846b066e1e1c21b87a506b121864358869028512be257898f095e17ba42eccdf212917be5c6902c8a43399414144af88ea006c29084ae84f30a6413c44af932219dc260885d10c212942138dc511fa04546d2846108b218ec4118d951b6a1e9c3388dcb06f20e6c2ca8975095e17ba290c4750a4238846e28b8d172e0b2c5e68905847e24125cbc23f11d127fe11f89fe8a4311d46e2801b1202388449e8641090a0b1411f82950322245a23ac01b0a420bdc21886fb0ce619bc23a863b172e262a290c2f708621bec339866f08ea18ec2908b978ff203ac0868b9702a1148617b84310df619cc33784750c7626346d28b9711f511d6290847497db3bcc74c4beb9536369253ac23f14e92fa6230876f90062efc22d80f101da204c3d3876f0736372a5f2c2c90cee12946d2897b0da21d9e74480ed0ecd1b061778b8e87af374440e83d70d812f3625286411b4e3d625e3ce5708792f1664982f919392eee625829097730b6c842476f8cf6045426184a5084e1e146da87a7057a0aac6f0869d010a45c40fe876e8b87170c81b464f8c9e38425dacca105f2325a5d9c2f305292ec66138c43086e311a00fc03f22f202da009c15f02b6004c00f8447016a3f4a1d6c3ad077212525bac21116a60852381c21120ee085200dc4d9003517be2528431025604b4075809f2256043a2b2c8fd090a24e2286cf7d1df9121608a8484803716dc00d44858f1e143438142f18bea00546f6401b8bde006c2b282f7090a054421882f08dbf251c0728df0890b121449c8ba71d66263a00dc5ef003611a425284d30f9e365417b823f201e1cbc474401b8bde121475982f5003611a425284d30f9e36d46ca87cd0f062dd408b878f0dbe24ea5bac92f174e253236fc2910c5f09342f345ef8bde2622178c2f116e917be8078bae80cb03cc3208cc280370bdc03282f50da63ca400d427981e6190413c456585ee12140a882f11bc51216179829104ae0a5480b8b9d0a0206640cd85651db6121432c8e128acb13242f7822b1bda37a40a38671091a159477e44858da6121424584c90ce21b7c3174baf847e24425d6c24d053209e20a0c48d02812ab65098aad10a30454252812b10a2226a2f3c1170bce19ec1564ba781e63eaa36fd1850ce101d633d8f6b022e429403a46a18e52365439987830f22207415e82fb0d423782368c2c7022a04ac66186750e52365468387911b660bec08286a1847e1d9a2dbc6df05e21b442fa8015052e1a8206bc0d101ae009a2b1c3911fe90bb6176801a80671e1401944e18b6e) (ReplayFast.packedGroup 6 0x10c46258e1f04fd030e009801b00ea002c252816b022a0b2c0b880d705563cdc3618cc916f21f343e7867d1a0e04e42aa8f1d020e04145e186e711462284337872b0c762a9c21c892506320c4c18b8aa90186336455542ab82d6035c37382cb03fa05ac06b86e705ee19bc31d8e7d1559035e25280d70f123cdc5e18ab082e301d4009817083fb2a6c242417188620bdc0b840d78596045406b84850f1e2f3431d8d950ce21e442b582fb053229ca06bc115098217e42528427157a229c4548da50cee25ec23084590c7618f431f8823104a3a5c3388d951b6a1e9c3d28ab70a9215ac095910d0aee02142358a4d086e035a0b5c2f7088e07f4373866f0c7639fc22381fd0dce19bc323863b0ce615843d7872b05ee0d6c1e59017098212942138a131442221451b816b01e6045c33f8a950faa29fc235824d087a0a4414987b90452086c3e283790b2507f6252845b19921f3c6ca81fd01e62e9c6ff8a2483fb33243e78db51b2a1f343c184c1094a109c5078a172026045c33f82ab1ece44340fe87c488b7284c510845b14850f2e25289fb13e627c408b867f059203cc6dc435b8ad62da4338863520da39ea0b8cb6d1c3d05ae2528a13146e03cc14c846b0eed004e00d84c100ea002c17b8e2102e222943798e81002609fc08a866f0ce618ec2a48da5129a19fc42880eb021e01a44bb835b12d5004e37987af0caa05ac5418bef002509fe4528e810de63c5433786730c76152447f84c1094a19dc6f3881b103a1f043ca827f0796045c16482fb037e23d41ad88f2879728744928a1e84ff27e449289f682e3388400d807500160bdc13f889f079605c42d3826308be227c4c5445f8596045426085f9094a109c6d2867712f618ec23081c1037e3a5c3b78da50f120b2c08a84a5115a22bc564845908d6208c41288291b2a1e9439c812b1e3a10dc22f835882e3006c252817114aa3cdc539417180361e2433b817114a10f2e00580751c42006c47f82f704fe0f2c252867702a2043407588fb1b2e37fc47743cb894a0bdc16282c91442289466487cf1b6a20440a8887882830ff4738401b80ea002c00d8141091e0f2c379866f0c7621944a743cb82820bdc261811508f61b9c395866f0c760f2c234856488f7179430382c7022a12945e18cc912ca2b0c3e687cf025a19ec3c1847b055607d453e46079606214c55f45e595b22b4c5d38ab2898705045138a19148a045c0798ba708d2226c525863b1cdd123e005889f091d004e75d84b10822187c6f9801500262d1a247c01b001601d42478993114a3a040a086f3120219bc31d86730a92253c42880eb021e01a408a84c30cf625e44b6835b894a109c18a892506b61ee43e187c50e660e5c096448f8036123c4c685a785ee33243e78d950e5d09fe2b58b6904fe39ea247c01b001601d40a084a50862109c5138a4b148a045c33d84bd19921f343e787c51b2a36d47368f6b1bc21a74075809f0c760e6c51e87051d2e44ba0a0c48f0d0e1b9c0a08ebb096219cc30f86b48283123c44f86e705ee19bc395863b028204541e584690dce19bc31d85659cfa226a1e5cabf174a2bc20a0ca45091e227c34386e71116223450c8a9501e6169c2f284b702821abc1c383ef0c760f2c2b28f7a8bcb03cc3738a3d1df2375c51c448f8862388422384898de60b8c5dd444788620bdc5bf414188d212942688cf31d6e1f3c31d83131b2a123a03ac00b00ea050444f86e709960bbc337872b05220a54689816f05d33bf406c8ccc8283227c0a042c3814625ca0a0c11f0d0e1b9c17b82e901be3fdc1618015152a34c427785a70bca07b4223817f224e02ec7e940758016050403a4279829631220a0c14b0c0d01d600d827900ea05042448cc90f9e36544a681170f1e24ea244c46921561f3c6da8d950f9a1e0c5d384bd094a109c35086771b9624bc08b82c91ece1f1415581fd83fa223a23dc1170f0a424c5ac4141931626344a482c9179a24da06bc39b067206fc1ac40d18996034406b8141004d01d603a827900161224664847b0d82253223dccc90fa21e943e78db508d2132c25284311bce18ec37f82ef08f6204433880fd171e250c4a08549021e0ff418a8e8a8913132c21886ff05de3b3c23d80fd021e010c03c8045129224444b9896705920c5463581b3193101d613c801b00ea264a23dc4cb1732405c37f82ef01fa0a4414a810f04ae066c03c813b007e11ea03ac00b0036132c5cc90170dfe0bbc07e8291052a043c12b819b007e01e4022847b131a12f423490ab0f9e36d46ca84a5129e01d44bc447b899639cc77e8b7308f612241e64705a23219ba13cc00b0036129421890171b9a0b9474182951776097c3ec870504f233243e78db50ef6373421882e5177633243e785551b2a11a42528431127603cc6d5843b024e18ec189809f1d2e19c488b90b48ef70b9414a8e99099643ec6e588110c7616543388561043a185c5b28ff71df909e64c58e83049a373449b86411bce20645c6877304f22442382cdcd131a1a864c98ba7127918c633b87bc8b7303cc3828126891f12dc2dc848f0d5d15963e1809f2055123e24790e30799116e1648bcc87d30de41f44021859219d2005c00b00423aec25886e9098a18c417b86d71de219bc31d845b0ef20b142b2445b8cde191c5cc901705c62e345488c4f173d)) (q (ReplayFast.packedGroup 6 0x10a4262805301d62e440878d2119f20d7c88a807d1446064415e40538c7612ac34a8889110e330c093812b1446027c0898b8d0d02014a010c25d095a10a42628d6b17a63c4c33880eb01fe29243318e7719fa0cc42b8819516d2288c126802084bb09741ab865311fd0d5e12e866f0dd223fa158c439065235620cacb99202e18e421c8d591d460654158829284bb340c26284ad08520d5c31d825d01d62e440878d2119f20d7c03e8b690322093414a82c507ae0c9625584ea84bb195c324863b202e13145cc919509561a5464d84ad19860d6c6f3881b0e62049c095809f02260f5c34087f100a710a41718291052a09740cd81990a0e33ec24a838f0716009c77e80ff1a420c9402943d7971a23ba1adca27171a27fa1abc4c5095a10a46b58bd30ce203ac3318e7719fa15c45c68b690322093414a82c50cea23ba0b2c4ab022a36944bd816521c90aae374911e82cb0b2c1eb41379ade043a085c10b026e1b9c88f83ca826f042c019800b08be035435c80eb01ae0d6c0b2813705560d8c1658ad708c22e343c042ab8d7203ac32981370ce2127c72983631b2a0b2c3e7823f09aa31b420082ab0ade2e3456542ab94da392c5344165896a194c338866301ae1ae477080eb08520d5c5248a150556288c2308a8714162e344fe829902ca2dbc67e853c86af194c33886b901ae3b8418980eb08ea0aac23d87f10a9215bc0c88a1d052a11b42018c6d058a1f343e787d11ba236543d28e5520520d5a23dc4b50ca619c43318ee1171a11ec2b8853f171511ee17b836b02a2044223ac6530ce2127c35c80eb08ea289c6ff8d950f9e27fc636856f147111d6230823d14190d6e22f80d501ae1ae407588fb08f62c0455d82cb06b60a645388b8d08ea2b3a23dc0d511f60bdc06b847b098608f43eb8baf0ca619bc35c82f701ae12d43388663202e3b84027830d0909130e06b84b50ca619c4331866f0d723b8402787a314ea405c18682f7090b3b5c2af85c514fe1ada23dc461171a407a230c4b50ca619c433190171dc20c3435c868f1156336c6d4855d0b810d6e08a8971219904de24f89651bfd042e019800b0216118423d8485093e0bdc0a8835b0a4204dc4c9810d0e5e0b2c0758d95098504de17b8789021a1cbc075872d1b2a1dcc3e790ab08ae11b409b896d058a3c3c74b8291122e18ec5d6435b88c20bdc0a888ed06b623a414c8c3e890b0bdc0a886dd189111ee23085f911f613644c6885510b224dc13a898a88c30bdc0a88540821700cc005856502160bdc0a8846105ee054423d80d5093e0bdc242872f1b2a25943e7894b10be31b4787894088f7035417b815111da12148078736821700cc17b81510216118637d8c488217002c019856508f6042c17b815110b6262c42b89890956043407586d108c22522085c2f702a228fc08686df02151596005845e8a832a3c06a452389561b42269c6dd0d96134c4034521927a1e2449d44d38982178a261c1370f9e377a260c6570ac219aa247c015098e2e621adc2f7171a0d6a194c0ff065112165ce901708c111ee520900f0ecd1186173909b05220a5412f84c9085217d46f782f1220e3bf222cc1c7045d10f6178909a86c7394c09b8d9508ae1b6213ac4ab022a25ec6d2845904ea332a085cafb05ee1bec5f58afc80671e1c01940d1829612b408585d1087a10a426585e1202e04340888d0301f603441b18efd00c2458c149445b81e2263a21ec1010f750cde2568ebd08221bcc71885570692340a019c00b066e00ca17ad01705e90dc607d80ff05eb0bbc4308294806710f417a800b08b6117c24f80d50d760dc40ab803312763b3c88d437185ee24bc1778ecf052a0a444838299192e1bec1b886691a2632440089055036e315a1b8c429099619c474b86170c460dc477e445f9936035222dc43d00160bd406a8c9b05de3b3c22d42e985d2344a22dc949126e244416484478532323a21ec00b06cb035418cd0171fee0054172829104ba0a5421484cb1d32047c7fb87fb06323bf41a1c079021d0bd600582f5066f035477086530852132c2338f0b0ce239dc291835d1d9e15c217ac33707960bd41b28c9b093e264c4a7893d0cf6045c21e8979068642ec3e7892d1b6a2e0c6f0443d85ee264c4a7893d096610f431d8b391c1a19c448b8737233a042414c8c57036a2fda21eccc3209603ac2368f1086cb0f2c4c682f599360b6c21484cb08ce2e7428082f50da60a5c6f78bb30ce2019c1158efd06ca1ff407f810e8797002c06a43378016035421e8447093e0f2c21484cb06863a643e6846701821ec419b8eaf1fee25fa223c3cb0852047c265897910d221ac1728e83052a097c6c18438887b0f2c4c644398852175c2598cfb1b210f2e70782f705da08ac5d9434389a6135423683f312da413c4bf431981f603fc77943178a82119a17dce3b068633ea15ec2c91e7a1e0c86d82bc85570b2424f867f1b2e37fa019c677093e0b245c28d97225a00cc411427f8cc619c20fec429217a34a20b8c55d0ce105ae1f38014827336146e08d40820f05740af822e81af194c6fb40c381d618ec70640759a8215c200dc5850b91004e29082848017002c03a801b0026030c37980d7059607f408380d70de619bc31d8da51275035e06b81079d761bcc339861f0962405c2088015152a1a1435a40d78de6) (ReplayFast.packedGroup 6 0x25cc33b8f8a85570194181807901a204c449b898b02cb05941a2894882cb04541b080d50bae0ca433b84ab10b6215c1678053052a05944c4869b10361cc40958b8d033203ac0138d8522f2043a0b2c2cf0522097c42d88570dea1ebc03b4131829223ea089cc1f02ca30da068c45f00f301e4378813080f30c0c03281f100f2034437483a91d761ba40058413055624c408a800b01aa254454d8ba481a30344089427f98ca0994644414b84e2324a089c1f100160f8c20640d1822a002c068893104fe2572068c8a5001625744ad86770d36204c0898bbf127d01e61818065001601e46dd814b11e101e606881f100161e1c5088a33145a12ac33b8f590c82116c079845508d6204c40d8a291ba21f0435e843f0ba60c4c1f18a310baa28ac84683dd19c63c1403c89c31d7e11ee2e68c08881b02ec1bd85cd183210342cd859d15c11036575859f15bd0f8e0f888a50de60ea605d837b183d034600580d111e10dee00580a312a50c0e032898d06f624f40a78bcf0dee1bc40f883030b9a07c44c9919912f202ec2cf8c2086070c0c1f78daf01aa2f3c73a8993233225e44b686410b3e0ea20b2ca6f1f1901960b2892707c60594032840d131a0b5c148824d07d62522206c3e302ca0194167898d0ee22e340f08fbb126e04544c5836101aa12ac206881b0e6204ac09680eb013e043c6909110868b0b341a2440d895619dc6f3869d0c7616548ad8e0287c7059422f4307822a0c1a1a2c803177e1034409826f1bcd05960328165170e1a5404a84b1098a002c1bd86e9202e19bc5cc82ab0c8e0d144988115001624fc18380d4868b2e7c5eb8e790b810c1e5df84fa82cb01940b281318dee04c416b8bba82cb002c498800b06f6257408a800b0956059445286f31bae19bc31d83611bce204c40d8bbf0e6204ac075810f1d6212245624165822a059413fc36101a90596005847b07c6340c2568429202e13145cc800b12a6256c1838955209e409c1a2827f0cae192467d8507171a0e2c0b2849501fe356213fc4ad04fe1fd223dc00b02260f8e1f1893e822713145cc901705c6044a1f1cbbf1e790dee005895e86c3190470d878e83d333ec0f441d7813e075a183c3f506f50196032847b090a0c1c3758bd717b605144418a13110a4484339866f07c6119c73c8a3f0c8e29fc07985c11f4e30dc65e8a3b0ea232a418a839d146e0d84658448580ca117c23dc6950016131404a84b10dd23aec37886d7142221fc51a887d055628b425280f308f6286c33f8dff0cde1ca431d8dd11cc6115423586bf14520b1440f877888f71a1c5cf86b317ae16bc169ce791b3101960058065123a0b4c183c14514110b4e032892b0016247437b813109be053c24084dd116e28045068631140d019618382d300ca11d60a288fa80cb002c5738ab5117228bc45d8ac708ea0194571447585de0a540cd82911d9e0dc408787650c76195c3248d130a8a141c008809f03ca4442169c30711f60c1c169845f80162562183c475060e1e1c22f447585c611d437b830088eb002c6e288f088bf002c478445b8c82379a183c14f060e1622089cd0308521314148829504be360c0338112882f303c0ff8c568673012c1e2411b8c9e17cc25b85bf19b641ec19c865e81f303e412a811a87db08ac03c87fc87af2e6c0468f5f03990f2e08e8218871f383468d438d8cee1a6a1afc6ed0822465a1aecb73078907a60f482c08677012c19d435b8a7217721abc3e5071903466e280d086731a4485643378a161b220d8c1b12291060e13d8182837b00bc0de433187461b1a192c0311a950c2e37088de857b144467b42af809641e2083c1071aad0a06185833884eb42fc43d425d89ea463a0cac5111ff1042e6aa86b081e314d436240e981221a5a03bccfb0bd242ba030c3d51d99014e07d80e880670e246c28321082a03ec03b4021861e0c441f6400b8016042c2628021114a1bcc06a8429095a20846c38e31082200cc69886730a1a0a4c1408d030f5e0cdc14a8061117a003400b8d13016e0abc53d8b5480671bcc77b86f31c9a105c336402182160f2c80b84c5173203c48ca86490ca618ec0198021022a014c0ca8da508b6326c5608d03098a2e6480b82e3171a0a541488a770336066412682990226059457c80eb09521dd20cad017098a2e648ca899080a70f2c078810b0066014c3298021202e13145cc863b1b4a17bc8ca845a82cb12b40ca40538066042c1e59017098a2e64078919500a6194c4c94053a02e13145cc91950c9218ec6818021022a12b4214805304ba09d40758b91021e348467c816484eb330c3c5425d8c762da40c8824d052a0b14192894e80a7340c2628b99202e12b41718b8d052a066c0cc811300a603ac0cacb91021e34840b2c35f00f9044e26282b081e3042c1e58f13098a19c4256866317a6340c1ae84291cee15c46b580ff066206540198b69049a326c33786e901d600840c88295058a03c4257867515ae22c44598275155d03c60858671079612b43318bd31a060d7421484c51cee15c40c88295058a3c4c6b580ff066206540198b69049a326c33786e901d60084089840d01e2059449741139326148c4a7405389561a540958733103a1a6411f88be8043097401082ab148d008612e8c9b1112221c01086490cae4654524863b1bce206c3988d03095a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c641cc45218056357c8438f6c87331c3c58780a4854b321404182a5184a137c65f86030a6a11943aa87e70a990a96287808309b60e6424d803717aa2f646af87170e261d2c68a87690b620c740ee84651ede31cc7a3857d197e1f3411487c5054a32821c5cc1f196213740f88a9916663fbc65b862b071608940408c2489bb0e7c01b84dd015e13942878713196e1da48bb850d91863212257c34b095d13ee65f840d190913ae15e81b70e861d1438c87cb1abe13867bf8c25197e137e30a8fa089bb00dc1cf8f27015d136e01b8987063513660e187e70e1a3dfc0378f6d197e130e02c84bb89763092257c03704060e8c1988d17015d12ae60f803718d23f8c0da815316321d0c0028b24894f089465f4471810216c402d8e32826f00dc09b84710e2e1c4c68a8769094e32dc287834d0635129e3089177197e125e642808308c912266348153090b06cc64b447d810600dc238838b0e2632dc3b4841f08eb119465f446b983e00dc08e84cd18d23f8c23587430e3211c42128cb088e304dc057446b82a60af40d081a3196e31cc28f8e2888bf32f428a8203006e0474266841d087e30946af871b0fee1d5c2f68cbe887f010c02e8fc3039601f220fc53b0396388a208cc1f005631a47f181b50a3a11c405743ff859632821fac1c3102e321401583530a1e3dfc59b87eb18e61c3c8a68393843a3092197c32f080240ba1c5c34d073e143c80a436183e206f2197c9750806258218ac1b518d10c0e0df8c9683b332c465e862d073a076213cc5291dc5079e1aa834f196e07668398ca8826f0e841cf8cbd1f6e32a2098c5cb0b0e2c3208ec8e102620c5408e80bb183e236c4688a991fc6080c0218cbd226a3fbc2c3852b0b9e207c2d98e2d11b211ac654411d862a04c415081f111b604742fc81371c6210642568cb109c2076460f8ff5007e0ffc612885d1a7e321446e8ca91ede0f541ce8769197e32f43ae8611041a0e2c12241d988b60e7c65e9089195104de08e85f903e20c5409882a1026e307c7fa803f003e309405b81a103ce1bf4642413791b60c5409881d904f1047646d81f1062a04c415088e306c2047420f8c85026e307c7fa820d184a31a47b787550e7e0cbc1b4836d19520e4c65b4137883e0c5409888db013e083c0ec8821232e0c0a08ec8e311b607c409882a1026e32c40f08c8503b2307c7fa803f003e0834612811d034231a47b78ca91ace054a0ecc1e1013e07641078037200e32a21c9c1b702a50c5618a80bb183e236c4688a991fc6080c65e852b1fde161c2e7881f11b209e468d8392862b300c098845f183e0c541fa8e31083232c446d843f07ff079c10580b7197a012c1ff43f59806117c60f8315069607c409882a111b6238c0f08c8506c2083463481b5005e0fd46128fc71952054c58c873b000a1da46ae43f59eda2cf47b74361997a166447284b1173d0cbe65884db07ea11f47dd88dd067a3de218ac1f102620a8418a85f9065e309402b8a9303c2239c6428f6f010e1d643b487210eba031c12382cb1bf50cbe18a832f082204c404680b7001a371406d431583e204c4150836107a2236c46c81e1190a11d4612808d1f8e02dc6548047062a316406a447580ae3dbc043916c865f20841978ca911b62364235c31501a9117e6018131005607660f882a103c2321404181d91a3a02921f1c09f197a08641d183e288b70e841d18cb106d232a221fc2e31f75107e0f0813084f3208413c8cb088270e8446d440d844a30921ffc39d19510f8e68d8ca887bb30943f68c7287531f7c6014345997e31cc2ba8ecc84f30e841cf8344826304c413c88e08727187c149435fa00231ca149d15d196d04de1ff88d8826304c446683a917ae2f6c33786731cf2119c2b4835f06923bf467c813705250d7e339866f0ad218ec5ea835f082217b44108cb11d7a18a478b84970b2a32a446d88d511ca0e4c3df43a982623c844e889df0ce634c42b48c97134e276c14c89bf1b0e0cb44f3438b996e06dc634413182622f5c5ed83a90962465c80b8b991c8e19bc33986470ca239dc7be85710ace29fc1b08b69071635fc24a43a9875204c44ef89d11c8e19bc4df8653192e0a644f389a71e060cb44ed43a987ba0ea409886f1138a2e844f643dd82621bc44cc43a98db604c6790813111990b0e1618ae686073bac654803707460c0c65e432d862a0cb4654413182620ea44e983dd138d0ea609883a9139227541eec2c71be90ea609883dd139e0ea46fa413191c6239c46d88e5026223521eec599172a32f21d4c2c712850d86682841f19610d1665e909919510c4e253910c80f301e457f908f15ed0c1e4f5909f13bd0c0e2e681f11fde14ac6428ff3010632fc05282d39a3a1192161c55915b901e603c8aa10b322a5a155c4f109fe17220b2c58f0d2504c67ca8bbf102504be2558d8c82270e1c04d91891745034660381ff187101e62cd859f15e901966288cf4804701e449b812f01a20aac03c830300ca448406a8023060e2522011c1f12242035407986eb17b62f5c0898c370586008c42d84b7173e385c2d682d2825f01e4181806502620594155898b022a19dc4b98e6b021a206c0758731025d059603c898b01a201e418180650556059449b42ab81a201e423a413181a201e418180650262045415582c3168a04b4399881d1316) (q (ReplayFast.packedGroup 6 0x109401d813101160cf460f8209190a020c0f89007195200dc30a8cbf08ca1d6438c83dc8173022c098803b22ee2ccc7f88c8503e208346548c1f017232c41c5834b026e11f205cc03b011604c4599820d183e3fc4654803706da0e8a045c131007631a405c8cb10116307c7f1803503ce32a47f88fb7196e0d2c30682bd036e402c3a18745197e1c643e58d5f201a12ea0f3cc69006a0e7c05781978e2e1cfc244408b817232c4634813100763fd4612808b196e144430681b7032e0d2c05d81f10416321404382450ec21d743f387690a3615420cbccb1196e1834098803b023a3edc654834d13ae27747a983f0811704c405c8cb118d200ec08e808b017502e663481310076047426680b9183e3f8c01a819706960db465b851109d5065e634811d026200ec05c8c1f006a3f8c2668fb71952122423587430e7a17e430f86150e321d7c65b8cbf1abe06dc612857d190a08845da82428263300c01d811d02620d6c60f81971962104c20f8cb706ee070c306830d1dd636dc1ba833f03ce0e741be85871531079e209834b03e20e640f3441f980604c41ad8c1f032e32c4209811d11b61004471856d0606233a209cd1b19520e7c1a789d6863b1d4461b4197980604c41ad8c1f0056104c18e8cb703860d2c01d852b105a233c20f88d10aba2a6465f858707ea32a477581970739107e015803b023a13340f8820907ba14846428713184a020c3b484df08e90c761a583ef183e00ec2ca811d0a92187c1b38fef1952321454c8083014a1c5c3898d150ed2230c23284e5063a3d1c3e988010c1e238a209cc0306b6307c015803b026214ac68d8ca9074632dc8ae850f09b21c5c1ee855d197e0fd630183f487bb07c410480a5010632121d1cc1f00760474266861f1fde106c6428a9901060294389876908ca32fc40483e10342071c1ee439d8a56056c32685ce86fb26d41f989b686b704c401d833d841a02ea13cc9a107e6268a0f3c763048904c66018c69036a00ec08e84cd0262307c7f188d111b6233c0f3834b095632a413c8cb1073210043a188e3057a15b465b427986960d9c13c41e7823a236c24d803b0b2a133446c83fd08da32c426884250f9e187c2dd87ad1b6a32dc47283531b5904c66348c030076047405d81f103ce0d2c0988cb111b60fcc20088dd11c60cf42708b30826331a4266813104f332dc1be81bc83cf300c01d811d04f232c40f388d884f3300c266813104f232da05bc3a319520d9c68d40938c32107a01dc03b183e32f404984131961024e0498c030076307c65e811d099a02dc10c9007195212bc22f8424816f00ec60f8cbd04062342049c03b183e32f4101802b0826236c4688cb107460f8c10a8ca906960d9c65b86090a16070c59b88e318e6087c312403b80763fd401f8cbd023a133405d80b70122024c108839d06b632c430588db11c60fcc75c88dc807732f4601803b1cba32146458049023a133405b807f011a309402b808911b61d643b487210eba032406383d107e604cc65884210bf2091c17b8b6a8077300c65e8c69040206d442787450f961d0c387879f005e047426680bb0422024405b804b19520c94658803b197e162465b860922ba40347b684ba8b1318647ec8425184a0d2c7b6403b980608040da884f0e7a1d7c01d4393872631ca2bfc60d163d15de6428b0d2075022e1058c8503e23fc46548577197e1844242832f06963fc46548b4f0802022a2bbc605090a022e0458f76874f3ddc39d8d350ed232d43a98c73184a072425040b998d200fc2ca809f099a0fbc2bb8cb7036e15fc75080b9190a2c3403f857d197e185477284250b9a3f941a583a68aff13342bb8cb7036e0fbc2ca809f03e2082c642857d197e18547d08425184a0d2c1b48087074f32a47bb8d61169e1cec24c8f470ed21f3c0ee87ad0afe0e9a2bec577196e14440db857d06960da47bf8ca90fca1cf47bb457d8aee32dc30181b7083a3edc1e88ca9199e42a47bb45778c3e3e422b3cc03195245742a0455d8c2a3b922a0c0310a1e3db47d18f7e89c30d2c0da802f0bf218442b68cbf1206082c6429005048a0014812437d8a2206d401787430e8a1c3c3e58f6d09c109e66348511180606d401784250c2a32fc13c8ca922ba3dfc3f187e50fd634d439e870f02a63db45868541184904c6634851f0c3e0df40f8813086fb0abc654851d099a187c212834b07de06d40178595013e40446b08b4f0e761d0c24c8f471a6a1da438787cf1eda1eb461283a709be0df465f8465218614f4642435b834200fc84e8c8506b632dc21fc1c1192d0d6e2bc836d0aca109420e84a100be17e430c83d1184a31cc65f808923260d6a1ceccbd099a0d14658860b007e42746428c8b0af210fc1a5839d196e18b42858559112e0714639439d996232f47f881cb19520e74485443f899a0d14658832f0c5a07640e5890a868b00fc65e90071952145484e8c8519160d141a5836d0aba32dc6128609011234243aa876918e61f9c3ae8f7f048632fc1148bb4868b32f4212841d07a210fc61290a10bf2072c2b2861900be0d122b2c03f1181157e1ce8b4e8abb32f465b850b0c12012404680b9040e32142bc855918e608ac65f86251efe14d421087e307a240ca2acc5370aa21f2c8b3454da186435c1ad4541a18614f610e8c728a4717ec5f343998056) (ReplayFast.packedGroup 6 0x3212098c0350402145c01d83910346232c39d87430e8a1da438c87f70f5204c20d8c00718d208040e48485120504c66af917509f5025665e8c690402145c003803b07220ed4654803d011632dc30481b711961d143fb87cb1dcd022e634803d197a080428b802d18e6068c465873b0e8a34d43b487f722ea32fc0458c8511320014822408b844a2f7c612402d80be07242b2400780760e44601808b000e00b404a8cb100a2307c54c8131196e070c1aa81b1184a087434f8c72836300ac040914d210e029a098cc030076022c003802d03e202546588051183e00ac54c8391026231cc02c81ab036232fc1128c250102029c4268716836306ac01d8051183e00ac1c8860521861d2469a87150eba029c124808103ce3092098c5870a56056c29f81c7036228148b58d1107ca41ac10d850704b62e8c71b83c680a30e441e08981195206841a78051196e183405ccf8919a102560f8852b02b600ec1c883b3077632a460f8a990062161c04a8cbf0c2a089461280570102029c38b87131a2a1c746688cb70a7603241e882230d15025601d83bb183e0ecc6548031076e0fd465b861f012a2ca463940958b0e381429581c7140a45ac72f906a805b001c0458c0300760e440168cb10172307c01580af0e2e1c4c3a5870d0ed204c404a8cb703860d548a585210985025601d808b000e300c01680b9183e00ac1c880af0e2e1d2c38987690262025464288c309d206c463980590356063a0d8c6110a761604295815b0456071c404818999d20556114868a812b001c01d808b180600b405c8c1f00560e4465880af0e2e1d2c38987690262184438e8209044a260c612821f0d2a015c0408c73012a06ac493852107ee0322098cc1f180632fc8618c73092e32fc6588209043a309487a83d5124502e6601802d196200ec1c883c1041a2604654834f00a20ddc4d94051806206840e38c7300b201bc384870b1a6a1e6c18d84e3031d00b601d839107660eec6548c1f006202bc38b87130e9634543b48cd1196e00b463980590356430c65f8131190a230c274818e805b0eec60f83b31952056c1c8853f038e3eb41a584070636005427285191186330464285871bd23faa003c08b180600ec1c88cbd0172307c0158203015e1c5c389871b0ed61d2c38687690fee1ea46428155079214c40288007183e080c015803b072202bc38d87f70e261c5c3a587690f5232140aa8cb10c163ff410f8c730356411c2064007996232f465f862922e6430c19b84e70a2631cc65b8cc10a7e071c69590550e0215c464b8c3704c632341a581bf000e00b20aac3910406047465f8131844a309402b821f18e606ac0c4411da2ea430c19b85150a2631cc65b8ca91982071c028836720aa196c77d40b9997a022c60180b903e2322c0488155196204742c6821f03de088c6398131196e1f7c81081b0823b300c0aa8cb10c1600ec1c88cbf0aea047468881a1061232dc28583550a461f8c3f58d350f6e430c2fe8392861306840e38c732186153469a83d50eba309412481e784422ed20aac091180600ec1c883b51952047465f858d043e07bc1118c731c4e32dc098c5251cb63cd208ecca90a2a300c01d8391023a32dc0e1915d19a2439c291411d8aea17fc0188515061200ec1c8852516823cd40e3826318e6055486185390e921d3c3f087db0e461e6c3c685a106360c7c2ed86950c7a0d4421884a319822f1c8929161191902e665e811d1962182c05c89b90c5218b40458b41034204dc0988c850d1208b461240b9980604746588cbd0c16022c10388e3190a18a405c8c2500ae022404386890eb21da40d587210eba17ac63980c7048e239c11483fe817308b405c411d997a022c601803b07220ed46548515023a079c65b86090386457486a8cd083cf32f40588cbf168206840e38c7300b204c46428137045a30943228088826f2ed4180891c826302442c681ef04463cac5da891c823b00ec1da8ca90a2a022c6018391040e32142bc811d196e18243ce8cd0823b022c1038c850076300c0588cbf076a32a401883030116300c46781c718e6016405c822d184a1fb482c40b9976a0c0446b40b1876a32a401885150092056c1c891750fde1fcc69a87691a2a430c18d8cd118e60d2c65b853f038e14945a98b410ae202c4103840b190a00540448c250f2e018c113802704aa14ca045cc0300760e44634802f036a022c05c8c1f1fc6104465480af07661c5c389871919621cfc3a587690ec6404427184e516ae32fc2868225043e30948238c72817331a40da802f07220eec1e08cb1195214741a78b4f06362c343d087111eda01bc61280590a79022e01d8391197a31a428b8201180600bc0da88cb0e8a1fdc8ba8cbf0e761da469a80b9184a015c044808b190902e66348201180606d401788cb0e7634d41158f9b18e5022e10f818918e500ee08e80b9196e00ec658860d11b6238c1f9862b0bda237201dc0b9196e04c40458043007614ac8038ca90a1e04dc1a581e70aba060465f81a1038a180c29a855118e61f8c152cd351aa5079e09b834b0262022c8038ca900760cf460f80b9196e143c1f7811d099a07c410482a4826f00ec045852b026e157465f8131008606040e28c73017232dc30181a1067a307c08e84cd083a0f4440b8471190a309489c8221176a235a09bc11d099a))) (q (q (ReplayFast.packedGroup 6 0x2c4d442b595ca002c4f442658a4a34f212cc259194a0d545fd4259869a0d3c5ff4237846e31541338c28846f09941388c2c840b14dc288854f1f5e40220e4c69320c241bc31b82871e6902be5a0817d0302196433640ab8156000c057419797a22ef421b8b4c83131da465a41379a4e430a056c0ad17fe06fc64840ad838607045fb40a7840232ca000c0a70fde1fcc69a873f02a6232c63780012079029e28b9174812b0d4c2a0403d9c4e32a201dc0570191001e01d8391000e02540538cb1007a02b4021852b026e32dc306819703e206040d081c518e6062465483c11532089461285b11a6a1d7412482231769062629b860d0a1e0d340c44197814e32c409b8cb70c1a02b401e8095000e00ec1c88197183e0724642808301561c643b1843f048907262958043041208940c08c25038a0d7a0cbc60d07220f044c08ca903420714287834d18e6065629b81898aa21f8c3f28d350f36063c000831a826f02b401e80a7196202540038b33039607c41068809183e0d2c1b584dd195102b601e80a71962025401d8c69015a32dc30681371fc62c3410f8225078231cc6128ca9069a065209bcc69015a32dc0db80a71962025401d8391040902b66348095007a1604053803b17ae2f6c28f853b0c2202b40f88fe3161a321c11283b1078635cc0af82b50d0e1a2c35983e7061e3662056c03b000e025401e813718e6068c1c880ad190a062460f8035015e1c5c389873f0ed233142728fec831304dc63981a3078232a40a9873b0e7a1fb43af8c25045a2ed412041378c2214ec28f858102ba0724404822b031102b601e809500760e440568c1f006a02bc38b873f0e960894612821f18e6068c41940ad97ae2f6c1d883c31ae6082c15a8136807b029c6588095000e00ec65f83e50c0a02b40f8803d008614ac59981810c5606840e28c73032e321454c857b06a1065e2958043030207146398b33196e416c0ad8983032e307c11b8c2507aa11c211bc05d012e009c835812104b21a1c11082be832f40746b9403d83e232fc1c88bd717b631a47f18b0d078232a401e851d032e32dc0db834d0636439c7bf419787860ec46b982b5032e2e6c11b41978a3e057c02f821d032d02b60538cb1197e181404a800700760e44056837d196e0e2c642857b05a60f044c08ca9034207141a6850f0ab231ca1c5c0a7197e02b41be862b012a32c4302820913710df604a800700760e448bb8b33190a0834169c57b183e230c041837d0eb102b60538cb1012a00ec1c88c69015a32dc0db8205840a307c1e08e3d195102b663480a7196232fc30280ad184a0b4c8bd8c7285a7029c6588c69015a309404a851f197e181416984850aed0b4e003805f02ba32fc61280a719620f5430283e5012a00ec1c8821b1942065c60f808101561c4c38c871d0f921d8c06585df0596091a0cbc03f1ae635643e340ad814e32c465f8605012a001c01d8391015a31cc0d182d3183e0f040cb8ca9190a2d3c1a583a685a700d42ad80ae832f082c1108136815b32fc003803b07222f5c5ed821d190a02b460f803505a502b60e48e870941029e04a800700760e441d983bb1952307c01b8197008614ac05681f115322ccc0c08cb7038a31cc1c58cbf044a309404080a70b610e2e0038197012a14ac02180ad03e206040e28c73034200ec1dd8c1f076632a401b8391071630940409049014f425c053438b800e065c04a852b008602b40f8818120b600ec1dd8a99012e422c83540ad812a065c003803b0776307c1d98ca9006e0e441c58cbf012632dc2878393190a020c05684db0e2e1c4c1a5874b0ed20774274839918e606b439343998086017c0e2807c8727001c0cb838b197e024c65b80950a56010c01d83bb183e0ecc6548037041208940c08c25038a357c2848c72871702540cb852b000e010c01d83bb183e0ecc6548037076e0eac1c88bd717b60b4c642858722ee082465b81810c06068409b82b503de01fc80142d381060b4c0564197812a00ec1dd83b319523f8c0cb838b197e025401d83bb1fc6307c1d98ca9006e0e446af80ad184a020c1ad438b812a00ec1dd8fe318d2307c1d98ca9006e0e44244873b0e8634d438c8d5f015a30940028083190a087463981a320790df638c80aa86b70894642435180c22e6c6124095812a19ca078ccbd196e0e4407883510a1618241c8835b18e606b429b8131190a0dd61038223026d0d6e0218bd717b60a9602f81c51c7201f2078ccbd196e32fc0788c7306a206b419b82a50fdd03c60218cbd00be071403e834b01e20d460f88b81191503c621f80f0867f1924337433d80ba01f204ac007012a072c0218bd717b60c24639831f000e02540e588ce81270db4049431f8352325a184c05f1d0e01f2102c0351ad20af2098c5791ed2459a04accbd012a32c4305803b18d2080428b8391026231cc0d181b1197e079c6128225190a15e42d287ef0fe61da439f88990006232a0f3c60b16c2091469d8ffc8363068c100851722e61fbc3f98d350e7e40f400088ca826332f404a8cb10c1631a4100851700760e44098822b043e309464285791a160222098ccbd012a32c43058c69040218a4098821d042226e2098ccbf196200ec61290f507aa279204accbd18d200ec1c88095183e08640988c73036232dc30481b7040a15d42bc8cbf043e) (ReplayFast.packedGroup 6 0xad60d0800103ce091c1dd82b4861f00042c38fef0b960d846344247800e002c0008c85010e032438e875d04822a641238b0c85c3032415ac3d10835063e6a7818e83570d2c0d58007001600041b3825919521c24385870f006234d43cd8763208e090427181f106360e446ba4051800207c41128ee5161a014454c4071884a0d2c1b38ca9006201c201ec391076600f2133c60505a509661a583671eda00c465442478776091a0f3c0070016321454c81e683f309640fc41558a8605742fa8154821714ac7b9810b0a0d09960058908849717d4116868a848f17647b941fb98f230ac21b8c828217197c08541f999562ff41a98ca282d70c3c188816a839f2dc40ff8b2c823b30146098437183902de6028267181902c6323810a811307e4603406d9b323b1a000c001032201b4000821b000201b40448301043e02dc1038c1f03e2001c0058cbd197e17fc0588a63048e1d843af8d150fb6047465b81c3066e300c1c8845b07c504765ed8bd70a7e14942b8834b066233f465440b7952202c665e8cbf0bfe001c00586250c520df448e8207183e091c3b0875f0e961f6c0458c03023a0e4405b408981120644000408998d232f4100806d0002087c65f85ff0126240c10c809f011229c4003849f0402240c28b821f197e15d42ff800b17aa2f6412185a303c21d843af8a530e7e1f6c08b867b1ed615142c891750e520e542a94089997a145c100821f197e17fc003800b0111024e2428c688113189431482af05c232a2036ccbd0002321405885f9039e182c30485ff196232dc65f8093038e09941158c0306960d9c61280571952022401887550e1a01b20e7c0b1190a001c0058cbd000231a40fd82110bfe247465f8229060106c63b0873f1f6102c679080b0815f012405740b1800206446428007001632f40008c8b016208ac61280890ed21d7412340b18362001c0058c8b123a08546428c97000e002c5ed8bd7000202c453181c1037e32dc601853f0a4a3a1c2b840b1997e012465e80010c4a18a40168c03037e02c43448fc5184906c6003800b190a32f463481fb0422247205cc391017104c601b913a81e300c40158c12816b14940e385aa8117071c1b680432061005e0a88c44801b003400b80b48003022c639800101e206c465e8c1f0262080c003800b0342016c6928240836331cc0d881d9039d06c60488cbd034206c42ff860b197e32c42c6824b06ea0abc654800700160d14634424b83e2462418041b1863e04c689c8c2481e3001c0058cbd011606846428c8b0af203c460f80830ed903c66458c85000e002c6398cbd011606840788cb70a6e142c304824b072604c46018563184903c6078821118e6322c0008007001632f404581a10396300c18081b1064a30941168cbe81e3022c07883d7184903c60d081b0800331cc65e808b0342000465b85370c1203c460f8203000e002c58440f1800232dc65e8609000e002c639808b03420d7c1b980f10c5a32c415a838b040e2e6c58f8c24871732f4304850b0a6e3214645857902620ff42ac43738002073c045435f800232dc65e86090a1631cc04581a1180601647e0424b997a1824003800b19160d7a000c007001632f404581a10ade00042ff8cbf0496307c101891d043208540e582251806309401582410ebe1c5489d839107c5092e65e80010c1632c42ff8cbf011615bc2b581a106e607640d88f5b184906c6003800b197a32146458579203100060458007001631cc65e81a10002307c101891d0432072c60180590056092c3b0870d00d5000663981a10002072c60181d900b2001c00581b086e70abc6548007001632f404581a118d208041a2cd7102a506c66458d250485000665e8c73063e3094003800b034231a4100891d04220d146018ff50722089465f800103620abc65843458402001c0058325094d0c7e003800b0342016c692824885a7350c86141e78fda35320ecc091040e3d7a05cc353017104de471800b12b5022e63981d9011632dc0d68cbd0c12244a045cc7303b232f4003831f026e300c04581e70c1617fc6588093197d079e0058f2114c5022e09b8c03197a0df40ec831f120631a410c81e719620db4157801f19520e4404541e786fa182c53881e706960dac2af8ca883cf182c53384a107fa079c612413783b2001c18f8cbd06fa002c1a2813719620c9465f826506960d9c6548373183e0b4c7fd833086e704dc658800b06fa0c7c1928cbf04ca0d9c65480310a2a0d2c02c8903040e32142bc9019184a0f8421083910636410c3cc4137863e0df4005860b026e092c65f876104ca1c341a58072868b32f41be8007063e002c6348d71109d0c962ff813683b332f42fc81d9196e18b431285370a1606b464a854f184a1f8c69a876907520e6411280f1190a1ea460f41d9997a001c005856906fa0c7c481832518060e2c30c8cb103b2307c10a83a103ce10320ecccb1197a128461281e707220762192c569063e0df42fc8137197e1864658824b0ec21d7c39f874b1a2a1f6c427832518d232a468d83911ffa0dca078c0f106890e660d68cbd000e002c6348201120608441128c250727349c2d8438b997a0df448185f9000e002c3148cbf06da462c612833d0942010c10c437d83e2080c1008c1f168231a21afcd270fbd0d460f880b485a701648a542bf94c6)) (q (ReplayFast.packedGroup 6 0x3540008025132624044c88ced1992077c31d87cd0f9e0a1c3c18d951b6a18ba012c0d508d200045d5867f19921f343e787831b2a36d447f88fd0482009447540df9fd2183a029c469084e00040cf8677144604547e44025893e075c1334001804a0514005816f0002280c4af402581be03b40008145001605bc25a90b1004a014c4248bec81db00047fb800102de1a1c08f81450996127c00580df150a0de44a889550f661f343d883d91d31037e0008ff702de000434380ed028a002c06a8955126203cc06f8e99123a030466487f907b61f3c31d895b1b2a1b9c09386af06f505be076814500160004498895d174e0d92000c001028a03c2076c00b028a00046e6893e80d303b48644033882a12cc1908d41006619241ae406589962e640e8400180d203540a2800b1092212c0328001022e132c24f8c9b09a60cc48278e9712be25744aa863b061619fc82581391026114425f895280d311a400080650ad2051400586710e5618ec825895c80cb002c0a2806500d2000449880b108da3c2c4ae904b04ce18ec07582f1021d01960a2800b00ca01a60a2800b109201a2095c1010cb622748488d1b051501a600080150002227c00081450016257c034895c802b2e74406400180022e7408b82a105e60a4480b8bb3002a0b6c0b786d319d6019c10981b901d60dc409541b987da043a07cc5011df9005680b82f301f2084c0dc801484270514266800b21fa2ecc265850108462f0477e40018426000408b84cb06560c94075812b066310a43298ee119fa19c2195c117028a127c00590fd09aa1f3c6ca8e35064b051400086b90016019608b812b01aa03cc4984001828a133437d800117ae051426686fb099619cc7438145099a019200ac4cb173200547928147091a0d0218fc1611d09084e10984cb1732405c0e8c1b910c504ae24f81d10255084e0a284cb099a2e6480b80650caa19c41778863052a03f410980b50515019637d82ef1d9e019217ac4cb17320bd218ec94f12960f6c4a2431b8f56001a174c2d90852132c1488f49052a0ba4337431381e620d2188c7831b2a36d42f342ad9a360f2a126c2570521075e0eb8ea8840b18ec10241d783ae18ec0758205849a0a1a0ebc1171ed619ec34e81d70559069e0d3820482270e240894033862200ca0b5c16b1f7102d659980b4812b070c04a413b8cba04ea187cfff16410bee26382fa86173a04408430384c61e4a178c2630ec90b860108b3480670ca401942dd885e22f212ec4f304b903660d68c94802b036400a8ef2856b3e1c8358c0885033a9c0c88e9f045d092e16e82fe83630e142038ce91c9e3a4a09dc32b089d02161df83ae80d3045c24e84bd1936035421384691992412c133824b0f9a1f3c3e8863b0c7a18fc07584370a9215a40d88d951b6a1e94087813b025a443433c8069013e02141cd870515b622d4140835885531bd46c342a781b22372123c2470cdd099e67790aa820b0aa422b8105106d096670a864b06161b847c7901705e1092e33882478c76412a120c4990b3643c466441e7893a367a051c59b0146100423741df81d6040472981d19b6203520dcc0fd068506c633d81170f8906ae1f5843300a1063e5c682e300cb019414a415588f208d2085c4ad1b2503c649f800b11a9031e478800b119902c64a8800b11b101c6710893e80db1bdc5184051801608fc467403d9d9e233a003c59906250006601830300023c841328006800319cc03681a1007a071c64b821d18d23c84601800700162c346208d71005e00040a98167037232a41388cc107820c7201ec0010a3e00f4658806d03423c846018007001631cc1338cbf00a224741ad8059000e002c0008241031e1d843ae84e309d21cfc3b48fb11fda31a41068c1e807b01b47908007001600f41158cbf00e232dc301895a80e301b401e821d007a071c0368001045632fc0d08f211806001c0058c85161a310481c8241077600143b0870d00e100f603681a1180600046398059016232dc0e88537018e00f47f740c7800e002c0c781f1153202347af40b1980631cc02c80010a8e01b40d08f21000e002c0588cbf0a72430c0c7874d03e21c3c06385870b960eec1d980f100d5031e0f883d7153102c62c0853b07c217dc424824a80db3c84003800b00da32dc0588cb10c1a256a058c06d196e300c612805703423c84003800b000202c465f86030ace14d457282490a520ecc3b0875d0e7e1da438e87c9061e32142bd808703be176c5d580c68163042c6018c25043e150c000858100ae0684058852b048e0f440aa85f6821701b465b8c03184a015c0d08007001600046398547163e15fc29b86031962063c65f81f1007a3b92036c1a100da06446128cbf0002147c6018057000e002c639904904ce14e43a68cb1031e1c3c39081f104b2042c2c385cb07760a9c60f410b800232140f3808707760b82036cc03184a06840368c73038e087c058cc69000e002c6428b0d2032090427281b080db14ec00085810a3e300c6128057034201b40b5810b02be0c6c28380b1190d042e29d80010b02001c0058c8503ce06ac0f88b0d190e056c08541ab831e13a480c406d8a7600042c0851f1806015c0d08f21000e002c0d582b502be0c6c6438d75096e212c036431b800e002c00081f1041608240c78241183e31a427191010ec1) (ReplayFast.packedGroup 6 0xa540cc848f052e44a406783fb11ea028e21483290966356417d88f68143326c43a80a30142002449440a18146045434a8033059e31345c68009014219c454080750152394c8598935157102a608a849d0e5236543998d071ba21f3c40e913122522644886845708aa11b42cf81351da62bb41ea904f15e5028634a8033059e43dc626848f052e18ec32b85070ae6264408a849d097a19dc09790fb2176079c05088131036114422a846d1ba238043e28ed322520f4c1c187b50809028e34a8033059e0a540cc8c4d171a002405189190d2a00cc5c682cf189a0a540cc80a3001202a43388a8100ea24d47298733103a034c0038009124102a634a8033059e43dc626848f052e18ec32b85070ae602a4069c009125902a608a849d097a19dc09780cf21f6079c409881b08ae114422a8d071ba2380439881350f8a3b4c8948e5301020f4c1c180ef0151028e08a849d0b36028c0699083221a18ec3388075047629b2069c11501461a5401982cf21ee123c14b849d097a204c40d8d071c021cc489884cf2252394c096845708a211541f783fb01d604d40608127098e034c1589198824f258c6c2896e81a7374433b8ed30f8a174c1f440b5993602d4324863b05ae0a540cc8191189a123c6df8297001223440bc80d30562131c471908310363804093912881a743ac06941798012326c16b8295016a23440c88fd5001202ec34a800908f502d616b8c4d052a06443388075001202d464d869511a2234c0b8859b0b3e278203ac5d700e905c600485cd17c505be87d89ee8273008c4df4009970e0022091c8db000225ca06dc8e700262632062cc2918be10dc63340c38516039414240099ffe0022029c2910cde3d240694025840a3aa2004c02500a60b7c79086f50012008a029c03300260b4406190e900a5009637c82d721d241040a482df018a04c2004c0c505ae0a540cc8dbf189a0a5c0f882f704c6002464d8255173203540768025004e060c6b781e3041e0844338918d011a147c58a40c585ae0a540cc8dbf189a41040a482971f32078412f848300a603145cc867116ea147c2e18dc70ae23fcc24681231d1e036c829413191aa233447288e1164e239a095c0330045013e02782ac82530ecc1d2412787f62372029d0bf090607846268fbb0576097c0298d2f0e06083c2938fb51732170c5d48dc680a707847018e0b061a34cc027820f0422014c5d481fc8203040432d812b034a02b614580ad050d030e080865b1b0e2a3c6c9828b050e0bf40618fba822f42fc47c410784f60e3c22640c3856e096c32d831f04f605e40bd82071c1a1134156830d02e207a2056c27b1e1901fe7a18033802601fc061894d015a00cc37a8f490a0a19bc6df80d39ade344c00c810e8067030c4a780331286034c19791290f9e36d4003894a81a7004c2148e8f128a067c4a540cf88020c6a061c0c3019e2eac4c940cf8186000447f40c3818600cc5d5867b022e127c25e80cf0dea3d24337863b1d521514825881b08a211b4700847715de0e5c26a40cf975625e444a8990818700cc06186f500023d2406740c3800223f4000889511e902b664d8012806700cc009807f9c8221d2019c07f00261bd405687af129e264c434886b0066030c4b640ad8dea004c3d780d3129a210c423867700662504056866e81a71bd400987af00022eac47f8831105e00cc067c8f3018711b412340ad8c7611b40f3407f80fe253c03f8993002604e44b6846d04ce030c825407f80fe2eac4a6801306522eac08a85d7093e19dc5bc82c505220a5462681910332241c875857100fa02b203fc00111de000447f80130966364c000849f00fe23f447688f308da133c133904b0f9a1f3c137831080ff36146a08d6f1b7d01a610c821502f635e200cc019019d014e1688639189a170a012c009173231340768255052a066401381e300fe0934752810f206200941458211041e37a42c0808d046900965b3827d0a0e19c42b98ee91d0e2e4c0ee87550efa0a741468b4a804312dc867401380a6004c4878024802703540348bc301aa01a466487cf1b6a1f346e88d07022a009416a8013127a24ec41d883d107220fc49c838d004210ac48c8933058a078415d8b8d189a03143388b750a3e371c2b8848d1d1d03167b085270e0501a606a8013000223b4079802505aa24042348f5911fe1bac0934021833e0082029c6eb1e560092010c115093e33243e684bd084e19dc3e287cf1b6a165c1c685551ba211a41c085d507b60dfc76980c500d1004e24f80d508d233243e78555002600941688e5b1f3237940cd821f1eae08740f680211bd1004e0b0815b002500967a5805310ea0092029c259004b0354012805301a6041c5e18ab2820f035423481070dd624bc0798127a21619ba083c0d5125e3d644a640d380a600044774053804a03540298bab062624f2029c02501aa000418988ec804b035401288471086253c4a58cc90f9e36d479c82d71b7e25341268295189a09541c681991236014c076802701a6078c17081070be219645b3825d0ce2171c10840ed81fa05e4087828b007e37a40f2820e80a7127c4a5800111de33243e78db5129e19dc2cb81150f9a12f421387c5071a15546e88841108a11a44a2831d00a617541c0837f018a1af4034c6670cca1f740348717025204c421d40259e72)))) (q (q (ReplayFast.packedGroup 6 0xd5e13d82e882cb0ae40b2421996e208045e4401999c200641ab417382e608621cccc0104022fc21cbc0011339018e0468063004d0e5602c874721850e4e11e838f92b2000446b438d80b639221c5cf071e990e2631b8692870f00d428e839f02a634dc3a1800b0e3202aa1c1c4c7214d0dfe1db8d8885cb002c46942c18b1a07ba118c52b0511047e295837e815b047c17282c080cf196c0568287051615bc03340bb826e014c05d41f183e208c2120c1f104810e060f88b06816b07c405a437f83e2356a0c1c1f10305041e0f88106856b07c47e8407583e20ad2027c1f100e9004e0278012815b07c405641298252004a08bc117002503b607680128013002400941b183e206c2042c1f101090df60f88ebe86f307c44c2437583e239621b9c1f11fcd0dc60f88b3e822707c4089407983e201e2155c1f1055502be0f880ae86db07c476841c983e207221b3c4610025006e0f8801a86cb2dd400943618e06004a1afc1f121c10d760f88b3a801b07c4006435b83e229921acc1f109d90d260f8880e868b07c47e7434383e23d7a1a0c1f114090cfe0f889cc866f07c45cd433183e22a2a197c1f114dd0cae0f88c2e865307c4702432783e241aa192c1f117010c860f89164863f07c4540431d83e23a7218dc1f11fa90c4e0f88f34862307c48a1430d83e20c9a183c1f11f050bee0f88ec285e307c482d42e983e241c2170c1f11d410b660f88b3285a307c45a042c383e23c22158c1f11f950ab60f88f54855307c4688409b83e2026a14ec1f11a190836106801282e705cc009418583e20612103c2070025082e1058012816702cc00942098412004a0f2c1e5002505fe0f8817e830307c40c0417d83e205f214bc5bd00250a3e0f885cc851b07c42e740bd83e202f20f7c1f103dd086610c8012841f083c009428983e21722012c803177e0fac075881300490a062e2801284eb02ec09b406980d2004a0a7c2cf1bc902ee00480131312053c12f8bcf1f3a002460f90cb017508c6826823084df0b8c0f082e320bd097e37b805313110536226824680db097c0a6806d04de29040298a3084df00044c4406d84be1e1c036414d84be274c4cd8053029a27a212fc2f7026d09765c981f316e1096e0fd81f71b92329a120c81f0481092e375824a84b3014c488424b8012004c04f8fe30277002409d86551fa904ee0048d11049614ac0c0804d089e003c09d8e611302004c06a811d04a641aa125cce5027700240be90d102fe04ec7e58fd11a22091c009411d953a04740fa8c2b086e31e2123c21701a9090666e85ca835f244400088ce831334d40c4418d835e063210bc11d040630cc65384371975085600482110025084e656820118c108466228201187101a624780688043123c0104117891e045a076c48f01d9046e247811a840b123c4314143891e050a0fec48f087107b62478b5083d3123c5b941e3891e1f520f0c48f04e9077e247828e83bb123c71541d7891e29fa0e8c48f1bd106e62478d98833f123c67d4199891e141a013c48f004d045608a8dda830713d428140a7814e318a096c219025905ee0f0801282f3098c011417180f20c1c004800b058505be293912282b3110c25c41498b76004a0a2cf81002504d60af815b20d23e1c00941318422255c009412f891e057c7ae412d9812004a093ca89042a004a083c08d1da23d7c1444101842e3f4c00940ef870e16141e240cf85c6379205acb7b0515004e00988d100160b7c48e401391a2002c48e80b50026008c06788d10016247405a80131546035425280ef02922824468800b123a033c7a18f39151a24ac5df8803102603ac1f582051bc103be468800b123a033c05a80131546092c468800b123a03bc79c892a81df033c50488d1001624740808be101dd04064688dd3100502d608088d1016a008c46840b5801602d2077c695001624740198a8c81a7127439a40cf82b21be448e40b580a62472054c6771015028e448800b10d902864fa800b132901fe004828080a72e1c03f803300a501fe3b8807f00a7014c472407f859e43a400991210012014c5c6892b122a08ec4c74053828a014c009800900fe265c05082df1375028602980d519921f3c6da8013093a002479b89b11e8626bc32090fa80ff0b7c029807f0d2a004c2668f43026101fe050805301aa33243e78db50d9e11a434a8013121e1bd454d807e8143014c06a801305ae33243e78db50d9a234c320910f02dd01fe87d904b139501de34a807e80eb30246bb895680cf09f40834053885201d437a82a91e921ebc02984cb05b20ba4233829500ce3fdc1a440538012028c03a82a90dea21cc02989bb132e21c4437866f0c760cfc3d784c11e92127479b80771361014e03a82a90dea13043d78505067e19bc0048fd5091e405c37a82d70142014a051c0750dea0aa443980a30d2a00cc16782970dea19bc31d8009067e1ebc2608f49091e24b403bc00900ee362c3d590fa81471a540198075059e0a5c37a866f055200242828fd5067e1ebc260848f0143141c004807703da02ec7eb4075828a02d405088fd016a028403a800911d501d664d80b501421a5401982cf189a2e34004859b014619c4540807502e208ec4f840a38d2a00cc43a863b0cae420c40d8e01059e0a540cc848f052e44a4054840107f6028c51e40a9859e) (q (ReplayFast.packedGroup 6 0x149c14683c307620ab41c7825d16be011c36e80a7033a0e5c663849501c6009a0cec4fd09f2029c37a88a5071e011c156819d011a3a64144419d89fa009c0728dc2814f0674053428982a22c4212bc0490585094e7fd8f6c83cf196c31d86f30dba1b9c12988e511c2079c23480d483cf079c33b88e684a71b7437a800b00e109060a8821083e309b414c41d785b2043a076c03f011a03b20dcc3b500960b820c7c1ef20c2026c05f417f8dd219bc80b81e304ae075c374817f04a6003c1ae812c82ff194480b81e304ae075c37484b1098a161c3538241037205fc0e7818f0655075e75d86e90122075c0f886510b0e0eec8be41d79d761ba43588df90776209c1ac81d684af1ba41c341e3a02e1bcc12b81e30ca212c432387af0739095e452825705123dc41074289914a0a24379858707550a2612b83190259095e3798f15063e0c6c33542538dd207c210cc587042a0ca433842158a4e03320fac04f1f6a04b20f8c4b1075106e676081b8819b161c14440cb8196001406641e9840630720e4ccb30c0632e20cbcb1d182d05961d781f50c0632020b0cc450406301a053c61d0c260d1c0f4401b8036039c0428165009205840478027001a002200dc165001202140f980a706ae0f0c70583c107623dcc4c0852b04a60c3c06a8197003612542c286e50dde07220b2c6eb027300240428165055204e413d81f3014e38bc0d28d1882cb02140f98139042609ec00480a70a56058406a811d0b0e260c0b281990c26161c004825305ae066c0f8421389660dba0b2c257027307cc0428009014e0bc476582e9063a0d44092c00905e2010c15883db1aa1029e156863504fa1aa4889831d1c4902160048139010a083c09685870d520cd2042c08502ca0854042c0091ee204e4004837902622d6c10c812505720adc04283ad0dea19a4004821302620244053837507320ddc4b4412586f204c4048800904322d6c09c82c106220d9c0738125027a3e5a1b3c3ad0cd21bd41b3437986f235cc062437980120f9409c86a905fa00248a083358dea0bea17fcd730572358a0b2c2ff16ee031209cc13903e600240b286ab07860ef410785870ce20c8688b832882cb04e41f4820f06421a943708164864304e40f983e707d2002459781cf06fe38ec107858700122cbc0e786e10dd61bd412f832106f23f7c2fb833487d30314048800906ea0db408743e780120f9606283e38926121c2468481056e0caa1eec0911d8904e6098812d012200241b686f704e60a2c02986e10271005600a8bb887b718744c143d9809214940c243d781c61252015c02b00d50f4e01189388797307c1018cbc82df1aa40b7439b8506081449c438f81220db204bc097011a04021b3c60101750ce6530800b134d0c2e2c1869281fb056c0af813081e70eec14740cf825a013c19c8f7080e301c406a83cb004a256446b849f12be050c4788f37127e054403880d5021a044407580ff019e25747298c49222a1ccc37d881d0615033e1318ee10ca60d9c18e8e1880e301c4498802512b233243e78d95093210c446b814302a203cc6ff8b7d127d01c601289590932257c038893f1e6e050c478407191ae00944ac901b109200040a8810d01fa43e41cd80ce804b235c0a188f1071e13340bc8931004a01c21e5cc9b12610e3e46b84cd1de20f2a012c4cd12ba235c0bc8931004a257a0a1c38f1092050a1e5c17912610dee1bd88d6879301241be43b3840a0a0c01143a98d6a1a1c18843978d461a4a132c265119d0c664528f708153239405488e685330a140114237872e2982102c23720e9055e2c68581026103b602e80268153127417b84cd0152054406382cb1e6e431407840a9815203b46e682e481db02a434a800b05ee133435d82e51056235416488150c7619bc33886fb0aae15ac0d7823901da0812054c0a901aa0c6424e869500160bdc26686bb11aa0b240ab8815053218ec59c88ce860b086c09341fb8802236a0f9c1f321d207ec1d48009060a0bf454c41f383e600221d7cc170c06306a1d5c82705190ea61d48fdd1e410ea60fd800907521bd47f143a983f600241478fef00121bac7f143358c1a180c657430583f6002419a8587060a0a3429580d100110c160048335060a3fbc0fd80d08713236c1fe88d886a3047406a43359f2600220fdcf71001107ce5c3828e818b1bd409880c5041e1aa4004828f07762c4c3348fe10c1a02ea062c131001209745af81fb041e03145a18350818b002410781f3008e031200dc1f30b0a006c8be86a51ac507ee098820f00123dc42d483c107861bbc372825d16be07ec1458285068a053c1c441fb9ee2008c139846314d60db20f9c6ab07860a3a062ce0b041e002406a833503f607cc06243519ee20d441e1808f198e1a9400d43a78a5601340c043a58b0e14ac14643a385ca26f21c3c38716190e8630f812c870f322c7b98a98865b014c09c402385ca24c446986cf00a6008a0ffc1ff070d0506236814080ff0b5c03f411382260022057c0af0011059631b816480c70574031420f9f0e083a0d6c1ad0ab1042e17b83a1083202c400588a511b61bcc1d188d302160cb406a43a38de6002c64b82991e2a233a1d0c00b0de6208406a88a511b60bdc740832d0161078e6fc86b11c9a1a0c0f1439d83c6075c35a4173816605ca1cdc1eb004d) (ReplayFast.packedGroup 6 0xb40278c011926023c6328035186600e4098804500ae45bc035816d197614746538ee9088207d202bc02d043a015c63840458262319401a8c33007200b40278c011926023c02e8cad0ba632cc30085110a6a45a41e987410e8a0a2c39287cb0aa20d2c1a68ca7008a14b4199812f0862037407b40359926032c39d8131009e3004020802d011e017410e812f18e203740728c891aa61d2401a83cf1645032e0168c9318ca34d4098821d031631c201acc6502d205b401a83371831023e02e8c6504fe09c480b8c330082039409780ed020101ae6498c6502a63ab40b38ca719662f8c138836b0225015e632873b1a6a062a027c02d02620344027802d025a31940da8cad005e0e541a78ca700960b0a027c13118ca06d46568605005a0874047402d98ca04c40168c01005e06d40278055984632b430280ca809f308c0168c0118ca06d40178057025a04c4048806b0e161cf401f81b9194e324c28e816d04e20db4619403f837a054c65982af194d00b6632802d00be31c40d18055207a1d2439e811b025a00fc0988091009d00b608d802d0bf204b401f8131012203f4632802701ba033c65981b70676329c19781530e7a1d7c121800b188a03d40848c3281eb00e43a08725029603d208dc12d0262308c2e98cad07aa04d487a8031023504d60488f9e805b04b409880911846174c0168cad07aa18144be90f51f3d00b6096803f026202446118c65005a31c402d81a3207a1d2439e804f809e054c19d8ca6805b04b42e9802d039202ea08dc95500162372089cb891865006600c890c820732cc06dc1c11925035e0df8c92819f188c65e40cb80ae0f5403587090e1e34d438e87c90ec6412406585df049231c4165821b1939023e638903f2185005e01881430b6e005a03bc1a9153d00c665e86e1006200247b88076806300c403bc1271832002406b80bb04762f245e58077044a087c2c68c2318e2020402d8bdf0e9a1c8406483d1062e17da03bc12d1832040c00480d7017608ec0e482d91802023c0e383410496233c48880771229023e06b80bb1972002411d8c9318e201640c6874d0e1e00aa018c009197a035c05d823b20820bf464982f7006232e43028cad076a329c04781d9064a0214632827f17e6147414d816c811f04c412b823480630e440818009197a035c05d823b20820bf40678cb30c1a32b41dc83b5194e023c1f08c2301b607641178259038a300466883530062094a06dccbd20820bf406d408f997a002406b904105fa2f245e5808f01b7021471f8130811f076402483430586023c2c58154819f32f482082fd01ae002429d80cf0bee055c2c6804905a2071c161822e819f15242e980d70176033c1f783b9076a183c3ff88051b6a38046538103197a1bac3348cbb1c06035406d84351e8e44344c540cf997a002482082fd019e0efc2598ca701aa19a465d84371866011c02782c303b2116416840cf80120e141e2804b0362033c8c18d9307b1040e37b8cbc81af1bd465e40d1843a31c2053c1e91975022666b868d099205440448f7116c6029c06883c31ac6331c1c5834305660a22068c089001a0cbc66b868d05d607840248240814f0224006832f19ae0544053868d05d607840248210814f02247b88cd702a22d8c1b980a70d1a132415583c3068a0f0422480d5087a149c5d8408999ae05440538deb02c20344044811f213503460b0898301a1029e6c080a71ee20dcc071811b01ad038e66a82ec814f19846c080a702663b541c9806c814f36040a8800b014e0dec60340a79b020544053811b1b02035e00580c712b224c45e180d701a9029e0ad815f0111028e1738de280eb04b430e8fe2800301d400082ad0146083c2c3852701c60a3417d88a50c7603ac06a84171fc618748208fdf02121fe40ea81c1122101d615680a3041e161c07182fb0a4e0a34000844508863f8c310813902260f1a000c00106962e2415680a3041e161c07182fb1fc61874310810303f1000615680a3041e161c07182fb1fc61884293828d000201d405381e714d5029e222844307b9000615680a3041e161c07182fb1fc61884293828d165e04d40008b89014e110c1e384910c9207f40cd8b8a814f000405182ad041e161c07182fb1fc618747ef8417014e05640ea81c1133e002c52c4159855a028c10781cf165e04d402081eb19f2406c01340a781460ab47f1816f1c3d000605380a3055a083c2c380e305f63f8c30e8fdf082e070400040a7855a028c107858701c60bec7f1861d0c4211140ac837680030ab4051820f0b0e038c17d8fe30c3a149c14688a50c7603ac053815903aa0ce400087f91349056615680a30207042406840e3855a028c3548fe2814f054406840a3855a149c02380a301c61a9c356810306b245f4053858716be0d7a081c0e30d4e0ab4077836c81e72d7c12e834481df02440478b5f04ba358a071c0a3008e0ab41c7828f03060bec0798b5f04ba2c4c1e083c30b0603bc66380e3004e2c3412e8b5f018a19a45668cf91fc207040ea860d057d028e1c782ad01462c32053c42d04ba057c2c3819881470ab4354838f16be097408180a70145040e35485830b520d24379815881471aa41c782ad0a4e0a341d8825d07862d7c30e80470dea028c0cc81d10c6619241eb81028147057475588810145029e27b84fd09f2))) (q (q (ReplayFast.packedGroup 6 0x11c077800d004d00be01b8039007612dc7218035005e00ac01e80ad16d500f67eb8bdb17ae0d146b1915f01ce0c0a01dc02b007200d4343868316563f5c3538f75065e098201cc1310d4a1aa401a802b096e09cc079820e806f05fc0154035805e0b94498402f818a2c34015c281026100967f18f7100330a5c2d485b51fc62c345ed8bd707620eec1e1815f1ae600ac00c8fbd03ba0484012815f0122064c01380470765009600c802f0399006614b8fe3161a2f6c5eb802b004a0062017c2971fc60c94586402b87c60bfa012c2971fc62c347108d728033008c1588f750002457a00bc6f90b6e00aa003c6f9006900160038005197200c400b85eb00e1005e003810b002d001e01880170b6e009400588e7197a1ba447280050032233c0179109104636d434c863b026e001c46d910d094603546a080b108c6327465c822d0452088c0938c2318e231fc1da805b010e32b41fc80c9109a1c7a017c2cb1d9e031a00cc0190012005c01780358b6e01c2017c02f0032002411f8136805f005c01786e3197900be00c8009002e00ae08580248033006411c803100e1006600c80050bd632e200cc017099a08ec13a40178062311400b801902a208e4005803c803332f400c802f02a204cc0d0802b00d900be0028cb90c2e040a00cc151003232f40998123028606bc00588e1005e0e241f9840100f62374207806c805f32f40028cb9179232b430d84251d1e108200cc02f003205440a1800b01b60d2c1c881af00f630046e78073194e1c2c38887150f9602ac60c83b502c632b2017c019196600bc0a8856f035d00be0028cb9197a32cc30b81a102a204dc015c0510285006665e80051972006401580b102a2152c099814300da002c36e86e7005b02a44704019997a001465c8019005732cc30b80b102a204dc0a1800b11c2100c06f8c6c803300646118151028604fc5e24019818203f465e800519722f2c0588151028606bc005817311c20064653802b195a18341fb900111ba31c4114816a8057186c09484231a320f7c6804019816232f40028cb917920d34656861b0706108a002c02f003200140158cad006a00b42e986270c520b640e382d118020aa460c91171a3e329a017c02b195a181400c80350322244a00cc02b195a00d46388605003230041698bc5005e0014016822104ae049a017c019180231c40158cad0c0a00d461180611d9215ec001805518fd0066638802b195a1814002802d00860b646598c93005e327400c80451845006600c8221024d00be17c80768033001402b802c800b00640028c70803300ac65680350c0a09143b0874b0071001600c8005007d00660028c19005632b401a802d0ba6308c04083d5071a31c400c8c010c0a091458b803a8033056c02181c5003100160158cad006a00b41038c7f0c0a001481d8c22800b00b41038c7f005632b430280350ba60014600802f0c4e00dc0e28c710312348a01bc009057d00be01681cb005d0016016820718fe15ec0158cad0c0a012401a9005048a000c00287610eba1c343b4818900de076c6388355044e018c65989d9038e09545a9402b806200d413280310056005e00b80708057324c6228031006e30041f78035005a174c17c8f01193a012c0e4823d038e31c486180590e9a1c3c0158c19040e0274119404b997a00c40258623026d012e64982f9193a00dc6008035005a32cc0e98227184602546538305076a397463f80871ee2401201fc21d024d00de018802d006a174c01b8c7f024e00fc046804b18e214e402781cb1966072419d8ca70a1e01740c48d2c80bb00b401b8127007e015e02182c2809f012c638803f00ba00dc63f857b024e00b402180350ba60cf42b2834b06d232cc0e48ca70a1e06540d683910791012e016804317922f2c152403f806e31fc0168043006a308c043818718e20714818808b06960da46598c93194e143c7bf87e30fd21da43bf8465067e098c14f4037807e012c01b8c70809700b402180350ba60714818808b06960da465981c9194e143c1278f7e806f00b401f8207183200d42e9853900721d2438a804b184602045b0803703960722025c02d007e00e469a875d1926010c01a85d300ba088464e82f9048607240e588c0807314e401c403f805a174c16c8cb3039214d401f81c5192631c40258cbb05461f8c69a9144809700b402182d91966324c0e28c71008a308c183827d04423672022c02d0b621d243a783cf0f960a8c65d82ad060e30cc131827d1912038412884e701b100fe622802d00860604297817d021202d201bc035005a242400580a5015600dc1c89007194d00d6649802d006a01240d08bc9179607040df81a9196630041848c70806b00b40ad812701ae300464981c1035232cc63888c905b214fc10d824d00d100be016804300ba01f45e48bcb1d0d00b6632802d006a00bc0da8c0100ba04b40d08565196606ec649402f806a00b46328131025a01146388539005e30041928d45194e054c39d8d3500734514649402f808a31c4622802d012e04b4098803518ca2f245e5802f218600fc3a4803906da1cf46538c3322de147465d816d04c609ac644800d009604f47b8832f075a0ae4689404b825a40d4018824108123dc2022c02d043a04c201fc12d006a31948618d65007d00e61da804b06f900d66328c930366) (ReplayFast.packedGroup 6 0x23840168f37177e2c6c24d87cd01aa236c463800f0025000600a802500520074002802d099236840868111004e03ac020801b05220a54072805f000200ac6b7826716c619c42368cff00250006000868d022d006e1628362802b002c41580150016238400e8005005a02ec0058da111ca006c051802e803b007400f802e803b00741508033034a01ec0878d6f1dbd00ce019803500a202ea01ac033001620ac00a400180020222019c001028500c60008070805f0004078402d8002031a015c001127d00a60008958804f00044ae40258002235a011c00100e2002c016401f8002038a00ec2f309922ecc00e86d3091603e200ecbb304560bcc2648147091a03e200dc2c7023219ec069823f1c0e341c3c181051b65006600082e300162e34710800d088e0e8a004cb8d0011004e00080b080071b9c001401183f6392c46c400f801631b44158d7b11c50036006800b119d00360008908801304341718b7d189a03ec07f887904de11fc191819e800b00040a840038012000c2b48557001e22940088019118a0014059800d09960b7417a4011825a01d414b400f8006158480b85570012003c096820f0b0e06641d08569004617e40498c1f19623f8c63481ff195235b40098649003630da007c0031a62002400780930002002c2b49073013e008c52c8a5b0022078c00e85b914bd007641084ad17a6187c074836080230004254800b067208dc1fe846d022a0282007c0010006155c2b48d3100122ee480b8011003a267c4d089ad02160ce424d8453000a1f3c0078db51b4626aa00ec0110daa008a008c0011a6226740048315000634c42b4801f1805003e0a4814503ca07b2001c009000a000400782971a6200242fc8017196e31a40db8339002232140018cbf0bda18546588a5d001609e2007c009001d006e13b8cc0800714446a487e30fca1da439e846500063ab2008c5110416307c15e81a70e8a31cc3e5821f1a9232fa007ccb718d214442fc81310c4a087c1128c7301b23092004cd310012003c00886250bf2006c1b0866c8037087c1128cb718e640046124011801e0024011856b06ca190c8a7817b00220c0a007c0091a62419402180291a66082410685f9183e32146548083001e184430f8cbf196211941cf875a801f300c65b82930386408a006c00116d50026198831d001a0ac40d0856b0e0e17e46548c03196e02e4004400d870e07641e54009870e0e940124005804a0012000c6f9000100160028c68800300043b8800100360034004800f004e021415d801d043204b200ec001001e009c006808505760b54004809106da0814141832c80371bd4007400d801a3c8401386f700360a42006c1d9003a00ac37b800c8057007400480af15310036000814f00121be415a800c803b00740138f20803b002400e80490586076482e401d8df200340ef80008037003413e827b0012006c03386708037003413d827d001e006c00e817502ee002406a8217034a0cca00ec00905520532007cf2b00010036000801d001a003c06a8009063a449486e811d042e0b3c0928300801f002400e8053001a035418e802b1e96003a015c00900020f2c01880271c6e2e8c1e686f502e1003e18e82e9130608c443b811c801b002401583cb00560074004803100a6003400789eb10ea05e2007c0090062014c2cd800e8057002418e81f305d2389200ec7710001003601583d2800b0804002400180023c845c38053001a27ac019800f8dea2622006cb8705be04ac7908027005e0024007800d006a00045c3803100a61bd4767829100f20aa414e827b0426091a007c0011e42009c5c3800d005e00d400e8053001200dc00782c106221b4c37a898900662b4458182cd148500de01b8f21004e2e1c006800905be04ac6ce829d04f6075c3384037801200345b38180806b002402482c307020244277807f06e100be00680011e42009c0048127009200bc1b882d1169100ce004859b006100be09382c320b90076004803104063042006cf21001a000404280350506007436d832c803b00047908035006202140068009003a00cc0174035826200241c7812c805f0ecc141839b0057166c55e401d800200c47908131025a0244042800d00120db41d982830736166c4e0400d80023c84004800d026204b4042838f04090036018826300120c740068185060e13c4015906d04c20d6c00e812721fe02f412d830d01a900ae131800d030a13bc183802b070243fc0fb8c7704d231d2015cb0b014e09a41018c0c801b098c0078011009201340938b0b03de13fc1308203016d0006004800d1e42006c000802f00550006102800104d90036790800d006a00ae37a802b0092002429580cd023e009c1618234805714ac00480cd0056097c08f866902ca065a015c01b006e00ac2958009019a07cc143831d1c4a0d42015c00900560e9a01bc0090a56033408f801b0626041c0138234806b031400d800d03e600242c38d73006a0edc1de8c1506423f7c01b800107660bea01bc2850c1a0f4a01ac009064e02646b98b2f039e026c2c3801b092a00d410a82ab050a0b6c185403580121b940c781f0801b07cc00484b71e421a94017800d1ae60c9c04d81cf165e02fa017c13b0057006c6ce802785fa4102006c02f0caa19bc01786550186083c80b802b005e04c435286550516)) (q (ReplayFast.packedGroup 3 0x162db88e6800716dc000c00100460004018800b001a0014001882b001100367228003801e0004018800b11ce00bc4708003017600340168b1b09ae03542018010801b0004018802f001e0b9400080310016239c1648ecf05de111c006400f805e006c00a8013000200c400588e10896035424c800f11ce19fc164882b0caa227c05d8403099e3d943e6845d0f623744239891f054e0bbc74a8c4d0926008200ac0010062002c00a800e803700bc00080310016236c470844b01aa003c473867f059233243e687d11ba21e9432a86bf08ba006c0098dfd0281006e0008031001600564158064801f0004018800b11ce) (ReplayFast.packedGroup 1 0x2001c004802d0016000c4738005005e000400b81ab017500263c38000800b002c00080050002371401682cb0031))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26653 : (runProg 6 (evenMask 217) (s26653,get4 s26653 0) p26653).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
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
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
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
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h30 h64 h72 h76 h78 h87 h88 h91 h92 h94 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have good : Claims4 f s26653 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3829,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1108 24),Z5209,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2063,(R (R Z6852 u30 30) u94 94),Z2063,Z2063⟩,Z2846⟩,⟨⟨(R u1 Z195 1),Z4228,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1353,Z5435,Z1353,Z1353⟩,⟨(R u109 Z2317 109),(R (R Z7602 u30 30) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u76 Z501 76),(R (R Z4783 u8 8) u72 72),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u94 94),Z5865,(R (R (R Z1673 u88 88) u92 92) u94 94),(R (R (R Z1673 u88 88) u92 92) u94 94)⟩,(R u113 Z2516 113),Z3324⟩,⟨⟨Z932,(R (R Z4889 u8 8) u72 72),Z932,Z932⟩,⟨(R u45 Z1905 45),(R Z6348 u64 64),(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u113 Z2708 113),Z3586⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1188 87),Z5263,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R Z2099 u72 72),(R Z7033 u64 64),(R Z2099 u72 72),(R Z2099 u72 72)⟩,Z2880⟩,⟨⟨Z255,Z4425,Z255,Z255⟩,⟨Z1466,Z5499,Z1466,Z1466⟩,⟨(R u45 Z2334 45),(R (R (R Z7775 u30 30) u64 64) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u109 Z663 109),(R (R Z4805 u8 8) u72 72),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1768,Z6016,Z1768,Z1768⟩,(R u113 Z2550 113),Z3388⟩,⟨⟨Z989,(R Z5080 u78 78),Z989,Z989⟩,⟨Z1959,(R (R Z6498 u30 30) u94 94),Z1959,Z1959⟩,Z2755,Z3641⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4005 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 (R (R Z1222 u8 8) u23 23) 24),Z5303,(R u24 (R (R Z1222 u8 8) u23 23) 24),(R u24 (R (R Z1222 u8 8) u23 23) 24)⟩,⟨Z2198,(R (R (R Z7362 u16 16) u30 30) u94 94),Z2198,Z2198⟩,Z2965⟩,⟨⟨Z300,Z4626,Z300,Z300⟩,⟨(R Z1516 u94 94),Z5648,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z7796 u30 30) u64 64) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z772 u75 75),(R (R Z4850 u8 8) u72 72),(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u107 Z1819 107),Z6152,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2613 113),Z3493⟩,⟨⟨(R u24 Z1007 24),(R Z5125 u78 78),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1988,(R (R Z6578 u30 30) u94 94),Z1988,Z1988⟩,Z2778,Z3713⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4035 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1305,Z5377,Z1305,Z1305⟩,⟨(R u43 Z2224 43),(R (R Z7455 u30 30) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2991⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4763 u8 8) u72 72) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1608,Z5766,Z1608,Z1608⟩,(R Z2486 u108 108),(R u124 Z3297 124)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4868 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1869,(R (R Z6256 u16 16) u92 92),Z1869,Z1869⟩,(R u124 Z2665 124),Z3547⟩,⟨⟨(R u87 Z1070 87),(R Z5168 u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2032,Z6660,Z2032,Z2032⟩,(R Z2812 u23 23),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3849,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1128,Z5217,Z1128,Z1128⟩,⟨Z2077,(R (R Z6937 u30 30) u94 94),Z2077,Z2077⟩,(R u24 Z2853 24)⟩,⟨⟨(R u1 Z211 1),Z4240,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1358 u94 94),Z5442,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2322 109),(R (R Z7701 u30 30) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u76 Z602 76),(R (R Z4789 u8 8) u72 72),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5964,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2522,Z3351⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R (R Z4894 u8 8) u72 72),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R u109 Z1925 109),Z6380,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2718 113),Z3595⟩⟩,⟨⟨⟨Z35,Z3885,Z35,Z35⟩,⟨(R u87 Z1192 87),Z5268,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7193 u30 30) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2890 u88 88)⟩,⟨⟨(R Z270 u8 8),Z4451,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1489 u30 30),Z5600,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2338 45),(R (R (R Z7781 u30 30) u64 64) u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3195⟩,⟨⟨(R Z693 u16 16),(R (R Z4809 u8 8) u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1775,Z6052,Z1775,Z1775⟩,(R u113 Z2554 113),Z3451⟩,⟨⟨(R u24 Z994 24),(R Z5084 u78 78),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1969,(R Z6546 u92 92),Z1969,Z1969⟩,Z2763,Z3665⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4010 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 (R (R Z1226 u8 8) u23 23) 24),Z5309,(R u24 (R (R Z1226 u8 8) u23 23) 24),(R u24 (R (R Z1226 u8 8) u23 23) 24)⟩,⟨(R Z2203 u108 108),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),(R Z2203 u108 108),(R Z2203 u108 108)⟩,(R u124 Z2975 124)⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z4668,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1576,Z5720,Z1576,Z1576⟩,(R u109 (R u107 Z2420 107) 109),Z3252⟩,⟨⟨(R u76 Z809 76),(R (R Z4854 u8 8) u72 72),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1833,Z6184,Z1833,Z1833⟩,Z2628,Z3500⟩,⟨⟨Z1025,(R Z5146 u78 78),Z1025,Z1025⟩,⟨Z1992,(R (R Z6586 u30 30) u94 94),Z1992,Z1992⟩,Z2782,Z3739⟩⟩,⟨⟨⟨Z141,(R (R Z4046 u8 8) u72 72),Z141,Z141⟩,⟨Z1311,Z5389,Z1311,Z1311⟩,⟨(R u43 Z2243 43),(R (R (R Z7460 u30 30) u64 64) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u124 Z3089 124)⟩,⟨⟨(R Z455 u75 75),(R (R Z4768 u8 8) u72 72),(R Z455 u75 75),(R Z455 u75 75)⟩,⟨(R u87 Z1612 87),Z5782,(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u49 Z2495 49),(R u124 Z3302 124)⟩,⟨⟨Z905,(R (R Z4872 u8 8) u72 72),Z905,Z905⟩,⟨Z1876,(R Z6284 u16 16),Z1876,Z1876⟩,(R u124 Z2671 124),Z3555⟩,⟨⟨Z1077,(R Z5183 u78 78),Z1077,Z1077⟩,⟨Z2046,Z6690,Z2046,Z2046⟩,(R u87 Z2820 87),Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1143 u88 88) u94 94),Z5237,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2083,(R (R Z7001 u30 30) u94 94),Z2083,Z2083⟩,Z2867⟩,⟨⟨(R u65 Z226 65),Z4274,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R u91 (R Z1409 u75 75) 91) u92 92) u123 123),Z5476,(R (R (R u91 (R Z1409 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1409 u75 75) 91) u92 92) u123 123)⟩,⟨(R u109 Z2326 109),(R (R (R Z7736 u30 30) u92 92) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),(R (R Z4794 u8 8) u72 72),(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5986,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2526 49),Z3359⟩,⟨⟨(R u91 (R u87 Z967 87) 91),(R (R Z4900 u8 8) u72 72),(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1943,(R Z6400 u64 64),Z1943,Z1943⟩,(R u113 Z2726 113),Z3615⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3984 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u87 Z1196 87) u88 88),Z5273,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2155,(R (R Z7257 u30 30) u94 94),Z2155,Z2155⟩,(R u49 Z2908 49)⟩,⟨⟨Z283,Z4537,Z283,Z283⟩,⟨Z1504,Z5606,Z1504,Z1504⟩,⟨(R u109 Z2358 109),(R (R (R Z7786 u30 30) u64 64) u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3206 u94 94)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4828 u8 8) u72 72),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1780,Z6080,Z1780,Z1780⟩,(R u113 Z2558 113),Z3456⟩,⟨⟨Z999,(R Z5091 u78 78),Z999,Z999⟩,⟨Z1979,(R Z6554 u92 92),Z1979,Z1979⟩,Z2770,Z3680⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4026 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1278 u27 27),Z5368,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u43 Z2210 43),(R (R Z7414 u30 30) u94 94),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u124 Z2983 124)⟩,⟨⟨Z341,(R (R (R Z4753 u8 8) u72 72) u78 78),Z341,Z341⟩,⟨(R u87 Z1600 87),Z5745,(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R Z2457 u16 16),(R Z3262 u123 123)⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R Z4859 u8 8) u72 72),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1852,Z6202,Z1852,Z1852⟩,Z2651,Z3517⟩,⟨⟨(R Z1038 u88 88),(R Z5152 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1996,(R (R Z6594 u30 30) u94 94),Z1996,Z1996⟩,Z2786,Z3760⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4132 u78 78),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1321,Z5408,Z1321,Z1321⟩,⟨(R u45 Z2301 45),(R (R Z7535 u30 30) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124)⟩,⟨⟨Z477,(R (R Z4774 u8 8) u72 72),Z477,Z477⟩,⟨(R u91 (R u87 Z1616 87) 91),Z5810,(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,(R u113 Z2508 113),Z3306⟩,⟨⟨Z920,(R (R Z4877 u8 8) u72 72),Z920,Z920⟩,⟨(R Z1885 u108 108),(R (R Z6314 u30 30) u94 94),(R Z1885 u108 108),(R Z1885 u108 108)⟩,Z2677,Z3561⟩,⟨⟨Z1095,Z5195,Z1095,Z1095⟩,⟨Z2050,(R (R Z6784 u30 30) u94 94),Z2050,Z2050⟩,(R u87 Z2829 87),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1147 u88 88) u94 94),Z5246,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2092,(R (R Z7005 u30 30) u94 94),Z2092,Z2092⟩,Z2872⟩,⟨⟨(R u65 Z237 65),Z4312,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1424,Z5487,Z1424,Z1424⟩,⟨(R u45 Z2330 45),(R Z7741 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u45 Z634 45),(R (R Z4800 u8 8) u72 72),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1746,(R (R Z5996 u30 30) u94 94),Z1746,Z1746⟩,(R u49 Z2530 49),Z3378⟩,⟨⟨(R u91 (R u87 Z979 87) 91),(R Z5068 u78 78),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1950,Z6428,Z1950,Z1950⟩,Z2748,Z3632⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3997 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1212 24),Z5284,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2176,(R (R (R Z7298 u16 16) u30 30) u94 94),Z2176,Z2176⟩,(R Z2942 u123 123)⟩,⟨⟨(R Z296 u72 72),Z4570,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1510,Z5628,Z1510,Z1510⟩,⟨(R Z2381 u78 78),(R (R Z7791 u30 30) u94 94),(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R Z3210 u94 94)⟩,⟨⟨(R Z748 u16 16),(R (R Z4834 u8 8) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u43 Z1789 43),(R Z6108 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2588 49),Z3465⟩,⟨⟨Z1003,(R Z5098 u78 78),Z1003,Z1003⟩,⟨Z1984,(R (R Z6570 u30 30) u94 94),Z1984,Z1984⟩,Z2774,Z3707⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4031 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1286,Z5373,Z1286,Z1286⟩,⟨(R u43 Z2217 43),(R Z7448 u92 92),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u124 Z2987 124)⟩,⟨⟨(R u87 Z346 87),(R (R (R Z4759 u8 8) u72 72) u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u91 Z1604 91),Z5752,(R u91 Z1604 91),(R u91 Z1604 91)⟩,Z2481,Z3293⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4863 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1861,Z6218,Z1861,Z1861⟩,Z2660,Z3524⟩,⟨⟨(R Z1063 u23 23),(R Z5158 u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2018,(R (R (R Z6599 u30 30) u64 64) u94 94),Z2018,Z2018⟩,Z2804,Z3764⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4192,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1330 u30 30),Z5414,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u109 Z2313 109),(R (R Z7598 u30 30) u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u76 Z488 76),(R (R Z4778 u8 8) u72 72),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u24 Z1630 24),Z5833,(R u24 Z1630 24),(R u24 Z1630 24)⟩,(R u113 Z2512 113),Z3310⟩,⟨⟨Z926,(R (R Z4882 u8 8) u72 72),Z926,Z926⟩,⟨Z1890,Z6328,Z1890,Z1890⟩,(R u49 Z2688 49),Z3581⟩,⟨⟨Z1101,Z5200,Z1101,Z1101⟩,⟨Z2055,(R (R Z6847 u64 64) u92 92),Z2055,Z2055⟩,Z2840,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z1111 24),Z5212,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2066,(R (R (R Z6855 u30 30) u64 64) u94 94),Z2066,Z2066⟩,(R u24 Z2847 24)⟩,⟨⟨(R u1 Z200 1),Z4234,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1354 u92 92) u94 94),Z5437,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u109 Z2319 109),(R (R Z7603 u30 30) u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z510 u78 78),(R (R Z4784 u8 8) u72 72),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1674 u92 92) u94 94),Z5868,(R (R Z1674 u92 92) u94 94),(R (R Z1674 u92 92) u94 94)⟩,(R u113 Z2517 113),Z3325⟩,⟨⟨Z933,(R (R Z4890 u8 8) u72 72),Z933,Z933⟩,⟨Z1913,(R Z6362 u92 92),Z1913,Z1913⟩,(R u113 Z2712 113),Z3589⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1189 87),Z5264,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R Z2100 u72 72),(R (R Z7141 u30 30) u94 94),(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2883⟩,⟨⟨Z267,Z4427,Z267,Z267⟩,⟨Z1477,Z5502,Z1477,Z1477⟩,⟨(R u45 Z2335 45),(R (R Z7776 u30 30) u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3185⟩,⟨⟨(R u109 Z664 109),(R (R Z4806 u8 8) u72 72),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1771,Z6024,Z1771,Z1771⟩,(R u113 Z2551 113),Z3413⟩,⟨⟨(R u24 Z990 24),(R Z5081 u78 78),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1962,(R (R (R Z6534 u30 30) u92 92) u94 94),Z1962,Z1962⟩,Z2756,Z3653⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4006 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 (R Z1223 u23 23) 24),Z5305,(R u24 (R Z1223 u23 23) 24),(R u24 (R Z1223 u23 23) 24)⟩,⟨Z2200,(R (R (R Z7363 u16 16) u30 30) u94 94),Z2200,Z2200⟩,(R Z2970 u60 60)⟩,⟨⟨Z315,Z4628,Z315,Z315⟩,⟨Z1518,Z5652,Z1518,Z1518⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7841 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z773 u75 75),(R (R Z4851 u8 8) u72 72),(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u107 Z1827 107),Z6156,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2614 113),Z3495⟩,⟨⟨(R u24 Z1008 24),(R Z5138 u78 78),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1989,(R (R Z6580 u30 30) u94 94),Z1989,Z1989⟩,Z2779,Z3715⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4036 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1307,Z5378,Z1307,Z1307⟩,⟨(R u107 Z2232 107),(R (R Z7456 u30 30) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2997⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4764 u8 8) u72 72) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 (R u87 Z1609 87) 91),Z5774,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,(R u49 Z2490 49),Z3298⟩,⟨⟨Z883,(R (R Z4869 u8 8) u72 72),Z883,Z883⟩,⟨Z1870,(R (R (R Z6258 u16 16) u30 30) u94 94),Z1870,Z1870⟩,Z2666,Z3550⟩,⟨⟨(R u87 Z1071 87),(R Z5173 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2041,Z6676,Z2041,Z2041⟩,Z2815,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1131,Z5218,Z1131,Z1131⟩,⟨Z2078,(R (R Z6962 u30 30) u94 94),Z2078,Z2078⟩,(R u24 Z2856 24)⟩,⟨⟨(R u1 Z213 1),Z4250,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1359 u92 92) u94 94),Z5456,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u109 Z2323 109),(R (R Z7703 u30 30) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R (R u76 (R Z613 u75 75) 76) u108 108),(R (R Z4791 u8 8) u72 72),(R (R u76 (R Z613 u75 75) 76) u108 108),(R (R u76 (R Z613 u75 75) 76) u108 108)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5972,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u49 Z2523 49),Z3352⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R (R Z4896 u8 8) u72 72),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R u109 Z1930 109),Z6384,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2719 113),Z3596⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z3978 u8 8) u72 72) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1193 87),Z5270,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7218 u30 30) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2891 u88 88)⟩,⟨⟨(R Z271 u8 8),Z4528,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R Z1490 u30 30),Z5601,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2339 45),(R (R Z7782 u30 30) u94 94),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3198⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4811 u8 8) u72 72),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1777,(R (R Z6065 u30 30) u94 94),Z1777,Z1777⟩,(R u113 Z2555 113),Z3452⟩,⟨⟨(R u24 Z995 24),(R Z5086 u78 78),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1972,(R Z6548 u92 92),Z1972,Z1972⟩,Z2764,Z3671⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4012 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 (R Z1227 u8 8) 24),Z5312,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R Z2204 u108 108),(R (R Z7394 u16 16) u64 64),(R Z2204 u108 108),(R Z2204 u108 108)⟩,(R u124 Z2976 124)⟩,⟨⟨(R (R Z324 u8 8) u23 23),Z4672,(R (R Z324 u8 8) u23 23),(R (R Z324 u8 8) u23 23)⟩,⟨Z1582,Z5724,Z1582,Z1582⟩,(R u109 (R u107 Z2421 107) 109),(R Z3258 u123 123)⟩,⟨⟨(R u76 Z810 76),(R (R Z4855 u8 8) u72 72),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1837,(R Z6194 u92 92),Z1837,Z1837⟩,Z2647,Z3501⟩,⟨⟨Z1031,(R Z5147 u78 78),Z1031,Z1031⟩,⟨Z1993,(R (R Z6588 u30 30) u94 94),Z1993,Z1993⟩,Z2783,Z3756⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R (R Z4048 u8 8) u72 72),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1315,Z5391,Z1315,Z1315⟩,⟨(R u43 Z2244 43),Z7461,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u124 (R (R Z3099 u108 108) u123 123) 124)⟩,⟨⟨Z459,(R (R Z4769 u8 8) u72 72),Z459,Z459⟩,⟨(R u87 Z1613 87),Z5784,(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u49 Z2505 49),(R u124 Z3303 124)⟩,⟨⟨Z906,(R (R Z4874 u8 8) u72 72),Z906,Z906⟩,⟨Z1879,Z6294,Z1879,Z1879⟩,(R u124 Z2672 124),Z3557⟩,⟨⟨(R u87 Z1082 87),(R Z5185 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2047,Z6696,Z2047,Z2047⟩,(R u87 Z2822 87),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3873,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1144 u88 88),Z5242,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2086,(R (R Z7002 u30 30) u94 94),Z2086,Z2086⟩,Z2868⟩,⟨⟨(R u65 Z227 65),Z4288,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R u91 (R Z1410 u75 75) 91) u92 92) u123 123),Z5480,(R (R (R u91 (R Z1410 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1410 u75 75) 91) u92 92) u123 123)⟩,⟨(R u109 Z2327 109),(R (R (R Z7737 u30 30) u92 92) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3153⟩,⟨⟨Z618,(R (R Z4795 u8 8) u72 72),Z618,Z618⟩,⟨Z1731,(R Z5990 u92 92),Z1731,Z1731⟩,(R u49 Z2527 49),Z3372⟩,⟨⟨(R u87 Z968 87),(R (R Z4903 u8 8) u72 72),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1944,(R (R Z6414 u30 30) u94 94),Z1944,Z1944⟩,Z2731,Z3618⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3988 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u87 Z1197 87) u88 88),Z5275,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2171,(R (R Z7261 u30 30) u94 94),Z2171,Z2171⟩,(R u113 Z2924 113)⟩,⟨⟨Z292,Z4539,Z292,Z292⟩,⟨Z1506,Z5607,Z1506,Z1506⟩,⟨(R u109 Z2360 109),(R (R Z7787 u30 30) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3207 u94 94)⟩,⟨⟨Z724,(R (R Z4831 u8 8) u72 72),Z724,Z724⟩,⟨Z1781,Z6084,Z1781,Z1781⟩,Z2575,Z3458⟩,⟨⟨(R u24 Z1000 24),(R Z5093 u78 78),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1981,(R Z6558 u92 92),Z1981,Z1981⟩,Z2771,Z3684⟩⟩,⟨⟨⟨Z87,(R (R Z4028 u8 8) u72 72),Z87,Z87⟩,⟨(R u91 Z1281 91),Z5369,(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨(R u43 Z2212 43),Z7416,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u124 Z2984 124)⟩,⟨⟨(R u87 Z342 87),(R (R (R Z4755 u8 8) u72 72) u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1601,Z5746,Z1601,Z1601⟩,(R (R Z2458 u16 16) u64 64),(R Z3263 u123 123)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4860 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1853,Z6206,Z1853,Z1853⟩,(R Z2653 u60 60),Z3519⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R Z5153 u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1999,(R (R Z6596 u30 30) u94 94),Z1999,Z1999⟩,Z2787,Z3761⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R Z4150 u78 78),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1322,Z5410,Z1322,Z1322⟩,⟨(R u45 Z2309 45),(R (R (R Z7538 u30 30) u64 64) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u124 (R (R (R Z3103 u92 92) u108 108) u123 123) 124)⟩,⟨⟨Z478,(R (R Z4775 u8 8) u72 72),Z478,Z478⟩,⟨(R u91 Z1617 91),Z5819,(R u91 Z1617 91),(R u91 Z1617 91)⟩,(R u113 Z2509 113),(R u124 Z3307 124)⟩,⟨⟨Z921,(R (R Z4878 u8 8) u72 72),Z921,Z921⟩,⟨(R Z1887 u108 108),(R (R Z6316 u30 30) u94 94),(R Z1887 u108 108),(R Z1887 u108 108)⟩,Z2681,Z3566⟩,⟨⟨(R u24 Z1096 24),Z5197,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2051,Z6789,Z2051,Z2051⟩,(R u87 Z2831 87),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3878,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1185 87),Z5258,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2096,(R (R Z7006 u30 30) u94 94),Z2096,Z2096⟩,Z2874⟩,⟨⟨(R u65 Z239 65),Z4318,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1435 u27 27) u60 60),Z5494,(R (R Z1435 u27 27) u60 60),(R (R Z1435 u27 27) u60 60)⟩,⟨(R u45 Z2331 45),(R (R Z7747 u64 64) u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u109 Z657 109),(R (R Z4802 u8 8) u72 72),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1754,Z6008,Z1754,Z1754⟩,(R u49 Z2531 49),Z3380⟩,⟨⟨(R u91 (R u87 Z980 87) 91),(R Z5069 u78 78),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1953,Z6432,Z1953,Z1953⟩,Z2749,Z3633⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3998 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1214 24),Z5287,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2177,(R (R (R Z7323 u16 16) u30 30) u94 94),Z2177,Z2177⟩,Z2946⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4572,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R Z1513 u94 94),Z5643,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨Z2382,(R (R Z7792 u30 30) u94 94),Z2382,Z2382⟩,Z3211⟩,⟨⟨(R Z749 u16 16),(R (R Z4836 u8 8) u72 72),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u43 Z1792 43),(R (R Z6134 u30 30) u94 94),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u113 Z2602 113),Z3488⟩,⟨⟨Z1004,(R Z5101 u78 78),Z1004,Z1004⟩,⟨Z1985,(R (R Z6572 u30 30) u94 94),Z1985,Z1985⟩,Z2775,Z3708⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4032 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1287,Z5374,Z1287,Z1287⟩,⟨(R u43 Z2221 43),(R (R Z7452 u64 64) u92 92),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u124 Z2988 124)⟩,⟨⟨(R Z348 u72 72),(R (R (R Z4760 u8 8) u72 72) u78 78),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u91 Z1605 91),Z5753,(R u91 Z1605 91),(R u91 Z1605 91)⟩,(R Z2482 u108 108),Z3294⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4864 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1863,Z6220,Z1863,Z1863⟩,Z2661,Z3525⟩,⟨⟨(R Z1064 u23 23),(R Z5160 u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2020,(R (R (R Z6600 u30 30) u64 64) u94 94),Z2020,Z2020⟩,(R Z2809 u23 23),Z3765⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4194,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1341,Z5417,Z1341,Z1341⟩,⟨(R u109 Z2314 109),(R (R Z7599 u30 30) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u76 Z489 76),(R (R Z4779 u8 8) u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5855,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u113 Z2513 113),Z3314⟩,⟨⟨Z927,(R (R Z4883 u8 8) u72 72),Z927,Z927⟩,⟨(R u45 Z1892 45),Z6332,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u49 Z2694 49),Z3582⟩,⟨⟨Z1102,Z5203,Z1102,Z1102⟩,⟨Z2057,(R (R Z6849 u30 30) u94 94),Z2057,Z2057⟩,Z2841,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3831,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1114,Z5214,Z1114,Z1114⟩,⟨(R Z2072 u8 8),(R (R Z6908 u30 30) u94 94),(R Z2072 u8 8),(R Z2072 u8 8)⟩,(R u24 Z2850 24)⟩,⟨⟨(R u1 Z201 1),Z4236,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1355 u92 92) u94 94),Z5438,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u109 Z2320 109),(R (R (R Z7604 u30 30) u64 64) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u43 Z525 43),(R (R Z4786 u8 8) u72 72),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1676 u88 88) u92 92),Z5871,(R (R Z1676 u88 88) u92 92),(R (R Z1676 u88 88) u92 92)⟩,(R u113 Z2518 113),Z3326⟩,⟨⟨Z934,(R (R Z4892 u8 8) u72 72),Z934,Z934⟩,⟨(R u109 Z1918 109),(R (R Z6366 u30 30) u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2713 113),Z3591⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1190 87),Z5266,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z2101 u72 72),(R (R (R Z7144 u30 30) u64 64) u94 94),(R Z2101 u72 72),(R Z2101 u72 72)⟩,(R Z2888 u88 88)⟩,⟨⟨(R Z268 u8 8),Z4444,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1480,Z5505,Z1480,Z1480⟩,⟨(R u45 Z2336 45),(R (R Z7777 u30 30) u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3186⟩,⟨⟨(R Z665 u78 78),(R (R Z4807 u8 8) u72 72),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1772,Z6032,Z1772,Z1772⟩,(R u113 Z2552 113),Z3417⟩,⟨⟨Z991,(R Z5082 u78 78),Z991,Z991⟩,⟨Z1964,(R (R (R Z6536 u30 30) u92 92) u94 94),Z1964,Z1964⟩,Z2757,Z3654⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4007 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 (R (R Z1224 u8 8) u23 23) 24),Z5306,(R u24 (R (R Z1224 u8 8) u23 23) 24),(R u24 (R (R Z1224 u8 8) u23 23) 24)⟩,⟨Z2201,(R (R (R Z7366 u16 16) u30 30) u94 94),Z2201,Z2201⟩,(R Z2972 u60 60)⟩,⟨⟨Z318,Z4652,Z318,Z318⟩,⟨Z1572,Z5711,Z1572,Z1572⟩,(R u109 (R u107 Z2409 107) 109),Z3239⟩,⟨⟨(R Z775 u75 75),(R (R Z4852 u8 8) u72 72),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u107 Z1828 107),(R Z6168 u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2617 113),Z3496⟩,⟨⟨Z1018,(R Z5143 u78 78),Z1018,Z1018⟩,⟨Z1990,(R (R Z6582 u30 30) u94 94),Z1990,Z1990⟩,Z2780,Z3733⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4042 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1309,Z5382,Z1309,Z1309⟩,⟨(R u107 Z2235 107),(R (R Z7457 u30 30) u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4766 u8 8) u72 72) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1610 91),Z5779,(R u91 Z1610 91),(R u91 Z1610 91)⟩,(R u49 Z2491 49),Z3299⟩,⟨⟨Z894,(R (R Z4870 u8 8) u72 72),Z894,Z894⟩,⟨Z1873,(R (R (R Z6260 u16 16) u30 30) u94 94),Z1873,Z1873⟩,(R u124 Z2668 124),Z3551⟩,⟨⟨(R u87 Z1072 87),(R Z5174 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2043,Z6678,Z2043,Z2043⟩,(R u87 Z2817 87),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1140,Z5221,Z1140,Z1140⟩,⟨Z2080,(R (R Z6983 u30 30) u94 94),Z2080,Z2080⟩,(R u24 Z2859 24)⟩,⟨⟨(R u65 Z221 65),Z4252,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u91 Z1397 91),Z5459,(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u109 Z2324 109),(R (R (R Z7704 u30 30) u64 64) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u109 Z3147 109)⟩,⟨⟨(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),(R (R Z4792 u8 8) u72 72),(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5974,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2524 49),Z3353⟩,⟨⟨(R Z959 u23 23),(R (R Z4897 u8 8) u72 72),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u109 Z1931 109),Z6388,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2720 113),Z3613⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z3980 u8 8) u72 72) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1194 87),Z5271,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7239 u30 30) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2892 u88 88)⟩,⟨⟨Z272,Z4533,Z272,Z272⟩,⟨(R Z1491 u30 30),Z5603,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2356 109),(R (R Z7783 u30 30) u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3201⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4812 u8 8) u72 72),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1778,(R (R Z6066 u30 30) u94 94),Z1778,Z1778⟩,(R u113 Z2556 113),Z3454⟩,⟨⟨(R u24 Z996 24),(R Z5087 u78 78),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1973,(R Z6550 u92 92),Z1973,Z1973⟩,Z2768,Z3672⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4016 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1254,Z5347,Z1254,Z1254⟩,⟨(R Z2205 u108 108),(R Z7401 u92 92),(R Z2205 u108 108),(R Z2205 u108 108)⟩,Z2978⟩,⟨⟨(R (R Z325 u8 8) u23 23),(R (R (R Z4751 u8 8) u72 72) u78 78),(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨Z1588,Z5741,Z1588,Z1588⟩,Z2435,(R Z3260 u123 123)⟩,⟨⟨Z813,(R (R Z4857 u8 8) u72 72),Z813,Z813⟩,⟨Z1849,(R (R Z6198 u30 30) u94 94),Z1849,Z1849⟩,(R Z2649 u60 60),Z3505⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R Z5148 u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1994,(R (R Z6590 u30 30) u94 94),Z1994,Z1994⟩,Z2784,Z3758⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4126 u78 78),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1316,Z5396,Z1316,Z1316⟩,⟨(R u43 Z2247 43),(R Z7526 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u124 (R (R Z3100 u92 92) u123 123) 124)⟩,⟨⟨Z466,(R (R Z4771 u8 8) u72 72),Z466,Z466⟩,⟨Z1614,Z5792,Z1614,Z1614⟩,(R u113 Z2506 113),Z3304⟩,⟨⟨Z907,(R (R Z4875 u8 8) u72 72),Z907,Z907⟩,⟨Z1882,(R Z6310 u92 92),Z1882,Z1882⟩,Z2673,Z3559⟩,⟨⟨(R u87 Z1083 87),(R Z5186 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2048,(R Z6698 u64 64),Z2048,Z2048⟩,(R u87 Z2823 87),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3874,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1145 u88 88) u94 94),Z5243,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2087,(R (R Z7003 u30 30) u94 94),Z2087,Z2087⟩,Z2869⟩,⟨⟨(R u65 Z231 65),Z4306,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R (R u91 (R Z1411 u75 75) 91) u92 92) u123 123),Z5482,(R (R (R u91 (R Z1411 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1411 u75 75) 91) u92 92) u123 123)⟩,⟨(R u109 Z2328 109),(R (R (R Z7739 u30 30) u92 92) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3158⟩,⟨⟨(R u45 Z622 45),(R (R Z4797 u8 8) u72 72),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1742,(R Z5992 u92 92),Z1742,Z1742⟩,(R u49 Z2528 49),Z3373⟩,⟨⟨(R u91 Z970 91),(R Z5057 u78 78),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1946,(R (R Z6416 u30 30) u94 94),Z1946,Z1946⟩,Z2734,Z3619⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3990 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u87 Z1198 87) u88 88),Z5276,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2172,(R (R Z7263 u30 30) u94 94),Z2172,Z2172⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4557,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1507,Z5612,Z1507,Z1507⟩,⟨(R u109 Z2361 109),(R (R Z7788 u30 30) u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3208 u94 94)⟩,⟨⟨(R Z746 u16 16),(R (R Z4832 u8 8) u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1782,Z6092,Z1782,Z1782⟩,(R u49 Z2576 49),Z3460⟩,⟨⟨(R u24 Z1001 24),(R Z5094 u78 78),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1982,(R Z6562 u92 92),Z1982,Z1982⟩,Z2772,Z3689⟩⟩,⟨⟨⟨Z88,(R (R Z4029 u8 8) u72 72),Z88,Z88⟩,⟨(R u91 Z1283 91),Z5371,(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R u43 Z2213 43),(R (R Z7435 u30 30) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u124 Z2985 124)⟩,⟨⟨(R u87 Z343 87),(R (R (R Z4757 u8 8) u72 72) u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1602,Z5748,Z1602,Z1602⟩,(R (R Z2459 u16 16) u64 64),(R u124 Z3291 124)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4861 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1856,Z6214,Z1856,Z1856⟩,(R Z2654 u60 60),Z3521⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R Z5155 u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2006,(R (R (R Z6597 u30 30) u64 64) u94 94),Z2006,Z2006⟩,Z2795,Z3762⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R Z4152 u78 78),(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨Z1323,Z5411,Z1323,Z1323⟩,⟨(R u45 Z2311 45),(R (R Z7579 u30 30) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3105⟩,⟨⟨(R Z480 u12 12),(R (R Z4776 u8 8) u72 72),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u87 Z1618 87),Z5828,(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u113 Z2510 113),(R u124 Z3308 124)⟩,⟨⟨Z923,(R (R Z4879 u8 8) u72 72),Z923,Z923⟩,⟨(R Z1888 u108 108),Z6318,(R Z1888 u108 108),(R Z1888 u108 108)⟩,(R u49 Z2682 49),Z3569⟩,⟨⟨(R u24 Z1098 24),Z5198,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2052,(R Z6792 u64 64),Z2052,Z2052⟩,(R u87 Z2833 87),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1186 87),Z5259,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z2097 u72 72),(R (R Z7007 u30 30) u94 94),(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z2877⟩,⟨⟨Z244,Z4344,Z244,Z244⟩,⟨(R (R (R Z1436 u12 12) u27 27) u60 60),Z5495,(R (R (R Z1436 u12 12) u27 27) u60 60),(R (R (R Z1436 u12 12) u27 27) u60 60)⟩,⟨(R u45 Z2332 45),(R (R Z7772 u30 30) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u109 Z659 109),(R (R Z4803 u8 8) u72 72),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1755,Z6010,Z1755,Z1755⟩,(R u49 Z2532 49),Z3382⟩,⟨⟨(R u87 Z981 87),(R Z5078 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1955,Z6436,Z1955,Z1955⟩,Z2750,Z3635⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3999 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1216 24),Z5291,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2178,(R (R (R Z7344 u16 16) u30 30) u94 94),Z2178,Z2178⟩,Z2952⟩,⟨⟨(R Z298 u78 78),Z4582,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1514 u94 94),Z5645,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z7793 u30 30) u64 64) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3232 u64 64)⟩,⟨⟨Z752,(R (R Z4837 u8 8) u72 72),Z752,Z752⟩,⟨(R u107 Z1815 107),(R (R Z6136 u30 30) u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2604 113),Z3489⟩,⟨⟨Z1005,(R Z5117 u78 78),Z1005,Z1005⟩,⟨Z1986,(R (R Z6574 u30 30) u94 94),Z1986,Z1986⟩,Z2776,Z3710⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4033 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z1292 91),Z5375,(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u43 Z2222 43),(R (R Z7453 u30 30) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2989⟩,⟨⟨Z406,(R (R (R Z4761 u8 8) u72 72) u78 78),Z406,Z406⟩,⟨(R u87 Z1606 87),Z5763,(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R Z2483 u108 108),(R u124 Z3295 124)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4866 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1866,(R Z6236 u16 16),Z1866,Z1866⟩,(R u124 Z2662 124),Z3545⟩,⟨⟨(R Z1065 u23 23),(R Z5161 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2021,(R Z6626 u64 64),Z2021,Z2021⟩,(R Z2810 u23 23),Z3769⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4214,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1342,Z5432,Z1342,Z1342⟩,⟨(R u109 Z2315 109),(R (R Z7600 u30 30) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u76 Z499 76),(R (R Z4780 u8 8) u72 72),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1661,Z5856,Z1661,Z1661⟩,(R u113 Z2514 113),Z3318⟩,⟨⟨Z930,(R (R Z4885 u8 8) u72 72),Z930,Z930⟩,⟨(R u45 Z1899 45),Z6338,(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u49 Z2699 49),Z3583⟩,⟨⟨Z1105,Z5204,Z1105,Z1105⟩,⟨Z2060,(R (R Z6850 u30 30) u94 94),Z2060,Z2060⟩,Z2843,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3845,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1127,Z5216,Z1127,Z1127⟩,⟨Z2076,(R (R (R Z6923 u16 16) u30 30) u94 94),Z2076,Z2076⟩,Z2852⟩,⟨⟨(R u1 Z206 1),Z4238,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1356 u92 92) u94 94),Z5439,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u109 Z2321 109),(R (R (R Z7688 u30 30) u92 92) u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u43 Z530 43),(R (R Z4788 u8 8) u72 72),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u94 94),Z5962,(R (R (R Z1677 u88 88) u92 92) u94 94),(R (R (R Z1677 u88 88) u92 92) u94 94)⟩,(R u113 Z2521 113),Z3328⟩,⟨⟨Z936,(R (R Z4893 u8 8) u72 72),Z936,Z936⟩,⟨(R u109 Z1924 109),(R (R Z6368 u30 30) u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2714 113),Z3593⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3884,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1191 87),Z5267,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2889 u88 88)⟩,⟨⟨(R Z269 u8 8),Z4449,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1481,Z5599,Z1481,Z1481⟩,⟨(R u45 Z2337 45),(R (R Z7778 u30 30) u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3189⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4808 u8 8) u72 72),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1774,Z6048,Z1774,Z1774⟩,(R u113 Z2553 113),Z3418⟩,⟨⟨Z993,(R Z5083 u78 78),Z993,Z993⟩,⟨Z1967,(R Z6542 u92 92),Z1967,Z1967⟩,Z2762,Z3661⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4008 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 (R (R Z1225 u8 8) u23 23) 24),Z5308,(R u24 (R (R Z1225 u8 8) u23 23) 24),(R u24 (R (R Z1225 u8 8) u23 23) 24)⟩,⟨(R Z2202 u108 108),(R (R (R Z7368 u16 16) u30 30) u94 94),(R Z2202 u108 108),(R Z2202 u108 108)⟩,(R u124 Z2973 124)⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z4656,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1575,Z5712,Z1575,Z1575⟩,(R u109 (R u107 Z2419 107) 109),Z3241⟩,⟨⟨(R Z776 u75 75),(R (R Z4853 u8 8) u72 72),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u107 Z1830 107),Z6174,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R Z2626 u123 123),Z3498⟩,⟨⟨Z1019,(R Z5144 u78 78),Z1019,Z1019⟩,⟨Z1991,(R (R Z6584 u30 30) u94 94),Z1991,Z1991⟩,Z2781,Z3735⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4044 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1310,Z5386,Z1310,Z1310⟩,⟨(R (R (R u107 (R Z2241 u75 75) 107) u108 108) u123 123),(R (R Z7459 u30 30) u94 94),(R (R (R u107 (R Z2241 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2241 u75 75) 107) u108 108) u123 123)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4767 u8 8) u72 72) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u91 Z1611 91),Z5781,(R u91 Z1611 91),(R u91 Z1611 91)⟩,(R u49 Z2492 49),(R u124 Z3301 124)⟩,⟨⟨Z904,(R (R Z4871 u8 8) u72 72),Z904,Z904⟩,⟨Z1875,(R Z6280 u16 16),Z1875,Z1875⟩,(R u124 Z2669 124),Z3553⟩,⟨⟨Z1076,(R Z5178 u78 78),Z1076,Z1076⟩,⟨Z2044,Z6684,Z2044,Z2044⟩,Z2818,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1142 u88 88) u94 94),Z5236,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2081,(R (R (R Z6992 u30 30) u92 92) u94 94),Z2081,Z2081⟩,(R Z2861 u64 64)⟩,⟨⟨(R u65 Z225 65),Z4272,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R u91 Z1408 91) u92 92) u123 123),Z5475,(R (R (R u91 Z1408 91) u92 92) u123 123),(R (R (R u91 Z1408 91) u92 92) u123 123)⟩,⟨(R u109 Z2325 109),(R (R (R Z7733 u30 30) u92 92) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 Z3150 109)⟩,⟨⟨(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),(R (R Z4793 u8 8) u72 72),(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5980,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2525 49),Z3357⟩,⟨⟨(R Z960 u27 27),(R (R Z4899 u8 8) u72 72),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u109 Z1936 109),Z6390,(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u113 Z2725 113),Z3614⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3982 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u87 Z1195 87) u88 88),Z5272,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z7248 u30 30) u92 92) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z273 u8 8),Z4535,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1503,Z5604,Z1503,Z1503⟩,⟨(R u109 Z2357 109),(R (R Z7784 u30 30) u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3205⟩,⟨⟨(R Z696 u30 30),(R (R Z4827 u8 8) u72 72),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1779,(R (R Z6068 u30 30) u94 94),Z1779,Z1779⟩,(R u113 Z2557 113),Z3455⟩,⟨⟨Z997,(R Z5089 u78 78),Z997,Z997⟩,⟨Z1976,(R Z6552 u92 92),Z1976,Z1976⟩,Z2769,Z3675⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4020 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1275 u27 27),Z5348,(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2206,Z7406,Z2206,Z2206⟩,Z2979⟩,⟨⟨(R u87 Z340 87),(R (R (R Z4752 u8 8) u72 72) u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u91 Z1599 91),Z5743,(R u91 Z1599 91),(R u91 Z1599 91)⟩,(R Z2456 u64 64),Z3261⟩,⟨⟨(R u76 Z822 76),(R (R Z4858 u8 8) u72 72),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1850,(R (R Z6200 u30 30) u94 94),Z1850,Z1850⟩,(R Z2650 u60 60),Z3506⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R Z5149 u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1995,(R (R Z6592 u30 30) u94 94),Z1995,Z1995⟩,Z2785,Z3759⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4130 u78 78),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1317,Z5406,Z1317,Z1317⟩,⟨(R u45 Z2300 45),(R (R Z7532 u30 30) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u124 (R (R (R Z3101 u92 92) u108 108) u123 123) 124)⟩,⟨⟨Z476,(R (R Z4773 u8 8) u72 72),Z476,Z476⟩,⟨(R u91 (R u87 Z1615 87) 91),Z5795,(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,(R u113 Z2507 113),Z3305⟩,⟨⟨Z908,(R (R Z4876 u8 8) u72 72),Z908,Z908⟩,⟨(R Z1884 u108 108),(R Z6312 u92 92),(R Z1884 u108 108),(R Z1884 u108 108)⟩,(R u124 Z2674 124),Z3560⟩,⟨⟨Z1093,(R Z5189 u78 78),Z1093,Z1093⟩,⟨Z2049,(R Z6708 u64 64),Z2049,Z2049⟩,(R u87 Z2828 87),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1146 u94 94),Z5245,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2089,(R (R Z7004 u30 30) u94 94),Z2089,Z2089⟩,Z2871⟩,⟨⟨(R u65 Z232 65),Z4308,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u91 (R Z1412 u75 75) 91) u123 123),Z5483,(R (R u91 (R Z1412 u75 75) 91) u123 123),(R (R u91 (R Z1412 u75 75) 91) u123 123)⟩,⟨Z2329,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u94 94),Z2329,Z2329⟩,(R Z3179 u64 64)⟩,⟨⟨(R u45 Z628 45),(R (R Z4798 u8 8) u72 72),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1745,(R (R Z5994 u30 30) u94 94),Z1745,Z1745⟩,(R u49 Z2529 49),Z3375⟩,⟨⟨(R u91 Z971 91),(R Z5058 u78 78),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1947,Z6424,Z1947,Z1947⟩,Z2745,Z3620⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3992 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u87 Z1199 87) u88 88),Z5280,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2175,(R (R (R Z7264 u30 30) u64 64) u94 94),Z2175,Z2175⟩,(R u113 Z2937 113)⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4564,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1509,Z5620,Z1509,Z1509⟩,⟨(R u109 Z2363 109),(R (R (R Z7790 u30 30) u64 64) u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3209 u94 94)⟩,⟨⟨(R Z747 u16 16),(R (R Z4833 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1784,Z6102,Z1784,Z1784⟩,(R u49 Z2579 49),Z3462⟩,⟨⟨(R u24 Z1002 24),(R Z5095 u78 78),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1983,(R (R Z6566 u64 64) u92 92),Z1983,Z1983⟩,Z2773,Z3694⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4030 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z1284 91),Z5372,(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R u43 Z2214 43),(R (R (R Z7444 u30 30) u92 92) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u124 Z2986 124)⟩,⟨⟨Z344,(R (R (R Z4758 u8 8) u72 72) u78 78),Z344,Z344⟩,⟨(R u91 (R u87 Z1603 87) 91),Z5749,(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,(R (R Z2460 u16 16) u64 64),Z3292⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4862 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1858,Z6216,Z1858,Z1858⟩,(R u124 Z2659 124),Z3522⟩,⟨⟨Z1042,(R Z5157 u78 78),Z1042,Z1042⟩,⟨Z2017,(R (R (R Z6598 u30 30) u64 64) u94 94),Z2017,Z2017⟩,Z2801,Z3763⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4164 u78 78),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1327,Z5413,Z1327,Z1327⟩,⟨(R u45 Z2312 45),(R (R (R Z7588 u30 30) u92 92) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z483 u12 12),(R (R Z4777 u8 8) u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1625,Z5830,Z1625,Z1625⟩,(R u113 Z2511 113),(R u124 Z3309 124)⟩,⟨⟨Z924,(R (R Z4881 u8 8) u72 72),Z924,Z924⟩,⟨(R Z1889 u108 108),Z6320,(R Z1889 u108 108),(R Z1889 u108 108)⟩,(R u49 Z2687 49),Z3570⟩,⟨⟨(R u24 Z1099 24),Z5199,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2054,(R (R (R Z6839 u30 30) u92 92) u94 94),Z2054,Z2054⟩,Z2834,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3880,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1187 87),Z5260,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z2098 u72 72),(R (R (R Z7008 u30 30) u64 64) u94 94),(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z2878⟩,⟨⟨Z247,Z4350,Z247,Z247⟩,⟨(R (R (R Z1437 u12 12) u27 27) u60 60),Z5498,(R (R (R Z1437 u12 12) u27 27) u60 60),(R (R (R Z1437 u12 12) u27 27) u60 60)⟩,⟨(R u45 Z2333 45),(R (R Z7774 u30 30) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3183 u30 30)⟩,⟨⟨(R u109 Z660 109),(R (R Z4804 u8 8) u72 72),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1756,Z6014,Z1756,Z1756⟩,(R u113 Z2549 113),Z3385⟩,⟨⟨(R u91 Z982 91),(R Z5079 u78 78),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1956,Z6444,Z1956,Z1956⟩,Z2754,Z3639⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4000 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1219 24),Z5298,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2180,(R (R (R (R Z7353 u16 16) u30 30) u92 92) u94 94),Z2180,Z2180⟩,Z2963⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4584,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R Z1515 u94 94),Z5646,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7795 u30 30) u64 64) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z758,(R (R Z4849 u8 8) u72 72),Z758,Z758⟩,⟨(R u107 Z1818 107),Z6148,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2605 113),Z3491⟩,⟨⟨(R u24 Z1006 24),(R Z5122 u78 78),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1987,(R (R Z6576 u30 30) u94 94),Z1987,Z1987⟩,Z2777,Z3712⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4034 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1293 91),Z5376,(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u43 Z2223 43),(R (R Z7454 u30 30) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2990⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4762 u8 8) u72 72) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u87 Z1607 87),Z5764,(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R Z2484 u108 108),(R u124 Z3296 124)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4867 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1867,(R Z6240 u16 16),Z1867,Z1867⟩,(R u124 Z2663 124),Z3546⟩,⟨⟨(R Z1068 u23 23),(R Z5167 u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2028,Z6640,Z2028,Z2028⟩,(R Z2811 u23 23),Z3773⟩⟩,⟨⟨⟨Z194,Z4216,Z194,Z194⟩,⟨Z1343,Z5434,Z1343,Z1343⟩,⟨(R u109 Z2316 109),(R (R Z7601 u30 30) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u76 Z500 76),(R (R Z4782 u8 8) u72 72),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),Z5864,(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,(R u113 Z2515 113),Z3322⟩,⟨⟨Z931,(R (R Z4888 u8 8) u72 72),Z931,Z931⟩,⟨(R u45 Z1904 45),(R Z6346 u64 64),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u49 Z2700 49),Z3585⟩,⟨⟨(R u24 Z1107 24),Z5207,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2061,(R (R Z6851 u30 30) u94 94),Z2061,Z2061⟩,(R u24 Z2844 24),Z3827⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26653 ok26653)
