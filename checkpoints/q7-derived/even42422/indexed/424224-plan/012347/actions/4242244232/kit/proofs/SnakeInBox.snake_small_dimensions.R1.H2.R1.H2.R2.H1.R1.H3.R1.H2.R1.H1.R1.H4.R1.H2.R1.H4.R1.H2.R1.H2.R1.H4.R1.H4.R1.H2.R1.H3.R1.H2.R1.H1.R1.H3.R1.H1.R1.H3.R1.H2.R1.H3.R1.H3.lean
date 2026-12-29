import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s29537 : Store4 := (node (node (node (node (node (node (lf 5639) (lf 201065) (lf 15968447265848) (lf 5639)) (node (lf 15965644998792) (lf 14589757504540) (lf 15965644998792) (lf 15965644998792)) (node (lf 35395) (lf 8740317266225206) (lf 35395) (lf 35395)) (node (lf 8460291869348008) (lf 13081970244668) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 11279883) (lf 26221245468) (lf 11279883) (lf 11279883)) (node (lf 14914706987) (lf 17070110579740) (lf 14914706987) (lf 14914706987)) (node (lf 106063) (lf 25269675580) (lf 106063) (lf 106063)) (node (lf 32409244369) (lf 8315214016566292) (lf 32409244369) (lf 32409244369))) (node (node (lf 40185491) (lf 13426116558906) (lf 40185491) (lf 40185491)) (node (lf 7664854567) (lf 6556135522326568) (lf 7664854567) (lf 7664854567)) (node (lf 126681) (lf 15964429144072) (lf 126681) (lf 126681)) (node (lf 65919677) (lf 16792827258940) (lf 65919677) (lf 65919677))) (node (node (lf 25812090008) (lf 11565293129752) (lf 25812090008) (lf 25812090008)) (node (lf 96829) (lf 8739491290320940) (lf 96829) (lf 96829)) (node (lf 124651) (lf 16375136443412) (lf 124651) (lf 124651)) (node (lf 219437) (lf 8174891796815914) (lf 219437) (lf 219437)))) (node (node (node (lf 6836920372497540) (lf 213369) (lf 8319479992864828) (lf 6836920372497540)) (node (lf 88621) (lf 13217241782300) (lf 88621) (lf 88621)) (node (lf 15694935983236) (lf 8739905486232634) (lf 15694935983236) (lf 15694935983236)) (node (lf 121453) (lf 16386947603564) (lf 121453) (lf 121453))) (node (node (lf 73231) (lf 13423424854046) (lf 73231) (lf 73231)) (node (lf 29647405) (lf 6767240414255134) (lf 29647405) (lf 29647405)) (node (lf 16383207117966) (lf 14522669618212) (lf 16383207117966) (lf 16383207117966)) (node (lf 64349875) (lf 15962810118164) (lf 64349875) (lf 64349875))) (node (node (lf 9857679021582344) (lf 14594751899712) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 16929599868054) (lf 6768203829113896) (lf 16929599868054) (lf 16929599868054)) (node (lf 111317) (lf 6274518809596936) (lf 111317) (lf 111317)) (node (lf 203659) (lf 8596691142857764) (lf 203659) (lf 203659))) (node (node (lf 15691170269858) (lf 13764315339800) (lf 15691170269858) (lf 15691170269858)) (node (lf 8740697655) (lf 13768878748718) (lf 8740697655) (lf 8740697655)) (node (lf 62247653) (lf 11704359474212) (lf 62247653) (lf 62247653)) (node (lf 209815) (lf 8386822664648746) (lf 209815) (lf 209815)))) (node (node (node (lf 6907426824589445) (lf 205185) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 25412589221) (lf 12806265531420) (lf 25412589221) (lf 25412589221)) (node (lf 14112033289) (lf 8458843629594688) (lf 14112033289) (lf 14112033289)) (node (lf 29150799) (lf 8385994272825358) (lf 29150799) (lf 29150799))) (node (node (lf 21258767) (lf 13426111840296) (lf 21258767) (lf 21258767)) (node (lf 14444051) (lf 12528171117598) (lf 14444051) (lf 14444051)) (node (lf 63283913) (lf 9776991837192) (lf 63283913) (lf 63283913)) (node (lf 62071) (lf 12254120535076) (lf 62071) (lf 62071))) (node (node (lf 41760395) (lf 16520374444110) (lf 41760395) (lf 41760395)) (node (lf 16257413673) (lf 8740315387177000) (lf 16257413673) (lf 16257413673)) (node (lf 63051) (lf 7331286930716680) (lf 63051) (lf 63051)) (node (lf 214297) (lf 12941289091108) (lf 214297) (lf 214297))) (node (node (lf 6587436581) (lf 7471889128649752) (lf 6587436581) (lf 6587436581)) (node (lf 8470158879) (lf 17069305270318) (lf 8470158879) (lf 8470158879)) (node (lf 64869095) (lf 22853742634) (lf 64869095) (lf 64869095)) (node (lf 216393) (lf 16378886647856) (lf 216393) (lf 216393)))) (node (node (node (lf 6558215) (lf 13426107645976) (lf 6558215) (lf 6558215)) (node (lf 8316454338906252) (lf 25789759516) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 8177095005538440) (lf 8740320487450702) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 15195755089) (lf 15964432289812) (lf 15195755089) (lf 15195755089))) (node (node (lf 7614997) (lf 32263430190) (lf 7614997) (lf 7614997)) (node (lf 30702131) (lf 13765121708062) (lf 30702131) (lf 30702131)) (node (lf 32939281045) (lf 9776433994760) (lf 32939281045) (lf 32939281045)) (node (lf 6777679273082794040) (lf 12255731147824) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 19662099983374) (lf 16513104885784) (lf 19662099983374) (lf 19662099983374)) (node (lf 25685227163) (lf 7049679344792620) (lf 25685227163) (lf 25685227163)) (node (lf 110752) (lf 13075796229134) (lf 110752) (lf 110752)) (node (lf 198949) (lf 8601364067310628) (lf 198949) (lf 198949))) (node (node (lf 7663276553) (lf 17062862821400) (lf 7663276553) (lf 7663276553)) (node (lf 17071673) (lf 13218587115574) (lf 17071673) (lf 17071673)) (node (lf 6489412817325690920) (lf 16241455585328) (lf 6489412817325690920) (lf 6489412817325690920)) (node (lf 214357) (lf 16791473516594) (lf 214357) (lf 214357))))) (node (node (node (node (lf 75397) (lf 209257) (lf 16386939738168) (lf 75397)) (node (lf 7931189803) (lf 22560657436) (lf 7931189803) (lf 7931189803)) (node (lf 104131) (lf 7261199774810170) (lf 104131) (lf 104131)) (node (lf 29153899) (lf 16243066198076) (lf 29153899) (lf 29153899))) (node (node (lf 53287563) (lf 26894700572) (lf 53287563) (lf 53287563)) (node (lf 14910508559) (lf 6063278089326622) (lf 14910508559) (lf 14910508559)) (node (lf 11757088458443790) (lf 31193897064) (lf 11757088458443790) (lf 11757088458443790)) (node (lf 32408720049) (lf 6626776460582932) (lf 32408720049) (lf 32408720049))) (node (node (lf 41758343) (lf 14182433463354) (lf 41758343) (lf 41758343)) (node (lf 5588619561984091174) (lf 7259822969346088) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 108183) (lf 5992631513925640) (lf 108183) (lf 108183)) (node (lf 65657020) (lf 6203878945082404) (lf 65657020) (lf 65657020))) (node (node (lf 26147) (lf 11840163174424) (lf 26147) (lf 26147)) (node (lf 16021021) (lf 17065547175980) (lf 16021021) (lf 16021021)) (node (lf 124579) (lf 22859028522) (lf 124579) (lf 124579)) (node (lf 214325) (lf 6626916852327466) (lf 214325) (lf 214325)))) (node (node (node (lf 18092549) (lf 199555) (lf 7331843934292030) (lf 18092549)) (node (lf 8199099941) (lf 14591636559900) (lf 8199099941) (lf 8199099941)) (node (lf 20746823) (lf 13769685110848) (lf 20746823) (lf 20746823)) (node (lf 32408721069) (lf 11428945218574) (lf 32408721069) (lf 32408721069))) (node (node (lf 20725263) (lf 13426109218846) (lf 20725263) (lf 20725263)) (node (lf 29655601) (lf 7470927861274654) (lf 29655601) (lf 29655601)) (node (lf 10892384841) (lf 14525353983012) (lf 10892384841) (lf 10892384841)) (node (lf 125557) (lf 6697969839011860) (lf 125557) (lf 125557))) (node (node (lf 7610840062175368) (lf 17068653080640) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 31748663) (lf 7050091124785192) (lf 31748663) (lf 31748663)) (node (lf 111305) (lf 12112896221192) (lf 111305) (lf 111305)) (node (lf 222127) (lf 6697147352768548) (lf 222127) (lf 222127))) (node (node (lf 85543) (lf 16513104895000) (lf 85543) (lf 85543)) (node (lf 8740695599) (lf 16517668303918) (lf 8740695599) (lf 8740695599)) (node (lf 64346853) (lf 12941310064676) (lf 64346853) (lf 64346853)) (node (lf 217409) (lf 8601227433662506) (lf 217409) (lf 217409)))) (node (node (node (lf 18616839) (lf 26212317208) (lf 18616839) (lf 18616839)) (node (lf 31855040141) (lf 14180660309020) (lf 31855040141) (lf 31855040141)) (node (lf 5912387943877872648) (lf 17069305272392) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 32409243343) (lf 8316450161850382) (lf 32409243343) (lf 32409243343))) (node (node (lf 18702447680520) (lf 13217242578988) (lf 18702447680520) (lf 18702447680520)) (node (lf 32664022707) (lf 6768202486936606) (lf 32664022707) (lf 32664022707)) (node (lf 42515) (lf 11701137200136) (lf 42515) (lf 42515)) (node (lf 60983) (lf 16789606033444) (lf 60983) (lf 60983))) (node (node (lf 12803069781130) (lf 17074693664880) (lf 12803069781130) (lf 12803069781130)) (node (lf 95803) (lf 23105395756) (lf 95803) (lf 95803)) (node (lf 108235) (lf 6909211901459464) (lf 108235) (lf 108235)) (node (lf 211229) (lf 16377276035108) (lf 211229) (lf 211229))) (node (node (lf 7663276583) (lf 13214560583704) (lf 7663276583) (lf 7663276583)) (node (lf 25954186935) (lf 33317492782) (lf 25954186935) (lf 25954186935)) (node (lf 62770855) (lf 14316504916010) (lf 62770855) (lf 62770855)) (node (lf 215373) (lf 8316454725253168) (lf 215373) (lf 215373)))) (node (node (node (lf 19157513) (lf 14590446446616) (lf 19157513) (lf 19157513)) (node (lf 6589011471) (lf 17068231524380) (lf 6589011471) (lf 6589011471)) (node (lf 104011) (lf 14519709476872) (lf 104011) (lf 104011)) (node (lf 15195742769) (lf 6203739358644244) (lf 15195742769) (lf 15195742769))) (node (node (lf 28628560531) (lf 13768365740086) (lf 28628560531) (lf 28628560531)) (node (lf 16020005) (lf 8739489411272734) (lf 16020005) (lf 16020005)) (node (lf 16796195850388) (lf 10188750858248) (lf 16796195850388) (lf 16796195850388)) (node (lf 17144231350488) (lf 16791216646192) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 25677872783) (lf 10878090492952) (lf 25677872783) (lf 25677872783)) (node (lf 33738290859) (lf 8457054238831660) (lf 33738290859) (lf 33738290859)) (node (lf 54887) (lf 21513705492) (lf 54887) (lf 54887)) (node (lf 208165) (lf 8174891259944998) (lf 208165) (lf 208165))) (node (node (lf 22726658697) (lf 8458838260885528) (lf 22726658697) (lf 22726658697)) (node (lf 17068593) (lf 8738942876680246) (lf 17068593) (lf 17068593)) (node (lf 32407670441) (lf 12943189112882) (lf 32407670441) (lf 32407670441)) (node (lf 214359) (lf 8597929972496434) (lf 214359) (lf 214359))))) (node (node (node (node (lf 75399) (lf 204141) (lf 8386962519522364) (lf 75399)) (node (lf 5372023466279846922) (lf 22568521756) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 10353936901) (lf 13768879804474) (lf 10353936901) (lf 10353936901)) (node (lf 65919723) (lf 16243334633534) (lf 65919723) (lf 65919723))) (node (node (lf 44906123) (lf 28496930844) (lf 44906123) (lf 44906123)) (node (lf 15179472429) (lf 6766965536346142) (lf 15179472429) (lf 15179472429)) (node (lf 32132931275) (lf 14521860114452) (lf 32132931275) (lf 32132931275)) (node (lf 16593399697584) (lf 12251945788436) (lf 16593399697584) (lf 16593399697584))) (node (node (lf 78361) (lf 17068651507770) (lf 78361) (lf 78361)) (node (lf 25683650215) (lf 12529507523624) (lf 25683650215) (lf 25683650215)) (node (lf 16934037458070) (lf 5992768952880136) (lf 16934037458070) (lf 16934037458070)) (node (lf 26267245665342) (lf 6204153822991396) (lf 26267245665342) (lf 26267245665342))) (node (node (lf 91811) (lf 7048714587756568) (lf 91811) (lf 91811)) (node (lf 8740166173) (lf 8458840945240108) (lf 8740166173) (lf 8740166173)) (node (lf 27576901) (lf 25543383102) (lf 27576901) (lf 27576901)) (node (lf 214327) (lf 12942094397482) (lf 214327) (lf 214327)))) (node (node (node (lf 43324037) (lf 211867) (lf 8601230118017086) (lf 43324037)) (node (lf 14642600485) (lf 24979725340) (lf 14642600485) (lf 14642600485)) (node (lf 60661447) (lf 8739493974675520) (lf 60661447) (lf 60661447)) (node (lf 63298221) (lf 16376747580430) (lf 63298221) (lf 63298221))) (node (node (lf 21243958406) (lf 14590448019486) (lf 21243958406) (lf 21243958406)) (node (lf 32397157037) (lf 12803044301854) (lf 32397157037) (lf 32397157037)) (node (lf 29663823) (lf 14525087119402) (lf 29663823) (lf 29663823)) (node (lf 64349909) (lf 8316588406111252) (lf 64349909) (lf 64349909))) (node (node (lf 14864921995400) (lf 16519569137736) (lf 14864921995400) (lf 14864921995400)) (node (lf 16255315481) (lf 8457466018824232) (lf 16255315481) (lf 16255315481)) (node (lf 56988313) (lf 8174887233413128) (lf 56988313) (lf 56988313)) (node (lf 208137) (lf 8385997225615396) (lf 208137) (lf 208137))) (node (node (lf 5299825134215644166) (lf 7049401782529048) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 17071663) (lf 14182002491438) (lf 17071663) (lf 17071663)) (node (lf 64342693) (lf 15964967063588) (lf 64342693) (lf 64342693)) (node (lf 200005) (lf 8315767530480688) (lf 200005) (lf 200005)))) (node (node (node (lf 43848327) (lf 13423423281176) (lf 43848327) (lf 43848327)) (node (lf 31856089741) (lf 13219120837660) (lf 31856089741) (lf 31856089741)) (node (lf 31325523593) (lf 8740319682144328) (lf 31325523593) (lf 31325523593)) (node (lf 32275027150) (lf 11291507836948) (lf 32275027150) (lf 32275027150))) (node (node (lf 75283) (lf 14591657289772) (lf 75283) (lf 75283)) (node (lf 16655124874386) (lf 8457052359783454) (lf 16655124874386) (lf 16655124874386)) (node (lf 108179) (lf 13075526745096) (lf 108179) (lf 108179)) (node (lf 64874167) (lf 22322114598) (lf 64874167) (lf 64874167))) (node (node (lf 9998691925767188) (lf 20413167640) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 8471209515) (lf 17065547160620) (lf 8471209515) (lf 8471209515)) (node (lf 128667) (lf 8177086256685064) (lf 128667) (lf 128667)) (node (lf 218397) (lf 8175715625236516) (lf 218397) (lf 218397))) (node (node (lf 14107824679) (lf 8738938850148376) (lf 14107824679) (lf 14107824679)) (node (lf 25819968694) (lf 17070915889198) (lf 25819968694) (lf 25819968694)) (node (lf 119401) (lf 16790406096938) (lf 119401) (lf 119401)) (node (lf 210255) (lf 8598067143015472) (lf 210255) (lf 210255)))) (node (node (node (lf 27022135941) (lf 26213891100) (lf 27022135941) (lf 27022135941)) (node (lf 14911036967) (lf 16519547359260) (lf 14911036967) (lf 14911036967)) (node (lf 16108059722890) (lf 28358809620) (lf 16108059722890) (lf 16108059722890)) (node (lf 29678161) (lf 6696320571557908) (lf 29678161) (lf 29678161))) (node (node (lf 28494080658) (lf 14182432414774) (lf 28494080658) (lf 28494080658)) (node (lf 30700069) (lf 7473264323501086) (lf 30700069) (lf 30700069)) (node (lf 42567) (lf 8172963088050184) (lf 42567) (lf 42567)) (node (lf 63035) (lf 16791485081650) (lf 63035) (lf 63035))) (node (node (lf 13078217176214) (lf 7469964983286808) (lf 13078217176214) (lf 13078217176214)) (node (lf 33738815147) (lf 7261197895761964) (lf 33738815147) (lf 33738815147)) (node (lf 120549) (lf 12251967808532) (lf 120549) (lf 120549)) (node (lf 207143) (lf 8175715893671974) (lf 207143) (lf 207143))) (node (node (lf 31317118601) (lf 11840967949340) (lf 31317118601) (lf 31317118601)) (node (lf 25954181793) (lf 8458017653690422) (lf 25954181793) (lf 25954181793)) (node (lf 33481411273) (lf 25269663800) (lf 33481411273) (lf 33481411273)) (node (lf 212315) (lf 8598067411450930) (lf 212315) (lf 212315))))) (node (node (node (node (lf 83595) (lf 216433) (lf 8317006091683900) (lf 83595)) (node (lf 16105367230114) (lf 17065010286620) (lf 16105367230114) (lf 16105367230114)) (node (lf 30791799493) (lf 14181197191226) (lf 30791799493) (lf 30791799493)) (node (lf 62772939) (lf 15970872643664) (lf 62772939) (lf 62772939))) (node (node (lf 23122482308) (lf 33328787484) (lf 23122482308) (lf 23122482308)) (node (lf 29647407) (lf 8737290388000798) (lf 29647407) (lf 29647407)) (node (lf 27836386959) (lf 14525349788692) (lf 27836386959) (lf 27836386959)) (node (lf 16593130201264) (lf 8386132517086228) (lf 16593130201264) (lf 16593130201264))) (node (node (lf 9857674860046344) (lf 26222827584) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 33201942183) (lf 14591099690024) (lf 33201942183) (lf 33201942183)) (node (lf 23374361) (lf 6696456399899656) (lf 23374361) (lf 23374361)) (node (lf 31777345) (lf 6696735035905060) (lf 31777345) (lf 31777345))) (node (node (lf 23264053893) (lf 8456089481795608) (lf 23264053893) (lf 23264053893)) (node (lf 49641133) (lf 13768341875758) (lf 49641133) (lf 49641133)) (node (lf 28625445) (lf 31717398636) (lf 28625445) (lf 28625445)) (node (lf 210235) (lf 16790399774762) (lf 210235) (lf 210235)))) (node (node (node (lf 51714693) (lf 219519) (lf 51714693) (lf 51714693)) (node (lf 10562741395806762) (lf 27669322780) (lf 10562741395806762) (lf 10562741395806762)) (node (lf 102985) (lf 17068231530560) (lf 102985) (lf 102985)) (node (lf 29679183) (lf 6696732083115022) (lf 29679183) (lf 29679183))) (node (node (lf 27690344070) (lf 17068644167710) (lf 27690344070) (lf 27690344070)) (node (lf 32262677160) (lf 17063668112414) (lf 32262677160) (lf 32262677160)) (node (lf 29663817) (lf 14525088692272) (lf 29663817) (lf 29663817)) (node (lf 64342741) (lf 8601361919826964) (lf 64342741) (lf 64342741))) (node (node (lf 7616011) (lf 28505319500) (lf 7616011) (lf 7616011)) (node (lf 14963225) (lf 14591099705384) (lf 14963225) (lf 14963225)) (node (lf 63069) (lf 13074970472456) (lf 63069) (lf 63069)) (node (lf 216337) (lf 6697284791723044) (lf 216337) (lf 216337))) (node (node (lf 15829951401634) (lf 8738251655375896) (lf 15829951401634) (lf 15829951401634)) (node (lf 16545335) (lf 26863505454) (lf 16545335) (lf 16545335)) (node (lf 27577895) (lf 22316871718) (lf 27577895) (lf 27577895)) (node (lf 209223) (lf 13080339181616) (lf 209223) (lf 209223)))) (node (node (node (lf 52240007) (lf 13425302336536) (lf 52240007) (lf 52240007)) (node (lf 31859235469) (lf 14593515615260) (lf 31859235469) (lf 31859235469)) (node (lf 31329723081) (lf 16521157978188) (lf 31329723081) (lf 31329723081)) (node (lf 15195757161) (lf 12253580518420) (lf 15195757161) (lf 15195757161))) (node (node (lf 47001235) (lf 26222821422) (lf 47001235) (lf 47001235)) (node (lf 14968341) (lf 7261196016713758) (lf 14968341) (lf 14968341)) (node (lf 6128983214411523140) (lf 16374061653000) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 31779433) (lf 22858985514) (lf 31779433) (lf 31779433))) (node (node (lf 81439) (lf 13764315330584) (lf 81439) (lf 81439)) (node (lf 5660817894048289818) (lf 12530050165804) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 24418845) (lf 11289089820686) (lf 24418845) (lf 24418845)) (node (lf 215327) (lf 8316590553594916) (lf 215327) (lf 215327))) (node (node (lf 14105727525) (lf 8458013627158552) (lf 14105727525) (lf 14105727525)) (node (lf 25684438174) (lf 7471893155181622) (lf 25684438174) (lf 25684438174)) (node (lf 15194165801) (lf 13080359631920) (lf 15194165801) (lf 15194165801)) (node (lf 218447) (lf 13080607617074) (lf 218447) (lf 218447)))) (node (node (node (lf 13766479907972) (lf 51141660) (lf 13766479907972) (lf 13766479907972)) (node (lf 8468059687) (lf 32241653788) (lf 8468059687) (lf 8468059687)) (node (lf 11687544482993220) (lf 28366149680) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 6633282059200667696) (lf 11427312061460) (lf 6633282059200667696) (lf 6633282059200667696))) (node (node (lf 6565395) (lf 16517131437622) (lf 6565395) (lf 6565395)) (node (lf 30702101) (lf 8740314044999710) (lf 30702101) (lf 30702101)) (node (lf 60951) (lf 12116138418184) (lf 60951) (lf 60951)) (node (lf 65922747) (lf 31717382200) (lf 65922747) (lf 65922747))) (node (node (lf 25946308249) (lf 11565285265432) (lf 25946308249) (lf 25946308249)) (node (lf 8809175004832938) (lf 13767000756268) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 120551) (lf 13488918398996) (lf 120551) (lf 120551)) (node (lf 203051) (lf 12117459623978) (lf 203051) (lf 203051))) (node (node (lf 31319216777) (lf 13215362726940) (lf 31319216777) (lf 31319216777)) (node (lf 13288409751712) (lf 17066889353270) (lf 13288409751712) (lf 13288409751712)) (node (lf 32407655081) (lf 31175266360) (lf 32407655081) (lf 32407655081)) (node (lf 197987) (lf 13081949796408) (lf 197987) (lf 197987)))))) (node (node (node (node (node (lf 4650039322884967428) (lf 202089) (lf 16243326221368) (lf 4650039322884967428)) (node (lf 15966585310344) (lf 16513910193180) (lf 15966585310344) (lf 15966585310344)) (node (lf 36419) (lf 8742241411588150) (lf 36419) (lf 36419)) (node (lf 8741766846058664) (lf 13494287108156) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 37558923) (lf 25812566044) (lf 37558923) (lf 37558923)) (node (lf 14910510607) (lf 16521157978140) (lf 14910510607) (lf 14910510607)) (node (lf 14919441935) (lf 28369295420) (lf 14919441935) (lf 14919441935)) (node (lf 32409244337) (lf 8596688995374100) (lf 32409244337) (lf 32409244337))) (node (node (lf 41759383) (lf 13768902611002) (lf 41759383) (lf 41759383)) (node (lf 8470687271) (lf 6767241756432424) (lf 8470687271) (lf 8470687271)) (node (lf 111255) (lf 16239307053064) (lf 111255) (lf 111255)) (node (lf 64346813) (lf 14319999819844) (lf 64346813) (lf 64346813))) (node (node (lf 18979) (lf 7470652178059288) (lf 18979) (lf 18979)) (node (lf 17070651) (lf 14179318143020) (lf 17070651) (lf 17070651)) (node (lf 120515) (lf 16787453306900) (lf 120515) (lf 120515)) (node (lf 198961) (lf 8315629286219818) (lf 198961) (lf 198961)))) (node (node (node (lf 68101) (lf 214393) (lf 8389848737566780) (lf 68101)) (node (lf 6588487205) (lf 13766999693340) (lf 6588487205) (lf 6588487205)) (node (lf 8036632260609156) (lf 8458842824288314) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 15195216429) (lf 16799264467052) (lf 15195216429) (lf 15195216429))) (node (node (lf 20717067) (lf 26213899294) (lf 20717067) (lf 20717067)) (node (lf 17064489) (lf 7048715393062942) (lf 17064489) (lf 17064489)) (node (lf 16383207115918) (lf 14523474927652) (lf 16383207115918) (lf 16383207115918)) (node (lf 64874163) (lf 16237689073684) (lf 64874163) (lf 64874163))) (node (node (lf 21649239701) (lf 16518487007296) (lf 21649239701) (lf 21649239701)) (node (lf 16930540702870) (lf 7049678807921704) (lf 16930540702870) (lf 16930540702870)) (node (lf 56994505) (lf 11700579357704) (lf 56994505) (lf 56994505)) (node (lf 206083) (lf 6274934884556836) (lf 206083) (lf 206083))) (node (node (lf 8033879178167428) (lf 20421041176) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 8740697647) (lf 24984450094) (lf 8740697647) (lf 8740697647)) (node (lf 64344805) (lf 12116676337700) (lf 64344805) (lf 64344805)) (node (lf 211265) (lf 8316591358901290) (lf 211265) (lf 211265)))) (node (node (node (lf 3936775) (lf 26222821411) (lf 3936775) (lf 3936775)) (node (lf 23264578189) (lf 13218583964700) (lf 23264578189) (lf 23264578189)) (node (lf 14114132489) (lf 8740318608402496) (lf 14114132489) (lf 14114132489)) (node (lf 29138479) (lf 8597237945885710) (lf 29138479) (lf 29138479))) (node (node (lf 21258761) (lf 13770111881256) (lf 21258761) (lf 21258761)) (node (lf 30174771) (lf 7471615056047134) (lf 30174771) (lf 30174771)) (node (lf 32267148488) (lf 10189308700680) (lf 32267148488) (lf 32267148488)) (node (lf 31780407) (lf 22053679140) (lf 31780407) (lf 31780407))) (node (node (lf 49102491) (lf 17070130262094) (lf 49102491) (lf 49102491)) (node (lf 16257413657) (lf 8742239532539944) (lf 16257413657) (lf 16257413657)) (node (lf 38427) (lf 8175711867140104) (lf 38427) (lf 38427)) (node (lf 217369) (lf 13078728568868) (lf 217369) (lf 217369))) (node (node (lf 7661178405) (lf 8457051554477080) (lf 7661178405) (lf 7661178405)) (node (lf 16543279) (lf 27669338158) (lf 16543279) (lf 16543279)) (node (lf 61198023) (lf 12942115371050) (lf 61198023) (lf 61198023)) (node (lf 221513) (lf 16791205081136) (lf 221513) (lf 221513)))) (node (node (node (lf 6558213) (lf 13770107686936) (lf 6558213) (lf 6558213)) (node (lf 8316454742345868) (lf 14182002491420) (lf 8316454742345868) (lf 8316454742345868)) (node (lf 8177644761352328) (lf 8742244632813646) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 15195755057) (lf 16239310198804) (lf 15195755057) (lf 15195755057))) (node (node (lf 11416121877) (lf 33337176110) (lf 11416121877) (lf 11416121877)) (node (lf 13388309) (lf 7261745772531742) (lf 13388309) (lf 13388309)) (node (lf 16796599297220) (lf 6624438387743752) (lf 16796599297220) (lf 16796599297220)) (node (lf 17144231350488) (lf 23664291888) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 10066995192540174) (lf 17062862796824) (lf 10066995192540174) (lf 10066995192540174)) (node (lf 25416263339) (lf 12804928074796) (lf 25416263339) (lf 25416263339)) (node (lf 106656) (lf 14312746819598) (lf 106656) (lf 106656)) (node (lf 199973) (lf 6626366559638566) (lf 199973) (lf 199973))) (node (node (lf 14107828777) (lf 7473263518194712) (lf 14107828777) (lf 14107828777)) (node (lf 8740172337) (lf 7261199237939254) (lf 8740172337) (lf 8740172337)) (node (lf 6489413298765205544) (lf 16378894539824) (lf 6489413298765205544) (lf 6489413298765205544)) (node (lf 217429) (lf 6697973865543730) (lf 217429) (lf 217429))))) (node (node (node (node (lf 83589) (lf 199021) (lf 16799258171448) (lf 83589)) (node (lf 6320051723) (lf 12804386476060) (lf 6320051723) (lf 6320051723)) (node (lf 100933) (lf 7472306008916026) (lf 100933) (lf 100933)) (node (lf 28628523) (lf 16380505152572) (lf 28628523) (lf 28628523))) (node (node (lf 40705675) (lf 42768412) (lf 40705675) (lf 40705675)) (node (lf 90673) (lf 11566090571806) (lf 90673) (lf 90673)) (node (lf 11759150178276366) (lf 31712139347) (lf 11759150178276366) (lf 11759150178276366)) (node (lf 32408707761) (lf 6697145205284884) (lf 32408707761) (lf 32408707761))) (node (node (lf 48053911) (lf 14594750326842) (lf 48053911) (lf 48053911)) (node (lf 5588619561984091158) (lf 7470929203451944) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 126663) (lf 6203737748031496) (lf 126663) (lf 126663)) (node (lf 64084156) (lf 11429459545124) (lf 64084156) (lf 64084156))) (node (node (lf 84643) (lf 6415395885439000) (lf 84643) (lf 84643)) (node (lf 8202770973) (lf 7473266202549292) (lf 8202770973) (lf 8202770973)) (node (lf 8530729332999330) (lf 23664334896) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 220469) (lf 6697285597029418) (lf 220469) (lf 220469)))) (node (node (node (lf 18106885) (lf 201607) (lf 8176268870715454) (lf 18106885)) (node (lf 14641550885) (lf 16515789248540) (lf 14641550885) (lf 14641550885)) (node (lf 5876288089845695494) (lf 7261750335934528) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 62248621) (lf 11703823127566) (lf 62248621) (lf 62248621))) (node (node (lf 20733455) (lf 13770109259806) (lf 20733455) (lf 20733455)) (node (lf 5480322201191733288) (lf 8456090287101982) (lf 5480322201191733288) (lf 5480322201191733288)) (node (lf 15187877453) (lf 16383598451748) (lf 15187877453) (lf 15187877453)) (node (lf 31779413) (lf 8175713477752852) (lf 31779413) (lf 31779413))) (node (node (lf 14864921996436) (lf 26894702664) (lf 14864921996436) (lf 14864921996436)) (node (lf 8739122713) (lf 13216708067368) (lf 8739122713) (lf 8739122713)) (node (lf 127705) (lf 6626774849970184) (lf 127705) (lf 127705)) (node (lf 198921) (lf 7330466055086116) (lf 198921) (lf 198921))) (node (node (lf 7394316839) (lf 17062862806040) (lf 7394316839) (lf 7394316839)) (node (lf 8740695583) (lf 17067426214958) (lf 8740695583) (lf 8740695583)) (node (lf 62245573) (lf 13078749019172) (lf 62245573) (lf 62245573)) (node (lf 220481) (lf 12255703884848) (lf 220481) (lf 220481)))) (node (node (node (lf 10231303) (lf 13421544225816) (lf 10231303) (lf 10231303)) (node (lf 25413638821) (lf 14592978742300) (lf 25413638821) (lf 25413638821)) (node (lf 5912387943877871624) (lf 7473269960645704) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 16524813913294) (lf 6909212706765838) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 36528218126) (lf 13426112888876) (lf 36528218126) (lf 36528218126)) (node (lf 12806297306258) (lf 7049677465744414) (lf 12806297306258) (lf 12806297306258)) (node (lf 109267) (lf 12113454063624) (lf 109267) (lf 109267)) (node (lf 65400563) (lf 11704633152550) (lf 65400563) (lf 65400563))) (node (node (lf 8194897429) (lf 10878086297624) (lf 8194897429) (lf 8194897429)) (node (lf 8471737907) (lf 14179318127660) (lf 8471737907) (lf 8471737907)) (node (lf 128723) (lf 7331424369671176) (lf 128723) (lf 128723)) (node (lf 212253) (lf 16789594468388) (lf 212253) (lf 212253))) (node (node (lf 6587436553) (lf 7261195211407384) (lf 6587436553) (lf 6587436553)) (node (lf 25954186911) (lf 14596199980078) (lf 25954186911) (lf 25954186911)) (node (lf 64868007) (lf 15965772369962) (lf 64868007) (lf 64868007)) (node (lf 216397) (lf 8386823469955120) (lf 216397) (lf 216397)))) (node (node (node (lf 9808654857) (lf 14594741413912) (lf 9808654857) (lf 9808654857)) (node (lf 14911036971) (lf 26863505436) (lf 14911036971) (lf 14911036971)) (node (lf 20748875) (lf 18275397640) (lf 20748875) (lf 20748875)) (node (lf 29678185) (lf 6274108103346196) (lf 29678185) (lf 29678185))) (node (node (lf 28628560517) (lf 13770115551286) (lf 28628560517) (lf 28628560517)) (node (lf 16019989) (lf 14589757528094) (lf 16019989) (lf 16019989)) (node (lf 45639) (lf 6624850704607240) (lf 45639) (lf 45639)) (node (lf 33484820696) (lf 23932727346) (lf 33484820696) (lf 33484820696))) (node (node (lf 25677346455) (lf 6414433812757528) (lf 25677346455) (lf 25677346455)) (node (lf 25684698795) (lf 8738529217639468) (lf 25684698795) (lf 25684698795)) (node (lf 52803) (lf 11289895127060) (lf 52803) (lf 52803)) (node (lf 197927) (lf 12941557526566) (lf 197927) (lf 197927))) (node (node (lf 31317118629) (lf 8740313239693336) (lf 31317118629) (lf 31317118629)) (node (lf 11263474171670576) (lf 13768342933558) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 33481412297) (lf 13080628067378) (lf 33481412297) (lf 33481412297)) (node (lf 217431) (lf 6909217538604082) (lf 217431) (lf 217431))))) (node (node (node (node (lf 83591) (lf 205711) (lf 8598068753628220) (lf 83591)) (node (lf 25144153739) (lf 14178781253660) (lf 25144153739) (lf 25144153739)) (node (lf 11428727301) (lf 7472855764734010) (lf 11428727301) (lf 11428727301)) (node (lf 62248651) (lf 16380773588030) (lf 62248651) (lf 62248651))) (node (node (lf 53302923) (lf 28505319452) (lf 53302923) (lf 53302923)) (node (lf 8737021481) (lf 7048440515153950) (lf 8737021481) (lf 8737021481)) (node (lf 28105873039) (lf 14522665423892) (lf 28105873039) (lf 28105873039)) (node (lf 8495820645179568) (lf 6626913899537428) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 7656975893) (lf 13769707917376) (lf 7656975893) (lf 7656975893)) (node (lf 25683650199) (lf 12804386479144) (lf 25683650199) (lf 25683650199)) (node (lf 111193) (lf 6203875186985992) (lf 111193) (lf 111193)) (node (lf 62065) (lf 6274522567693348) (lf 62065) (lf 62065))) (node (node (lf 84517) (lf 11840171038744) (lf 84517) (lf 84517)) (node (lf 16013853) (lf 8740315924047916) (lf 16013853) (lf 16013853)) (node (lf 27576869) (lf 26348689476) (lf 27576869) (lf 27576869)) (node (lf 219447) (lf 13079533875242) (lf 219447) (lf 219447)))) (node (node (node (lf 51712645) (lf 213375) (lf 8601235755161704) (lf 51712645)) (node (lf 14645748269) (lf 25786604572) (lf 14645748269) (lf 14645748269)) (node (lf 54365831) (lf 14182002497600) (lf 54365831) (lf 54365831)) (node (lf 62245549) (lf 6626088460504078) (lf 62245549) (lf 62245549))) (node (node (lf 14177456166022) (lf 14594742986782) (lf 14177456166022) (lf 14177456166022)) (node (lf 32397157033) (lf 13215362735134) (lf 32397157033) (lf 32397157033)) (node (lf 15187876425) (lf 16795916888106) (lf 15187876425) (lf 15187876425)) (node (lf 65399525) (lf 8598063384919060) (lf 65399525) (lf 65399525))) (node (node (lf 79387) (lf 17069324955720) (lf 79387) (lf 79387)) (node (lf 17068585) (lf 8738940997632040) (lf 17068585) (lf 17068585)) (node (lf 65385113) (lf 6626912288924680) (lf 65385113) (lf 65385113)) (node (lf 211217) (lf 8597103459721252) (lf 211217) (lf 211217))) (node (node (lf 5299825683971458054) (lf 12527365811224) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17071647) (lf 14594320924718) (lf 17071647) (lf 17071647)) (node (lf 60132005) (lf 16239844972580) (lf 60132005) (lf 60132005)) (node (lf 206149) (lf 8386136275182640) (lf 206149) (lf 206149)))) (node (node (node (lf 52236935) (lf 26212326424) (lf 52236935) (lf 52236935)) (node (lf 25412586125) (lf 13768878748700) (lf 25412586125) (lf 25412586125)) (node (lf 31327621829) (lf 8742243827507272) (lf 31327621829) (lf 31327621829)) (node (lf 32275025102) (lf 11428946791444) (lf 32275025102) (lf 32275025102))) (node (node (lf 39660179) (lf 14594746656812) (lf 39660179) (lf 39660179)) (node (lf 8527424342803602) (lf 8738527338591262) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 109141) (lf 13487843608584) (lf 109141) (lf 109141)) (node (lf 64868023) (lf 12941583743014) (lf 64868023) (lf 64868023))) (node (node (lf 19528695167514) (lf 12527360030744) (lf 19528695167514) (lf 19528695167514)) (node (lf 5658706694147429402) (lf 6556823253969964) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 33609585818) (lf 8317823746088968) (lf 33609585818) (lf 33609585818)) (node (lf 220445) (lf 8316453114640420) (lf 220445) (lf 220445))) (node (node (lf 14103629321) (lf 13764316401688) (lf 14103629321) (lf 14103629321)) (node (lf 13219823971486) (lf 17074673999918) (lf 13219823971486) (lf 13219823971486)) (node (lf 14119375401) (lf 12255725904944) (lf 14119375401) (lf 14119375401)) (node (lf 213327) (lf 8600953361059888) (lf 213327) (lf 213327)))) (node (node (node (lf 27022144137) (lf 22591328284) (lf 27022144137) (lf 27022144137)) (node (lf 8468585999) (lf 17069305270300) (lf 8468585999) (lf 8468585999)) (node (lf 14649955909) (lf 42014803) (lf 14649955909) (lf 14649955909)) (node (lf 29678129) (lf 8314801699702804) (lf 29678129) (lf 29678129))) (node (node (lf 28493292676) (lf 14594749278262) (lf 28493292676) (lf 28493292676)) (node (lf 30700053) (lf 8458426749328414) (lf 30700053) (lf 30700053)) (node (lf 42519) (lf 11291504691208) (lf 42519) (lf 42519)) (node (lf 128755) (lf 25274906680) (lf 128755) (lf 128755))) (node (node (lf 13078217176206) (lf 8455127409114136) (lf 13078217176206) (lf 13078217176206)) (node (lf 25145726619) (lf 7472304129867820) (lf 25145726619) (lf 25145726619)) (node (lf 124645) (lf 19900952596) (lf 124645) (lf 124645)) (node (lf 208167) (lf 8316453383075878) (lf 208167) (lf 208167))) (node (node (lf 23800924809) (lf 21218475036) (lf 23800924809) (lf 23800924809)) (node (lf 25953657505) (lf 14180660320310) (lf 25953657505) (lf 25953657505)) (node (lf 33481411241) (lf 25538100280) (lf 33481411241) (lf 33481411241)) (node (lf 221531) (lf 8600953629495346) (lf 221531) (lf 221531))))) (node (node (node (node (lf 99979) (lf 218023) (lf 8177093236006972) (lf 99979)) (node (lf 16103487915146) (lf 23097530396) (lf 16103487915146) (lf 16103487915146)) (node (lf 28641168005) (lf 14593515624506) (lf 28641168005) (lf 28641168005)) (node (lf 62772907) (lf 16245750552656) (lf 62772907) (lf 62772907))) (node (node (lf 45161098) (lf 33337176092) (lf 45161098) (lf 45161098)) (node (lf 8737020457) (lf 11840968480798) (lf 8737020457) (lf 8737020457)) (node (lf 32132404879) (lf 22053692964) (lf 32132404879) (lf 32132404879)) (node (lf 124531) (lf 8597238751192084) (lf 124531) (lf 124531))) (node (node (lf 9857679021583380) (lf 14182024780864) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 13081309170838) (lf 17065010289704) (lf 13081309170838) (lf 13081309170838)) (node (lf 31765065) (lf 7329775102217224) (lf 31765065) (lf 31765065)) (node (lf 51571122240) (lf 7330053738222628) (lf 51571122240) (lf 51571122240))) (node (node (lf 30781297317) (lf 8737564460603416) (lf 30781297317) (lf 30781297317)) (node (lf 50690733) (lf 14592978742318) (lf 50690733) (lf 50690733)) (node (lf 30722629) (lf 31985834094) (lf 30722629) (lf 30722629)) (node (lf 212283) (lf 7331291494119466) (lf 212283) (lf 212283)))) (node (node (node (lf 43330181) (lf 221567) (lf 43330181) (lf 43330181)) (node (lf 23801976485) (lf 28476202012) (lf 23801976485) (lf 23801976485)) (node (lf 9816541705) (lf 7473268886903872) (lf 9816541705) (lf 9816541705)) (node (lf 29679151) (lf 12113701527566) (lf 29679151) (lf 29679151))) (node (node (lf 14177456166022) (lf 11842341328936) (lf 14177456166022) (lf 14177456166022)) (node (lf 16518490708136) (lf 6556821374921758) (lf 16518490708136) (lf 16518490708136)) (node (lf 54894281) (lf 14525357128752) (lf 54894281) (lf 54894281)) (node (lf 17075377129684) (lf 11429486808100) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 15481371) (lf 32263430220) (lf 15481371) (lf 15481371)) (node (lf 31748649) (lf 17065010305064) (lf 31748649) (lf 31748649)) (node (lf 47643) (lf 14311925772296) (lf 47643) (lf 47643)) (node (lf 220433) (lf 8315765919867940) (lf 220433) (lf 220433))) (node (node (lf 15828072088710) (lf 6768201681630232) (lf 15828072088710) (lf 15828072088710)) (node (lf 8471207455) (lf 14183076237358) (lf 8471207455) (lf 8471207455)) (node (lf 29150759) (lf 12941578500134) (lf 29150759) (lf 29150759)) (node (lf 211273) (lf 14317294481456) (lf 211273) (lf 211273)))) (node (node (node (lf 43855495) (lf 13214557423128) (lf 43855495) (lf 43855495)) (node (lf 6626779844921484) (lf 16517668303900) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 31327621769) (lf 17070915889228) (lf 31327621769) (lf 31327621769)) (node (lf 29679213) (lf 21513662484) (lf 29679213) (lf 29679213))) (node (node (lf 47003283) (lf 26894700590) (lf 47003283) (lf 47003283)) (node (lf 30700083) (lf 7472302250819614) (lf 30700083) (lf 30700083)) (node (lf 6128138514200037396) (lf 16786378516488) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 31779385) (lf 13491876431914) (lf 31779385) (lf 31779385))) (node (node (lf 19657937923086) (lf 20421031960) (lf 19657937923086) (lf 19657937923086)) (node (lf 5660817756472759322) (lf 7260510700989484) (lf 5660817756472759322) (lf 5660817756472759322)) (node (lf 56992417) (lf 12113723547662) (lf 56992417) (lf 56992417)) (node (lf 217375) (lf 8598065532402724) (lf 217375) (lf 217375))) (node (node (lf 7661177353) (lf 8739488605966360) (lf 7661177353) (lf 7661177353)) (node (lf 98881) (lf 8457055581008950) (lf 98881) (lf 98881)) (node (lf 16267907625) (lf 13492676495408) (lf 16267907625) (lf 16267907625)) (node (lf 221519) (lf 15966836650034) (lf 221519) (lf 221519)))) (node (node (node (lf 7048439726935172) (lf 24470383644) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 6319525391) (lf 33317492764) (lf 6319525391) (lf 6319525391)) (node (lf 11688643994620996) (lf 28366673970) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 32409246441) (lf 6204151675507732) (lf 32409246441) (lf 32409246441))) (node (node (lf 8139287) (lf 16518894641206) (lf 8139287) (lf 8139287)) (node (lf 30689813) (lf 8742238190362654) (lf 30689813) (lf 30689813)) (node (lf 12041175985327126) (lf 21510516744) (lf 12041175985327126) (lf 12041175985327126)) (node (lf 65918651) (lf 32791128120) (lf 65918651) (lf 65918651))) (node (node (lf 42286745) (lf 6415121007530008) (lf 42286745) (lf 42286745)) (node (lf 8809175004832922) (lf 7261747651579948) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 124647) (lf 14313552125972) (lf 124647) (lf 124647)) (node (lf 208171) (lf 6626779413372970) (lf 208171) (lf 208171))) (node (node (lf 12117354301576) (lf 13765120637980) (lf 12117354301576) (lf 12117354301576)) (node (lf 25953919136) (lf 7473267544726582) (lf 25953919136) (lf 25953919136)) (node (lf 33481396905) (lf 31712139320) (lf 33481396905) (lf 33481396905)) (node (lf 207203) (lf 16243057784888) (lf 207203) (lf 207203)))))) (node (node (node (node (node (lf 69253) (lf 204137) (lf 16793084132408) (lf 69253)) (node (lf 15966585309320) (lf 17063668104220) (lf 15966585309320) (lf 15966585309320)) (node (lf 101059) (lf 7050093540704314) (lf 101059) (lf 101059)) (node (lf 8742248285573288) (lf 14318920835132) (lf 8742248285573288) (lf 8742248285573288))) (node (node (lf 40704651) (lf 26222821404) (lf 40704651) (lf 40704651)) (node (lf 8468057615) (lf 17070915889180) (lf 8468057615) (lf 8468057615)) (node (lf 14918915599) (lf 26343417412) (lf 14918915599) (lf 14918915599)) (node (lf 32409232049) (lf 6274932737073172) (lf 32409232049) (lf 32409232049))) (node (node (lf 48050839) (lf 13770116599866) (lf 48050839) (lf 48050839)) (node (lf 8470160935) (lf 7048716735240232) (lf 8470160935) (lf 8470160935)) (node (lf 108231) (lf 16789062871048) (lf 108231) (lf 108231)) (node (lf 65661164) (lf 16381584137284) (lf 65661164) (lf 65661164))) (node (node (lf 20003) (lf 8455814603886616) (lf 20003) (lf 20003)) (node (lf 8740173341) (lf 14591636576300) (lf 8740173341) (lf 8740173341)) (node (lf 120483) (lf 22053722148) (lf 120483) (lf 120483)) (node (lf 201009) (lf 8597104265027626) (lf 201009) (lf 201009)))) (node (node (node (lf 5509637) (lf 215971) (lf 8390123615475772) (lf 5509637)) (node (lf 8200149547) (lf 23105394716) (lf 8200149547) (lf 8200149547)) (node (lf 15696546595972) (lf 8740317803096122) (lf 15696546595972) (lf 15696546595972)) (node (lf 12814822679300140) (lf 16799532902510) (lf 12814822679300140) (lf 12814822679300140))) (node (node (lf 20717063) (lf 13425303909406) (lf 20717063) (lf 20717063)) (node (lf 15183667753) (lf 11840976345118) (lf 15183667753) (lf 15183667753)) (node (lf 16383071587470) (lf 14523743364132) (lf 16383071587470) (lf 16383071587470)) (node (lf 65922739) (lf 16375128551444) (lf 65922739) (lf 65922739))) (node (node (lf 21649238665) (lf 16518897262656) (lf 21649238665) (lf 21649238665)) (node (lf 17068599) (lf 7471891276133416) (lf 17068599) (lf 17068599)) (node (lf 65385173) (lf 6696731277808648) (lf 65385173) (lf 65385173)) (node (lf 208131) (lf 12116654317604) (lf 208131) (lf 208131))) (node (node (lf 15690632610948) (lf 14176633773080) (lf 15690632610948) (lf 15690632610948)) (node (lf 8740697631) (lf 14181197181998) (lf 8740697631) (lf 8740697631)) (node (lf 61196997) (lf 12254115292196) (lf 61196997) (lf 61196997)) (node (lf 213313) (lf 8598066337709098) (lf 213313) (lf 213313)))) (node (node (node (lf 6033927) (lf 33337176099) (lf 6033927) (lf 6033927)) (node (lf 31855040165) (lf 13768341875740) (lf 31855040165) (lf 31855040165)) (node (lf 5912387943877872708) (lf 8742242753765440) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 6597218146260130862) (lf 12938336301070) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 36519812104) (lf 13217241782307) (lf 36519812104) (lf 36519812104)) (node (lf 15449482771) (lf 8456777481874462) (lf 15449482771) (lf 15449482771)) (node (lf 43603) (lf 21511606280) (lf 43603) (lf 43603)) (node (lf 61043) (lf 12941315307556) (lf 61043) (lf 61043))) (node (node (lf 49100435) (lf 16521179750484) (lf 49100435) (lf 49100435)) (node (lf 16255308313) (lf 12530044394540) (lf 16255308313) (lf 16255308313)) (node (lf 63003) (lf 8316449356544008) (lf 63003) (lf 63003)) (node (lf 218393) (lf 15964957601828) (lf 218393) (lf 218393))) (node (node (lf 5513169417) (lf 8738526533284888) (lf 5513169417) (lf 5513169417)) (node (lf 16543263) (lf 28476217390) (lf 16543263) (lf 16543263)) (node (lf 61197991) (lf 13079554325546) (lf 61197991) (lf 61197991)) (node (lf 211277) (lf 7331292299425840) (lf 211277) (lf 211277)))) (node (node (node (lf 10760713) (lf 26212341784) (lf 10760713) (lf 10760713)) (node (lf 6589011495) (lf 14594320924700) (lf 6589011495) (lf 6589011495)) (node (lf 8177645701663880) (lf 8742245438120020) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 29679185) (lf 16789066016788) (lf 29679185) (lf 29679185))) (node (node (lf 22295061) (lf 13218609922102) (lf 22295061) (lf 22295061)) (node (lf 30696997) (lf 7472852006637598) (lf 30696997) (lf 30696997)) (node (lf 14872050501780) (lf 6694807132445704) (lf 14872050501780) (lf 14872050501780)) (node (lf 33484826856) (lf 12942925920304) (lf 33484826856) (lf 33484826856))) (node (node (lf 21650814607) (lf 5921852599843864) (lf 21650814607) (lf 21650814607)) (node (lf 25416263323) (lf 7260785578898476) (lf 25416263323) (lf 25416263323)) (node (lf 56729760) (lf 16236892182542) (lf 56729760) (lf 56729760)) (node (lf 202021) (lf 12116922753062) (lf 202021) (lf 202021))) (node (node (lf 14105727497) (lf 8458425944022040) (lf 14105727497) (lf 14105727497)) (node (lf 17070649) (lf 7472305472045110) (lf 17070649) (lf 17070649)) (node (lf 6489413298764681256) (lf 16791211403312) (lf 6489413298764681256) (lf 6489413298764681256)) (node (lf 221525) (lf 8316454993688626) (lf 221525) (lf 221525))))) (node (node (node (node (lf 99973) (lf 200045) (lf 16799526607928) (lf 99973)) (node (lf 5370334616419582986) (lf 13216704909340) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 11428729413) (lf 8457468434743354) (lf 11428729413) (lf 11428729413)) (node (lf 29152811) (lf 16792822016060) (lf 29152811) (lf 29152811))) (node (node (lf 44899979) (lf 51157020) (lf 44899979) (lf 44899979)) (node (lf 8737021485) (lf 6415121812836382) (lf 8737021485) (lf 8737021485)) (node (lf 11759150178274318) (lf 31730767980) (lf 11759150178274318) (lf 11759150178274318)) (node (lf 32407659185) (lf 8315626333429780) (lf 32407659185) (lf 32407659185))) (node (node (lf 48049799) (lf 16517681700922) (lf 48049799) (lf 48049799)) (node (lf 5588619149531696150) (lf 8456091629279272) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 102039) (lf 6625950216243208) (lf 102039) (lf 102039)) (node (lf 63087) (lf 6696460157996068) (lf 63087) (lf 63087))) (node (node (lf 85667) (lf 6556133374842904) (lf 85667) (lf 85667)) (node (lf 17070637) (lf 8458428628376620) (lf 17070637) (lf 17070637)) (node (lf 28627557) (lf 42014776) (lf 28627557) (lf 28627557)) (node (lf 210231) (lf 8315766725174314) (lf 210231) (lf 210231)))) (node (node (node (lf 37032581) (lf 213919) (lf 8177093504442430) (lf 37032581)) (node (lf 14645746219) (lf 17065547159580) (lf 14645746219) (lf 14645746219)) (node (lf 54366919) (lf 7472856570040384) (lf 54366919) (lf 54366919)) (node (lf 63298277) (lf 12116139991054) (lf 63298277) (lf 63298277))) (node (node (lf 10615537167) (lf 26213914654) (lf 10615537167) (lf 10615537167)) (node (lf 25950509737) (lf 8737565265909790) (lf 25950509737) (lf 25950509737)) (node (lf 21274189) (lf 16795915315236) (lf 21274189) (lf 21274189)) (node (lf 13096848487663700) (lf 8316450967156756) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 14863981684872) (lf 14183106911304) (lf 14863981684872) (lf 14863981684872)) (node (lf 16257413687) (lf 7261197358891048) (lf 16257413687) (lf 16257413687)) (node (lf 111257) (lf 6697143594672136) (lf 111257) (lf 111257)) (node (lf 200969) (lf 8174890991509540) (lf 200969) (lf 200969))) (node (node (lf 5298136284355380230) (lf 6556820569615384) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 17071671) (lf 13769684058158) (lf 17071671) (lf 17071671)) (node (lf 62245541) (lf 13491065882660) (lf 62245541) (lf 62245541)) (node (lf 222127) (lf 6626917657633840) (lf 222127) (lf 222127)))) (node (node (node (lf 18632199) (lf 13422886408216) (lf 18632199) (lf 18632199)) (node (lf 23801973389) (lf 16517131430940) (lf 23801973389) (lf 23801973389)) (node (lf 31325523653) (lf 8739907365280840) (lf 31325523653) (lf 31325523653)) (node (lf 32275027174) (lf 7331425174977550) (lf 32275027174) (lf 32275027174))) (node (node (lf 18702447680520) (lf 23128217644) (lf 18702447680520) (lf 18702447680520)) (node (lf 16655125669538) (lf 12803049026590) (lf 16655125669538) (lf 16655125669538)) (node (lf 108227) (lf 18826162184) (lf 108227) (lf 108227)) (node (lf 65400551) (lf 12116950016038) (lf 65400551) (lf 65400551))) (node (node (lf 19524392072212) (lf 11565283686424) (lf 19524392072212) (lf 19524392072212)) (node (lf 8471737899) (lf 14591636560940) (lf 8471737899) (lf 8471737899)) (node (lf 128715) (lf 8175849306094600) (lf 128715) (lf 128715)) (node (lf 215325) (lf 6697971986495524) (lf 215325) (lf 215325))) (node (node (lf 14105727527) (lf 7472301445513240) (lf 14105727527) (lf 14105727527)) (node (lf 25954184863) (lf 17070110579758) (lf 25954184863) (lf 25954184863)) (node (lf 60657319) (lf 16240650278954) (lf 60657319) (lf 60657319)) (node (lf 218445) (lf 8175854674803760) (lf 218445) (lf 218445)))) (node (node (node (lf 4758337233296296964) (lf 16518886776856) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 8468586023) (lf 14183076237340) (lf 8468586023) (lf 8468586023)) (node (lf 61710027) (lf 14527762571272) (lf 61710027) (lf 61710027)) (node (lf 15195230801) (lf 11289873106964) (lf 15195230801) (lf 15195230801))) (node (node (lf 20440228996) (lf 24470394934) (lf 20440228996) (lf 20440228996)) (node (lf 30702137) (lf 16513910216734) (lf 30702137) (lf 30702137)) (node (lf 61017) (lf 6906325683415048) (lf 61017) (lf 61017)) (node (lf 33484296408) (lf 12943194355762) (lf 33484296408) (lf 33484296408))) (node (node (lf 25677346447) (lf 6555171302161432) (lf 25677346447) (lf 25677346447)) (node (lf 25684698779) (lf 7050091661656108) (lf 25684698779) (lf 25684698779)) (node (lf 6381115388755739682) (lf 11702211990548) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 200999) (lf 13078997004326) (lf 200999) (lf 200999))) (node (node (lf 23800925833) (lf 8742237385056280) (lf 23800925833) (lf 23800925833)) (node (lf 25954187953) (lf 7261748993757238) (lf 25954187953) (lf 25954187953)) (node (lf 33481412265) (lf 16241724020786) (lf 33481412265) (lf 33481412265)) (node (lf 221527) (lf 8175854943239218) (lf 221527) (lf 221527))))) (node (node (node (node (lf 99975) (lf 209263) (lf 7331843665856572) (lf 99975)) (node (lf 31590275755) (lf 14591099686940) (lf 31590275755) (lf 31590275755)) (node (lf 5840188786643076100) (lf 8458018190561338) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 62248619) (lf 16793090451518) (lf 62248619) (lf 62248619))) (node (node (lf 23122482308) (lf 32255041564) (lf 23122482308) (lf 23122482308)) (node (lf 12869161) (lf 11566098436126) (lf 12869161) (lf 12869161)) (node (lf 28105870991) (lf 14523470733332) (lf 28105870991) (lf 28105870991)) (node (lf 16593399685296) (lf 6697282644239380) (lf 16593399685296) (lf 16593399685296))) (node (node (lf 7656974857) (lf 13770118172736) (lf 7656974857) (lf 7656974857)) (node (lf 24608853655) (lf 13216704912424) (lf 24608853655) (lf 24608853655)) (node (lf 23374409) (lf 11425701448712) (lf 23374409) (lf 23374409)) (node (lf 62017) (lf 11704337454116) (lf 62017) (lf 62017))) (node (node (lf 11817509) (lf 7259820821862424) (lf 11817509) (lf 11817509)) (node (lf 11122667829090332) (lf 8742240069410860) (lf 11122667829090332) (lf 11122667829090332)) (node (lf 30726757) (lf 27959302224) (lf 30726757) (lf 30726757)) (node (lf 201017) (lf 15965762908202) (lf 201017) (lf 201017)))) (node (node (node (lf 39131781) (lf 215423) (lf 39131781) (lf 39131781)) (node (lf 14645746213) (lf 26862443548) (lf 14645746213) (lf 14645746213)) (node (lf 60657287) (lf 14594320930880) (lf 60657287) (lf 60657287)) (node (lf 16524545476780) (lf 6696457205206030) (lf 16524545476780) (lf 16524545476780))) (node (node (lf 27686409350) (lf 16514593382430) (lf 27686409350) (lf 27686409350)) (node (lf 25816291496) (lf 14589757512734) (lf 25816291496) (lf 25816291496)) (node (lf 21273161) (lf 14523746509872) (lf 21273161) (lf 21273161)) (node (lf 65399509) (lf 8600949602963476) (lf 65399509) (lf 65399509))) (node (node (lf 8141339) (lf 27700010060) (lf 8141339) (lf 8141339)) (node (lf 17068569) (lf 7472853348814888) (lf 17068569) (lf 17068569)) (node (lf 47699) (lf 7330599735944200) (lf 47699) (lf 47699)) (node (lf 213265) (lf 12254093272100) (lf 213265) (lf 213265))) (node (node (lf 31052354215) (lf 7471614250740760) (lf 31052354215) (lf 31052354215)) (node (lf 8471211567) (lf 16518473613358) (lf 8471211567) (lf 8471211567)) (node (lf 8601235784829092) (lf 16377283927076) (lf 8601235784829092) (lf 8601235784829092)) (node (lf 209221) (lf 8597242509288496) (lf 209221) (lf 209221)))) (node (node (node (lf 39657095) (lf 13424765463576) (lf 39657095) (lf 39657095)) (node (lf 31859235493) (lf 24984450076) (lf 31859235493) (lf 31859235493)) (node (lf 28104297097) (lf 14596199980108) (lf 28104297097) (lf 28104297097)) (node (lf 32139496654) (lf 11703824700436) (lf 32139496654) (lf 32139496654))) (node (node (lf 40708755) (lf 17068647837740) (lf 40708755) (lf 40708755)) (node (lf 16020019) (lf 7050089782607902) (lf 16020019) (lf 16020019)) (node (lf 11967695381) (lf 14312477335560) (lf 11967695381) (lf 11967695381)) (node (lf 17075645566134) (lf 16789874468902) (lf 17075645566134) (lf 17075645566134))) (node (node (lf 9998691925767188) (lf 12802238986264) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 5660817894048293930) (lf 6767929488075820) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 24422989) (lf 8599298724896776) (lf 24422989) (lf 24422989)) (node (lf 210207) (lf 8386821859342372) (lf 210207) (lf 210207))) (node (node (lf 7663276581) (lf 7261744967225368) (lf 7663276581) (lf 7663276581)) (node (lf 25819968670) (lf 7049680686969910) (lf 25819968670) (lf 25819968670)) (node (lf 16270021193) (lf 23659049008) (lf 16270021193) (lf 16270021193)) (node (lf 215375) (lf 8601228238968880) (lf 215375) (lf 215375)))) (node (node (node (lf 11565309168772) (lf 26216517660) (lf 11565309168772) (lf 11565309168772)) (node (lf 14914708015) (lf 27669338140) (lf 14914708015) (lf 14914708015)) (node (lf 14651005509) (lf 28363003940) (lf 14651005509) (lf 14651005509)) (node (lf 29676113) (lf 8385170444404756) (lf 29676113) (lf 29676113))) (node (node (lf 28494080644) (lf 16517131430947) (lf 28494080644) (lf 28494080644)) (node (lf 16009749) (lf 8739901728136222) (lf 16009749) (lf 16009749)) (node (lf 60999) (lf 11428943645704) (lf 60999) (lf 60999)) (node (lf 128747) (lf 26348652600) (lf 128747) (lf 128747))) (node (node (lf 13078217174158) (lf 8736602387921944) (lf 13078217174158) (lf 13078217174158)) (node (lf 33737762475) (lf 8457466555695148) (lf 33737762475) (lf 33737762475)) (node (lf 117443) (lf 12939162581012) (lf 117443) (lf 117443)) (node (lf 197931) (lf 8386822127777830) (lf 197931) (lf 197931))) (node (node (lf 31319216805) (lf 12528165338140) (lf 31319216805) (lf 31319216805)) (node (lf 25953925296) (lf 14592978753590) (lf 25953925296) (lf 25953925296)) (node (lf 33483510473) (lf 26343409720) (lf 33483510473) (lf 33483510473)) (node (lf 207763) (lf 8390122273298482) (lf 207763) (lf 207763))))) (node (node (node (node (lf 83603) (lf 200053) (lf 8317830725410876) (lf 83603)) (node (lf 8245948021818506) (lf 12530044393500) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 15696547384002) (lf 17067426224186) (lf 15696547384002) (lf 15696547384002)) (node (lf 65918635) (lf 16795506370640) (lf 65918635) (lf 65918635))) (node (node (lf 23122482308) (lf 13422887981086) (lf 23122482308) (lf 23122482308)) (node (lf 12868137) (lf 6415396690745374) (lf 12868137) (lf 12868137)) (node (lf 16383207118022) (lf 41985592) (lf 16383207118022) (lf 16383207118022)) (node (lf 30729779) (lf 12939141607444) (lf 30729779) (lf 30729779))) (node (node (lf 5047131659050690568) (lf 14182435036224) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 16930540709030) (lf 6556822717099048) (lf 16930540709030) (lf 16930540709030)) (node (lf 23368217) (lf 8174200038640648) (lf 23368217) (lf 23368217)) (node (lf 197891) (lf 8174478674646052) (lf 197891) (lf 197891))) (node (node (lf 30780246661) (lf 12802238995480) (lf 30780246661) (lf 30780246661)) (node (lf 25819444396) (lf 16517131430958) (lf 25819444396) (lf 25819444396)) (node (lf 30722597) (lf 32791140468) (lf 30722597) (lf 30722597)) (node (lf 219451) (lf 8175716430542890) (lf 219451) (lf 219451)))) (node (node (node (lf 51718789) (lf 201089) (lf 51718789) (lf 51718789)) (node (lf 23801976461) (lf 32241638428) (lf 23801976461) (lf 23801976461)) (node (lf 14114132549) (lf 8458431312731200) (lf 14114132549) (lf 14114132549)) (node (lf 15195741743) (lf 6626775655276558) (lf 15195741743) (lf 15195741743))) (node (node (lf 12852745) (lf 13423427475496) (lf 12852745) (lf 12852745)) (node (lf 91699) (lf 6767927609027614) (lf 91699) (lf 91699)) (node (lf 32401366729) (lf 16246163167282) (lf 32401366729) (lf 32401366729)) (node (lf 126583) (lf 11704364717092) (lf 126583) (lf 126583))) (node (node (lf 15482395) (lf 33337176140) (lf 15482395) (lf 15482395)) (node (lf 31748633) (lf 7473265665678376) (lf 31748633) (lf 31748633)) (node (lf 42571) (lf 15961199505416) (lf 42571) (lf 42571)) (node (lf 211225) (lf 8386134664569892) (lf 211225) (lf 211225))) (node (node (lf 15829951136902) (lf 7049676660438040) (lf 15829951136902) (lf 15829951136902)) (node (lf 16545327) (lf 14595394670638) (lf 16545327) (lf 16545327)) (node (lf 27037223) (lf 12117481644074) (lf 27037223) (lf 27037223)) (node (lf 213321) (lf 15966568214576) (lf 213321) (lf 213321)))) (node (node (node (lf 52252295) (lf 13216056901656) (lf 52252295) (lf 52252295)) (node (lf 8316454742348964) (lf 17067426214940) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 8177645701663940) (lf 17074673999948) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 15195757137) (lf 12940775290900) (lf 15195757137) (lf 15195757137))) (node (node (lf 7400970914441363) (lf 27700010030) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 16016933) (lf 8457464676646942) (lf 16016933) (lf 16016933)) (node (lf 6128983214411523092) (lf 11014210853896) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 16271069753) (lf 15965777612842) (lf 16271069753) (lf 16271069753))) (node (node (lf 19662099985430) (lf 14176633763864) (lf 19662099985430) (lf 19662099985430)) (node (lf 25685227187) (lf 7471616935095340) (lf 25685227187) (lf 25685227187)) (node (lf 110800) (lf 19095646222) (lf 110800) (lf 110800)) (node (lf 218399) (lf 8600951750447140) (lf 218399) (lf 218399))) (node (node (lf 14107824677) (lf 14588952221720) (lf 14107824677) (lf 14107824677)) (node (lf 17071677) (lf 8738530559816758) (lf 17071677) (lf 17071677)) (node (lf 6489413298765219880) (lf 14317310222384) (lf 6489413298765219880) (lf 6489413298765219880)) (node (lf 211285) (lf 16241715605554) (lf 211285) (lf 211285)))) (node (node (node (lf 13766483841670) (lf 26220194844) (lf 13766483841670) (lf 13766483841670)) (node (lf 14910510631) (lf 14596199980060) (lf 14910510631) (lf 14910510631)) (node (lf 11688645606021706) (lf 36742712) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 32409246417) (lf 11702189970452) (lf 32409246417) (lf 32409246417))) (node (node (lf 14430743) (lf 17068650459190) (lf 14430743) (lf 14430743)) (node (lf 10844766130423828) (lf 11842310658088) (lf 10844766130423828) (lf 10844766130423828)) (node (lf 111315) (lf 12940772145160) (lf 111315) (lf 111315)) (node (lf 65923821) (lf 15968193531964) (lf 65923821) (lf 65923821))) (node (node (lf 50676383) (lf 6555858496933912) (lf 50676383) (lf 50676383)) (node (lf 8809175004828826) (lf 7472853885685804) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 118467) (lf 15962819579924) (lf 118467) (lf 118467)) (node (lf 211245) (lf 6697148158074922) (lf 211245) (lf 211245))) (node (node (lf 15966585310372) (lf 21226339356) (lf 15966585310372) (lf 15966585310372)) (node (lf 25953394848) (lf 8458429970553910) (lf 25953394848) (lf 25953394848)) (node (lf 8742248285587656) (lf 31980575800) (lf 8742248285587656) (lf 8742248285587656)) (node (lf 209251) (lf 16380497262648) (lf 209251) (lf 209251)))))) (node (node (node (node (node (lf 71301) (lf 207209) (lf 16386402865208) (lf 71301)) (node (lf 87595) (lf 11842310131740) (lf 87595) (lf 87595)) (node (lf 102083) (lf 13219123986490) (lf 102083) (lf 102083)) (node (lf 8742248285049000) (lf 15968188289084) (lf 8742248285049000) (lf 8742248285049000))) (node (node (lf 44898955) (lf 26886311964) (lf 44898955) (lf 44898955)) (node (lf 14914706983) (lf 17074673999900) (lf 14914706983) (lf 14914706983)) (node (lf 11759150178276422) (lf 28374538320) (lf 11759150178276422) (lf 11759150178276422)) (node (lf 32408720081) (lf 12114506833940) (lf 32408720081) (lf 32408720081))) (node (node (lf 48049811) (lf 26221254714) (lf 48049811) (lf 48049811)) (node (lf 5586648824694721558) (lf 11842318522408) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 126675) (lf 5851894024521736) (lf 126675) (lf 126675)) (node (lf 65661116) (lf 16798732839016) (lf 65661116) (lf 65661116))) (node (node (lf 22051) (lf 8737289582694424) (lf 22051) (lf 22051)) (node (lf 16021037) (lf 16515789264940) (lf 16021037) (lf 16021037)) (node (lf 124611) (lf 22322157606) (lf 124611) (lf 124611)) (node (lf 207153) (lf 12254898578474) (lf 207153) (lf 207153)))) (node (node (node (lf 9703941) (lf 219513) (lf 8601229849581628) (lf 9703941)) (node (lf 14642600491) (lf 14179318126620) (lf 14642600491) (lf 14642600491)) (node (lf 101959) (lf 8742241948459066) (lf 101959) (lf 101959)) (node (lf 63298283) (lf 11291506264078) (lf 63298283) (lf 63298283))) (node (node (lf 12336655) (lf 13216058474526) (lf 12336655) (lf 12336655)) (node (lf 29647401) (lf 7259821627168798) (lf 29647401) (lf 29647401)) (node (lf 107089) (lf 28362960932) (lf 107089) (lf 107089)) (node (lf 8813030826419378) (lf 16787446984724) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 11015690987656) (lf 17068242825280) (lf 11015690987656) (lf 11015690987656)) (node (lf 14970393) (lf 8738528680768552) (lf 14970393) (lf 14970393)) (node (lf 56994457) (lf 7330049980126216) (lf 56994457) (lf 56994457)) (node (lf 209815) (lf 6626778608066596) (lf 209815) (lf 209815))) (node (node (lf 15691169481860) (lf 14588952206360) (lf 15691169481860) (lf 15691169481860)) (node (lf 17071675) (lf 14593515615278) (lf 17071675) (lf 17071675)) (node (lf 61196965) (lf 22048436260) (lf 61196965) (lf 61196965)) (node (lf 215361) (lf 8600952555753514) (lf 215361) (lf 215361)))) (node (node (node (lf 10228231) (lf 21917349912) (lf 10228231) (lf 10228231)) (node (lf 25412589197) (lf 24447577116) (lf 25412589197) (lf 25412589197)) (node (lf 5911824443228325896) (lf 14595394672712) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 32409245391) (lf 13075775778830) (lf 32409245391) (lf 32409245391))) (node (node (lf 36528200712) (lf 13217267744812) (lf 36528200712) (lf 36528200712)) (node (lf 25146779283) (lf 8738252460682270) (lf 25146779283) (lf 25146779283)) (node (lf 58963) (lf 11288820336648) (lf 58963) (lf 58963)) (node (lf 31254071) (lf 16239850215460) (lf 31254071) (lf 31254071))) (node (node (lf 49100427) (lf 17070935568468) (lf 49100427) (lf 49100427)) (node (lf 5624718865320136728) (lf 13766999694380) (lf 5624718865320136728) (lf 5624718865320136728)) (node (lf 12182188888462362) (lf 8386818101245960) (lf 12182188888462362) (lf 12182188888462362)) (node (lf 220441) (lf 16239836557348) (lf 220441) (lf 220441))) (node (node (lf 14103629349) (lf 7050088977301528) (lf 14103629349) (lf 14103629349)) (node (lf 16539167) (lf 32241653806) (lf 16539167) (lf 16539167)) (node (lf 62770887) (lf 13491871189034) (lf 62770887) (lf 62770887)) (node (lf 212301) (lf 8175717235849264) (lf 212301) (lf 212301)))) (node (node (node (lf 19149321) (lf 14182424550424) (lf 19149321) (lf 19149321)) (node (lf 8468586027) (lf 16518473613340) (lf 8468586027) (lf 8468586027)) (node (lf 8177645701662856) (lf 18826176008) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 29679153) (lf 5992633124538388) (lf 29679153) (lf 29679153))) (node (node (lf 22297109) (lf 13426115510326) (lf 22297109) (lf 22297109)) (node (lf 30696981) (lf 8458014432464926) (lf 30696981) (lf 30696981)) (node (lf 16796599297172) (lf 7328125834763272) (lf 16796599297172) (lf 16796599297172)) (node (lf 33484826840) (lf 15966582919216) (lf 33484826840) (lf 33484826840))) (node (node (lf 25677872795) (lf 6062590089247768) (lf 25677872795) (lf 25677872795)) (node (lf 25416259227) (lf 7471891813004332) (lf 25416259227) (lf 25416259227)) (node (lf 52837) (lf 16374331137038) (lf 52837) (lf 52837)) (node (lf 207141) (lf 6626778876502054) (lf 207141) (lf 207141))) (node (node (lf 23800925861) (lf 8739900922829848) (lf 23800925861) (lf 23800925861)) (node (lf 17070641) (lf 8457467897872438) (lf 17070641) (lf 17070641)) (node (lf 33483510503) (lf 23927484466) (lf 33483510503) (lf 33483510503)) (node (lf 210263) (lf 8386823738390578) (lf 210263) (lf 210263))))) (node (node (node (node (lf 71303) (lf 203117) (lf 8316593774820412) (lf 71303)) (node (lf 5372024291182269986) (lf 13766462820380) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 13576213061) (lf 8738943413551162) (lf 13576213061) (lf 13576213061)) (node (lf 62773995) (lf 15968456724542) (lf 62773995) (lf 62773995))) (node (node (lf 53288587) (lf 27700010012) (lf 53288587) (lf 53288587)) (node (lf 12869165) (lf 6555859302240286) (lf 12869165) (lf 12869165)) (node (lf 11759150042745870) (lf 32804509812) (lf 11759150042745870) (lf 11759150042745870)) (node (lf 16593399697616) (lf 8597101312237588) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 6414433838244998) (lf 16518895689786) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 5588619561984085014) (lf 8737566608087080) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 126615) (lf 8174062599686152) (lf 126615) (lf 126615)) (node (lf 56895) (lf 8174203796737060) (lf 56895) (lf 56895))) (node (node (lf 87715) (lf 6767239608948760) (lf 87715) (lf 87715)) (node (lf 17070621) (lf 8739903607184428) (lf 17070621) (lf 17070621)) (node (lf 30724709) (lf 25274947644) (lf 30724709) (lf 30724709)) (node (lf 213303) (lf 8597241703982122) (lf 213303) (lf 213303)))) (node (node (node (lf 39129733) (lf 210303) (lf 8600955240108094) (lf 39129733)) (node (lf 8200149541) (lf 24441805852) (lf 8200149541) (lf 8200149541)) (node (lf 60658375) (lf 8458018995867712) (lf 60658375) (lf 60658375)) (node (lf 32408717997) (lf 12940773718030) (lf 32408717997) (lf 32408717997))) (node (node (lf 27824823947) (lf 14182426123294) (lf 27824823947) (lf 27824823947)) (node (lf 32392960681) (lf 12528165346334) (lf 32392960681) (lf 32392960681)) (node (lf 21274185) (lf 28364533802) (lf 21274185) (lf 21274185)) (node (lf 65399539) (lf 8597925945964564) (lf 65399539) (lf 65399539))) (node (node (lf 14864921996424) (lf 14595423774792) (lf 14864921996424) (lf 14864921996424)) (node (lf 7664849433) (lf 7472303592996904) (lf 7664849433) (lf 7664849433)) (node (lf 65385161) (lf 7330462296989704) (lf 65385161) (lf 65385161)) (node (lf 206089) (lf 8315628480913444) (lf 206089) (lf 206089))) (node (node (lf 5299825684777029154) (lf 6767926803721240) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8740691487) (lf 25789759534) (lf 8740691487) (lf 8740691487)) (node (lf 64342725) (lf 14315699609636) (lf 64342725) (lf 64342725)) (node (lf 198981) (lf 6697286402335792) (lf 198981) (lf 198981)))) (node (node (node (lf 37556871) (lf 11841667356696) (lf 37556871) (lf 37556871)) (node (lf 31856089765) (lf 17066889341980) (lf 31856089765) (lf 31856089765)) (node (lf 31327621831) (lf 8458844703336520) (lf 31327621831) (lf 31327621831)) (node (lf 16524813913294) (lf 8386956345506830) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 36528218120) (lf 26217584684) (lf 36528218120) (lf 36528218120)) (node (lf 16654588003474) (lf 7471889933956126) (lf 16654588003474) (lf 16654588003474)) (node (lf 124627) (lf 12938087790600) (lf 124627) (lf 124627)) (node (lf 65400503) (lf 12254388970534) (lf 65400503) (lf 65400503))) (node (node (lf 19528687039508) (lf 11840162641944) (lf 19528687039508) (lf 19528687039508)) (node (lf 8202774059) (lf 16515789249580) (lf 8202774059) (lf 8202774059)) (node (lf 104091) (lf 8176261622958088) (lf 104091) (lf 104091)) (node (lf 217373) (lf 7331290688813092) (lf 217373) (lf 217373))) (node (node (lf 7661178377) (lf 8457463871340568) (lf 7661178377) (lf 7661178377)) (node (lf 25684700831) (lf 16521157978158) (lf 25684700831) (lf 25684700831)) (node (lf 8671741968485542) (lf 16378089233450) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 221517) (lf 8316592164207664) (lf 221517) (lf 221517)))) (node (node (node (lf 22722974343) (lf 17068642594840) (lf 22722974343) (lf 22722974343)) (node (lf 6589009423) (lf 14595394670620) (lf 6589009423) (lf 6589009423)) (node (lf 54367883) (lf 19900966420) (lf 54367883) (lf 54367883)) (node (lf 15195230769) (lf 6625951826855956) (lf 15195230769) (lf 15195230769))) (node (node (lf 14588969297028) (lf 26220206134) (lf 14588969297028) (lf 14588969297028)) (node (lf 14961173) (lf 17063668127774) (lf 14961173) (lf 14961173)) (node (lf 45591) (lf 7328538151626760) (lf 45591) (lf 45591)) (node (lf 128635) (lf 15966851354674) (lf 128635) (lf 128635))) (node (node (lf 11016497343630) (lf 7258858749180952) (lf 11016497343630) (lf 11016497343630)) (node (lf 25684694683) (lf 13217244938284) (lf 25684694683) (lf 25684694683)) (node (lf 118501) (lf 12114528854036) (lf 118501) (lf 118501)) (node (lf 202023) (lf 15965226037286) (lf 202023) (lf 202023))) (node (node (lf 31319216807) (lf 11566088993820) (lf 31319216807) (lf 31319216807)) (node (lf 25954187937) (lf 7472855227863094) (lf 25954187937) (lf 25954187937)) (node (lf 33483510501) (lf 16791479838770) (lf 33483510501) (lf 33483510501)) (node (lf 210267) (lf 8316592432643122) (lf 210267) (lf 210267))))) (node (node (node (node (lf 75403) (lf 213361) (lf 8176268602279996) (lf 75403)) (node (lf 12804953031818) (lf 16515252375580) (lf 12804953031818) (lf 12804953031818)) (node (lf 5840189336398889988) (lf 8739493169369146) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 65920747) (lf 14319994576964) (lf 65920747) (lf 65920747))) (node (node (lf 37033092) (lf 32263430172) (lf 37033092) (lf 37033092)) (node (lf 17064495) (lf 8455815409192990) (lf 17064495) (lf 17064495)) (node (lf 32132931215) (lf 28358766612) (lf 32132931215) (lf 32132931215)) (node (lf 16593398636720) (lf 8315763772384276) (lf 16593398636720) (lf 16593398636720))) (node (node (lf 9855475836790792) (lf 25812572224) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 25683644055) (lf 14178781256744) (lf 25683644055) (lf 25683644055)) (node (lf 31765077) (lf 6626087655197704) (lf 31765077) (lf 31765077)) (node (lf 57921) (lf 6626366291203108) (lf 57921) (lf 57921))) (node (node (lf 5263725831013024772) (lf 7470927055968280) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 50690747) (lf 12806265531438) (lf 50690747) (lf 50690747)) (node (lf 28625477) (lf 31180527720) (lf 28625477) (lf 28625477)) (node (lf 202041) (lf 16240641863722) (lf 202041) (lf 202041)))) (node (node (node (lf 43326085) (lf 217471) (lf 43326085) (lf 43326085)) (node (lf 10559441249522724) (lf 19946524) (lf 10559441249522724) (lf 10559441249522724)) (node (lf 8106588688450694) (lf 16518473619520) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 122479) (lf 6626363338413070) (lf 122479) (lf 122479))) (node (node (lf 27690344074) (lf 16518888349726) (lf 27690344074) (lf 27690344074)) (node (lf 32262677164) (lf 16513910201374) (lf 32262677164) (lf 32262677164)) (node (lf 29663821) (lf 28366106672) (lf 29663821) (lf 29663821)) (node (lf 33484557013) (lf 8601224480872468) (lf 33484557013) (lf 33484557013))) (node (node (lf 7616019) (lf 28496930892) (lf 7616019) (lf 7616019)) (node (lf 31752761) (lf 8739490753450024) (lf 31752761) (lf 31752761)) (node (lf 47691) (lf 12937530994696) (lf 47691) (lf 47691)) (node (lf 215313) (lf 6626916047021092) (lf 215313) (lf 215313))) (node (node (lf 31052353159) (lf 8456776676568088) (lf 31052353159) (lf 31052353159)) (node (lf 8471211551) (lf 17068231524398) (lf 8471211551) (lf 8471211551)) (node (lf 29151847) (lf 16789600790564) (lf 29151847) (lf 29151847)) (node (lf 206151) (lf 12942899703856) (lf 206151) (lf 206151)))) (node (node (node (lf 43851399) (lf 12803740038168) (lf 43851399) (lf 43851399)) (node (lf 31855037069) (lf 14181197181980) (lf 31855037069) (lf 31855037069)) (node (lf 31329718981) (lf 17070110579788) (lf 31329718981) (lf 31329718981)) (node (lf 123505) (lf 12116141563924) (lf 123505) (lf 123505))) (node (node (lf 47000211) (lf 25007256622) (lf 47000211) (lf 47000211)) (node (lf 14968357) (lf 13215365890078) (lf 14968357) (lf 14968357)) (node (lf 15725791765) (lf 16236622698504) (lf 15725791765) (lf 15725791765)) (node (lf 127609) (lf 12117486886954) (lf 127609) (lf 127609))) (node (node (lf 19528695167508) (lf 13214557419544) (lf 19528695167508) (lf 19528695167508)) (node (lf 5660817894048293914) (lf 7049404466883628) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 24422941) (lf 21512132622) (lf 24422941) (lf 24422941)) (node (lf 213279) (lf 8597928093448228) (lf 213279) (lf 213279))) (node (node (lf 6587435529) (lf 7472851201331224) (lf 6587435529) (lf 6587435529)) (node (lf 25819966622) (lf 12806270252086) (lf 25819966622) (lf 25819966622)) (node (lf 16270021161) (lf 12942920677424) (lf 16270021161) (lf 16270021161)) (node (lf 216399) (lf 12943168139314) (lf 216399) (lf 216399)))) (node (node (node (lf 13764332424324) (lf 42753052) (lf 13764332424324) (lf 13764332424324)) (node (lf 14911036943) (lf 28476217372) (lf 14911036943) (lf 14911036943)) (node (lf 5984586550283113540) (lf 28364576810) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 29676081) (lf 8596276678510612) (lf 29676081) (lf 29676081))) (node (node (lf 77335) (lf 16517144830006) (lf 77335) (lf 77335)) (node (lf 30702117) (lf 8458839066191902) (lf 30702117) (lf 30702117)) (node (lf 36375) (lf 11703821554696) (lf 36375) (lf 36375)) (node (lf 128699) (lf 31180509240) (lf 128699) (lf 128699))) (node (node (lf 13078081645710) (lf 6063277284020248) (lf 13078081645710) (lf 13078081645710)) (node (lf 6697975103968410) (lf 8738941534502956) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 117411) (lf 13076601535508) (lf 117411) (lf 117411)) (node (lf 199979) (lf 6274935689863210) (lf 199979) (lf 199979))) (node (node (lf 31317117577) (lf 12803044293660) (lf 31317117577) (lf 31317117577)) (node (lf 25953925280) (lf 16517131442230) (lf 25953925280) (lf 25953925280)) (node (lf 33483510441) (lf 27954028600) (lf 33483510441) (lf 33483510441)) (node (lf 220075) (lf 8601228507404338) (lf 220075) (lf 220075))))) (node (node (node (node (lf 99987) (lf 203659) (lf 8388199470112828) (lf 99987)) (node (lf 16105366963338) (lf 12804923349020) (lf 16105366963338) (lf 16105366963338)) (node (lf 14595424355460) (lf 7473268081597498) (lf 14595424355460) (lf 14595424355460)) (node (lf 61707947) (lf 16248971778152) (lf 61707947) (lf 61707947))) (node (node (lf 45161092) (lf 11841668929566) (lf 45161092) (lf 45161092)) (node (lf 17064493) (lf 6556134180149278) (lf 17064493) (lf 17064493)) (node (lf 14321487285390) (lf 25543353918) (lf 14321487285390) (lf 14321487285390)) (node (lf 65923827) (lf 13076581085204) (lf 65923827) (lf 65923827))) (node (node (lf 9857679021583368) (lf 14594341644352) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 16930540709014) (lf 8456778824051752) (lf 16930540709014) (lf 16930540709014)) (node (lf 31765017) (lf 6204150064894984) (lf 31765017) (lf 31765017)) (node (lf 199555) (lf 8315216164049956) (lf 199555) (lf 199555))) (node (node (lf 11842341913732) (lf 13214557428760) (lf 11842341913732) (lf 11842341913732)) (node (lf 97855) (lf 13219120837678) (lf 97855) (lf 97855)) (node (lf 26511909) (lf 11429481565220) (lf 26511909) (lf 26511909)) (node (lf 198973) (lf 8316453919946794) (lf 198973) (lf 198973)))) (node (node (node (lf 51726981) (lf 203137) (lf 51726981) (lf 51726981)) (node (lf 31856089771) (lf 33317477404) (lf 31856089771) (lf 31856089771)) (node (lf 10890807817) (lf 8739906291539008) (lf 10890807817) (lf 10890807817)) (node (lf 29152847) (lf 6697144399978510) (lf 29152847) (lf 29152847))) (node (node (lf 21241353) (lf 13216730873896) (lf 21241353) (lf 21241353)) (node (lf 15494707) (lf 7049402587835422) (lf 15494707) (lf 15494707)) (node (lf 63283919) (lf 16246165788732) (lf 63283919) (lf 63283919)) (node (lf 31780467) (lf 12116681580580) (lf 31780467) (lf 31780467))) (node (node (lf 41760403) (lf 14596229081166) (lf 41760403) (lf 41760403)) (node (lf 8739115545) (lf 8458840408369192) (lf 8739115545) (lf 8739115545)) (node (lf 42523) (lf 6909074462504968) (lf 42523) (lf 42523)) (node (lf 213273) (lf 8597240898675748) (lf 213273) (lf 213273))) (node (node (lf 86569) (lf 12802243720216) (lf 86569) (lf 86569)) (node (lf 16545311) (lf 16519547359278) (lf 16545311) (lf 16545311)) (node (lf 62771943) (lf 12254920598570) (lf 62771943) (lf 62771943)) (node (lf 214345) (lf 16241447170096) (lf 214345) (lf 214345)))) (node (node (node (lf 70153) (lf 13214558224408) (lf 70153) (lf 70153)) (node (lf 8316454742348940) (lf 13769684058140) (lf 8316454742348940) (lf 8316454742348940)) (node (lf 7614145052117128) (lf 8458845508642894) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 29679209) (lf 13490531108884) (lf 29679209) (lf 29679209))) (node (node (lf 76309) (lf 28505319470) (lf 76309) (lf 76309)) (node (lf 16016917) (lf 8738939655454750) (lf 16016917) (lf 16016917)) (node (lf 32940337813) (lf 6202225919532040) (lf 32940337813) (lf 32940337813)) (node (lf 31773241) (lf 16790411339818) (lf 31773241) (lf 31773241))) (node (node (lf 19662099985422) (lf 14588952197144) (lf 19662099985422) (lf 19662099985422)) (node (lf 25685227179) (lf 6768204365984812) (lf 25685227179) (lf 25685227179)) (node (lf 56729760) (lf 12938357274638) (lf 56729760) (lf 56729760)) (node (lf 220447) (lf 8601226628356132) (lf 220447) (lf 220447))) (node (node (lf 14103628297) (lf 16513104910360) (lf 14103628297) (lf 14103628297)) (node (lf 8740696625) (lf 7050093003833398) (lf 8740696625) (lf 8740696625)) (node (lf 6489131342348980264) (lf 15966577676336) (lf 6489131342348980264) (lf 6489131342348980264)) (node (lf 212309) (lf 16379155083314) (lf 212309) (lf 212309)))) (node (node (node (lf 13766483841668) (lf 25007256604) (lf 13766483841668) (lf 13766483841668)) (node (lf 8468059663) (lf 16520352668700) (lf 8468059663) (lf 8468059663)) (node (lf 11688645606021700) (lf 55384120) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 32409246385) (lf 6696732888421396) (lf 32409246385) (lf 32409246385))) (node (node (lf 14433815) (lf 13219146793018) (lf 14433815) (lf 14433815)) (node (lf 93751) (lf 6415398032922664) (lf 93751) (lf 93751)) (node (lf 111303) (lf 13490527963144) (lf 111303) (lf 111303)) (node (lf 65923773) (lf 16243071440956) (lf 65923773) (lf 65923773))) (node (node (lf 50676377) (lf 6766964731039768) (lf 50676377) (lf 50676377)) (node (lf 8809037429298330) (lf 8458016311513132) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 118435) (lf 16237697488916) (lf 118435) (lf 118435)) (node (lf 216365) (lf 7330466860392490) (lf 216365) (lf 216365))) (node (node (lf 8174891678910600) (lf 14177439071260) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 99907) (lf 8458842287417398) (lf 99907) (lf 99907)) (node (lf 8742248285587624) (lf 32785885240) (lf 8742248285587624) (lf 8742248285587624)) (node (lf 199017) (lf 16792815695928) (lf 199017) (lf 199017)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x855c00a04b612f30a810e1248439143c6062dd850d04fc1222a9413704d800e04f612b2978a21848cb9230da12e0de611330a8431843cd4637347c70c887c5842c322859843d840cc1a141810210860e32e283de1ba60cb06b85970c88595828cb7e326607704084f61085aab2c085a30c885a1143c3060e1850e0d75aa704684353d9cfea3d95aa31b98ec169dc06a0765a4f32c9a4d69ac80226b882d693cc123124ddb06b807a27081e5372cdca2808dd9401d03e40159df0a3828a01059cf2d3a145636cef2390a0fd405cc1e31a4e3b38e80053fecb6e3c2ccc62ee4e8f0c5a075394ce523a34eeb02e8a213b7cb7e300484b2028849188cc4a155862240647bf0c5806e129833d1bac0ae0dd46234158f09107cb620d0c3160d0434f188841e1a483161ba9a761ef9a6a3b59aaa179834d3b5c316842434f677807606b834e2b985a138fc31684047c706ba1251bac7c669a86ea85847c718887c61079a4e1a7a1611f1c4826a086ea1f19a691bac6ea06b8e3d1bac62210786920c5a17d1b9d0523b546230c5830e0c49a4e69a862269d8ede0cd84826a085d617699de6aa81ae8498d42109842a1b586ea1b998d93b7da760c49a6a0c39a4e0c5a10e677807606b834e2b98b621689aaa1b185da6a046230c39a4e3fea15a6739aa9107c3161078622110a155188c41e0c586222d683420d284aa01d9a8238fe16e677462310783163b7841e3fe9aaa85699ce6939aa62caa0ca69783162b98b4e6a88cde66a84a66a085c217c9a6a677a0a281c90161888e3e3baa16968dc31601f8b660d259cf1209a353fec3162d88edf8488349390ce423b74e4f2b68e4e3fe47bf0c585b216d99de1ef9aa9107c41e69a831669d85aa16c85b66a099de6aa80762d8a15e0d347c769d831616a85b216d9a826779aaa12087bf01d8b620d3441f8329a5e0c5a12a677807606b87c681e834e2b98b4e2d68b6281c85a26a89aa66aa8cde1efa112107862210da0e20469a9613999cd844c44e119a112693441f0df85563c18e3e3ba841e69386c668de17a6a0441f305841d1efe12a677831601d87c60d38ae62d89aaa06b85a28329a5e85e9a821ae9a961ef9a751f1da7668da12a67783161f1a0723509aaa17687326a047c71f184ae66a61873088c262a947c78619a4e832862285a8eea38f8f0668d84420df9a5e6a987c66a086ba6a587be86247c76a984420dfa0ca69787c6862cce6155616b110a169188da4e1889a5d68de12a67781ae0c5a1266aa9a76176a161188da3613386226a5618784a99de06b83161209a82861a17f849a17d861c4826a083361b586ea1b9842610a98da350a17d860c5563b590523c1617f6aaa17b1769a75636c31681c81ae01d98da0dba1772048aa50dbcb16010836e2c58042369821a191617321a804185bc5d669d616700b8426168610f0c5a10d84ae12a8599a7585ac41e66a8c1612b9aa5859c5d6858da82857c4a666a612b69d85e66aa831685760cb0c5a12a69da0ca67785e66aaa15f2d8a1220d34eef3b690563bb615b0c5a157848833d854cc2a10d614f0c5800e0d3614b2d8a1430c5a1413cfe1323cf61470c5834d850c06e0d361070c5a10584fc80a01f8b66210613b202807e2d9884984dc3162d3834184cd0523ba60cb01da12a69d8316636834e2d98b626aa85b669a81ae07981da293a0c984bc01e10d612b12699a9849cd42168612301b99a9847c31601f8b660d1611b01b8131407d01e3b2d03e3b2611730f812610e610f8439a75844c6c66a0610f17585b21799a8269a9aaa1b1a10b2d88d4216880120d361071aea103165859a0048ae60d360ff0c3809613d836183ece6683dd0623aa41732d58e0905bc16e007817183cd5f605498c583bcd4235d600f36c8db68035a5b0238b720d85a4b618866a4ed5a236969a2268f84da6925a5b6969a321339a25696c4f21329a59549cbfa0fa8b421304c0f30395265748bae5734f8340d8f8168dda3669784ca6934c0f30395322ea952d303cbb22ed95f5302cc0e2b78c0983ac55214b9351839c9962908a21687c39a0e09a1d22bca562b0489b22b889a2884c9f30d8c9d838c3221b585a22c08431837cc3a10d4df730b8c9530cc6fe233cdf637c8b15230c8ce27f88c12f2c14e2f24c2f30c8c2e2a952df29882592f2d2d205592dd2f1d05a3ef4acf2f28ace2f160db2ab89b6835c29e834cfc24128e99833c8d623c60cb0c5834e0798b6227160c73668d96830cdea2c560bf0bf93f182eca5282dc9762ae60b3216a0af25d893d329cc3610f4ca33298af232860ab08fa0a73aa906239e46f33ae8fee41c426309d87121ab424f0988a0609346cf1b3812210e46ef1bc8aa21bb60a33058c49827cb6e3068c89826cb462fe609709aa081824cc563198b15823c2860b8608b1928742821c57e18560831d5a07d32eccc232ea04181fc1fe0ae411304281122a9607b2c28ae281dc0760d3607306b859d81bc3060cb606b01a812d) (ReplayFast.packedGroup 6 0x81f4f2307d868a3c8424318e8242550a1f62958aba1c785468a3a2a638b95558a9c94e896954655280d28a8cab206782ae8a7e19239a628f06f81ce8a3629b2ac82ad87dc242556954218e8e324b383022b08ac615180ca294a1f603e857667c4e33556954218e8a5a2ae854687d8e3255561f7253a25a25f954655380d287a8f860678e773d68e75854c22e8908e6d3e8cfa22444fb34188fa1090c24218e8666090856a18e85463ec518f03280d24c849cf0c7a151090c63a27396ee22b82f64c7867227396ee22b82f64c7863a0328a5646391960a18dee87da29a382422f09089de08b629b3738dca2838d9a3658b422a98c262c561f73548d6a5b981c22628aae28ca1f609049cf18ea2924c78dee070868a28f8e2627396ea413a25a3fb96da3a280d609049cf360919638996ea89696da2ed8dc23548d5638296e6316899629089ce271807a21062973608e2638396ea354a25a3708bb65b662930bda2698a3c54a554628b2a28a720a862873879f818a0e2423d3454b265854989fc98a28b81ce3558aae26e625f256819587acbb628d80d2214895e224503340d9031874ca062878dcd86fcd9a2f38dc5587ca223718bea21b561b3548d6a86f96e5583c832271560b070a1ad152cd6a273452715285265a755133d1940f1c787d54bbca328974fb304d9ba93c8c1c208d4ebb3c98f223fb904a3ec906a2458a82388463b18ea1d250382fa544826a0bf92ee07d8eba5878a3e389961a89681c258280ce583961708c8ab2581e1ea3a0560308582860bb55fb09d871207082a11fcc1d2010463b18e870250387f258082763ae961e2b08a262909616196c1ce2ab8d56867463b58187ee196960657e879a5448eba5878e26586814e2b0a25a2968ac658280fa4bb897e033816e66e463718d8a1e18e47f3581865a1e48eba5878e265868dee1cb8ac63848d161fc42570828a4e09556075818eba587a26a4bb86862b08a5258280fa03399f589ec92e05b50432f1904189dc27a18586ae3c7cf1e89cd05a3cd626f262881a26c4f1b4188f1989aca5a2b04fcf4188fce27d626729389cd896c98288eca522ae609716e9d853d5cf5a3d555ff41b8faf40d8fad196d5fe503a25a19682fa54482fe4bb8eba587866228f81fe09aa095884c0ce08f6097070823639e90623aaa07e1e095f9196e09657f8eba58796061968a52296960a03e92ee15aa2120339a51825d5fe581940e89995128258eb640d8fae3ae961e38ca23a586626757f8eba5879606196a25a0bd92ee3ae961e38c961a2ae898204d960a03ea2630339999897c1c608d60873618652821625b5038eba58795fe2b08a262948a5a290960a4bb961607e86622628aae071823639f905a3ef89b6206960d874ceba5878e2a58161a715f8261830c99e2a956132e28c0145ec11201051773678dcd3aec8ae869a0c22958dce36795fe50382fa544826a1e2a07e3ae8fee41c8d963668d7a372a1d24bb917645e8aba88b96023788e22895961a32d8c72584897658280fa30081360338b4266b62572f782822c5622f1cba22d894ceaa4188e920a7624f03382310a0cc4e37a8e0909fc79a09f809e0ba427f1e6a1ce0a0827e01061d3874a0c1823c7968234ebf3d68ebd892dde678085e276260c3581a1a6372917645e8e2e5868a562f78bce2ae8dce3438d968308e09891d04a3c862434128e8188fcd9a3658b1588ecaba253897e260960e584960a88dc8d6054a233214891188bcdee383622b28e80ce21498ce08fa22727d8e7a4188fcd03fc0fe0ae622326589cd887c996271621b09d870a0a862170a8a18b8648e7d829c26a07da18a0ae40ff829823503ec0fa00280fd884c52e57e620f2e88dd5882c0ce2236207073a19d880c1c6867c98a86761ff15f8eba0988fee3ce61fb1938615873c79a08582e186dc2f62b061a7503a1ce581a1b65448d6a585871e86961af28c898a86b61f786a89b9873e1ce50361f3367a1ef2978bea37561cf87388ad417d06241761cf86d951235a9616354826a2ab898a87382fe4bb8a3283589b987ad04a3a6829d86dc8ae86d82fa58161b722b8d6a5858d52503871e86d61e71e7821682361e321688c9877c74a09e82b9876c2fa22b61d70339989874c2fe22b61cf2958aae26281be07192ee0bf82560938aca28780be253960e3758ba222d960a28a881a26ca1cb225a1c73efa1c34168f7986fc1ce26e61bb07382a13f0d04a3f061a71d9a1a586dc1ce2ab898a0bd92ee28c89ba3f0904a3a682ad86cd05a41961af26e823686acfbe4168e7d869caae2628d5209a81ce0a88e963a6905a4128eae3f082ba27789b9868cfbe4168ead867c9ba3f0904a3a682a1866cd5e3598b15865cfee3ae61934168e95863c26a825a18b0a8a17f3aa90623a4617b2928dcd0a0c2820b8432f015832d85bc8de82c4b9b2d588412e5cb9a2e58a2185acc36326616701a8139858cfee3a2615f2d08bfd856cb4231a448f0c7810e1238439)) (q (ReplayFast.packedGroup 6 0x3c5cf5a3c54ea33fb8ea13cbd03e3cb4ff341590393d8d0563d84ec74158ec53fad0564064f9740d8f953bfd0363bf4e7340d8e713dbd04a3db4fd741290453c4d04a3c44fd34168fd13e3d05a3e34f434188fd53ccd0623cc4e4b3d08e493f9cf4240a4fe33d090113dacf423da48573fa8855397cfea3974fdf40990812b6d0522b64e3b4148e392b6cff22b64fdb3fd8ad92a3cfe62a34fd73f78a8d3f4cfe22a349f73f589f53dccfda27d4f6f3f489f5215cf6e2154e4b3dc8855001ce4a00143670c283658c2c6d610c8b0210ba30700b85a18b9ca668b961030c3a1016a9c31e6a946eb0c686e983bcb6283b61270c8a125837c31e8374ca70c78ca50d2c3160d2483b2028839211c80a2114d4f2678d4d1b3c31e1b341bb26881b90d1c3160d1433f0c5833d0dec31a0de442f0c7842d0ddc31a0dd43730c68371274c99627449cb26589c9238c812238483f202883d210c80a210486f203886d10fc31e10f44330c7843110ec31e10e44370c78435169c322169459f0c8859d166c32216660730c8a071580c79e580612f0c7a12d838c31a83861170c7a115895cdce372a1be365a2558c0c85e28862ff0ada2fb2a189118bdca5e2fa8dc58bccaf62ff62ef07e861d583c99635c960d8bac5e617d9e818b3c65e07ea1ad8b2cf7a39f823227b89722244f9b3fb8f998adcd5237261c3214a0ce223a1c23e361b32d38c01867c20a09656cb8718889410d04237056c7885822d4c6c2f6879502f3718e0a2e88f7f3108cf13a2c1f60ae4e832ab81c688642434cc81c65c840d7152863a199863a15280d60908e821c2852615d8e893a0ce2e5b4468337a8de62c540d71a08a560354e334128f7d035e25a0354ba71f5a28208f4297316902d035cba6035854a1c2863a09080fa1ce8546463856a69540d71528ba618e8242199931a5b080d62ae894e25f80fa5b296c604d85462ac88d663399960678d0a3998e6e39c99b2418904a40d8e1e3868fde3a08f522a3822e0a587d52e9c54a18e866618e82421528ba61c2874e8a48e313a2c73a7db4ba72e98aba09a876625f96ca3a296c538cc7aa1ce9ff11a0c54a090863a1a08e31408e21a8a587d51a0ca521a04ea73d68ea51a0ca5a4088a421a08e2a4cd97025c980d65aacaae071822e862a21938ce25a38c4e974168e9657e4e3318e854a38c868203e813638a9336413c0ca666502f3138b1538cc63a090854a40882762aea29225f8e321d2904d408ce2a5b54ba78a4953d152c63a8ad854a4c78a562ae894e2e996ea40889765b7813615d96e22ac88d6032854e067999639a88b64169bbe3e38cd623e502318e96da15282425af90222ac96dd408d31e03595fa19c81c23aace9a890822d2e9e2b62958aba253854a4c78dae09096be09d863a32ba25a25f96da03e96e25b7813628e80d62ac88d66338e3642090264088ba63788a8d2e9c8d62148fe23f7905a4188f7a3e98f8a224890e23e8ba6693454b8b296ea8ad8a6609096be09d863a2aea292550854e8b396da0348eaa3678dce3548d6a5b987121528aae28aa19d3aad6be8a495422998aba25382765aaa1f63aa906240b4f3786c8f358b2e2b6299863a2aea2928b2954187fcde209da1fe87d62e73678dd58b8cde21dca1a5152c1be073854a5b962b78ada2df5baa2bb38996ed8adc2425bba2ba5af8276378931e18ea25a5b680d61a280fa8b7a2b625f8f765b896de04d90622ac88d63f798ce2a362df2ae8a425b98aae071960608b62db4168e960a762bb8a4954218ea2ba5bb62d73108e11503c81a2254b9b3ec8f7526dc98a26d49c723588f9090c2420ac940e3c88b9920cc9c620c8c69544c1c22ab8d5686b4b9b09082b25038b9a46546831a0867e4cd4b9b290940e0908b9a1d9871e38a93365c981c22aba0a5503c63a2e682425448526199876609a940e3d190623aa82be053a2d338b969d544c7662968aba25f8546199826a54490623aa82be8b0c14e05496958a5e1923d2504f38a971e5c48e8b15181520afa0fa8974b9b09082b237b863a2e68e8a5bb8f230c088ad3a2d31e09a82b228f8f2239f8e8a4168fee3a5904e4c7868a28f919629096e62ab81c68a587020a851970c08ac13efc8522244b9b0908dee18ea2c22968aba8b296ea15391968b396da3ef8a2a5b9899635a854a2718e0a0758b998b3c94e25d96de5b88c7205488d6586e25e8b189153efca5a2aea2ca5ba854e253826a0348bb23ef902e4188eaa87d91765aa502f399819d3efc26a3548d6a5b9898a2aba20658687023ef8e124168c423ab8f7a40b8cf22248e1e27b82b98b2c94e896897e5b696e25b780d20548852235818e244a2c73ec8e658b0d6ee18ea2ba09062bf2ac829d8aeca5a2aea2ba38996e98aec94e896897e8ad96da5b896de3dd81522148fa323590623e862b7896897e5b6a1ea5b862b329285498abca6637362ab3758b862884e470018fea39162a707d8235899c996899628f032823d87dc78a) (ReplayFast.packedGroup 6 0x912c11a01064471e487e9910c27607e81c62ab960608d643f2d08e158e0c5320664e4f39380c2001507330d8435152c0e615282fa4f8929e515945207d8a328969446033a3825168d8241c943e88b8d5251281ca2aa8e4541cca3226281f6378944209e877e3ab8eb28658f6e41c884e2148e225138c6e25f893a2348fd22aa944990ecd162ae638389694468cc894e25f944a513881a05488528e064378d9891990cc1ca86bc64e86b642f02fa42b0d48405909c1ca908c64e08d628f1a2a28d907c10e10d641b3c68e79905c5661fa641305682b5903c0d206663531e3a351152c0e64a7854a514540f354a22d152c54a3899459152ca320be93e207d8a568cc894e503943a3678dce3758d522e881ca1529446033a1ca512454b28c8bf6512863a2aa8549503e3322538a32364878a903943e5108de23aca19638c90723888cbe31c944e25d944651280ce503640f28ca22e35496e98dec7828d4c14e0b062bb1dd82bd5bac1f6072864e08da1ae39e8a7683da1f52e7cc6e2e756e783d94413f6cfda3d988294c7c1524c789155b8cbf637556df2a188f95b6c152063554305482b5510c27a8d4454b0328e45039c54a2968ac21528a5a0bd9542510826a5b78ab203996ea8ae96da25a96e6693897e5b888d621481522448fa68648f8e0a7a37a83356e715296de8ae96da51082f6550826a5b9a40b28aa4098aec0e689696e9039c0e68ae50632d58841039c0e65b6944203590625b98a2a03996da15294425b782f6550826a90296e5039c54a2968aba51080d65b7896e2ac82f6550826a25d80e65b888d6054a40607b89ee4b7891206fa2da3e9640b20681ce40d640725b88d6054a4030ad8eae3ad8f8e3eb88fa32d89158ffc26a87d63fb09a82b921bc86e2886323054a3218fdc9b28c488fd8fccaaa833a31226c63ef2069b258facf423e263e73a4a0f63eca3a78e982b58f8e0f60af63df2d788398f6cc5a21063d7082825d8f4c85a24e63cf2a088f98f2c8d63d063c701c883d8f0c1520af63bf21490818eeca668edcbee37563b302b8379188cc8631f86218ebcc4238263ab2f98b15287ca1e09763a727b89118b5e2d623e63a31dba38b09ea07d5bbcd96166531f2a182b5152d31e15294425bba38a89696da2b08ac60338a42253897e5b996de5b88aae8e7c81a870639b02883f98e5ca522608ac95bbd6ea5bb896e5b756ef152a30e15288ae5bba38a5ba931e51096e6071a3965b680ce2eaa1ca5b763971528ab58e4cdee384638f07e86624bb4f0f2138f0d8e2c54a4c78a3e22b96ed8e1c81623c61cb2068aaa87289b58d4c77e3a262ff35489b98b7c0722105a5b07d815208c9193890a2fd462cbee3724c272148152309a2fd391da5a26e4c2738c88912adca522b0454b152837e4c79192462a3522538c2632ba2de5b680ce28e94422ad897e5b796e22aca1c2205881a20896e6070a21e35a96ee19e822e39f8e868648e720a7826e39163832238e328bf637f07e8662361a33a63ea2258dec81606f89c98ddc9ee08f62df30989828d462cb0da8da62e74f0f02f88c5391c18e067814a05181561558e463c362b723e96bf3e58e9d309e2de8d48ab61528c265b9a2b235aa21e01e8dca2fd8be62104c275b794422aca3522ad931e071a2ca3758a0e8ad8e9a0ab829e1c0826609d8c2637b96bd8add31e28c8fc28ad89b98b2d4424c781c628c96de5baa352253854a2e88bf65b680ce206a35a8b25a1f687822d8dcca3a20681c68c58a8640d636f03ba36b00881d98d9cfae3ad6363072a1ad309ce123838aa62d48c2631a635f28588c58d4d31e8d7a25a69396e65108136071a3518d7e3328b7635b2aca1923e3829e2a188f120de1aa08b40e3038883622f635727d8f8222463535b996de4c796da033896a20699aa6bd9c2e017883d8d3c8da32389398d2c05e03b634700b81d9225c896871e1c626c62ff3ac8faa8bf634327b888d24dcc2e24d88e18cfc1fa193823d8cec1fa198823d019c06620f4dd32d48dd18cdc10604e63332958ab98cbc9fe2ae632b07d826a0ad63273808aa58c8c29e8c7e17e0ad631b57f890d8c5c81a26d88ee8c4cf963f156cb2aa881a5b289b58c3ca422b047a30b782861e862eb2069cbd881cba237462032d78841848ca562b261132e48379836cc4238550532ac81c64bb881a41460bf3918fd981dcb4a2105a5b86a8231693ca422ae5a1f36d89b9549c07e2d9a145420c8d6243506335a905b2928dca887a2222f99055285ca16375505701e8841414e1aa26d504b2d28839152c54a510421b017806627240a708680a628850475498c0920cc99620c503f2aba20509fc21609f503b2aba20140dc98a836453717ca2e9149c536149432f2cf832d40acb1a69350270c7a111406c30a81d50130c7a1213fdc3966874fef0e99a593d6c2f682f435b0c283590d8c30a0d8435f0c2835d108c30e108441b0c3841920ac80220a482f200882d26ec98a26e49b326289b1))) (q (q (ReplayFast.packedGroup 6 0xe683ca6835a277a883be0e39a257a8e50a6855e3b78e9f3a7a884467e35e3b7c0844a1179e397c0de5a1149f016f4db4a6df84526f4656b70284526d765677049b861159b51958db9a1149b65857ccf6857655f0b28116058655b00d801a04e655736f9be1954c71240f654f33f8c697c8c5ae7c8654b1c990fd951c2fe2b06513355a511950db121149b0994fc06e0cf653b30d848d94dde86801a53387b9be594bc4461139e6a7eea1ee6f3652b0719d0d949c112859417335c817288765237e886a27da651f7d59f721a89ef1946c67a28f81c28a9a51739fa1920a6651389f81ce3c5cfca3c585f9943de427af844e79946cf8458c361b38aa5942c3a678465070f9833d7d8cc3610c5e27789a5067d8844679d650711384567915eef00b81e5789df1a7bb84627896503044a4d204a5fe77f9a50279f85e6735650317885de74d5fe77f09d2217d9e697ede5027f98db67ed650336f8db27f064ff6d284466e9465b28b8659410cd5641063b32d6834129dc06a07942ab2ac82a90abcb928ec429b0a68a760ab64fb7068db270364f701ca4f3041812d93bc0ce93564eb043812d939d00e2ef644f913882d186c07601f89c90c4c30a0c4861929eceb63eb8eb205488523db8a7a24462db3ab8ab28b6423728f8235938ca42936e21e936a221937e09238464db01e81d9935c96a06342ef2a782ed934c06a01c89c98c6cc8621488d68c68e2187bc06e87b64cf0418169932cbbe3f88ed1286ca0628688c5931c46278c64c32c08d7592fc5be18564bb36486150b9c7960b964b71388e2192cc10e016812d92bc8d624564ab2069af1923cc623846087821a48e8e864a70a2859d5a9c1fa5a95c633219c61928c1fa07d93e98d5c8528d5649f3e089f5410ca2e41089b9582caae07e9609926c26a3a2608707fa085925cb0231a64932388aa5923e1963c9643790d82c58fdcaaa206a3f5821c76e821648b2149a59921e4726f264832818ac191de476921a4826de6487111845e6e164831149bad91ddb4691d9b4191fc446118845e7cf647b11484567e464771129b5191cc4466e8646f8c88bfa2bd8d7591ac076558cb62851555f558955e1e3877a55d555f557877e5cb55631e187721e2956103fc1f603f645f3798e11916ce264db644738993d1696c0ce69648b32aa89b9227c8b22278a2190fcb862e08a21908c966872639f2d88d758dccaaa23ea31226e63232d1a43d87bcb5a12ba14586bc1fa08d60d720689b55b4c00e10d56a707d958d463c81a8fc4f1f25f8ac533cc1fa15f8772364a2e23c78615152c0e61528cf2463932e5c882fa554826a07da25a5be8a3a03381c208c8e7a83d8e8a1e39699581c72e9115317070a421463ccf215280e62ab82fa58193324b3826a5a993164639336073a0d689f56a7896932228a898a07fa3fe3648eae3ac8bc63db88524ca897e8cca27e4cd518f295a4663678d5287b8dd64c993222e88bee206896a28a863a4638895581c0e60be854a2ab8cf20718a325b4a25a5a9a1ae581955a55180ce35589ba3f28e52894c67a08b56c331b8d21581e25a8c8a46207d826a28c81c62ab8d5288ba21658196c1885c1f65108eb236da2424bb56a78968a320bea2168dc81f69188d5288ba25236d92ee39ea0f6510a3fe5a962178968a320be8aae8cc894e25fa216551954a55380ce8e762178cc8a320718aae09a81f69188d523728bee343863a38580ca1c0a21608c637354e955a55181fa198905255261af28c81c6295a4663678d5287b8dd62e88bee18ea4625529546032896a87256d307182fa2ab955609aa462354a22e86b96d18c7c68a07ac0ca08b41e307a801207862530718aae55696d609aa1af89494415b3e0f68ff4beb2978bea22e4f7f2e2837933cc54a03982fa33c932e554826a07da31e5aea1ae38996fa5c98a3a25c80ce2958d9e3758ba2070823239e8e8683d90325108e8a5b3873e3878dee1cb87ea38485163df631f0be955207da1ae5be8a3a033a3fe3aca2428cf61af09a8a522ae970a25d8ab2901971533cc0e60be854a86b8e262ab8cf24b3933609aa466354a3722778a2a8c793218dcc1ce9174cf32ab81c628ca3225568a568cc8d9e375a4662538ba235489ba3f18fca40c8ea657e953e37b872e1e48e121fa8c421458cf231c954e25d954a8dc95458c8ca320718aae07da462354a22e91996d68c894425c0a45a3ac64672959175918c26a28c81c6917caae83589b9916e24289364573d08e9186bcaae0bea1ae4c592ce07f826a8ff8eae8648f8e2f1a31e4c8897228a932620682a626c88fe1c08d52836631728aa315910c81a4c9631f09a8a522ae932625da4064ca61af0bea31e54e8aae071a1ae54f8a32193a4418c7ca320718aae09a81f6915a31e5ab9607033960608c645709a81c62aba25287d61af07ea22e354a1ad8c7c1f609a8a522ae89760a7a31e5ad632309a8a522ae89768c8971d8c7c1528c764530aea1a226e644f3da8005) (ReplayFast.packedGroup 6 0x2648823208a0bd8e1c8d68e160ab07da0aa0ad675f206903529bca6e0a966fb9be82bd9d6c7aa18f675725d97f98f0c27a8f0675302b81618f8e4d204b63bf254a3bd5afc8d65af88f13d1e3e23d1674f23488f99c2c8169c263e705488d68f982a559fcbb659f62b78ada42126cc81a26c674b39d8fc99d1c6525f3582b235a71d591c9766174baf5918bae60a49b328b8aaa26c6743235a6fd9cfcda68c0672b05488d69ca673b08682599cdcb5620e673305381524d2672f25f9a4d9c3e13e9c388419cac2c28d9a71d238cc3e2386727256a0cd9c8c52e0654f0f2058f0d9c7c95a244623725aa2359c6ca428886717294885a25d88bd9c4c96a067670f2d584b9882c96a882670b06fa63d9c1ca42934a6a99bcc6829bc670325d98799bfc96e31188f99bee0fa06566f723581522569f1a0ad89e23f48ead878cb422fe4957255815a87866f33848e0e358a0919bbc8d63ec8f4227890819bac06e99b66e77ff85ea7a5657f95f9e827eb85c674e4dab2be8b0e36a9a259b8caea2be8bf99b7e43e2fe66232be880e2c1881298866db08286459b5dd661779eb59b4c0d24c166cf15687f99b2c81a4e066c77a888399b0c0760d266bf01da6719aec1ae16866b73698da282466b32bb8b0a31a66af91aa13e98b66ab290a6a7888a20298f66a30dd80b618f669f31185426f0669b049843d925cae692566978458aa59a4cc2a10e668f0c5831e12d48ff0c8858e0db48f723d8a6e23f668b7db85be7d566872808a061906077229a0759a0c14e14c819599fc5621fe5df30548911731c09e03a5a0777c9cc608a9a05083c636191820e168667b07d954199dcb522d589d199ccb5a851442710986f999bcb620d264e712e8dea7e34857215a4e58e6e39a102666b1dd8e89999c59235d4c533148b158e6e39a03b51f7053851e06551ef47b91f601066630f6a65f02880f1996c78e4d464c32b8a4c1943c14e0af63cf10486b120cca4620c61e331ea4ad819c00a00381617eaca5225da1e1149c52614f86397c6c8d605482b68d9891129cca728f35f07797a33a7c1469b1a69f467f7869e807469b1a69f3e1a59f191a6c6a21a69fc97e9c43a2b8a145689c80e2668a21683da262ed9a0d7c2e50e7c284621119f517c2dfaa1159f097d3dfa6819844e7d34f173c588b1995dbca26b9add994cae22bc8c0506ec20206e664f8ec83422d88e09992dafe6b584626b766470c8831a19048cb23288be2d28849920c98a2aa8fd1448d1224498041871d0fa43d8041222e1c6222647b92082e92afca5225d8abd5b2c1ca5b260d72aaa0d5908cab20a9531707e93158a3ca3e8a3637b28aa421872ca2a87256cb28a96c9184c5e6184633b111a479392c1fe8de40e329180e12d7ca3e8ce48072018e49215c80621546ab2d786a9857cb7e8575f3b0439f39941c062941432f046842d0c1c3060cb664311f902598fca422726547296a545583ca46583663b0bfa30d98dcaa624dc11e24d66330a182dd8e0c0ce8e05ebf7afa63217685ee7a366337fda04e1789ea57afe0167af85d2813662f290a21d98ad126446a11a44466277f99d4e16b9ced988cc9a2525a630f9834568ecd162b14ff72a88e110f2c3ca6988ff678783ae68e656b95a9b91987c5662fb84055b9d6e63ee661b15987f9985c326959846a95846df1b78aa5984c5ae983df7e7cb84627bc5f7f11184567df660b28a903d981df8e12e64532aba451980cdee2a963c31dfa3c197fdbaa6fd844e6e05a630f29a62796838a7b44beb202880e2fa65e30faa5e197eca66266880e367820a28865f71c482760a86453073826a9145fcf1c79fcd863c80a95b5ffb1c982997f3c1ce2aba18d7aadfce7aa9e9216e9ff97aac5ae16a9ea97f3de7a7ef85d27f3484748c881a49046ab27088451a9c6aa2a286a58eacbda8ea503b28c903941cc11a41c65f3002837597ac42e10c800e97a4fef0c28fed97bc0a203a65eb2b88345979c10e10b65e32d3806e0d14e8b09e8e89977cb4e0fb80620d165db3978ecd975caf231a65d33448575973c8b603c65cb0549761971c90682765c3028837596fc0a296ecb8a0dd562f31d8c7258b551b1e3878654646f31bc8e21155ccc6155659b023a59996dcb920dd65b3181835d96bc08e0d965ab32b8ca1969cc1a10865a33318b6e2ef659f02585129665627589877e545659b2dd8361965c11a32965932efa58f3f88ee5962cb921ba461317585de7ab460f18489f218340f72978a6603d6587013a06d960cc2a11f9aa595fe57e74885ea79a657f16f85ba7364cf31938cf195ed27249b804195dcd4216764f3016a4f195cc5de16c9e4579de57217785b279d65737a385c67ee41b306c8626167656f2928d6a887650b324886224e56db25696d98fdc9ba834a2bd846ca2a8fd4dd32d08dd17e3c43210f810e131448b30a8b5a1228c697cec4868465f03005803204a5ea32d58b5e3855a275388bae5075a0f50b8baa50743cb68983b2)) (q (ReplayFast.packedGroup 6 0x25f813605ba2c26ae543725a99a9336d43633680e680f96a2295969a07e968a367a332253a0465a380ce19a81c208b8e863e0a20e224569b80f96a28cc8cda80f96a2295894e811968e28e80ce84a897e5a496962aca206870a33a5a6612b336a1298cec81695b62072148a3a26281c62ab8e4608c8d5239e8e863f38f8235ea2063ef612b8b480e5811c0e6896a2d1336c22232e87b60be854a54d943669381f6336a04632e94360be953609a81f628e80ce5859691811c1c250d603f0888cba29f87b60be854a54da5b250d4cdb5a3a25a25d969e5a59aaa5a44a7f38a80e529ac1fa4c581c21c78e7a39f8fce8648a7e29a82a132eccba5a4a26a4c4a30e8e5969a5a38a322aa881a33696a2848897e033a1c25a54cdb32ea26aa06931132ec8aea0596a12ffcc022ff8d9e84a4cb33368cba80d8cb280e4cdb80fa046336a049793de4e91fa33a7bd5e4f7939ea61139e2d914ca3207d826a073a83203f85da91466e719780ca08e4537a0885369b95e6b17b9e697ebc5c27f05e837a085b61789e6d7a0de821729fada29c3ea84d59df06ba0721e485a1109c0426778425a28c96a206889590dc852257815290d61bb2aba1b9a1ec2f6a1e689f0b4816d9efc04a2c7888226b882e9ef8bc1a26c04e96b9aa281b6897125a505a24c6c616842e70be82e598cc2060bda6318d5c85228fa3563dc8dbe394a211a23cd9e18f688b07982598f3c2761c5a3cd247ceae3ad8fd23eb89e22474dd33748c69a21c0ba0dd4b833838dca3738b821a067e737b87323846677086a6a9888cb423724fdb2008fd9636d8da4064a4799d89d28888a468b75ccb7329cba78085e67795ccb9f99cb61769cc99f9c5d617c9df59b4e6d2032a7e59b4e6d24eb688323a887e20a687f2298839a1eca5a2b265671108c697f4c01e00380f17abdeae7f4a56617b85ba74d5eafa1ea87e7ab85ce79b687f16f85f279f687b7359cde1709ced959dfd274985ca7575fd317d85ea1719fd1958e566958845a6d044233b98ef6000c3620008421a1de4f693c88bd829c76682961af195a1ad884ca3a884483720da0d5a1ccfb283d826a9ed56bf2aca71a98b81be20596be0a6409302480d9a1bc85e23148db236894906ac1aa0a4686b0c5831a0fd6867046843da18c40a0fe80a20de685f0188b4e0d2685b268899607968573508599a14d5fe246476f09e81fe1db82c5a13cb1a2dc88863368bbda12cb223fb882a3d88ed9a0ee27e0738fca3a98299885c09e03b800e05a5b53a0e9b51224c9de27b88915b9ca322aba2165b9a7a196cda4e2538a3e09a81c219ea2a603f8e263878e7a5a7931e9cb96957ffc39296c4c3b30e84397f0dffe79f9fd21749fc17ffe84a7ab85ae7ff684b16a85ba7a567d71e687ed250cd9a3658b16866a7d5219c93a2508866058684702584de0d868437929e8a0e69e15a0fdcda1739e95a0ee83aa0f845e704683f6f0a83b11a84626eb5b536d99b461199b5121bcb9621b461f364861da0dcc3a10c6833070a0a5a0bcfb283da3a577cc9ee77c561b235895a0559619a0ae2c689747a306a81d90bac2f608187a20ba638325ca381900c2c20af89ee27c8a862a2891e57f8e216aac8d625681522ac826a90042eb08182f60ba4483004800e1b184826aa8439a09c88220a441b0408419a08dd3a75385ee736681f35aa22d954c276954681b28f96922b0a25a290968e3c7969a20696962aa80ce8706817389969d30fcc3e10d681307180fd9a8c6362bd8da29a8680f1cf82bda02d1caa01c20a367a645a00c64a1f5531f3eca0f64c7640f151a40d24dca9e24d41bb0a281b9835ca2a835669b30fa699587e1be587637f28fa37d8fdcaae8fd6503265a50129ec95e29e631b254a319225ca2a225505328c90515baca325ba4e4728c8e45870c95287067ff2f58dc527ac9ea38867f7292a7f59fecbf623167f735a9175285c9fe28567f3054814e5e66767054a76624567ef0f785719facd9a37567e703396699f8cb4e3a367df2f58dd523fc59223f566f033966d167c9a2267859d9f6c02a00d880e058893d9f5cbde37262fb3eca0f605482c20af89ee8be6723053a7219f4c52a0666177266a1759f3c53e065666709284051bde6661bd67cb082a759163caea2c38d7506ec58e06e67c714f854618e67c32fc88b99efcf62400531f054931e27b89199eec14e8e062bb09ea2b9830c0d222449b335589b1233cb16233a0c19edc8d68e9c1528e962bb053a2b99ecce123838c5a35d67af2188a210aac7260aa67ab1e0826a81f4a1f1c49811280ca0228767a731c94c59e8c1c626e551307d867a544679f005803a076679b88889d2291a13d9e5c67a19d92fd9e4cae6168678f01d81e51aac07a1aa678b3f98ee59e1c0760cf66cb9b2937d8ebcd528eb678307f87560b0677f11988f99dec26a07080fd0e5c39696667770c8831e1bb484b7a888499dcc07699b676f2148952223676b01a81dd9d9cfb63af82b59d8c98e) (ReplayFast.packedGroup 6 0x99ac442018833d941d61275e8442941561311597ee6c443df0f79611963c0da0219c578cd9c55913dd861159db1396c442107a46a2d89562850804601f80620df84426b497ce6cc9b26662a8a60f38b2e6cb9b0e6c688822dc808e08a80da3968e628fdcf623f8882a3118bbd8f9db1e6c4845a6cc5d8f75e9d8e1169d89856cd12856635f1108341698c06269862839638bc185bdcaa76fa0b71799db182bcdba76c5b3b6ce9df636f9e0d6cecdb636c9ded5ffd7ee5fe97fe5f8a0ae3819b3982bd7ee5fe980611097e22d68e8e6b485e66c658076c484466c257ff6c7844a6c457fb6c597ef11081355f8c44204d97cf6c59b321139b1129bce6639aa82e8648a6d5edc0ca151822e5b8e2821f5569f4198eae1e3a3528ce8c7627c8a8a388568b297a35d58fca5e36796e1393c0ae05a40c70318e4d038c0e2835558b1cda48d526c0ce257818d4dbc1fe364878a5a251f3214895e24651eb147819d146c72214687d526dc1c626d490f8ac8d6a95b8e0a01e9061038cfba3eca3bd030c0c2253a332038a8aa60146872aba7a1038c0c22539589030c0e25f3949a5a7936e5fb80c26018a561c781c219a829a3a48e9a3a7a1923eca2423e58f4a08b80be03380ca5f8963e2fd9faa5fe88d69ed8816231884e9c7890e05e8e1e1f541f32a1a371030d69e4db97b603397e203080c603897ce1a1949a5fba0ae47c91ea1c781c2a0e829a5ff8e923a68e9e6938fb23c4a2423e5897617e82365fe89ee07c88d69eda71e2cf814691357b703897ce5a7936e1a1949a1c7973b0708eab3aa8299562e0ae5a7936e5269a4e2b197fe0bea46256240e352680e25ed827682b969e4db97ee58597fe82d8e9283da832562a66a5ce60b75268ab25a795fa4db56170718a328fd40e3526969e4dba816562826a07d97ee03897e228e80ce8f9961582cca429088e9a890823206fa6769c1999d038e81656297ee526969e4dba0ae91897fe29080e25b6a0b65fe56dba1c8e665b640e3a05958a9d5a3e65a7936e032963e02f97ee526a0ae91897fe82c826a8af8e92a1c97fa25da16e9c5885a038812e2709af59d5d49a5fb8ab25a7936e82ba4625ff826a07d81420ad8eae3ada1923e38e728af818e06f822a98f881693da0ce9d59beda05c2fa8238a06a2b63e75a7936e07094998d6c05a03ba20b007812d82bd69e4dba0ae03397e202fa82a8f9958a35497ee526826a5a7936e82c97fe0718a3240da8be2058e929c5a8725fe60b35268ab209a969e4db81f698ba71a20581be8d6a2be3ab8e9ea0582b63e597fa05088f2234a0b182be82a526a3e6562826a5a7936e07d8d52a0997fe5fb8ab298ba71a20581be8d6a2be3ab8f7a39f8e9ea0582b608c8f965fe814228e88f288297e2234a0ada09d49a09a969e4db81f60718a3208c8e7e864a825a0ad49a8f9958a09a969e4db81f6354a82aa0897fe0718a3208c8e7e864a8bda0ad49a09a969e4db81f605f82b63aba192a2fa82a5ff68bf2ab81c60a768bb1cc8e0da2de29e0a668b3294a8af0be8ac18f9cd528f9a5b2601a832a2ace2a5f368330bea30d96ce62e9c6807a290a5b22ae682b9c681bea09e2be5fb68232539a4d882d69e4db884e21697e228ea209a05ce9e3e5949a5fba7b72aca7258f9d7fe8f997ce354a7b66018a565a7936e52681c62ae894ea05867e372963e2e88bf65f880ce87297eda05d49a5a7936e071a8165f880ce20d97eda05ca562ae894e526969e4db81c625d97ee5fea816a06c71e0a668175a7936e5268e923a68fb289092ee27b90823219739915caae26282763a08de291567b735597fd8f9c2fa22b8d56601569f8f9a7b638a969d9edc2f68f9949a1c7958a1d9826a2968e2a2ae9806253a7225ff8aae073a1ba3a48e9a83da2fa3f082ba5fe89de25d89b65fb881a5f867232968aba35aa56e8ac81d696ce0763725e0783da3f96cac872206896a6caa3c6781650f256a7b58f9e5465f3633b053a2d31e382bd8b0c6ee1be828a95d620f7fba0fa9c8612b09a895a8f96047a1c8e9180fc8d68faa0cd7fbc75e943569f22b98055a6c1ca03f56971de8c863788e2154ec77a1e3951d54dc3220c68635406cb22a0940032dd8c1a13e80012b4c6e684ca0fe2b490190d8c3629638bb94f8c8d6a0a89114b3cc629f946234b393e21eda30e54d81c254ea7f6556867a3899a4e2538a3e555a25a9cb9546553954a03388d62aca1c208b881e39e8e7e3a18fb23e38f8239ca3be23ea1ea188819d54fe11630a813e10e55374f892ce5a593e24b3953637b953d54dd2ce1ed854a3838e1235a864e5568a426938e2694095569cb8cfa55395363219bf954fccf254f569733c872e54f410b042812d5a4c5ae7fb568f26785a15a2ca7a0b1531314b97a5149c526039853a1509661336c11e05a4cbb33693122968aba5a28cba0bf80e60bd953625387d21f0968e25fa2d15a3d6968b0a2fa399a25e5a4568b32e82fe03982f654d8e2a38b96a25a7a332)))) (q (q (q (ReplayFast.packedGroup 6 0x584806609359cf77aa3de20e8b4a6ce42c707d814e67382c5715cdbe33b9729714c61a5585c4f693854a2b15b235bfa0ba5c64a7b29ea7816c3e20e32e4a7b07f8a793bac7ce897486f3ba886d222ca2a206895221488896abc6565825a6b07180ce835a74a06757cf09a814e5f35a0b1ed88ae951850215259fb3f0a0d53cdcd92378a2e23cd8e2167dcd4281c4bcf3668bce37559ef8628231140c99695b8d6a8ac8dca85e880a2d2807a9e78d9a36587a22c5868214059eb775a09677959e7017a36d673e0fa8e059bb2928d6a895593720694495fec9a623a57e319581fa3a0ce8286292ed406c05240657cf14ca6f95b8d6e288443b37b783b27b244f77b39c7a13d9ef55c1c81a870561301e883d410c1ca20d500f09a8a32a045003865a3a13f6c03600f829285d4f6b25ea3d13d9e2e209d87123ce8ea286e4f5f0348d8d337c1ce3374f47389970d398ce265bf4e3b3899721363caaaa284d8b8ec841e3854d7f03296c5337caae41046231ed854a0be86212cace2689694552b6cf461f5423b86a823929ac0ca09ea0a9280d4565c3971a27dcab284a49ab033a2051d5cd9207f87561c18de215fa27503fc26a03f46a70c0a30d183e1ba3a4a1923c68f323d2860e1a984ca1f5491721493e123ac1ca0709451219c52e215cc86586482f906a21120aca3a2148a691aed70e25f9705162c1fe9ca45038618e090d8cc1e95340930b68116219816d011d61201180910d0cb720e8809613d8361011c0462d997ee6c9404b08a804a03640475848046024430f0c381020218e39011c34202f80463378b2a11384421409dce6cb806e558858a3a38ae61ef83ce1ae9dee77785b678346bb06ba0729ae81da1ae8a029b6458b110806e5589e0e77b85e673045033108442140a8a65f345031109a690d0c0462ca844e110858a0d099f2662a5e26804343110a5de5fb9b2d022ca4e8874047584809201188823378c4211097e2a25813666240473378b2a1139612011808a75f87be6c5408b0118cde2ca858a110808a1ef833ea258342002998a2b783766c384ff0e999cd022c4421ef84fe0229b2113fc4f214084fe6c39b369629aad022c7da15a40472ca9612110808a01180523da882a3988b720df8b2e11083e655899f62459a0a83f8dba8a0482b0df8b2e113844275f99f255883d235f9dd27669dc636e8b728a0a0fd022cb2a1139612110808a2dc882a75f9b16766806e0f495627719dd217985b68509cae7708ae606ba07218a81e60768a4e097482b0228b725848442363858a0f39da26c3806e5589daa17985b68509ca67678ae606ba07207981da293a3d5162d612024c4423da408b0df8b2e2ca844e584844227d808a75f9b1635f806e24595627719dd236ea7be2f09dae72b408b27d858a110808a0f39b0e2159c51022d61227d858a398837e2cb8b2a305844e0c3a44e022882a3d9900e36f8bc1022db0a713810664d8b2e200844223a8c468598bbe7288ffe400900e08a8ada3d88e5e024882e036819636289aa0228fce39949f70df89f62ca9612110a0fe7158f5e0f38f6b04d9b093d7c1366c34e6336399ea0f399e5363c3da0f99d7527dcb2e3b6a3f63b9458b0df858a6738b2a113961211089f535fc44275f9b1671680628cd458b0df8b2a305844e0c39612110841613d84fa13c858a27dc9165fe83e66c29c4e016a335245c442679998a66e885701ba335162cb2e200808e1628ffe400900e1b98ada3d88e5e96b898ea20901a20b80da07e8d8e31188e628c81963998e723ec891621589f5162c08e2cb88022f08bbea138c464068fda3d78f6a35f86e638e8e6296b80da07e858a1988196185a24639b4cdf2ca844e11696123108442763a3e6772806e337837e0f983ea0f399fa77e9da667384f68cd9c5d673cb7222080522cba84a3fb8c469644cdf31096123379d8d396c4420cf4b2b76c961275e8c421108b2a3969dbe0cf80761799ca9337c44294fa3e52cad61275e8c42396a0da0df8cde76d8b2e2ca88725849d7a31084427158e5aa29a8960f39dbe76e99ee7658dba2dc8bc29ef9b124009caa01b99cd715cc425f84cdf5849d7a2d9c4425494b2b5849d7a9418c425849d7a7158b2a337837e0fa9dba2c683ce7658b7267b888276c84423969dbe2d98dba01d8bc26c49daf40099cf3d8a58d337d61275e84429e1961275e8442107a16d0d9c08e2dc83a60d94b6782d9ca92cad61275e8c4211097ce01b833e110961275e8c425f3806e76b956276f8b2a71599ee0df99ce3a38b4e2d99dba76d8882337a58e3d9900e82b8acd963c052220882e26981e600ba165673d61275e9c5667b9caa673a50784f9db5673c04a0df84425849d7a31097ce01b99ce3da8e6276c822a963888276e9a6b2d3a141673c04a110961275e8c425f3806e5589dbe2ca9a6a22099ce76e5c575849d7a3108442018a5de76e8b1a9419dae5f38cde5589dbe99a837e0f49d9676c8b7236e8bba3ff86e6a119c55) (ReplayFast.packedGroup 6 0x6d384466e04b9b214881a235a76e2e68911469c2fa8c3a3961e688aea2b8f1e2898ac625391a64a893424d1934e4d28de209d8aaa206898a80f529f3e588f1469d1a651f945e51a946e51d8d8251c81fa033881a2628852927a76d469d1a65cd97a2360977a5e581fa19880ce64ea355469c27646997825cc97765dca38e37888d69208e7d469c1c6033a75e5e488ea5e1503709d8a3a2069035468ce7a467cf1a2ca519b14e9e49463cfc226e4f7f0fd8f7e102514341b8fae8ef513f8909c5d029c0a608680e9428cd52382509f03395593ddc3867de4f478618e11398ca2a9544cbb3678a01309cd9e8ed4b2b07e857e87e4a03295a3b51aec142580462325696d9093c1521549aaa27b93e1089cf8a23e40d7089824e896944608980d638a80e6951824e89686228c396fa4c881c604d81e26b446230358e2a039a546089824e896932271396f23898a0218886ba511424f08980d63898e2a039a5467138a0239893322ad824e2ca86221aec1f6278427f07d9aa9089c0d638a827e0888cba0399c4e18881f60898cae3d1826a0708c26093422709f81f60898f76513826a0708c261ae4f7709f81f6089897e1ae8f4609a8e3b0708c278afa18a717427f08980d609f8c2638a9c4d32ec22632ea26a3098ac532ee30e08988720358ac63898cba3c781361ae971620680ce66280666c94cbb035894e8c3887236b8f4638e81c609380ce69a881a8729c566734c27035932a389897e4cc4a7f0338a3607d8c2636f9191089c8520358a360898a7e25780ce2238f763ec8cba0558c862464f470358e265154a7f09f8a7e04d88d608988520358a364a78e2a3898ab29ed80e64cca1c23e280d23ec863a88da71e159862205e9b1529fc27e4c942270358816089a30e693a63e25381be29f8e2a039a5461888f463ba929d3d1c2268c380d638a80e69518622205a63e06f9a4e2538a369224a7f205822698f81be693a30e09f894e21480d628d8e2a03982fa4c99a5a552422709f822664d945109fc0d689a82fe29f4227089a4424cb422721480d63d191a64688e2a36080e61528ac604d970a25380ce8df98e66c696da662a3565ae955209f82260179ad13d1c0ce0358f462538ac638a85493d1c0d623ac1c62ab8a3623a8fbe36f8db208ba1aa9e848eb3de8f862f18e52687424f3d180d709380d65c4824e03588ea0bd93360be80e638b972a89697020338a3a5168ab225a8136427a1c25c7897e9cb99aa0199c2d427c24e23a813603582f64cd82fa0398e2e5caa25a5c080ce205881a5c9a63e679866a66648eb093a29209380d68c397264cd8a3223a8e2e5ca8f1e2ad971e5c09712033900f2aa970523accba09380d64cda30e5c988ea5ca9c4e2ad9702253945a14c9a6a5c448eb09380d64cda25a5c0824e03980d65c4a30e5c98a3203388ea281a08e5b5945a09380d609d9c5923ac24e035a30e5c9881a2aa8aca25fa1c25c7424336487868c640d729582428a4a8ae40388ea035867f35aa5b1035c0e68cc897e253a25a427863a035867e512944651480ca5fe8835427ca56896918a2fb8d523758d9e5ab96b65ac96ba28e918d403e33225f894e295a25a4c99322428909e4ca99ba895932e354919923aca56a2b80e6195824204da2928cc900e35a81e223a9ae5403e25a372918a346863a03ea7c60329a51090e1da0398e2e8a4a33251580d64168242403505b35aa56e37288a6416500f87680e604da29232e856e14b81e26b7424f403824e44f9caa555513f0938a568969546552914244fa33289599ba253897e3549552553919b2068a2a8fc424f295824e5bd8bce896919e46696f289599ba359a19a1a08d525c28c4e28a8e121c0944a09a903d5bdc24e72a970d556c66a4104a032809b21093c24e08888ae1409559280e25a25f96f5278cab209a88d62569f1a550a7662788eae3868fd1093c24e896a33225389762809a093bac26a811a2bd280ce2e1d9971a8be81523998eea280555b0c087b6152424f09393225118ab28cc894e72a96fe25f96f6054a87284a8e66897a5461f380e5093c96a5568136729826a72a97220939b0e039424f1ed9d760bfa63a848824e6c9897e206971575dd32a25f9a4e152a12172ace2e68257234cc826a9c8a40a5c85ca7513929e22b82fe0398e2e5159c7b25fa331556e2363ed8ebe5569a0b68280e5556c1521d9a4023218cb9403d55a40397268c39a4e2539c7a5caa25a25f97025c7971288d81523ed8ebe72993360bf945a039826a1d982bd729c0ce5b6945971ed00e5c99a4e38b80e698e933651681f609a81c25c49aaa8af971e3a689768909702717ca3a893500f5c4900e5ca89a638b80e6951854a2ad97024cd945a2068a3209a90370719035403dc5e1d9a25a5c0945a2ab900e4cd8a5a2ae9712253897e206971e9c9a2fa3e25c5f51680e609a9c5a9519335716ca32071a25a5c0a75e5c4500f2ab81c61d9a0a61f2900d464c152257885207d9192884424f)) (q (ReplayFast.packedGroup 6 0x5591451a2c80a006880e00a8a5249f898255140c71a28e2a03185a626486892b6c1522b649938968e2e4a4498f202801a00f81da27240c71a285a61638f8603187ff38a9135031d18638a801a00d812e09d870a214880a1ff802a422927a23589522aca42284a8de23a491725528fb23d0a6ee0bd89122638992645990a3208c7e03b90de0518b2e03198cd4dbcc62035518731082761c2918638a9279461c8d6254909b2aca2b53e1c68a1698e2a499482346190991a2c5a6163880a0068afa2ba802a4948822460946a4db922a03c8c062ed80d287a9a9e3e18e5220288468c3a63e0bd81be430868a08b554703a88bd51ad1522089182163910a48c8622034922a4dbe25a4db4a6b28f868a29a5457360a3194f8e63e91aa62d208c8224dbd24a16990873899251208c58e4428276378927e48a8852442908620287fe006803648c812e235895a2ac936e98f81be8af8e923eca6ee3d089123208c7e26389926428146052881e208536f48c8ab22359242211898a4d0e3ea9ed527f202880e29489829f0525b033925a2979229496c80a20380be033a7fa48a51bb055a7d1461c0ce0329185246c1523788962246511f46e9fe616d85caa0f4b0f035a61695849eb4d09b551dbdfc21db9e6a7a0476f7f085da7a0474b202927d169c74a16385a627a876e51a91511dbe5fa473869220282b209e81521db8ebe95b910a3f69242377898a2ab8a8e235923127ae546169ca561d289ea16990ce2c3a8ae4594b0f16389ea1d285a62c3911e23586922628aaa22b82fa4388276071a2be3a495523d0523b3648e21447ca56a2b90952c3c9ea1d285a6295a8ae45645a745486924339242430910a0718a564d291ce00f8b0e169801a077803604b857e6b849eb16389ea202a56e09e82b21a48fda3778e8241d923a2ac8df541dc27a2aa8df53a0c8d609e954e4354df707da6f527ac80a95b827a163801a00f803600a90ca95e81f6550911a3ab8aae3a5491b3af90763ad8fae31c877e27a89191d2c80a3a095464f8827a1d28df642aa56e51590d607ba1de1c18eae864a1ba4244df71d295464f8858e202801a00f803600aa5fa95ba1c6479870a2aba12a477474b16395464f885fe09e87b61a4880a006803e00d802a447a56e1e9874a05492764a0a57a4958a2a4db474b1a4802a00d816600f82921d2858e2668afa32b8df60548c72727511f4968e2e44b911e1c28aae84a525b09e8692820925a554cdde3f6525b4a0827a3ab8eb64968fae88d554f9208eae8f055473a0858e38b946a551554b2358ab2908812e3a498e63d055474369282433909243290c6435870a09da4222068e9e3e5a7b551ac2f622b53e316393e2511ce2e45b53e3202928245691564388ab21c282760a98e9e3e5a7b6206927f95b91653a0c58e3a0927d447c80a95b92893a0c222295934a4338e824f8944638b912e44780c1511ce2e4a253e3295934a07e8e2e0304e8308890ce295934a4a092863a0925e5f891d53a0d3e207e86563a053e347990364774e8309d870a006803e00d802a3a0a57a908a18a8845287006803e00d802a8719122446911207e865628ca212033881a3a18f829db52832608be949fc22249ac7b63c8525b202925695b88d6920925d48ec80a006803e00d802a95b9121478c0ce2e6511f1958e81433c80a006803e076a63d407cdee407458f163923a4338e2e4a050cf163923a4338e2a4a150cf896925a44790ce202801a00d802a95b927e49a812e03b881a457c0ce669511f163923a20293e2457911e38a928697ea56e4789fce49f53e3296820668993e24788d9e4a1858e38a92394f8c2f6296820617f88ae36a501f0a1a175163d446407858e088872e37b880a0068b0e00f8aea38381da98f8d75484c2fa9f5458f202801a00f858e4f8927d163c03e2c385a2163921146edfe698985b21719e95163d01e269858e4a18d56006803e2ba911e07981ce1c49d367539d5e16b87368519ced407d01e478946a08290ce876915e863927e4478aae914878e46e546b40791e2515cd9e2959a25513c3eea17501f407944795190cd407e18e49f911e2ab8a5617fa8ae457901e914534b36793494f8e63e98e81d94d2c216689534709aa2da8fe501f1e291e1312ca962884b333048b32312901e96153436ec84466e2533730a9aa54ccdb4e6e084566fd532f1c582a54cac3d69e14c533178c51469cd0a15c425f2ad932a469825e389977d4cad1a622ba8b25e051a74ca91a6097932e95193525e3903651e532f469932a22ba54638993565e4903651f532b8c3825e5e78e2622b97a1469c79609797522b08a563899755097c7961e682fa8e5a30e469972e5d097465d3825e4ce81fa033932e295975619893294cbd7468c3974e2aaa3965d0881a28a8aca25fa1c25d2425f5d1a30e5d38aaa8e597422068a2a081a87a296897e097974a02fa1c14cad32a08eca2a08ea0d54cac1c65185327041a15693351a795191a54c8dbaa) (ReplayFast.packedGroup 6 0x42980ce00a801a03b80362a481623f691b20be91c22ba91c62fe8baa68050773f6a54646c4fdb38b91c13f3c5420654e4f041892e3934f872aba451222caaa222410b28e81093cdc7723cd4757192875526dca3226d4f77290a675097c2fa097468728c868523ac81223a4a9398880c524dca9224d48e3126a5e1049c1262384c3f0498c3d3c8c52e14780e5386c0c6587436f54d836d325caaa8c548eb9f680c51b2c66e9e5458f57f91f10ece17e90843ab6d484c603543a3028a5b506dc6ca06da1250e0de8a36c9e950adc3820ada8420e483a279643830e083b20ea83ba7b443837859e120f19e1d0adc3820e38f75059dae66c185b66b8415b2b9a2f1042c95e92240c704280c6059a25a37b8c96056858e0ad910a446872e951a22e2568e124338d52310a6290add2ce035a25a1d2923249582b69518a7e432474b05488d62ac895aa1ca12a3998f8a9dfa25d0aacac62ae8a5a0c04167325816605681773899249059c0c61cb8dee04282aa9518e0e43390da44b8d529189289031c15a03181761d28166042815a031858e951920a2578a7e42c474b031921e0aace26056410b031810a0aa874a32592020be8ab600690b200d88ea4834c9738a8159264cd566c1474b40781090aac10a0568dae081874a29682a91d2c0c6056a54605dce2a480410b056874a454866e031914a422858e006803600a817604289926ae474b1d2916622fe546433474b45690e21638f861d29156059801a00d812e2698b0600f8afa95190960778c9641d474b03881c69519095059ca52202801a203802a8e5927e26088be0bf80e9056c15a3f3816638680c6452915a438a546422a22e1d290960998d525854e1b3f380c6056914a059915251190e24549282456801a00d812e38691564628d521d2908a4b380d628a82661c8903d386d156202801a00a913a03c80d2669881a1d242b7256895e495415b0568e1a0598a562ae894e43192423f68fce16381524228f22099a5fa47381fe0ad9231431e18e0594e1b163a5464338e1a43581f644989e249c4e1b0598a562ae894e951858e431909228c81524468e1a31c912e4a091e24444e1b16388d607d8fda9d9826642242b723582b63ab8eb69208fae386a4ad431caae059a5462958aba2538fda163815243188d6a1ca12a3998f8a06588fa3108466437e7e603550c7432940e9184fdb0568fce031858e480910209aa54642c90ce4858aae3f68dde37d920d056c1660568fce97e9269422c812266a601056c166163801a00f803600a815a4228e2e47b508b47792824758766054a2363ed8ebe43e82bf09a82bd169d2ce035415b059815a43c880a95b9fce46f415b163815a1ed802a2be80363f381761638b0632a87ae16946f31e28d921bca3fd3f3d08a05980c616390de45182f63f3901e42c4fcf4338a564d28fce431912d3f3ca564d2801a00f90ce077880a00d8fce03091e64a081c604b91de92a91d53f3cfce407921d3f3c1fa1958d92433801a00d802a4a0812e03b8fce88a925d3f3c1fa1958d922628a324bb8e7a3f388524079209451ce2e42250df22b8165431d2824a1508b0598a56a2b80c6407920141dc1c66c04f8732191453a0cba23ef4993054899136ac73e8fe4aa3056a2d11a2c1c686b42ab4c68da9093c1f609aa411059c0c6488858e00680360aa90de44d8166494868a4a489622a8927a04b824e45ca1e647e86566c64aa30aa81660c080c640792211a2d0de006803600a868a04b926603b80ce662901e0c048eb04b9089059c02a00d88ea05980c6a05922123ac58e031922223a82aa43791360b9917207d826a0ad8eb63eb8aa21a2927a88d92652a8d2926aa927923ac14205491720b9c2860b945a7321878672742ab0aa9172163815200a803605991c616982fe494913614b826a7fb8eb639ca25e49e45a7471858e0548b062be8caa71842ab031922200d802a05aa631031c58e16988ea0aa92920318aa245c8c722c18afa325a8ae0be8a52499a30e4a3880a782881a49e4aa303185a623a82aa4a4858e95190de24694410aac8ea03185a616382aa95190de37894423ad8fae433a25a3e192790aac0c623a85a645ca54623a85a60318de2163801a00f90de44d82763a091fa0bea1ce0768aa2070958a46aa55a49e88d62ac82aa3a498de3d04e8316988ea33c913523ace8203185a6163a54638990da44b880a006803e43381de4a296e645b82fa2b18ab6253a6e249881c672f9cc222088e93a0c0c69518e82031858e1a29076424909643290c609d8ab20be88d68c38de2435898a206934141dc68a006803604b8e82031858e41d908a0be90e245590364339165422c01a00a80ee202803e00da30e077908a444912220680ce67f508b422a1d6497508b0719ad141dd11a45692560be80ce257a30e23a92713a0c69216382b21a290ce3f68dde3a0908a41d912649780ce188508b44696e649c4f8741da2364974e833a090c92cbdf367bf845e78d4993))) (q (q (ReplayFast.packedGroup 6 0x818844e10c9f494a8c7de5b684e61cd945a1cb863616d85e21799d2a79c95565498e8e9afa07a9e1950a7f58b4e5839fde0f49fda539844e10c888269044e71cd80d61cb84e64a8867a4cae5464aa52a3139872e38994b695182fa89692aa4fb94a607da21239ea0f68d49461139c7de18d87e61cb873648584e67d892a2503a01a80385ce1729d4a4ca9e91503ce1e80285ce1728db274f9e864caa0014a8dfb23879fbd139c72e1cd87de0cb87e619e940e36d9f6a7219fe213992a1503c67a1f7872e1cd85ae16d85b236f940e7ad877a4a8e5464a8540f18da5ea0f5843281e9d69485d40e48596ee36da5215bbc44611396ee16d86a2818921e87b9eb55bbdfb636d9e7e5b9c3d684d52174858db67c7521716b85b616c9e424858e8e9af8dbe2d39f4d503e51e5b59f327c3940e17385ca73e932a78a56db874a88d5b5c446113a52e1a8a535373d1765bb8dcd351ca1235156bb10b802ea248b0210c56b716685962c0802e10e49272499fba172a0155ace12600b842d5abc3267cb85de16b961e1f19e255a4e11610b8432048a4c25a3c9962a9562758985de73d845674656277df9ef1588c1b62a9561f7409cf61189ccd57fdd0e751844e73e555b1f9872e1cd81ca19e91e27438e063b59d461189cd9555c9a6554e546078554f061817a6b1554770884626d54eef6938a42265821a03ba0ba22aa63e1e8d1ee1e8a49131ecb9697045ef31e9619170d54617087921f6855a17ac5be17a8eee732801295d45eb16f99de67d8ae69b085ed170d5461f6855a0d2c5be0d285ee1f185e90d2c34a16fc5be1709dda55385d21769d829dc9de1170c5ae16d85aa16c9e02762a77272e45bf7799dd667a85be1709cb69dc9df5553ddd677685d672c4eef732a66e17a409713c841a3bb809517ac5ea7799d8a1779cb917ad54e76185ea72d554f17485d672845ef892954e17b85da761554f77d85d27644ea33a882990d2c34a732a126004a66d0d2c0769ae8ae60d2554b7fc9e9a55285e2177a0261f19d51552dff27a685ae7f155471cd87ed54ed53a589551b3648eb28918b293c2d51a3c296210ecc3b28ff4d47166a856351a2ad51ad1266f047071c7870652e428f10d8c3e10c828e2a9544709a8659503df3236c9f294c6d31a5039f6a16b9e65503c5e216d9e454d0dba616d9bc94c6df8679285ca7d552938ea8dc9415e62e415a7194a3c71e073928786e9283834a0d5223ca3a38ca2428dd888d49fc11a05a52672c983be81b525f2b7a5d5353cd5e35340470119b3112acb5a12a8e8d495cf321ad5243047a6ba1db52233a489de781521f6f79c2a1a89ba1485dd6674186a274d520f002a36929ac14e29a4d7f070867235f520b0da864547ec1ce070939947bc00e8d14eab07080ce3aa4d6f2928b4a35b8dc5479c1ca53251e319e81ca3559d4d470d1c245d4b4b2d28b4688751df1779e71475c2762aca6ee3a495f9473c67a08d51c700480f11ddc77624c51c32d18dd546fc2f657c51b712d91b391d80d5400c6ae4008f39268c9a25a34a132999175283ca0e284863d3c2c78a5454b1f2d2a87d0d7c4e20d744db0e691b10fec4da7ff42b70fe82b618e46032db8b1e0f18dba3c2435f0e486022dd835d155c3c61555187135a5a5129d95e46d918665091be64998ee01b84a655885e665951b7461994226589a29e3996246d995d46fc996268a78d46dc5d664951b32dca8450e5c4e20e551ab27ea439461d18665744b312c81350f6c3da96f5187177992663b917301aa85945bc8aa0194097025850a0d6515b27e8aa5455cb7696791539e28c89451d1264519afd452c44a7045147110844e3a39ad944edbc26de845a6eb512743c9b661119b9943cc44e1189b41438e13e9dca21d432c55e9ab840124acb6e01383be221a4ca81b492717896911b0cade2b88c99184c02a00d8161045c4126e340df0b487e21ea8dee24a82d21f886120458302a27897e15c87ae18c87aa283856e2498aa695786c203784021278e1124ac2d21f887ae0b487e20458302a27861225f8572296856e24aa27a082a2ca9919a2628887aa267a0929f950c728aa26d429d80239295f124cc96e5f346130b487e20aa453728289322a941171f882d20458d1a0aa411f14d811e1849cde1789d5d1dbc76e7a09fc1045c7e215b81161cc90c5411c02200b81611dbdfae1db42472d18d75047c53618485d21769ced045c7e215c83f20b4830229681160968a1202aa55e058811e42941171f882d28198246045811ea1690a5091c7e20b4830209190c62969046a27509797680d9411c16202c802215ba066079a85a839a43e4258aba24989761b7812e41150c71f882d21ea50a72a98dee1ea509736787ad1b7c6e21b743a30f683a1422e6566ed4fdb6019b152fecbfa3f6907771e80c53f6cfda2fe91c641d8e2a46c5077031897e0be88e93f6c0c63c78bfb00d802a2a481623f691b20be88ae031880e2048b062be8c9a24e897646d9076) (ReplayFast.packedGroup 6 0x1cd8e0254f82f292140f706d96da5bb872e03d995a26885b665240f738096da06d87e61f7872e1cd953e0bc89ea1df877a06d82f238087361cb953e5b696ee1f98e1e03d9b450bcce021cda52503ddb426db9b6a1a8a4fe36da0ca03d82f2078a7f658d40f70f183920f09b626cf998e85780a201780f637342f30bc8d4654c56ef1f987de1cb96ee7a1994e38796265a4d6926d3562738096255bbc7e61f7872e5bb931a65b9f729ae8d4a58996f74409ba95bbc4625ad89271cb8de6380a6ba24956b75ad962638256b745c98fd589c7e61cb873654fa5264c85147380953d0cac24a01781d906dc73603591460ca8e0637f87e61f7872e1cd962606d9291589d1460ca8e0637f87e61cb873658956232689621589e64a4c1d0f2177a60e63f9baa1b396f543cce1e6d998ea6d19b6a1b390f106dd1de27a89a206d51470ca8e061f7872e1cd91464c1925647753071cd80d61cd872e0ca8e0645187e64c185ae177945a587810e94e812a004a1263879d31516c40e111962506dc1b69a553071cd872e0ca8e0645187e638792564c185b2789a53a79e53077359cea1a8a53a5875257849813b00b801204e51471f987de4a491460358e1e5a451470359103983a53a5bf432b37887e61f7872e1cd8702447857a44080d60ca930651692564518e1e5a485f6291a53a75256937929e927a3844e5ad525709d85e21799cd2739829a11392563a4545b4669b4e17da6494c1d1020ca8736035872e44789a21f98e0236c919a54f9321466c5e21799ad536cc73604d4a4717d9d0e1119cf90cac73603587e61cb832a7e1919a7a5432b1cd872e1f787e60ca80d644783827ad9cee38781ce0709ec25a487e6799872e6db8a4614e968235193050e0c5de74784621119b0675ba12e741432b0ca914636da6d50cacdae0ca863a3878db20e08dbe5169ec27aea15e5a4df0a94e9b6d516c5de75a9d72747a15e1189d6d0e0c3827e1919b11884466ffa01684b9f3136ccdae36d8db20e085f67509d4a743a15e1189d450e0cdae0e0432b19d8dae0358e1e0ca51031f987de1cb873644080d6466945a451877e38796920cac32a0e0c3827929e928579e8e1139b4e5ade53a78a56930be93dd516c67a19da5464a6519b50c919a0ca877e7389eb6179914550ecae22b9940f8c18439440e466165c41e1cba8561658a5637345971cb841e165801200b87365ad8e3e832a8561f987de440940e19494ba516877204a89e9503d1461dc943e04a9321451e00a74f85f67a151031cb841e165801200b87365ad8e3e1f987de520943a527813a27a93221df867a4fa82f24a9441f1079102451877a1dc945d451d1463818dfe1f987de1cd9292035940e65d969291a9705503c7361f787e64518e064a48dfe1cb940e5bb84625c2d9525a456ef1cb87de1f987364518e064a4940e5c085ae7ac540f91a9562852800e5039fde16c9d61503c44e10b9b894a4d6ee0355147440841e1f987de1cb873645192921dc940d5c0de726f584621119fde84b9f15503c7de15f9fb27f880d617885e679c9d2a81e84aa7f7844e6f5848e7c552931cd872e1f787e61079102451943a503929280296d67ec85ce1729f2674f9e8681e848e6f952931f790fa43d97027f885e21798db679c9d2a527a07a3a3a7862b992915c0d0fa43d87de16d85ae16c9eb6759a07a3a3a7862b98b4e4a4a05e36f949d451d1464ca940f1df82fa4fa532b5039f71451c77215f9f5d440c41e1cb9482440864e4ca51031cd872e50f87e61f791467ec910238196ef5bca14a6f951031f790fe440a00a17385ca74f9e8681ea7863a38ae62d392928008db252e51471cb841e139d4821e19461107c7e61f7872e1cd84e6381841e45196fa518878e0be93ed451c7361cb841e50f84e638187e61f796ee91a95622d8a14a003946210b97024fb878e5c1914616c9bd55c1dd1616c9f5d5c0c2f208592aaa23867a52e56ef1cd872e107943e1f78a0e1398e0637f87e65a496ee95c970216b8e1e7d986ce78957031f98736734a5266d156ef14794615a4d1de5c09e529499545107c7de1398e0637f87e61cb87365a4841e5b696ee5bc970210796f22839e52551a52647757035c085ae7d7570311885ae7f7519b50c940a0ca82f24b1867246656ff8a196f73879e92118a0115b6c736035569318d96f65b696ee5be80d636f96925bf9f9e7be9f9a11583d679456ff5bfa14a5c09eb21119f455c0c44e93156ff44983d670756ef0be96ed5bedf7280180d61139be69799f255bdc6361ed8d6aa238d9e281820a0858dd615281e20f596ee47796f37dca0061189e855bbc77a1df93e5477d6ee4779d295bbc5ae16c9ce15b6d45a51f84121de96927c59f2616b85b278c92a391a9cfd139c7e61f7872e1cd96da13992a251694ba51f877a1479f714a8c7de5b684e61cb94ba4a8877a51f52a31f787e64a8940f7e885b67d752a31f796da1398736516872e4a89fe216b85b27ad9d669afa07a)) (q (ReplayFast.packedGroup 6 0x6c1844e87b9d6d0e0c0f61f987de1cb8736102863a0fd8382133848212c85b28529bd518ec7e61f78ed617284b3102848212c9f4a1799cfd12cc4b213345cb3a38ae69ae44b312085e67e89c2a113a1ee818448394c96f90fdc3f67c585b616c92a27d2440b10c842e2b8a14d0fdd6fa4099f250c9d43a120a14501dc3f61cb8076102877e95182fa4b5407703d87e61cb8736088832612ca46a9f8807612a91ee372812a7e997ba19ea5fd12cc72e0c98596070873603d8e3e1f9846e147972d11bdd0e7429ade16da14a74743271658702070829a3a78efe08883f61cd872e03d8e3e0c987e61f784b21729d0a1a8846d172c7361cb87de1f980f638f859608884b207083f617d86a2172a1ee6b845f71cb873604d81666389ada3878dfe1b39b01172c6a21139d2d12ce46a01d84aa47b812a7e9921e97f85b64d09b7e1139bd90fdc5961cd872e03d8e3e1f987de1c083f6378827612c81c20a68e923cc86b2133838391a84aa4ca844e0e044cf7459aee113a1ee75844b3165873603d87de549a5464f881e24da81ce04d9aed118dc5288743f70fd840b95193590fdc1c20a68e9283da49a0be95750e0dfde80185b6818432b0e096e618d8ed60ca43833678dca3758ed6281a88d0cacd9e87486450bccc1e33da0a106dd46a6d184566de40f71cd80d613387e611880f606d832a4c89e4a0bc8a450cac1b603d84621f985e21799cd20bc9b4506dc0f61188e02381872e06d89a21f99f867998d460e040f71188e0613387e61cb80f6111832a7cc83820bca4710cac0f61188e0238185f617896b618e40f711884b21cb81b61f9846226884ce4c88e066db919a83280f606b832a0fd862a10285fe9ae8da234d8af636d837e1ed85ca1a38f2a3fc95563568b366d6807a22681e68f6a17a87845cb088a4e207844631cb81b613387e61cd8db2449846224985ca1ad85e64959f09172c7c6172492778a844e7a346b7587844e73945cb9ae8d4a3824463111a60e11885e25ab9f5106dc4ce06d87e61f787365b686b624989ea1728dfe98490f21a884a678a85b2949961d172d31a7c285b617296d678a49eb1f787e606d84ce5b686b62498e060bc911d249d32227a85ae16d86a27889e4238191251add6da13387e67898e0644782f293f9b7d133c736035872e1cd902610b810e048800ea0da11638284cea168aa5133c7e6133a64906dc7361cb81b650f841e95192aa1ad94ba19e8e260be94b64fba25a529919252ba72e52c81e255646b706d872e4aa873650f850252c81e20728be5133c7e63ce91265ac9e761189b4e16c9b4906dc1b606f96da13387e61f7872e1cda71a37f8e0624993061ad41b70be872e1c081b695192da09a829a3a4a0f68ce933906dc2fa133872e1c0822214081b6569826a07d829a3a48e9a83da2425509c5e610a0ba60b41b719e96da13389961f987de1cb873606d96ee5898dfe1f18ea243c8e1e5a444cf1cd80d61cb914613381ce4a444cf554918e37391461cb84ce4a4e5464e044cf28b84cd463d146951918d373c7e61f7872e73892923738e1e73a529373687363819cee04d9199463c72e2f99389451c22207081e206d44cf1f9872e1cd870218e945a587a11613391024a48dfe58844cf2ab84620a69d463a685e246341b71f981b6133463b1f9872e1cd8639133cbe61f987de1cb87367349cda738992219e8e1e73a8dce380953e73384ce5d54dcf4519cd12f9c7e61f7872e3739cd27388e1e73a8be6451dad6739a53a1139ccd2f9c0f61cd8e06372918a2f99015373c7e606dc72e1cd81b618ece06380911e268953e18e84464a4463b73e85e274141b71f9872e1cd945a58781b65ae911d06dc7e61f7872e1cd8dfe3a896b216b81b503dd54603d872e1c0941695192fa18e850259382fa946951d18ec72e03d954650587021cd863a95192fa07087e61f781e2592914658e96fe59391e219e8e0674f8dce736514755180f61cb964a505873618ea54607892fa07087e61f7864e5829d3e736992e291914637356ff0a68e9a3f08686354a465551c7365518db31f9872e36c8f395bdca665bccd5245d554714e80d54a4dd0e1789d1d440d1024a49d0e1719f554a4c5de16b9d09440de4a95c9cd13cedb466ea85ae17885de6e99bca1f19add0bcd1720bc4927290a5011add5466ec41b778981b638797027d741b706d84627fa997a1b341b765a86ce7d940f737887e61cb87361c081b606f96da03d8e061f1841e2498ea216b9e2610386b53a8c7e61f78dce4a446b709d86b63a88f39373d6f644084626fd49271cd872e1f787e65b680f637f8e0606d87c643c8926373912645ca52543cd70a5bc4dcf1f98e1e7d8995694990f1249de526519e4638786a279886ce788448f0039eed03dc92606d96da5bb87e61cb80f63828de637aa6ba37385b6789848e6d24dcf7c2848e6db492706d96da5bb85e22498d4645c991d351cd4638249271f9872e37989269ae84624c64d471f9872e) (ReplayFast.packedGroup 4 0x38f87b615281e20c99382073816617d432717f864e0709d3e7488e1e1829d4a73c90120c9440b1cd80f60fdd5264f8432b549846101dc73601d80d50c9d5fe87b9ae504ec0620f4833d01dc0f61cb873601d832a04e8ed691aa14a102832504ec32a0e087361cb80f654987e604ea6be87ba6722748012018840a0c985a26de84aa6b643276e09ada16c9b7d04ec32a1cd872e03d87e604e81361029b7e97f85b66e8413b0c985ca04ea5fe6e885e66b6432b0fd81be10383821cd872e1f780f60ca95261f9846e381a1ee99c89d2004806212c851e12a85a21078636073848112cdbaa1799bc912ac51e15084aa1799bea66689ae38781865e79bfa33e9bed12acb022bd99b638781867129c3a33e8c9911bc40e03d87e61cb873611b8ed604ea5fe1799bca1139c4511bc7361f9813611b44835e892165d3446f103a5fe16c9bda1139ba50fdc40e0e080f61f98736120816691a84aa04da5fe4d0844e6f685b6711416703d87e61cd846e11381667519d2e6bf85b685283f5059ce0687b8165120c7361cb87de03d832a1f98ed6172813a120a67201883f66b99ade661851e1508e1e36d81866c097a633e9af5120dade1139afd04ee14204ea7910fddd1e))))) (ReplayFast.packedGroup 2 0x1b744981b5059c42e0cb81220b74077951807503dc0629779562372407710287361ed854a01d80f61dc838103dc7361f787e603d80761cb85fe38f85961ed840a15281e20c99382073816674f9d2a16d9d668529aed059c07617f8596102872e1cd87de1f980f6))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,5378642594998538279),(1,7316170302288301060),(17,16240655538221),(18,4758338403678032390),(25,28506688137),(29,50690721),(34,32805062809),(36,8388201370433167),(37,582119176420932472335),(41,2272848139871273955465),(48,32260022326),(49,105667),(53,88108),(55,25682068111),(56,3876132708717076),(57,25814925356),(61,33465387657),(62,26887663753),(63,1587452352362983956),(66,5438644695572),(68,33609554571),(69,3536813080982609453),(71,32798492820),(73,54105771),(77,88205),(78,23129311881),(79,17208107947659),(86,17075108172456),(89,6556135951777430),(91,54082703),(92,33614573781),(93,16518897267264),(106,12803069782666),(108,32530851479),(109,8315629300946989),(110,12875144177811),(120,55652501),(122,19248980439572),(124,1071859813390835004948),(131,8672011197443750),(134,29046936197),(137,14503395373128266),(139,19248976242696),(141,9859946764315668),(142,785376304128700459016),(144,4297932587429423),(145,17075377132244),(147,10068165572442649),(149,14661852410516),(151,25954172462),(152,11056284949046301),(159,3981273227606553),(160,64086763),(163,17211331270827),(165,8531211309384866),(166,38133578260),(170,54624414),(171,32125832847),(173,8174892081563692),(175,19662099986958),(177,2038199757657879577),(185,25953123982),(186,13218608919182),(187,13975596903566),(188,62773993),(193,20075359784997),(195,7009926146103710212),(196,10915271776421398),(202,29046954149),(203,25009673871),(207,23129574020),(208,1108825958294313782799),(209,15691170269828),(210,25281777824),(211,14315832778760),(214,10347922430381574),(215,10351840919839271),(216,16455824401068),(217,20217633197577),(219,1144975072032787807147140),(220,30917873831),(221,30914203270),(222,30917873286),(229,20218437193225),(232,32124522121),(234,16243075664012),(236,2713327209560602),(242,8174891275718697),(246,31319215753),(247,8460291593560743),(253,55924901),(254,10351223251427879),(262,10488934797694479),(264,3746602165178009931815),(265,605380804738976608546262148),(267,25009673866),(268,31455795371),(269,31452124810),(270,16105367230090),(271,31455794826),(290,32274470565),(291,55650955),(297,55399466),(310,20217631886863),(313,12806266844188),(317,1737170469836129591343),(319,1967268544432590345),(320,65383064),(323,10351841726713381),(326,5766898775356103197),(329,16518489395249),(333,17207704499343),(338,7470928281763884),(341,2805908396203183463468),(354,2784866206248479),(355,26334344286734),(358,32529542323),(359,55405747),(360,32529540754),(361,63272492),(367,25279680672),(368,25950509728),(378,6803734513930400),(379,7775924281391),(384,12674429056479793),(387,105382357036996308911618013722),(388,51199119),(390,29046950533),(391,10911423485725718),(392,5439181568520),(397,25549431974),(406,8326480935450),(415,127701),(416,17279518606498),(417,23380213643801),(418,5047133657292880409),(422,4258096022131628091),(425,28638788760),(426,32935873173),(430,25146768911),(432,63037157),(434,13216728019513),(439,14458252261035),(441,199463),(442,30914203279),(443,13081982624938),(444,8398554545693),(445,605636320535970317813509786),(449,17067426218557),(466,5439185239581),(469,8739647007),(475,32798500004),(477,3981133376929309),(488,4511847229218171524),(495,25411275405),(497,32932193941),(508,1968078747563299769476),(511,33337147932),(513,14327059314675206),(520,7050297304174601),(522,2128483614774278681),(523,21381569851926),(524,4403973803593798316),(525,1533938094001367048),(526,30657319109),(527,28506688132),(528,30654171780),(529,7472512969771584),(530,28505897092),(533,10623410223),(537,10623418927),(539,4439156316495236758),(546,4088545417140809),(547,7586881547922321928),(548,11547631627283976),(549,1071787896534284404744),(551,8671395412546198),(555,127648),(556,11970669802986004),(559,55936705),(560,15970888681608),(562,3898583485611839620),(563,2162420404225456293018),(566,16386830994574),(568,31319214733),(570,54625950),(573,22829382801988),(575,1107140187307116556260484),(579,33619815112),(581,2820188959694862),(582,19737677166111),(583,2649309407809221702670),(586,1035020967604187580937),(588,3981133779582493),(589,62756495),(592,8777914768786594),(597,11759356201950751),(611,29046965912),(612,8595176094476820),(616,55407795),(618,1177863036638564007031318),(620,23380884757065),(621,11969020128410137),(622,11970670340647444),(625,11688645606022733),(626,29046966420),(627,31854777994),(632,5439181568534),(637,5439189171741),(640,33484825257),(643,28369841842),(644,33484271257),(645,65392839),(646,15969947823752),(647,3717734284702808605),(666,4261369790873113),(667,4920750979755555354),(668,22831403409485),(669,28493292685),(670,1089945952008353365518),(671,4262817203240473),(675,15208044888101914),(676,63014542),(680,19664385883674),(685,103072),(687,54366880),(691,12674635349135400),(692,13689750181400079),(694,729819512376410521114),(707,8316454204688524),(711,31328412357),(714,10915272582786585),(715,1921854294739407362602),(716,2021525594702891529),(722,31332872405),(727,19257708261896),(729,51726893),(736,4494185912733366434),(741,15903245291158),(742,813190783305485917192),(743,8671329508740207),(745,416168888682548992158728),(747,2217218724401391112250),(753,213845),(754,7258858741051407),(755,33483509464),(762,17143550808771),(766,99886),(767,1135521152921453744443542),(770,17074703667368),(771,4476028846138249758),(777,17143552896681),(779,32139748506),(780,1088250721305268557792410),(782,17273598334602),(783,53303467),(786,17281662946454),(788,4367980190405057186),(798,7614278053735561),(805,1948551218563944980),(807,16524812852395),(808,63037134),(809,32126883466),(812,4295746327954907708),(814,33483484841),(822,27702140550),(823,4265431901958173),(828,7933278745),(851,17213354010290),(859,33484819157),(863,3241090911319065),(866,25278107813),(867,4088545416614408),(874,19679414073878),(882,65399016),(884,4494257108940337324),(886,32935077525),(893,2200999019570541593),(902,1178142607763149566848134),(908,215881),(910,2714217071784470),(912,203559),(913,2092913033848825864),(914,38400712223),(915,16452050296461),(916,221977),(918,22591899693),(919,207625),(920,7982886975005),(924,217873),(925,221969),(928,5916926727878906376),(930,19662107328025),(933,28668385311257),(937,221981),(938,5024589560345),(942,5606637262255979534),(943,221983),(945,201509),(946,203557),(949,16861283309733),(951,8460704588861608),(954,2820188948675092),(955,8812202008056454),(962,12529534795304),(963,8177644727994889),(964,215861),(965,1071499419315083429908),(966,211767),(967,63282848),(968,25814917679),(971,203577),(972,211771),(973,14779444765),(975,162603),(976,14539541818414106),(977,17211465496730),(981,222017),(982,11084387859484),(983,4088545416614441),(984,201541),(985,11424001565),(986,16593392080073),(987,14820741380344854),(988,15207769473322006),(989,28640880777),(991,6415673073930374),(992,217929),(993,5849485163033),(995,213837),(997,217933),(998,219981),(1000,14536653854247950),(1003,217935),(1004,211791),(1007,5912387943879447048),(1008,215893),(1011,18706885270030),(1012,14680279306769434),(1013,215929),(1014,6204153852401709),(1015,204673),(1016,208745),(1017,208751),(1018,201581),(1019,20217631100425),(1021,61962395),(1022,6489413230045192744),(1024,1126370396328040087066),(1025,203625),(1027,3102076522762760),(1029,16524814698668),(1030,22279223282185),(1031,51213983),(1032,435058354614234811218452),(1033,31858448555),(1034,25028816327212),(1035,890952295916863539451043888),(1036,217969),(1037,2995972840634905),(1038,4087236378506265),(1039,4087445900507674),(1040,2995972839846408),(1041,41494159),(1042,31328407749),(1043,9638995055129),(1044,1533938094002418198),(1045,32809003720),(1046,33476158121),(1047,211839),(1048,31862131332),(1052,32123213455),(1053,65397443),(1056,11759150178277958),(1057,17068653077056),(1058,4402421487771888176),(1061,5280754790071274500),(1062,1948375090138724890),(1063,5851509457433),(1064,65656949),(1065,2642359444985882912815),(1073,11970670339856969),(1074,1140233988800077815687816),(1075,55936664),(1079,61961772),(1080,7614488507402901),(1088,12255732246576),(1096,3824198903642761244),(1097,8315216172442157),(1102,4258024827672092717),(1103,28940704164884),(1104,26334344288841),(1106,4258022345425574443),(1108,5318195852086909998),(1109,1035021001272032513551),(1110,33611420826),(1111,6905775928936473),(1115,28509047433),(1116,55388813),(1117,33484288183),(1118,2309632869821058452612),(1121,10492577332614666),(1122,33484300969),(1125,29041441944),(1127,14539262907936281),(1128,9894925792210457),(1129,16452056867496),(1130,32408708785),(1132,6626779710703756),(1133,12942928595084),(1134,9575657381843464),(1135,4475041001636931614),(1136,17144227410103),(1137,13766482530950),(1139,19257700396052),(1141,1127235792521281681945),(1143,6697284814273593),(1144,16787448310297),(1145,7472289619653141),(1146,18702447434248),(1147,39922315),(1148,22967089926670),(1149,18702447434271),(1150,7472301440252437),(1154,8671255282406038),(1155,39922311),(1156,25953398431),(1160,19597012516381),(1166,26267243543607),(1168,16800082392228),(1174,4492459398257455625),(1175,32274501292),(1177,10281058110280196),(1178,33461710913),(1183,27693751942),(1184,19596479599124),(1185,1533938094539289620),(1187,2995972842207770),(1191,14959691087254596),(1203,63272621),(1207,13833189533832),(1211,9857472864203286),(1220,8742233087967793),(1221,19253279078937),(1223,28395928854047),(1225,54075021),(1227,9998691795745306),(1228,8315216172445741),(1229,31854777999),(1233,2713461426760724),(1234,17140191948447),(1243,63298092),(1272,28639844517),(1283,8530723414562987),(1293,7327988395053576),(1296,38401752601),(1297,8326480936477),(1299,61164169),(1301,2202019366372146223),(1318,18702320022030),(1348,8326473333273),(1350,19730826817049),(1357,49901219),(1358,12804412702248),(1360,19664381686806),(1362,6697974966025276),(1363,14312746803721),(1367,25012288575),(1368,32928516740),(1378,33617707693),(1406,19528694905369),(1408,25146769038),(1409,25953136304),(1410,4087235848452633),(1411,60140233),(1412,28506688149),(1413,4087238660207641),(1414,7569765851183),(1419,14178790465064),(1423,33472999081),(1425,4330823426773127232),(1435,4474619265758016009),(1439,2217434260633783937097),(1442,17142341011592),(1443,33610372250),(1445,26266698544687),(1446,1588262008593855513),(1447,55864221215),(1449,8738252460667415),(1450,1533514919464677896),(1455,4403013015750080541),(1456,16593130184815),(1457,849633063622406318088),(1458,1876493624525753369),(1459,55446355485),(1460,31452124805),(1463,11688645606021659),(1464,674479280155281863190),(1465,31317905061),(1466,7982882242073),(1468,33476931189),(1469,33468265077),(1486,4130692411912),(1517,1173121464881394196),(1528,2995146326817305),(1531,72237),(1535,23666966573),(1546,22962928651278),(1590,1913118077396995599),(1646,17143552115874),(1655,16656067552917),(1657,26883467913),(1659,10033596720490504),(1662,28942328435220),(1665,8314526829172761),(1667,8458015777018396),(1672,3428939870916075016),(1677,51728549),(1678,32408691360),(1682,4474620919341420601),(1683,109264),(1688,15691842407049),(1690,1534043924283275801),(1693,20440229005),(1704,151333),(1705,31452124815),(1707,4087237056412185),(1738,7473402031151689),(1742,32810025081),(1748,8316454739974189),(1780,3392981442373903405),(1815,19251257945108),(1822,65397455),(1841,11565310743172),(1916,11757088458423831),(1934,4185967233640484909),(1939,4258024827678390317),(1960,60132028),(1962,16380515141742),(1963,16792832002196),(1967,16799277074540),(1984,45172365),(1985,2180108711771348426797),(1992,6626352330200101),(1998,44911245),(2019,4259644135578883748),(2026,31192879752),(2035,5849894108701),(2036,26887657097),(2046,38129646100),(2073,41492101),(2074,39131786),(2075,10280714513697284),(2077,31327619716),(2079,19662106279450),(2081,16255839775),(2082,10915272985439766),(2084,8530935482505890),(2086,8742592823282888),(2087,6597218146119605291),(2090,1587239527471389704),(2092,264165687313576590703832869896),(2094,106185),(2095,276136600307031751799606276),(2096,5912387943877872681),(2097,8848421755651234),(2099,11687544483519044),(2101,23376050819604),(2103,33733826186),(2104,31319215759),(2105,33073499286),(2106,16513092575768),(2107,17075369240229),(2108,4476029257102974991),(2109,211743),(2110,147217),(2112,20493313791503),(2113,6733227524708517),(2114,8530723414563499),(2115,17143962644659),(2116,32125832838),(2118,4088820295309897),(2119,26486067365),(2121,32932193938),(2123,31858448013),(2124,199467),(2125,31317905573),(2126,55675557),(2127,52529829),(2128,30646815373),(2129,30646815364),(2130,32928516749),(2132,18767939905544),(2134,16317984105132),(2136,219929),(2137,23124581002),(2138,32275025067),(2140,4168341099096118404),(2144,5318192614606395432),(2145,31871313050),(2146,146201),(2148,213789),(2150,8777776389260450),(2151,14868009003144),(2152,174879),(2153,11056284949048861),(2154,174873),(2155,9857680237408788),(2156,8460291861991589),(2157,56704665),(2158,19527755643418),(2159,17143962128088),(2163,13287462878874),(2166,65372831),(2171,62212749),(2172,33483494071),(2173,38400704026),(2175,4268540837405),(2176,32935873156),(2178,37031556),(2179,5506294627866),(2180,19251266073110),(2181,14183095672457),(2182,9998692604721684),(2184,33484298981),(2185,9894929287908374),(2187,64062139),(2188,11757088458445326),(2189,22962928652831),(2190,106697),(2191,8777913827689634),(2192,215833),(2193,215863),(2196,19257700395016),(2197,8777708605637794),(2198,123593),(2200,9638999519257),(2201,32805040788),(2202,82073),(2204,213819),(2206,32132906127),(2207,45665790493),(2210,19532855917076),(2211,19257704591894),(2212,81561),(2213,164637),(2214,19526681901588),(2215,146193),(2216,1443865207028066312),(2217,9857679023157780),(2218,8777844702422166),(2219,33484826777),(2220,65383060),(2222,38401760799),(2223,19526673773588),(2224,4512232880514886826),(2225,171793),(2227,2092913037880341012),(2228,19660086719502),(2229,5989589329800895050),(2231,30654171789),(2232,42159861277),(2233,33481125529),(2234,3536461789303968276),(2235,5588619561984085017),(2237,17144231355081),(2238,28391902051359),(2239,11979535153146388),(2240,8671258779161238),(2242,25682598059),(2243,109216),(2244,174925),(2246,2201913813255879727),(2247,19257704591892),(2248,61196988),(2249,16314754759322),(2250,19657938711054),(2251,106695),(2252,127696),(2253,23123008132),(2254,38398606874),(2255,19253279076872),(2256,5911824443227778568),(2258,13764335571590),(2259,16592989691590),(2260,38398606870),(2262,26883463817),(2263,30645766701),(2264,4087720777363990),(2265,171807),(2268,1071859813390835029012),(2270,2039292057778137096),(2273,11694761639452237),(2274,19662107340319),(2275,9859950664497689),(2276,61962427),(2277,63279776),(2278,4186389445971357828),(2279,17075377121445),(2280,38401764895),(2281,6026877340765142554),(2283,65596013),(2284,31854776485),(2286,17144230531737),(2288,38407009823),(2289,28506688141),(2290,7444245411029359130),(2291,5660817893910927901),(2295,32939020485),(2296,29046938250),(2297,8316453933619245),(2299,6907150858492489),(2300,2092772303757417028),(2302,19662099986966),(2303,38400704029),(2304,10070300179316238),(2305,2038869432985203734),(2306,5851509439002),(2307,9575656581255694),(2309,16587347818665),(2310,159513),(2311,31452124813),(2312,19526681901594),(2313,9857682921763350),(2314,15966585294887),(2315,15966585245193),(2316,4087720777101846),(2317,1984368426289476630),(2319,16042699105430),(2321,8458838263244824),(2322,3500820990655270020),(2325,2995765608462873),(2326,8456776678927384),(2327,63822012),(2329,65398967),(2330,32928516757),(2331,4476207525516120252),(2333,6626779440683053),(2334,25543392910),(2335,8316453904472613),(2339,33617705133),(2341,32677943980),(2342,19662099986969),(2344,12528158519831),(2345,16655259887259),(2347,11759150178277902),(2348,44898953),(2349,6885800841249578535),(2350,10911423485731862),(2351,2861373216079587585045),(2352,33350342356),(2355,27686410886),(2356,29046938245),(2357,18702051580936),(2358,16796599267474),(2359,4512130076983253666),(2360,32805040274),(2361,4529930481965292196),(2362,44898948),(2363,18702051586574),(2364,37558921),(2365,51715725),(2366,8600954977972796),(2370,16592452820682),(2371,11771244671417882),(2372,4263158246033437),(2373,37730925076),(2374,8323117890073),(2378,3175747273422289433),(2384,5992634760854061),(2385,98969),(2386,12803716183085),(2388,7983292773917),(2389,12938083881532),(2393,16524545476653),(2394,3753621256284446765),(2395,65383108),(2397,32931145362),(2399,12943195449400),(2400,31856088719),(2401,10280714513697289),(2405,32126883471),(2406,10351839440555529),(2407,20218434833935),(2408,6489096157701104168),(2410,62758001),(2414,31316856454),(2415,31316856457),(2416,30914203273),(2417,3377775690813640562191),(2418,7261183391841807),(2419,8212343651896452),(2420,8354733639424168),(2423,31317904009),(2427,11567326368388),(2428,30914203269),(2429,19528694905364),(2430,33471426201),(2431,8315629294612525),(2433,4259644135578884772),(2434,4087238131464730),(2438,16587347284640),(2439,8777495992421512),(2443,64072388),(2445,17212002350223),(2447,55937172),(2448,31858451115),(2451,33599606949),(2452,17074032578728),(2454,8454709710700056),(2455,13766487773828),(2456,13767695733380),(2457,4185544539601449621),(2459,32927468164),(2460,31854774916),(2461,14872047855753),(2462,19664381686809),(2463,16587347286688),(2464,18706885271071),(2465,29173310630),(2466,6626917656584213),(2467,12942929381004),(2468,16311525660298),(2470,53310635),(2471,8315625261013549),(2472,16724382278824),(2473,14872047855748),(2474,28640880772),(2476,32274471075),(2477,8706852508228258),(2478,32529540757),(2479,31854774933),(2481,28506688188),(2482,3825607232395179032),(2483,13288137380512),(2484,7472853366646793),(2487,2291727934438043652246),(2489,5047131592479484948),(2490,32927468173),(2491,3811454284453059009050),(2492,4151348357353265826),(2494,2819016825254926),(2495,11688989202617389),(2496,4330823014456269888),(2497,28640880781),(2498,55872021),(2499,3609823966127281284),(2500,18702051598344),(2501,27835861128),(2502,64072340),(2504,65383065),(2505,22827235056196),(2506,2784866206236182),(2507,63285967),(2508,14176621441039),(2509,31865278661),(2510,7614482194442373),(2511,8142461598002838),(2512,11688989203143213),(2513,4330223564931235897),(2515,11695176106942541),(2516,22455852682),(2518,4438310239204883606),(2519,1588263041667183636),(2520,131468738035029541409318769670),(2521,1984404024589038614),(2522,14588969297037),(2524,32927468181),(2525,25550747299),(2526,3100492875708953),(2528,19662508932622),(2534,32805046932),(2535,42807445),(2537,7261189985566748),(2538,19661164658205),(2539,8671258779164310),(2540,8813167996414140),(2541,22825489696797),(2542,4903897735993507353),(2545,23129522737),(2546,4438310239204883609),(2547,18702452152846),(2551,17144227934409),(2553,61961901),(2554,33481150168),(2555,16523997569703),(2556,17070110555663),(2559,8777846451187913),(2560,11263474171670064),(2561,33468270233),(2562,8774124707282998),(2563,19679414072334),(2565,50689695),(2566,38134888980),(2567,33476149947),(2568,109137),(2573,33737496747),(2574,16262658077),(2577,10351221367918095),(2580,13483184410627086),(2581,32932195507),(2584,8178604278108836),(2585,31455794831),(2586,23666706056),(2587,8178677567555720),(2588,14536653854227997),(2589,7614145052089997),(2590,54607513),(2593,30922330279),(2594,3898579699181883524),(2597,25413634697),(2598,942587290595264055817),(2599,27699004047),(2601,31319218341),(2603,56722079),(2605,36657183252),(2606,33618491053)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29537,get4 s29537 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29537 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34d8a9e24fa06699c424f24c862247a8e6639ba0f6890824e2d790a5278c0ce27895ca06f81f64d1453b9b480fa665851e14e9631278c0be0338d461479779188d56a188979524cc95a25a989521bc00a88242df059a81604282de4b893d24d387831e38931089cab2235a87208942df0598dee1cb8e12310810a0b795ee5e781f6053a3522788eb662f8e7282ea4ee62742df2ac896e0b7956a380853258695e282e95ca07080ce1ddc19e39aa1923e396de8af42df25b8ab209a81f60b7a4065e5a0ba38e97790b7c14e21ba68109fc78224c425f399818d059c10a09f82fa2b18ab625387763c781664e0982660f88d6302974d059c10a09f87760be8f1e2ad88ae05993ae4f593c63788d82464934d059c276042827e1dd82fa3c78ab62ac81666258de20978e929088e8e8af870203581be9b385620b7977a14a9669059c2fa3c7a8ae281810a3788d325e581661cda67d34cc2fa0978e664479499302c156526a2c688c477709f82fa22b877647e98451ddc27e0be88ae2ad8776431a8ae28180ce34c81661cda6ce30280fa6808e966328bb25a04e97389967d059c0d604d81661049b1134cd79e38997a11ddd1e6627427f042918e09fa25a1dd90d243593824b893ae25a919a4f1897e34c8f1d1ddc10a09fa25a4638776567982625a80ce5d3814e336a3391ddc776042827e8969142458916657895ca25f8f1e25a8d3301d8e969238c6215884b28c88d313a5c0d604d914937de2ba0538cdb3ad8e72063477709fa25a463810a1dd959e46698251ddc10a09fa25a4638df657280ce1dd95f222b807643847773788d82464956909fc27e1dd9382567984660fa0ba6098cda5d347770428e964b893d21dd934d3a5c27e0428ab23bf88ae3a5807682e913a57280ce438c1e21c481c23fcd9d68d69ae93bfcff282e90e20428efe627944225a80ce3ad8e72063814e5e74eff3898efd479ce266284ff33fc98c109fc10a4799382567827e61151fb3899849479d1e64b890124f451e7463810a3788712479519b054862227da2369b487023eda4163afa80d37dcab237d89f6377871656280d53a5ce96578425f0be88d64668f423878c86097993d479e4223a48ab22358df6256a6ee4268cb657b519b256a6ed464c77a8c6518f09a827656741eb19c81e9093d5865cd824e5fd514b1c59c09451ca9a3835143042913b2ac8e975108e963ab511f0508156097a47943cc7263ca50e357b8e2657c50c791193d5404c91a8f04ff338998bd163d69632181561634f3b0709c5d3cac29a8a7819d3bfd8a233697a13a8ce265424adb1908ada00883753a3c2764cb4e3f1daa3cd2b6ca662f3a3ba2b64e0355a8c7657b4dff1d687625cd4adb0dda5c2002a8892a0c94a031454b1c982a5042ce024ee8ada575854a62ca25a6238a8262da33225f94ee62a81c20424a7f2578a7d2a0ce024ee8ada575854a62ca25a62394ee07d8a8236cceb2890867a8844a8309aa33a5e2454b2b695d638093ba152988e53b8cda5e2454b38093ba2b695d637f986a07d927249b8a5282e8ab62ae94ee62a894e09a81525508c724c7891a9d98e6638998362a08fce62d87de88b86f21528d5e5faa6b69f7a0912b6ce3e62d8a56a2b986a36c8e3e62d8a56a2b986a2b697ea3648e024ee94ee8cca25a25f988e20a98a938fce3e38a986938fce2662ca25a6238d820bea8162b18f1e60d894e62a88525e296963218156a144e038a4a546575986a37fce2e62c8e2a62d94ee09a87662b697ea07fa332896897e62398aa90d8c865e24adb2b6a2924ee8e2a62da33253b894e0708e2e62ca25a32e988e59c8dcf15185352b6d5d61d994ee09a8e2a62da3321c78ada36cce2e62c4adb32e897e59c98aa19985462b64cdb25c814e9ee886f83ea32918cdc3e6d8846a703462f18b863221b4a0b0498aa5094c61a438a66e9e6420729682f6081825114dc0ce19aa15206740b302c8a0a2a985363364dab47e91e64ab4be7866a2552cbc26a90244472cb8be611484452f9cbe67a74da3316a56e88f807a8bd9061356e6725588e15352da561149a3d351dade665822a6ea4d3737b86fd2f9cb2e1129e55111df361119f89291c80e204893a03149eb035846779389ea291844a1199e3d291de5e1169e2127ade4e91f846a7c1444f11380d5274c10e84b8c3a38449af37ba83510ec10e10e49672498939250d18a4f7492741c8c3e24f489b5b483451f7c72e8e446cf07d86863ee87ea83d8da91adcaaa431463b9b29379182c7b21fa45f7409a83638445cb3798d6238345b723582763788f41165d3c262d94f65778686868a499133dbca706844a6e84483133848274344cf9a2848313385d612044cf74485aa74244b32a6a50a1a044ab6e985b26b7448316c9f59113d13a113914a6e6844f119844e6e1446f1379ec5118c01600e81e5107d142388440f2998bce86689428ab440b07381c24e0438329383290c9c96620688f50b7c0fa72b99f2071a6d1) (ReplayFast.packedGroup 6 0x378874e886a5523a489d62768a2a3ec905e3d095c2571982a2428e211ace3328b98d0ea01897e031840e37a8e123468cba4b386b21b180d604d882799381b51c8e25a1c781ce1c892ce20182763d995824a3957d201d59a09b95951c8c71e07390a6560826e55f46bf15ea7591acca662f3820a3678ad918fc6be1b1863d16dd26a001e292001435715780d50c4c5460a841970d59ed9001c60e2ab898a295a25a8cc897e00181960c48d9e085871e1a28d521ac81ce0a6826e3a4937a16d93a91acd37e39893a50c4e25a0c4871e1ac81ce3d9826e4de46b34d682761c843134df8f664d941978cc894e89692ce0358312580814214f819639aa1920738f7d0c4c9561ac82720c493611acd3660c4c1ce4294007183a33225f8a5607183120018d9e085868a35488061a1468b031a1be3718bde3438e0a2a586820098e19001c60e071a33225fa25a1a280061ac88073f28ea6a0646b307186b2835a45623597d9001c71e001468b071a33225f894e295a25a2ab868a5eb97d609d870a1f0c0ce19a96c51a2c1fa5f8982226a98310c4c1c68cc894e89689a637b92ce0a1813607883121e796026389aee98d8e1e6c0431303581362558dee0718aae0c4829a6388e9a3a78aa63f08f9623486671a1a3ae23e4313071903e14f8f2a03397d50a8c96a034819d09cc1ce09bd2820a6409b1c29021001ca320718aae2629aae07e868a1958d921d68efe38e8e7a39f8e523dc88022cd88263c6905e864861618783120a8a28a34e809a2de827209b8e22001a0be31f8805183ce2e18386668cc87c21d881ce1c789c60308a123548d3214b95da21595e60a689763a699fa5734f033219c811f0cf0255b466749a860f38b8a562ab89a61eda29207881ce1f090c61d8871e18380c2367821614b90d24e18de297d8e928648f323d282621f5857a1998642375930a0f5a7ee44050d31c7866a435460f1d8860e4349385431d3525d48a324318fa295447c338ba29207389a60788a5637b80b2030875a1f0871e434864a83a87d63d2a1928a693bd1f0d03e4d440b30a18d9e085879e58080b228899321f0992d438d60202c8a2140fcdee6ab903e354a8b9435c6221f550d319a871e0718762364868a07e8e7a39fa2423c6905e8648f4e187a28a92da80101ae76a01a8521271c9c67f38f6656849c72538aae37b81ce1c79fce42987329f98e0e5768c42354a11a0a695ce3a789763e589c657950a71c780d63df853e42950c73d981ce4e1868a1c7a515429e1923d29051236c8da2614f031d9871e3c050531d6a80140fc1c61a2a18a3df4fa335491760304f037f38f0234c4f9b2888b96a214f7f25582993c8cba28de4f035bd80c11a2ca321a24eff07e8656414460f15f860d3bec8522548fa1183c276192871e1834ea328aa75d3a5c5524c44e8f14b853e5a84e3f47ca2c62f94e3b2ab92ee86a89b5089c95a0894e030169fd204b49eb12e89e937dc2764a34d3309aa1ba488903d302c0be3df4ba706fa19d29ce19290893bd1d7c81a70147234a393611accaae4d697aa20689b5062cc0a4f586b25e8818a57c875e05991962898ba5062cc0a059853a1ac8a724f597a24b3a25a5c98f22628872228e80ce2b29802580814206281c2a2d4a731ac853a30293d6612870a09d97a289698a214b80ce29c4c0b38a86b12f9c0ce25781991acc1665d998864e6853a1aca25a4b3985a0338be639ba24236aa2512f9c0e647a896a04246b30599766605877a1c48166360a25a616939a0338de209d810a908896a3a48e9e3cc905e39c86b238884d60674ba719aa7792b2c1fa195875a2e94a73042896a067a29e90849e305591f10a9c2761c282a5188e2960a6453b14e862238a98c9255c72203549330c08ab51fde422042462338b853917bc53217b453b05998823899885148c02e04b447309aa3fe8ce9735104e4ea12e42e388da3668f0416795181650b7c716311841214884723be8f023cc8f9a29c8e3d059c2dea0581660b782fa0b8a396537810a52c8de251d877a22b8f1e542945653e42e305982de0be950622b8ea10b7c1664af810a50081f60b7a25a537896a0b894b24b3945251da35283e91f50b8c16650082de042a25a537896a4af80ce37d94750b7c1664af940207d810a54194760b7a3525378eb682e8fae25594f90b7c10a25b81664af81f69ee8213399a0f68d44167059a81608482de059810a0b88566158813637b872e8968e124eba6d203e8d1650d42e308492e204281660b7826a89692ce03593ae04d896a46693c625f9bba147934d093c95a72642130b7816609382861e582fa0b982e28e58a060848aca25f87f6933a216159a6d2662424f0b781660428dee1cba25a4b38e1204d824e1598d1633fa6d203e99b22b187e238799a1093cdee1cb8e1231392ce035a25a14ea416581873e278824e2808bee295a332366a86225f83160318be5093cdee3848c4e38392ce035a25a093897e2ae89fa27f828e91da0ee)) (q (ReplayFast.packedGroup 6 0x30d847a907514302780f10f8c8b645040a302883e245951433409141459c05a97351631328b722ef8fe210851572d6849e698447711d90710e3c38e452cad23b08305450cb7e0fba1b12d5cb568b7513b4a680ce507511f53880ce4b04c9f24b8c9d15dc44215d474705594c51d0d11e1d194621d0945d447d4a2519876a521508b42287531d8874e51847471d18752520510331c8c7651c50e34e380d24bf50d7435814e97250d756c815655950d3053815251c48b30728a3222c50c730aa69a04f843d429c7661df94a1422d4661de94a140fc15253150232358fd13a5c0ce28e8e328908e953f4cfd23ab8fa68e94f7f7a985ae7f24a7706b8a753ddd85e206986d3dcc07622b4f6727782b9185c5ce1798615219c99621942a315382a13d2c0ce03296513bfd87e31ca6ed3bacc7631c97613a5e3427174e8f055867d398cda64824e3f0cd80d538ee5567034e1b41884c5243caae243420725f82a9019c066584820537fc7329f9a776824400738a800537de38698f4dcf3e588f5368e70a2234d4f6798f7534eca42934812e47ba70534cc95a3ba4cc301c812d2f7c38aa264b9b36791c1255ccc22554b7b256a8712d2c04e4994b373658d4d26dcaae26d4a8305994c9279c07281d49e32699b29276ca325a649ab9258e15255c50697140932a78091245ca4213184ba043a3e1219c1128f845132418512455471f05098291acce2e4f6460f9fc957205595e90afc0ce257819d09cc9e68f241bb8b1949902cc1d206e400702c800609c853a06297a28968a5a2ae8ac2628894e25f91be04298c29fc852e245427309c82be29080b23a586b21c780b21838e2e07093d91acce2e5e9460f02c8e2e62e93da21998c62aea0ba25398a60338f290afc0b2896a72e18386b20af81c24d546b307093cd183c60e02c86b1183ca422ae894e9cba25a02c860e4d59782033829a3a6a2421c1c66a08b460f02c852e0af93ce62698ae033a2a10afc52e02c886632181564f08e3e62442738a482be02c8e9602c860e38b80b2a0882710afc0b2896a72e8a482be1acc7021c1895637ba48d0afc0b218386b209aa7f20af8eae3ada1923eba4225e4989220198ad1acc0b21ac480732189e11fdcda69eb467f235867d0c4c80e2048a8102cc00602c87f60c4847335a89a90c4d26a2958472309a80697ea2e68968bce2f788060c4870225589c71a0a48d0c4c26a042a42227d8e9e39ca33225f967a0c4989511cc10a201826a11c8eae864871e9084807042956a2199c7a57847f71fda72214087f702c80061fd8e2e09aa332253a20e5e747f738b95ed1f3e56e20299b91f0c7c69d6467f254a231146e6ba9f2440b1bba4a61be40b3001867e02c42a78aca29243387cd02ce332253a29214680b21f0a25a32e810a9b48ab210282a63a78e72067852e15196311f0c71e20a87c22d2866a1f58e2e3d2984686482761fd47c31d889c502cc51a0858a561ed8dee20180b24b38cba04d856a9f198f102ccdee8a4851a0788a5627680b1146e29214687c2146a2922cd482b154852e5e7451b8cca29220a92ce25f810a035853e146934e21593c5146cdfe0358956070866a429851a5cd482b1c7882a2d2ce2e4f4482b0708e2e5e780c214b90523d2810a864a299102d382609964a1028dcd1f0c10a2aca33225fa25a1c7882a1d38de20a98e923cc87c28b893691f0c27686997de07087c120ad3825ec982620a983d2cdce2e4f498462b6ccf203049db38b81c24f440a726580a5271c74e5d3482b364882926ae25a29590562d28dc9243cab204248070a18805242c27635f480736790e11f3e79e1c2e2b235a89960a18dee0268e0e38287328618da220c428324f80c5026cdee243400702680061ed82820aa894e25f816e20185b61ea860e242870a9fca20e9be979a1f389f5242c60e577979262ba7f214b8c8671f8d0a72748070a087b602680060aa897e25392ce3a3860e1c2826a9fca6f91c2c0060a087b602682aa25f86b355c95de21995e90a0c7b602680060aa894e3a58e2e18382735e995f6053826a9be409b20182728a48006896809a4e293b637d93c1026c006071809a03382821c287ca20d9839026c1c600186b22ab982e5e0852e19a80990a0c1c600180ce09b983a19a96a909ce29220180064b3a25a2558e8e04d82824ed82724f042834b3895637ba25a0018aae26987b6071829a3a6a1923f08f4a1a189b635488160a08e0a078908a345a15a33f9af66be9b0221e8e1e69287d5201c0068a48e2e5e998ba4f68866631909e82e98a51c8ca2a2548b991b1cc62923855e93946b31d8874e5d5462325a9a69146c622146460f1d8876655c45b709a82765694007183800616d8a661ac826a1d981ce1c79fce34ca1ba3548e92284a1be83d8fb28fe81ee896a33225f80c61a28d961b187224a3a50e5f647235eba3c25f946c78968dee3828296474826e47646b32ab89a626281ce1c7a25a8cc897e1c88a1235486b22018276) (ReplayFast.packedGroup 6 0x508a5a1c0a2920af8e260ec852e17e89f609aa4223a4a0f68ce871e5da424b092a6751c7e72e5d845fb1c08aba389827225395aa56ea72e56c88d621485fa3ec90d624445fb3a48f8a0a6a70a9ed452f0508e2a0af83b2389a29256b986e09aa25a9cb98526198aa25d743b32968aba2538ac25308f5a1c78da29cb94c64c7a2363998fb63afa3c2528873203991f651942bf0508a5a2ae894e2b0a29238a87020af83b214b89f609aa4223a68fc289f853a081987514be83a4ee43b3042944656b42bf5308a823d6871e3688d561ad82063ee931e5314273896897656e89f661e414b26089764f4414709a83b1050c2be05181426078de24e898721c094d22ac82769088e923a68ea6052932e6189036033933a3538d3a07098ce3a58a8e20588e698b8e0666b414b5348ab2052933a693894e26089763bf91d1052cab2262a3ca82e987d051c2be05082724ab937637882764e48e264e7a25a4e3896a4ab8ab242d90be1c0a4223a48e9e3ec8f9614b933a9cb9396833a6ee19f814a051a3ca31f8c82207a76114bd2ae1c0a83909cc52e0af81421c087a21108836a0e933a693894e17e8d4e34e8b3209da4223a68e3289082723c4943e2ea80ce22481c24734f134da8eaa617427309da72e378a4223a6a2423a48ab209c80ce633a3ca4e9973909ccab261581c209c91cd2ccd80a19e8ea917eda4e253a25a82e8ab2389936a606987a07095fa5ce8de223596be4758e9a03293063548f122cc85f920dd4a2368871e19e80ce410933a9cb94c616394651e8c1421ce471f368a25a52f453709da3c914bc2be0508702530980e09d8e2661ba25a61480ce14ba72e619858e5d7452f4ce890e071903a36d96c50cac0ce9c442bf38a8006050870252e92c653d874e3788e2e474a25a539866a427950a9cb95020af852e51f42bf00196e227ca31a51f4173265a4e29c68e0a0048c561e841430af81724e898725348ab21c0873203981c20a68e9e3e58142618a25a82e91d29d0987d050c1c20a68e9e39c8e9a8908a3a0339c5e93593165ce81f605097d2580937d05cc2be1c085364e492ae389939e8968dee1cc80e604da83a4ce899629081720caa72e1a990564e5828638186d244988564cf45370af870214d88363688e2628f936a070973a946829a03395ba3a48e9a6178fb2890a0ba4c591ce61e80c227b871e5804da338994cd20dc2be1c08732039853604d8dee8968836a0e933a2658a4205c832a9cb86a635390560a18e061b4932a44980ce61588565d6483789694be19e80ce36894c69cb933a36a8835368d4be0338732039813637b8a3e2408a7e40393f24ce82862658a4205c832a35386d24158e064ca453753093aa389973a61b80ce89698510afce2e0af800638a92c6474950225f9a4e514800653da25a42794e50afce2e0018fce2578732035853e38a92c653d80ce19a909e0af85365428da239b4be739c96020508be53f3c0064f5800689691c12a8c8068d98aa13c0c53e53f815205b926e328856e3c04a6f054826a29b8fcd516c27a52854573899405514c18a542502f8bf902d510e2268cf543f38998614c7d31e387a2f93a0c27628aa55286e8d523a68dc638c8e8150ece264e1543701da30d505cbb267853e7055976d4f7ce2e47453d738a94e5163cd8216353d39e994cd4f1c1fa28c81c667b829908cca320718231445d22e00191154eed5b600194014ebd5aa00193f54eac67a61c53a719e987d4e0c67a4e7537f19e95bd4dac67a622536709a95914d8c6524fa535b52e877e502421f1df877a55940ab02a821d4d3d5b61df9815361d5b28ff97c5282cd868bb46d31b48a094d0c182660533b0628a814cbd86225a98714cad98e66b8456664532351f8c86540531b03280d24ed52db59b930d485d2164b6531307ba3614c1c27642645c768699d61719a654bec062318a6714bbccea36f91d14b8d88a56ea08660652db80d9a82220a02947edc0e47e9c090a0c80e20482810a3cc2a0a349ab35789a94b5cb5288852a331881354a4c8b603e4b8b01b812d0f5c3d622d806299740bb387a01d02dcb8a96e80ba02d528f0ee9ff546fd1be6eb528311080f5132c4ca6eb51d34748006622527f13c80de807527380780de77f526f51e80065da526b110856d13dc4de86084d911bc46e13d52672d88e15495c0064b04bff598800650b40b702d8bfd488c3867fd520b1f885c102bc0ae49f51fb47e9209487cdbe0d0521747ea02e482c88669f51fb21e887e6a145b347c9e6e16c9cdd47cc5ae1779d252c3c4c22c342532908251134e6ea38544cb47c999d10cc44210c446f11b9c6e1329c6511bc4d211b51f30619c092dfcb7e2d38c0547ac06297b51e743493e5465c11a46551db530854650851d353391c338a950d46fd1be667444f12f844d46fc17a6af4c7b2958dd5000e13200042030808c79466c52a51e51970b4a751464cb6e2dd9ee1463c18680e51532dd9152966428f4098dee0a35177))) (q (q (ReplayFast.packedGroup 6 0x78890e82ea25a001870261b93926198c721078546603827633c8d7e5f0963e59545471cc81363289b0114fc0065f2939a616864e3aa451b001939a9b4965e19c973911cc00655e85fa5ef417300193ba04281465f2414b0358cae2958d9e15b854232ba69e63ca18637440e320681ca6bc409b050a33225388ae0268a561c08172052a2929c88f5a2a0898a2aa80e21cc94a24298de209e9022531897652f8472521857e40044738b98a12367820a2e88d523578d8e02f851a09640e305c8142052a7222a088ae3d680e2533a332253809a04d80d631184725218d921e281fe14f94be0c9a11a3e28f923c68fc2185a0d514fc5428cc894e25d854640f8a8a9be44739c88a828cc894e8b98a12367820a3548e06846991a22794bd052c0e205c94ce050a33202692ae14f94a2378841e11c94861d08d9207e8b2a3c9a246858906a7178e2205294bd11cc41e4aba3322958d9e17994be0338471179c94e25d963e531941a032867208b8e8639c91ba5194547311a332253897605294c638888d64198f8e9bf88f62aa881695b8a8114fc8ae0c094ce441910a1cc870a0a1813603581e21078c466bf98e286192d631a44731408dd63c88a81107c1be8ac8da905cc0e2050a332253809a295817238b92c28a4a72250195061d9898a2aa841e52d8de209e8756030a2e62848d9e0828ba2354902253f89765388d8e02f87c2096441f038809a050a722541a292501a33225387021cc80d614f8f0225d94e217982a747d947905cc0e2050a332026822205c8e2e53f897644794e20a994b619a909e1d3950635aa2b241581be35b822e35e8d9e39e919e030417308880e2050a332295870224080c62618e2e44a82a61ce94b6107950695b8d6a5838172229a0c6371441f1d3866a28c81ca5ed942e58f86d203042a738b88ae08883021cc82a604d80d6078950614f81ca15b9add038c0e2050a33225fa25a22b809a10792ae3d694be531847288d8a823e98faa1ac8bc689194861ada0d6364878a07f8615107c0e2050a33225f894e0268702151841e8a484721a293fe53e87661c880d61cc94ae1d594928b98a1232e8ba23548f5e50947234ff853e179a7ce47d91e5179ce6a39c8bc63d485e51a2c72203587321a294020b894b11c8c68a50087661c7c1528be8e669f3468b2aa881a28a900e9c9a3f20348f8a354931e250441f151a33225f88ae0c092ba1a292aa1ce874e3788c62107929a03486ba14092bd107ca563098bee15792a63488d9231b841d1aeca2a40345e71ada0d617987d51a2c5468cc897e4ae894e29587021cc82a603592be14f8aaa2068a2a403a0ce0348f9e4a68f5630990524a945478cc897e896894e4ac94da8a4a72223593f65378766054898a2aaa2fa399a7ce03587325298de209e8fd1038c14222b82220c0a33225fa25a32b894e0268dae1518e3652f94c641e8a3a0338fea1a2873a110850221488d60888a8236a96ca038902a325468b0a9900e2a0454705088ae088830202687021ae868a14080ce28e85461d0909e52c94963648b2a906a33d151e33225f8cba42794fa52c942a19a874e37885465b889f28c694751a2c14202688ae08883021aea25a529868a14094dd1a2c66a1d3a25a28c8aaa072868a52286d336491a286b468b28ca33225fa25a2958d9e0858cba1a2863a354822e86a89b91aee33225f87021cc82a60a18136035853e1b48a3a033832a2b28e663ec86ba42794f91aed00e19f86ba52546d308881e237b897e8968702537866a28c81ca6b798e234586d23829afe6b68d521158f151ace2e62848ba23548889196e3de4128dc918ec2220329139026c142026a3322538a5653092b638ba7228a494f204293fa896897e53594ea28a81524c78e669039422309a3ba5238d7a29e409b08881428cc894e22b8a561c094c20c08e2e53ca25a25f94d653a8a3a033866a026873a52a8c621d38de218e822e06f81ca8ac810918ed4c239e8e86890905e3e08f4e3ef87d62e885164768d223098c6e48e948d026c66a53580ce28e87021cc809a512810a14f81ca2b2822e5238be63a145fb09a92850ecc9a60018da90afc6b24e8414305094360af40ff28f81c219e80fd0afc14295181420af83b205981e21cd807604d81ce6b443b395194f61cd80762b1813605992c60788ab607294e6033881a661916e6bc42bf050a54605087020af872e1cd80762b08ac6078813603581662ad8a262538aaa35583b217ea27e1968fc62a182763e5863a23c45fb4ac881a846a3f231192ba3c792c10ecc67a0729ae50afc702042a83a050872e01d8ac652a8ab65358e2653c897e53a858e51b41431c081420af83b261c94d28a495be27d987e08191d214bc7825db43b30af93de0af814200183b2542a292502876653da25a9cb94e6540a2360548fb63af932290043b3001a29250287662968aba25394f64f7940a296a25a08194e65408852054a2fa9ca87223ee81fe02fa0d62e9949d0afce2a) (ReplayFast.packedGroup 6 0x21781a512bc7361fe82fa88ba5463858c6205981e204784ae26881ce26487126ba4993264984e56997561e09839264c1ce26449a307889a24b1950e51f81ca14c9add268d1e221845e72f3897e03185e5189c32218989a215f8a8d02aca9a312894a41180a9182c73618243df8c883dd18bca9690f868102dc7ea083855a02d89a228345fb3188666896891216b83363858a96379833235d8a42433a72e18b85e69aa8d4e2f485f92a3c6829374a8b05981e294a461b2939a36186a66e0224a7b89e9f8129bc6b60594a6b92f9345294c7ea11f8409292c1fa9b9459b166a85684348bb2f6a7e9197c80e20288b9069e4e29c681a6839419719781951c8ca5e1c84a273668a5e9f7454f15380c1170c5c21fe46c7315a09288fa7fd0cdcae20cd86c5282ce260304a03502935a546a3a127de086515493324c94b927cc8624b149d73608dc1263c9962928d6a95ba2b2172898e385a4da9e7807a82490620698721271c1ce1c4a51267583be75547a33608cde0df87a1250c37e03e9a0e21880ca07299e1245c5b64e281c207a8e7e864a2be60e42538968c620948915243c86224c8e26243493338994b5244c032005812e9a3490f5018a6a51e490b242877a517490b1e1877251842471539199056c15a09146d301e86d1232cc6611f8d7616486ed231c1c208d8e7a39fa0f6864a2be8d49529227d432389942d222d30e3899309218ce264b0485f2178862261421329488c9066c1f6032852a0538212066483714d852a4d4427f4c292ca4bc92f609f9301209c0ca063401f00d801e003802e096481f38992e51f5c6122a44427164a6a1096e77610940231f1a12600882591f0c1f63ce47a32ed8bad008c022471434b9b383491e2c726035476b153853258a47532be8b063268a45104c41213141971da81951cec5665ff44d387b84d11c8cd9a8c0470b19c80ca67440f74628bee159a8622d8a14603d800a0dea61d1c0d31603046d384f8e1913bc4ee06346c7317a60514dc53214d424b29382491afc95a1c744f70e684f516bd2ce16b46631988a09174c5d247c46b300187511a2c3d247a4667026a48d18fcde62cd463b026a0b117ed0ca10145e702689c516bc09a1b1457f366a2a9151e4769a49b5114dc54e4bc451b030a38e622421f1d3821d138d2564e744737b69e1a0ed9a310a6d2e2030427325b895a53f42630028062844840505cc15625686622d78e7a3a18f1a3ec8e72282a4ae1388199050cefa3e2409b0268f72050414b3f18a864a740e718e913a03492b1026c14a05088ae0c0a722050809a052827214688ae0c080061c081723678a1208280e6354829a4ee98164d3826a378a4223a48f321af82610a6c006073829a09b8e9256a980a83d826a1df8f66954417305c81ce001829a09b84723a496ce56a40e70018732039813637b88ae0c08d9e8b98a120828e0618f853615ba69e56e985e2cb988114de3322808d1a209451b22b8302001870256b98529c8826a042a1ba9828e92354a0f6284a3fe5f04273052809a05089329c88006896a0ba146873214d890e03189328cc894e295870209c854605c81ce1a295b205197c5151cd9e8b98a12082963e22d889e4b789a245ca77263f98f616b98e914dd5ae603986e4049865146c7028cc894e896a0ba00180e61468136243893209c8c4614d8172073829a3a48e9e83d8f969bf88d636145378cc8d9e8b98a120828e06646889d146c00656b986e29b9865052c142026a29215185028a4a3322538006295870215f851a05285364e6988261681c20338f2a14fc5325d945370ec800609b938e6028a3233ca5525bc97bd052e29214681e2243a33225380061c08dee1cc828604d80e614d9882052853d14dc0060ec826e0a698e26178e9e2a98c463e5a74d146c90e8cc894e1c0897e14685fa0ec898a001826e179829a615980a37785363a445fb1c08dee179451b14f8cba14645e700183b209b829a4e398563a68e9e2358fc23e5866515fc1e28cc894e0018a561c0939204298521078a32033857e61b85e603987326038cf295496f25f045e71508f2915fc0064e49852033841e042a3322538a561c0897e619857e1cc980e33c8e8236797c115fc0064e49852033813615f998632e80f915fc0064e4810a61497c203393c5151e292050850215f809a050a292078890e82ea25a8cc894e00185e64e6988261d81c231c85466058de247545e782e80c6896a2928cc894e0018a561c083b20a68e923a68e9e3eca2423f08f9640c85e617e86161a293965f18a324c5468b0a68e9e3e58e9a3f08e923ec898a00188d69ed88fa2058c4231c8ce64208f2a21389d602f88c626e8be22f58d523828dde1a0a3ca09d91fd185c0064e78ada60645fb0ec8006367821658f85fa1859396604890a596461723588fa31c8ce6420884e2758c4a40b45fb001939e606890a59845e78a4800637b87320a1813603998e22a988d29bf88fa4e78c42428868515fc09a050a292)) (q (ReplayFast.packedGroup 6 0x3598c5606a801f36796061e48dd615684a2127815a0078b1e4a480820a2836d06ac7de31580a688b8d663578d5237b87d6951873626381660788a5622b8a521f889122a3820e88f8a263758ba206c81aa091848106cca5606c859e15f420f3578dee22ea0928668ff610a86fe11384ba95d833214841f347990d205593fd06ad42244e8d8e50741a707c9615066ce16383849e3799241056c47e1f886f9029c73608380a6056873606981aa158855a066821a951834a1f8823655c95a654c877a1c486727fc423707081f608d953a4d1967508dc67208d8915029c736029820f0be85c1029e54606a85620668736069855a08687d60568516070867a08f89968c38a4269385ca35c87e225382520b195362a38da602d820e0298f9a101953a54787127fc44070329a7a1c28c0e2708a190b1d55e194425319e81c228f80fe8a9953a3a180ca39c819d08fc67a0708166078a27e5449d3a3f28712394a31e547415b1cd81a606a8562156819a086a54605693da4e2935631d8f364dc9212137415b06a855a158a5462228736069819a086867608f82fa8c38ab605981e205680fa27187a108fc1aa1568562951888a19d8736069819a086881e0d287e2389938608dc7121df9ff1086e54624c889e27c821a543947e08d82fa8c38ab605981e203e81ca1c242371de940a09e82c68ce421b951889e08682fa8c38ab605981e291b8941086c90e227419b06a855a158a546069873637ba8161f787d63198c5611f84a2066821a08d823e1e488ca9dd801e1bb8a429ad88fe029a066094953219c904d094c25219c968659d878258d4253094814e1e39c8d094d04e58d423f06a87de11f8dee15681a61cd823d08dc21a06681aa1f7847e3158c66158a8161f58dee156a5460698736094a77600786ee8b086fa9ad8d4223f88ca099a0920029a4e3bb885e83981ee18aa066070867a08d8e7e864a2be10188c603299c269c850a68a4407389978d094d20a06a421b06681aa1f7849e11f8c563198562a0587d637b855a95181a61cd84de222881e19d823e1e484269dd801e1bb8dfe232a6b623f8a42693821a217a0e618a82527a19a720e28471094ce26996419ba0581aa1568562951889e27c8252502950e51f94f625b8199094c1aa158855a227a54627c80ca19c87de11f8c56319a8161f58dee1a481a61cd84421ed945628f823e1e4801e1bb88ca1be88fe2909a4e099821a253a0aa69b9a46066872a3cf841908fe2c21f885e906ae5460698d521cd87fa1fa82fa1cf823e101859606a846e12b825217e87b112bc5b612b446f06aa25a1cd87fa0be840608f859616d87ea1cfa5460698d524ba938a4ed871287fa60a4dc816617e825106ac73695187fa0be823e101859619381c21f0957257d95a631d85321c499727449f9647b920e06a8c2e3268b9210f816211b47c307087361fe82fa16d87ea1cfa49a3ab8eb2864a2421f0a2be60e98ba624891a82e98ad193c40608f87361fe82fa95184dd165c40608f87361fa873e1fe82fa95181a658192ce13781c2165957257d958e14c864e7438a8a6ea91ee26fa3e1165c1c25a9a49a3aca2424d187c25e497f262e9892053864e14ca0ba05b9c75137d3564f093da1e092e912bc1665858595101c23e1cd87ea1fe82fa0698d5210187b213786663798dea31881a6354823e10187361faa54612b44df95187361fe82fa1fa873e08f81a6354840619487d620b881e28f81c219e8e2645a95a255b87129549d3a7db816647b920e14a85ca35c816254b8a8e722836a1379ed520bc7361fa873e951826a03f8e264e193521c4a2ba29c8ead194e546194881e3898ada568465395180fe916a08650e44071cd87ea1fe82fa95196064b387de310873e101881e28f81c219e8e2603095da4c5960a2ac8e7e059a1923e39a4e0a7894e5b7440709a80fe360a45a07f865281f8e263ac93be8918a6a051423f1cd87ea1cf87fa0bea5460698d52264823e52e940a4b18e8a2808eae5278bc651f82c6543a25a17e94e653d825229b42c709e82c624694e682e950108fc9921cd87ea95181a608f8c621998dea379840612bc5fa98182528e7440708f89921cd87ea1cf87fa0be81a63548d82896a54610192964fa93ee4d893f6928882e2ca4407896a54610194824a9948a3a2a4a236c4407896a54682192aa52996ea29f81669cb94ad08fc9921cd87ea1cf87fa0bea5460698d5224c84ae2438862515827a22781f628f867a3a289da1f58eb20598fd689085ca35c823e02fa86a2a3836a1018ba227549931cd87ea1cf87fa0bea5460698d5258192ce264949e543947e50294f64b1864e31d8532053896e7dd8a7a71d49933608862928867a28289923ac94563928e2651e499328f8fd6890a246370a28e08f86622e8a42e22744af24c84ae4b18a0252744af27d8a09069c7363838de688b8e16069849e49041a71cd8e0e379a22e9518e163198c621fe87ea24482fa1ec87d69ad8a8e12b9a4e) (ReplayFast.packedGroup 6 0x115a6b21a640f703a801e035870e0c783221bb83161a8954903ac01e035870e0c783160c89f127c89e2d031c152336a679011c01a0c7a44900fe3b20cf806e11340370068e164b58a562e0402b00780d650181f609e94fe09c95423ad8e720a9401b00a801a00d402b006803e00a8175006c8be006403f006a72e031403701191360019251006c01a01180c625f8f1e8968aba296802a00d933a0be901e08e910a48c922a40d920100dc0c625f88e900ac04600187fd006c01a49d8e260119279006c04603a801a03d8006421401b031a0ba026801a2c1803e00d8aea00a801e035a54631a813231180ee0778e123fd87de0838c3a0d1823608682fa8738bfa1d49a0642a894e42482de42c40eb031880a006803600a928a82e9262206912e001924a007a54604c80ee45790d9011d07601181d603a823b430800642441b721e9a9904ac1ca1c140eb01180ea070912e03dce2e44240eb07580c6202801a00f8afa2ba802a03d80ea04a912e43a80ca433a7160779112300941504ac02a00681d603d80ea011800646080ca04a40f707580c6006802a03d80ee2978bf625d865d03dc04603d8006496812b01181d6031880a006803e433a716077922a21199d903dc04607580c6202801a00f803600a910a03d83024338a569c5934a448911243e80ce19581fa08e911903dc1d6031880a006803e00d802a433a7160779122446a2ea4444047011a1da1f54047007801a00d812a03188122c1880e10d804623a861208f8949011cb06007803610d801a04a80d62ba81b603d8236159834608387e601140f703d8d1633f8a4503dcb06007803610d81d60068afa2baa1460918bee03d963e8e642472fe81d6031801a2be802a03a8376688825225e8d0e091425300a8afa0dd801a07580ea2918bea0bc82470f2882106dcb06007803610d801a04a80d60758afa2ba802a1e6837a06d823e0a08bea0b480ee98783460918cfe3f6424700782361f6820d08fccfa342823506dc796007801a00d812a03581d603188122668aea00a8a460c48f6a0b680ee987834608f87da8c981b508fc0361518d16083423700780d60068aea85181b5086c5661f541d722b82f6075420f2c1803610d8b0d075c0c62048b0620380362be802a05888ea252897e32641d3605980a206980d06cc1fa909411300194e902cd81e00194b902ad2460019129022d17e00190e5008c0222658a4e082a73d008ca4e0828af606c81d2008820e07581d295181b2186808a3698afe2be80aa0828a4e2658dee02c821a1b5857231884c2288811285c421b37b8da62be825a21a8a21083c08a95181b215a41d795181b2022856a07481b2293820a2bd8732008e6ba008a265074cda60828a4e2658b9619041b30228da62bd820a0da8e6219081b21f899de09541b302281b2157820a29389961fd8a4e2618ab906cc3820da808a15b8bd21008a4e0928ac1043c7261c3871a528408b0268da62bd8af202a820a293899604383822e58646190a73e90f8a220ad886a02286d6503408b2bf8afa293899691d84662d5808a2728dfa0749179043c0aa2658a4e0828da6288886a06c8afe2be8af207584c612e810e01080b27e341d72658a4e0828da62e58af61868642075820e9ae8dee219420f0828996293a73e02aa6a5075ca4e08289962e58da61908e6206c8af62bc84be1b5a10906cca4e265820a02a81b2186836a9cfa43e9a9a6668c341b302a820a293899606c8492075808a9cfa70d075c1b202a820a293899637e81129cfa06a9a941b302a84b60758dfa06c41d70828a4e265a266022a73e1b441b3293899608287f60498da62bf8afa9cf8a222a9a6a621a81221fc40ab08280a906ac01e04d419b6ac846a6b241976c2846a6cc40ab29380a9056c11a30fa0de2a940b79509b1d02ac1d69ce40a724284e5007c0a61cd801e3188e1635985622448a56179a331007c0a6876801d020e57e17485d616a9cd5007e5461cd80a6263816607888ae8cc8a561f5808200780aa367a4662e68dd63548d5e02d87e2189819622e84824a4815a0668a321b3a552547419b14d9309056c1ce1c2883502ac01e020a5461cd80a626381660788a5616687b2073955e7549d2a16a9d3d007c7d69518736029898e078a33229588ae37ba22e1f78d5e3598c5600787de029a22e3598d5e3548dee02087d69518736263816607888ae2958a521f889122a3820e06c8aae073848202a827e1b3952e14c951502ac54e8b38835020c7d69518736029898e0788a5622b808202a8d9e9198b9a3758d5e02d86261f8848205688ba065c9122a3415b091942e14c941102ac0821f5a5461cd80a626381e229587b2182859a156863e0668d6602a83722a3908e43d90fe43b819643940ab1ec8d9a2898dd603e8ede0f78b8605680aa384849e95f9eaa38791dd056c7b205b81f2056953a50b962e727415b1ec955e71a99ca0e79c8d020c7d69518736029898e078a33229588ae37ba22e1f78d5e)))) (q (q (q (ReplayFast.packedGroup 6 0x5858231079c2b20aa94ce02680ea3858dee310981a089987a25d985e07984e20c0903608ce30e04d41e753381e647480ea37b981a0268e163798a96296829a4908712082a1ee2d6a6de93e41e702a80e30268035006c2b202a800638a91d222b807a0c0813653ca3322538a56001809a03894e220681e6030820a8b98a122d18d5200686b63848fc63108dcd079c81a2aa80061d594b637b8e0e3848d5231086b63ee8fc683d8f9687d8a8623b40e38cc894e1d98006026897653f88d6054871e03580e289182320308d9207f864a822834a9e0861e9ca94b615e8eb60d4884e9f9863e3eb81e692b8d9a2f58b9d08ce2e62848a262d18d5e09f40e30548eb23ea9df20b0403b02a809a08c800638a91d2038a332295807a138894e04d827282e94f253f8aaa235866a07282c63e488fa3108e123858a9637a8d524c480390b1ca32001a2420dca1ae50b963e030427302a823238a91d201e813600180e21388272538427b3798dfa0da427342794f108cd5ba09c823202694ce8a484e20b181c62ab829e09e8e990b1c9a609982766068dee3838e123548b521a18fca394851a1e786f509ed4ce4748fc289f423308ca2924e7423329594ce09c8aae2628a32071827a617986e82e987a25688d60b18bf658f80c236481fa0dda2423f08f6e08c8f0e26d43770268e9a3e4a2be23e8276310a39260642c75338bfe0b181565da437328ca2423f08a4a3e889b90b1c0ca25688263998e6e3eca24260a89ee08c427b0718aae21c986e3dd8ea225a8e962a18f9223c427302a813609c807b290809a8ac8d6a95b85ca0a980ea385807a37a906209e883109cd86e0a9a29213891d228f809a1729a4e2538a4226594ce02a82c6617897661e88d62aca29202683720dd86161c08dee0a18e7e2a98f8e09c4377085a73d0dcc09a077823609f8e120358c42861872609990990b1d1d28a484e221c8d3a35382c50dbc27e03542c74e0a2610a9c09a7a88d7298b42732348a9a8b54137541800662041170268d6a95b9ea241540e38a4940500ac01e035809a00a8136951811609c9b1e0be80e20709ffa6ba8e9a078a24269381ea54b905a6f8867a57d40e309c802a9518116007813602680d66c782fa95181c29469ffa6ba8e92078a0f68ca8502038a0ba83c427300a801e1e241170078136035802a02693be045816609c92e60bea1daa058ab60b193b29b187161d742734ef801e035826a1d293ca82ea40a4ec41178c39a4e0be894e4b9826a045a0f68ce9351045c01e0358e6647d9351038c1f607087267fea51a3a6913e629402b045a546876a3324b0940625394f2038a0ba53f802a4c794b63eea22ea078d5222c8165038c01e04d94f24b094e2140865a05981e2038411700780d653c8116501836e82e94fe09c931e39982a50dbc01e04d94f295192c2543809a44794e225a836e353867a666436f00781361ed933a9b18aaa2069bea36f8db62254117007813603594f295187b602682faa05a30e2ad89324ce94e29b1881a51e85f6045436b31982790d2c75a92e433f8968c690c4dba61129b7d0b7c2de0bcd99611299910b7cd461129b8208a9ad90b6d31a4b642c750e93890addff636ea0410a5c09a0078d890a2d026a0d8e09000c6e6000401b006862d0a0c01a9bc427f0068a8d09ec01a1b1425b00684b1095c01a1034253006a23d091c01a314423f006829508ec01a23342370068681086c01a866420f0068c31079c01a82441df0068b15010c01a01041d72d69265065dc0a70d846a6d741771129a1104cc46a6d340ff56b80064fe40f70659b1d03ac09a383403b006872286640333458b0d009c02607580f6453802600e801603a82f6076910602682f642e81c20c5801600c832204b9ad66b885ba6ba40f700981d644181320268b120c580162bb8322077924e03f90ba296876e03d8aba35d8e2698f9246260884103dc1d600981de493809a03d831e0c5801600c84626938e2605d9245077c09a0c583221db80260758132077a80a07f910635a923e073934648b41df009910600e801607690ba3e1a2b248f41d703d800638a91322958aba001809a0c78316005803238b912a05dcd1604b8b0d03ae30e026831600e80160c881e603a9ead04cc01a0c78322026873e1bb80262c48b0a00e801600c8aee04c91fe1dc836e47241330c78322026873e1bb80061d390fd03dc09a03b891204d408302085b103bc31e0c5a68e46c40eb2c48aee22b8d75009c09a00983160c880ea1f8876e2c48aee22ba30e35d40eb03a801e035831e0c5a6b211940eb00780d60c783167c08b0e91d87e268e402700780d60c78316005832200986ee03a80f6896a54648190ae03ba79e43f80ce1c985c503dc31e0c8801e03583167c080f66f440eb0c783221bb801e03580ea952831e0c886ee4868b0a2bf8c9a46b813231d9f4104cc31e0c886ee4868b0a0c68afe32691ae31da02213c9ee903ac01e035831e0c583221c380ea03d9e6e) (ReplayFast.packedGroup 6 0x12dc4b670540b702687fa00e801e02d8b5a119829606a83ea6cd8cbe6cb40b7026801e06a80b512ddb9e1149b6905dc562117817668544a31129b89126c29602d44376e5845a70f413304c9be10d1c59e70342f388b840504dc99604d42570248e2600e41231b0846503dc09a15e4093024809a1fe801e5fb81220959b3a34480f5095c122024809a1fe82563449b39095c09202687fa048801e5fba3961598dae6cea6522d384b68f94123024809a1fe85660a58092048420f17085b107fc01e0d1883a9cd883e2b881fe00380c107fc01e5fb8b0d048c01e0268ac65fb812200cc03246d41232b08f1e026842e04984a21628dfa048915904fdb826ea844a6f8409304f825602687ea0be801e10d8092126812612e840604886e24568ab9024c43604f801e5fb809a02491b6007849e03bc382132409300797ee026813e46d849e0e0825633d84366938b5a1fa82fa0bf82f2024844a0619b91024c09a46d83820bca13a03b8dae6de9bb66ea9bba21f8db6133a0ee14683121a7817e6ada89e024a0669c581fe4de8bd20834437026813e1fa801e5fb825625f8d0e10d849f38e97ee1279baa1129b81127c49e36f850b1129bbd10dd7ee04984061b798fe36f9911095c09a00797ee11382563488c361f78431095c01e5fb809a0ea8b4e0be844e126812603b850a2d3801e095843212d81222f4823904fc13e10d45c71598295170c63236f813304c9bf516ce55618c449f36f9b9510dc56600797ee026829610b84361278dbe167db621149b95127db821149b4d10dd7ee38e442f007809a12787de46a828d04fc56600797ee0268d120a58e121f784362c3413710b843604f8135162cc2a095419b0669abd15ec4c6384403f00f91b5128c01e1f784a20ea450b2bc8509149ce0e1678e15142cb021664327835a3120c944d338b80b302c80390cdc3560cd41b328c81b10e6c7be13443230098235095c0c2007422f0c88d4207741430e6916104ad10200e4117256881a1ae817a050a0cd02ce25a38a800602680b2693897e04a811644c950217282a6166825600892c614280ce0019a4e25f9502253857a08b81be98f88162238faa149457b0018e7a3ec8527201947d095c85200194f6527875a36482568a4858a5024257001852652792c63538a3a03381fa6359441045c11602c412b04594e502cce2a001809a02c94e64438a5616c40b338a800602c94f6042a33225f94ea09592b6033812a39e8fb2201946d095c09a0018e2a53d87b644585ae3598d5e1668af209540b338a80061ed85ba542909e4b1857a8a4940a08195020b886be16980b116ec026295809a16c45b73f18f962068aaa9c945b316b8d5e3598bce16645af295809a03a8e1686f859f379823d166c23e165c236384457f574895257a457b001876251f456f61580ce4e5456b615800653645633529a15157c74651940e71388006039455b01b8062132454f61880065394523113840e91d44e72f2a7324b444e33d290e1056c15a126444325f8441126c97e0818443007842e8cb84990d3c4420d3852213999bd056c97e2ae8f1e27e89fe8d3815a24f8a9a10b8425056c2ca05685a6a19444311084e1151d65225a965514de32e2514523148954e0d34527001864a52745235539341146c3720e08d45142c00619b866a4b145034b5a565139c182665444305f8441138dac60619ab5137cb1a2dc83a62ef44435539bb909ec2863818d361be879e95d40d709e80d50cfc4420cf443b11084390a2c4420a244c711089ad00fc44200f415b11081590cdc336035441310480d5007c01e035428f110828d130c44226a43f711083f512fc5ae03544bb11089cd12dc44222644b31108d5912bc44224944a311089d1127c44217d449b1108965125c442497449311093e1121c442852448311096e504ec44204e447f1108525091c246035447b110a13511cc4424cd446f1108d89119c44240543631108361118c442a294457110a14110dc442a0d432f110832d10bc44230f442b1109561109c666035441b110a671103c4429af440711090250f7c4429744383110a5dd0dec44241c4377110a3350dcc44291a436b110a3090d4c4426a9434b110a1650d1c4428474333110a1050b1c4423b542c3110a0dd0a6cc5603542830cc80d509fc442851427312580d5092c486035423312680d5082c47a03541ff1108345079c44215a4137110842d030c44210d40ab31980d500ec02a006c03a006986e00e82b20aa894e00694ce09a809a2ac81e635480aa04d898a0308c423848dde408987a25da40a61740c32538226846964661e40ab0ac94ce09a8d5208c82aa02a809a35a82a607f8e1231080c2089a70107fcdee08d80220a640c30ac94ce09a8d5208ca26a09282aa2618d6a47482a6296894e02a809a3108dfa219985e28d8d8235a89960828726035828200880c29d1a3fe07f999a63e8eae3ac8f6e3e3887623d420b051a5560309c0e08287f682642331388302)) (q (ReplayFast.packedGroup 6 0x95480b7354803502ac00603380b660587123fc406f0af806e0cc83460788016042800661480064e48a2a2ab80268cc894e295809a0018cae03380e6089980e37b90de03a975e0a680aa35485320868252391885e07b8a22634992a09780f9089caae09d871295496c61789cdd039c54243c40b71888ce60c9406f02680e611b84b20ce806e0af83320d181e200988ae295830215098e26ba9ade04380b637b82863d18251039c33200582be0d181e2089839a03e80e66614347001841d089c02638f80d7295809a22e8036357836d005c2be00597ee295809a009822603a80d638542270098d5e3598a260db40170af83320058cae0d182260c5809a3858b5a0d94227295809a0f7840e3668226a1b440f02683de3598d5e0c5836e4a096890f7cd6635783162fd8bd611e836d0d1c09a0af8cae0d18be22fd8bd6009836608d8d5e0868e120db8c2a0f791b50d1c2be2898a5602680263758dca3658d66086836e08d8e1230a8c1e0d14017026a13a212800e01c80163848b0e37a8dee10f401732b809a7a8884a005836635780728cc88a684e8a260db81de1198c2a0d1c4b632f83450d9ca5602680ea385823612580d50ccc2be32b802601e42bf1038e26001819f32b83323388cd633984160af836661fa0ba50f80ce0678e6e38ca242224844271743673898cae10582be103800602683323108e1237b981e3778ce232d91d661c43331038e26001833210b987d0ccc4161038cae38980060af833214e9a4e253841a0d99871110ce2632b84160af81c2103442f105840e32b8e2600182be0cc853a8c3830269382a6106809a82e943e41580ce34e8d4e66799b266b87122488dfa60782865a343672ac800623588fa3e28fb24f9a4ad0ccc00632b81c628c842e153a0ba61f833261c88d68dc8366354827603a8dee607442f07180060c99871106c40e0018e2631d976d105ce2610380068a495be14b9871103ce2e38994d10d9c1c62628ab28af96163a48d528f28dde03a43639308d76959a45d0d0c04e425a5850c7c3160c789e90ccd87e25891d107ecd5207ea4310c8cd5222c43132ac8d322de81be3e28df50c2c06e0dd42df34f82de0c842f30b08e110b7c02235d4297614895a615428b3678c7909ce57602042637b99f3e724834281041eb7089c0211a9b55072c1ca07a40534cc9bf297f9bf6014999aa25828a6e0405397f93320149b72049c3ce8d78e5a2b7a5f1014dbf604980522008b1a4cc830a2dc808e13f82720d985fe6e0845a30584f21059be26f983320989bcd049e5fe4cc9bea6e081260a2c45a6f842733b98fe23b68f62220901a31184dd098c582161a0bd020c08295f425f0fc8dd5089d44e3754167435800643440430278041058c3ce15c413f20a853e62041272d98271048c4a6641844a63c40c7059939a00192bd02dc3ea37540930a2990501dc6960c4400b0078126002809233f8cf60a58076098841901dc00a0248cfe00780b6048807603181aa049829604f837e33d849e0998cfa32b87b617f8e3641f90063cb8ace1a3887284f827e10380620b791f9024c0b601d809103bc062106409303b816206a80c60078122049825e04f800a0c5809234b8bd2313852608b85aa0c44093002809203b816206a80c60078226097837e32b81261ed8d0e260826684f8b6e0bc833f6ed844a6e342f32c882f1089c2266e742f30bc8bb903bc16206a80c6007825e0df800a32b81261ed9bae705809203b8d0e260826684f9c062c88ffa0bcd00a3f78e3503bc01e03b8d2d099db961429c0d097c29604942270979bc5058c00a1718125002c12604880b6007a56611982960898b6609991560fa968a285827e002800e0bea33205888d9099c01e0498122119803a026a56603181aa1fa82660cf9bad089c1260c58122007849608d846602680c602d81aa0898b660bc433f04f833e17684cd0cfc26663c813e0dc84aa86186da0b142f300787e204f80ea124837283b803a12a82673339b9e333825f1129c15089c1260c58122007849608d8296119809a03180b606a803a0be80ea2d987ea12483ce0faa0ee1bb8636089955e32f9c1d089d55e70941f770084a26ec412704880c602d81aa00781261f987e20d884b638781537009b8a1149b55049c1aa02d80c601d91b5048cb422d680c602d81aa0078076316834600e8cbe04884b5031c0b60be8c2a0318126295831e16b8bce086412730a850200740c7095801e0bc8c2a02d82fe0078c422d48dfa959833e110842e04980c64b1940a53d95025398152256931e033825d031cd5200780c657a95de574857e2358ab284688fa0598f9e5a38ea60998549031c26a07d93c262498ae033895e03141f709a8d52026801e08993ce62681f61b38a3a03381661c98639101c60e6b38e1e6b0428b63c845e63a40b700780b630a828a9598b5288b8406007428b02d801e1268e061cb8289126c0b698687fa1fba6421b585bd02dc0b6007873a02681aa126801d) (ReplayFast.packedGroup 6 0x3c8042018997e0f4868a9978a6208040f302680ba0369f3e01580627e480ae724810203c9ee60f4a65e0f5887222aa04280c8b229688ffe84c813a46140f30269c927e49f3e30680ae0158b76a1198da3b983823f8a0427fd8602031a04d036c09a01580da0929c11036c09a015806202e9f920e0a0422db80da0f49ff67b980f2724813281386023ff86e60fe835e8079fca1b5832d04cc056018842903cc09a01584da3b98fe2180842a81340db02680ba7e4847e01583825b040bb026805602e9f3a70440bb02680ae0159f3e02e83e60fa83ce7fd9a8a8109ee6464808e13e80da9668ee23b98e5e3f880f280c8b222208bc201282b6756837281340f32d9805502ec09a02e8055036c09a015823270440af026805602b837e02ec05e70440af0269f920df80ae6a29ff60f18392810a5be7b940af02681327e440a30158062731809e03c8a62228a875017c00a0798231015c09a7a9805601780ae0df80a26a2809e02e83aa2c3800a04680da05a40bb026837e459928e81040a302683be0eb838a02840af02680ba02b9ee601583aa07a97ee04d41eb02681af93c9a8902bc09a02e9f9201589ea048919680784ea01780ae0028cce25f926d04dc09a02e83aa7e4805e7a983966a8813502ec09a77f809a01580de02e40db25f8571028df92810a0e27b9405f02680560289a8a7fd8047026809e7a98f7e1778026756805e06b80460108b0d028c09a0159ea60289f9203681ea8389ee67fd8b7607b8b3e2cea0328138f7e1778dda75641ef0268bde181927107ac09a80e8c6e8108cb22c98929036c09a704809a80e80a27e481fe07b8056046a0e27b9808e7a9838a013a4f680c887e7fd81ea0368e561b9850e807836a3df41ef0269ea6015a0e27b9838a0139f3e2c3810607b84fa9668ee23978c1a02380da257897245441ff02680a27e48c6e0028d1e49a40a3026918d015c09a72480567e480a205e9a8907bdff607ac09a08a834a75641370268b4a0c1a042279a031028c09a06a805692c89e9015c09a06a9c927a981366a2805a078820a7cfa1023bc8eca39081ea80e81ee7b980a2998a04222a9ff62c9a0320ee805681b41ef026922296741eb02681e272481aa0829f3e8408ef63f9850630681366a28906255a04207a8cae32283da2dd9ee507accca00e41e35fb81a904dc09a06a9c927a997ee026820a7cfa1023bc8eca2d2a04204d8306075e032279817e80e4137026813506ac09a70441370ed9ff504cc3c27fd41230269dfd047c006287410f026811d035c09a38540c321ca201010c05a041804100fd4c253489b22a04037026828a8c880d5004c01203d801230a85ba14040135fb85ba004802b0029269004c09a22b8a5600291b611385224a084b2004802a37b80ea09e8036867830100dc02a026844e37b91b612c801203a827a00285ba13087ae102402b026800a16e801a00591b64a088ae043802a1d081f61e982d246f402b02691b612c801216e84c2168800a00680160038122113803e295802636780360a281d6422848286181f619082d60a4400b002802a06a801e0fd809a1f781362c3402b030813200a801e09f800e002819b02682f104cc02a00780c28d784560668131075c8ba086413300a801e009809a0028e1604c836229588b9066c09a159800a11340c300797ee03041330268595030c01e026800a03d8b0d00ac09a075800a026a32200797ee03082fe0be8ae22b7801e02683aa2c386321f8835200a81ea04c820e066815a1598caa139840619c81e23c240c32b7801e0308b6a5fba30e007809a0ea863200aa39615981fd030e30e2b88ade007809a06a8b0e18c8352066825600a815a10c80c20b9802e123860e02681e209c402b0268b0e00aa16a32f8cd671041e32958b9906fcd1669341b77029c361169b91069c1a66a5a052220a059069c1a66a4888681541a721f81b5052df928108cc6812414705182764d9414751693f104fd50a0019885042d87200194f5039c95a0c440e34cf877a4dd40c70268486113402335c8d6200881dd02dc4e238a82d901bca6622e40170cc82be005806e02d81be073a292295809a0018cae56d80c6150872604297ee0519bae5f28576367825e86740c7001985a00980e235980c63ad8e7204282a2035965d031c0068a495b609aa33a5d940b701ba29200582be8cc833203180e6042a2920018aae28a80b637b80ea35489ba2f195ae5a7975d02dca2a2ab8026026813e3a68fc202d89b904fcaae8a4800604fa5f6564413f2ab826a0a740e300980e1039c2be0cca332005806e8a4800661480c7253800603193ae1e09759031c00602a95b61e0976502acab23a8a0d6206814901bc0160af8332001834601b80aa031938e3a8826e0c982761c98c42437937502ac00601b8ab20af83320d180168cc894e0268cae02a8dee38480ea3108d52039985a033813e1dd40e728c81a502ac06e00182be0cc83460788026005809a02a985a6028a32))) (q (q (ReplayFast.packedGroup 6 0x3a412304888c202f413f00294ae0019811045ca9a028410b134800a042819e474410b00294d204295be05082a9042c00a04582f64e8a25a00294d2042976e02f932e02a813e693897e05c81af05581ba3a34117002a30e04f811605c8abe04280be278897e0064117042800a534a30e04f8aae5db85ee474a39602f811621541730029502001987d042c00a042414300298722ac897e260987e02f80e60509885058e25a02f414f37b80a1050cb7a2068f8a9c940d3034808902fc4d200294be02f985a005985e050854e0028a2e355a83a95487261699809050c00a52f801616e985d02fc00a290899605095aa080922602f82160a981620538d6a006a72e06b98520718da690f885683985161478b8e4db8d21053c2a641540bf002814256aa29200282025ef878636492264e3814e1f3a72e614854e07182960a98162055885605c8c863ae81ae14580be3d286622f4a429053c00a489807a006414300281ce053985a9c88141073c00a053985a0ac86a5053c00a0ac94be005985e081985207181ce34c4143080814e52f826a0aca33a3ad8fae00682aa081894e614814207142030029759071c00a15a41772ec89728304143321a4ad022c00a050820a002814200181c6596820205d965208880fa3d2808a59586ba59787ce5998d3a1b29999071c00a050800605d820e5948202089822a9cb965659780ab07180a908ac00a0508006083820208880fa3d28bfe15c876a6974227002814225f8209083c00a1514203002814200192fe2968202598965605d96522aea29225f9522596874a0b885a659041770028142001820205d420b0058bfd080c00a005814105de25a598414300284d250641230508122221817602641ff04e843a02141f708d80e9026c09a4854033026803107bc09a12d41eb0268265078c09a0c741770268175024c09a02441b702681b5075c09a0d841af026859906ac09a12c41a302681f5065c09a0654187026836d060c09a0cd417f026914505ec09a1324153026815105ac09a46f416302685c9052c09a1134143026844504ec09a0ea4137026a7b104cc09a9dd40830268081048c09a78e4107026a569040c09a8c840f302691b5036c09a64040bb0269c0d02bc09a70140a30268e11025c09a6a3408f0268b0d021c09a27a406302686f9017c09a6a0405b0269a2d015c09a1bf404f02699c5012c03a00482bd006c2be0064047026999d010c86e844401f0269b75000c09a010801e7e4800281280466a2817a7249c1224b9325011c09a010801e7e4800281281aa016804624b897672497ee38084120f883d27fda0427b987d233b84f5011c09a01080460079f9226188b68108cee00e404702681aa01680420079f92000a04a32b8d02260a0425fba4f2380841272483d27b99ff61f484f5010c09a0079f9280e9c120609c9206181ad007c00a0269c1202681220109a8a5fb809a0079ee67fd839e023800281291767cf82327a98046810804a72480de80784f2181835a3b68ec60c19ebe1778f7e80c9d5a2708a75012c09a45281d5011c09a0e98b4a3b086e62b48fee49f9c91010c09a048801e000a04a0108cae341809a012a0427fd8dbe011404b0f9805d011c09a8109ff67b9805a000a04a45d9f3e7a98b2609880de0dd804a807404302681220079ee649a809a000a04a45d9f3e08c804280e809a7a99ff60138046807404f02680de15c9c920fca0422c98cea487404b0269ff6011c04a0119c91012c09a7a99ff60e186060259ebe1778f7e1a487c6756404302682327a9800281291767cf8042724804a0139fd2330a0324889149013c09a22d88aa810838e80c404b0269ea60df8ad27fd8ec27af85de0c19d5a80c88aa1aa4043027892e933401f026800a078801e7049dfe026820a7cf800281283a26a28d0a058a7ee81091a60df809a000a04a0109c920219ea62c9804a0c082220138341012c09a7fd8dbe000a04a0109c920bd804a013c872220a0321b0a2dd012c09a0219ea62d28ed23f88ece3978ec20138b267fd804a2f09d5a2b5830e0689a75010c09a2e48e4e3278b0d007c09a078800a000a04a0e89a8a2e4a03a05f9c921baa0e20ab83568109ff60a292ed000c0ba0269f92000804280e8056060855a704837672440030269c12026804280e805608c9f9200081827244003026805608c9f920929f3e1358c1a010a03a33480ae31b80626a280a28108d262db801e0f49ff67b980021088f063ff8fe6155a09e19b895e2b3401f0078bfd028c05601083ee0284063026805608c8061010c09a0109a8a02e80637e49c1205e9c920418b8a0154043002809a01580ba7e480ae31b80da7cf844e13580f204180427b98b7604083ee810814a7fd8cc280c8b2201880023c18ffe155866e2ee4063026805602e80da11380f20188375040c09a0109ee603c809e02e9f920369f3e306844e015806231b9142459887222aa042052a0322c8830a050404302680560c580ba036844e) (ReplayFast.packedGroup 6 0x5fb886e145852a39c9c72022818e0928c0900cc016001803a00f803201081ce089802a364878689680be28e80520819a4e253825e4c58e7a3a1905e39c8e2213b8329014c00600f80aa0894043005803a00180420858d921e1802a3218e2241b8fae004404300c801600e81ae0584033005803a00f80060688042077802a090816100acdde007c00a1094013896808d003c0ae00e400b5fb803200280ee007400b5fb802a002809204e400b004800a12280a20b0800e06a401300a97ee06a807e124814a2d6800a9598dea03a8012930400b00a800a01480a20358dea37b843a03181fd014c00a00cc02a03d8149002c00a007c02a5fb8091002c01e1c68726896803e00483f602f820a057800a16d8a8100ad7ee00a81e600c83e60fa806a026805206da25a0168095014c09a00a81e600c83e600783ea345805210d8dbe0048109026c02a131809a34580a1026c06a07980320f983ea2d9809500cc02a01a803213197ee0288d1602640335fb8031026d90e0a3406b02680be257896a25c806a00f8112089409b253a239025dc2e66a9c3223080b5023c80602f405f25d80bd013d3ea001809d012d47200181ed007d7ee012801e01380f6023404f025805e3458d12026401f0178462033801e011805e02e83a601340cf049805d025d7ee01781e60df8096033809603d40cf02383ce013c04e00a40af04a80060944097025802a017409701781be896a735017d7ee05a805e052811a066405f05a805e11c80f1017cb5a025805e9598c222d980ea1248012075405f011817a34381ea260805d025c47205a405b06fa735013c04e022835610097ee01680ba896805f02fa13e22080ad016d7ee011404f32b8d123468d06000803e033805a025805e3048512013932601140cf3448d1a693808a0d583ea2fc80d602fa3de5fb819621f80ad026c8c202680bd02dc88202f409303c80920a3408703381c501cc1d200193fd01ac96a015d4f2001820d010d2b600181c500fc03e82e80bd00fc872056805600f8042021808e5fb8105015c15a25f9a4e00f8042023897e015a3c601c885a084406303480bd015e71602f803e0108086023897e8cc81162ae8f1e028810a27f8a5a37b893e24e806a5fb80de34184be06980b6022823e2ed818a09599e100fc03e0c5804225f80d61098b62096403f0188056010897e0c2803e07983e67ea897e0108056018830a00f81e60f9a33202fa13e0268d1e00f847606d805210d896a1f28dbe088403f349837a052400b002803d006c00a006411f002811d012c00a01241470028145005c00a00540b700280b5099c00a0af41670028165098c00a157425f002856d03fc00a03f421f002821d095c00a0ec42530028ee9091c00a435423f002908908ec00a1a9423300282e908bc00a48d41e700281e508ac00a15c42270029865088c00a61c421700297c1083c00a61b420b00294c5081c00a61d4203002987907bc00a5d841df0029395074c00a56c41cf00297c5071c00a4e441a3002935d067c00a528417f002980d05cc00a521415f00294c1054c00a4ab413700287a904cc00a5cf4123002975d043c00a5d940fb0029465038c00a4fc409f0029579020c00a559407700287ad018c97e0108aba27f811624f405725fa332896805601888de01d83ee0fa8b8a0d340772d38c062df8b86251406325fa32e24f405725f80562ae8a5a2b18d063248c8e2d3804200289360c5830205782ca08ea5962e28149015c15a015a25a2d3897e8cc804205283ea3018116942405725f80422388d29010c00a25f804233d8ac614d80620b49a4e1ea9c7a4db8dee2ae847227f893a2a7805604d406325f804233da0ba14d8b422ae89fe296a34e018809e03ea34a2f483ee043822e02040630108cf625f8aba27f893a2a78a9a27e807605c806101dc97e0108aba27e8cf627f893a2a690c682e9a4e34480764db97ee05e4077002a7364db817e5fb833e03c81a21ee81d20b18075010c00a25f81527ea80be693a736026804233f85369608ac603781a62aea3320aa89fe29682ca24e8a9a018908a1ac818a03880aa60387164db40430028152067813225f8d2e7ea9a4e9cd8aba27e89fe071812205c81ce1ea87ae01085929a141cf048897e2b1813205482d287b834d010c00a25f8d2e2b182aa37c897e0b482ce010834d048c97e0549faa693a73634b8aba27f81224db40430159602010412312b8121067c31a0c5819d071cc9230781dd04cc97e34b8c9230781527ea9a4e9cd80be06981c62aea33227f8a5a0738132077c24607784ae2d68121073c00a25f81527ea80be693908a1ac818a03880aa48b823d071c97e34b8ac62ae89fe28181c607382ee24f41cf2678b122b98c9224d82ca08d8aa502ac96a02a41c70028205015c00a015806216487ad067c3ca0ff8089054d2a24db92fa0548cfe03c809205c415325f8f1e14d8d2e96080de07b8e1e05441730a3936d041c356380403300c8105050cd6a)) (q (ReplayFast.packedGroup 5 0x4007001800101ac17600040672468001015d69e000403b96a800100dce26000401b0998001004c1023578032006400302c8066000803a02c807e0078056004806600f80620b88035015c06602c803e01882b2010a87a8c3806a008805619f407f00e806602c803e01881ba19f40573e98bc61ad8d52015400f32b800d01eccae08a403b0588039015c05600e404f1a4814500dc0360138039012c6920124077053803501ccdee00d406b01a8039000c002098405300081f1012c00202940430008f5900fc002082402f0008171008c0022a0401f0008151005c00203e401300080e1001c002154853203e4003001806201480122ac8072290803e0588042013801e2ae8036377894e09d871290880023a48e9a00580da3d0a3ca23980220708e95005c0722908162934812e00b8075004c072290801600e803e2b082f6004800601280e6020407701c8a4293681da030a63d01cc0520048006058804e00d827601ca40a04340730018061019c03e00e404b0048049018c122004815d00dc4d20678012518800604c400b0028035016c7ce01e405701080d5013c00a16940470028299010c00a4db40332f580bd00acbe202f402307780064ae401b0028185004c016010801a004803a00f8072001822e08980321a48136087802a002a25a109936e02f8dea035816605b80228f782062069c95010c032004803a00f801a01c800608781de3e1823a08140330048052002803e169813d006c01a00f8051006c01a005a25a00e401b00180128a4801a0058201006c00609780be077822602a82063538d3a011811e1c985a5004c04e00680320228012896815614a804100cc00a013802a00c803a169a25a4db84260d5818212f80d60788de608d82822f482de35d8d3a9aa8d2205291ee32940370098035013c01200a815600c803a32e808a14aa1f2010c95a01880be064a2c619f403317b80130048016015401300a800600c800a169a25a004a29205f80be3ed8086163895e39d91ba0428cba022403303f826a2a8816100ac032296a1b60108902014816e019804e03f805a00a898209080bd019c0420148066321802a1bc406b26080bd019c042014826a05580060858ab22358c8600a891e8b4405b01d815601380fe1e1824d014c01600e4043005803a0588006005803a00f822625a803221c80420bd82324c9a30e08180668fb4043001801600e803e073878600a816e091807201d826a9ea86f26b0a6fa3ad84d6) (ReplayFast.packedGroup 3 0x3de806a02240233ab801700a8bc689c8002004800e0078042001803e0bd804e0878a5a0098de20068aba016805e008a0d61ad85ce17c86ad001c0668f0400300a8072003801e009801629680062b0801a2ae807603a81428a480420118d5200880560868bc601b86b601e805e000400f00a8026006805a0088aaa003802e00c807207e80e900cc026006805a008800e00b8d920128b2a90681b1003c02a295800a367808a0328672072904239f800e2f18322371401300d801100ac4d2018401322b8109000c00200e805205b9c81003c01200a803207d4003003800101ec07a))))) (q (ReplayFast.packedGroup 1 0x4d2003801e0008a5a00482f6010821e013800600f80228e282ba00b89de27b801a2ae8016002805e) (ReplayFast.packedGroup 0 0x0)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z677:=zu 13 0 [12,9,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z762:=zu 14 1 [12,10,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1116:=zl 21 0 [20,23,17,29,5] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1270:=zu 24 0 [26,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1665:=zu 31 1 [29,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2170:=zu 41 0 [43,33,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2644:=zu 51 0 [49,35,19] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2967:=zl 57 0 [56,59,61,49,41] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3191:=zu 61 1 [60,57,29] (by decide)
  have Z3193:=zu 61 1 [60,53,29] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3213:=zu 62 0 [63,60,54] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3290:=zl 63 0 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3455:=zb 13 3 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3527:=zb 21 0 (by decide)
  have Z3531:=zb 21 3 (by decide)
  have Z3533:=zb 21 4 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3550:=zb 23 4 (by decide)
  have Z3566:=zb 25 2 (by decide)
  have Z3570:=zb 25 5 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3582:=zb 27 1 (by decide)
  have Z3583:=zb 27 2 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3595:=zb 28 4 (by decide)
  have Z3598:=zb 29 0 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3615:=zb 31 1 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3617:=zb 31 3 (by decide)
  have Z3619:=zb 31 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3649:=zb 34 4 (by decide)
  have Z3651:=zb 34 5 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3660:=zb 35 5 (by decide)
  have Z3671:=zb 37 0 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3674:=zb 37 2 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3677:=zb 37 4 (by decide)
  have Z3679:=zb 37 5 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3682:=zb 38 1 (by decide)
  have Z3683:=zb 38 2 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3686:=zb 38 4 (by decide)
  have Z3688:=zb 38 5 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
  have Z3712:=zb 41 3 (by decide)
  have Z3715:=zb 41 5 (by decide)
  have Z3716:=zb 42 0 (by decide)
  have Z3719:=zb 42 2 (by decide)
  have Z3721:=zb 42 3 (by decide)
  have Z3724:=zb 42 5 (by decide)
  have Z3733:=zb 44 0 (by decide)
  have Z3735:=zb 44 1 (by decide)
  have Z3741:=zb 44 5 (by decide)
  have Z3756:=m.conC 4 (by decide)
  have Z3763:=m.conC 10 (by decide)
  have Z3765:=zb 48 0 (by decide)
  have Z3773:=zb 48 4 (by decide)
  have Z3774:=zb 48 5 (by decide)
  have Z3793:=zb 51 0 (by decide)
  intro h6 h8 h16 h26 h63 h64 h72 h78 h87 h90 h92 h102 h112 h126 h127
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u112 (R u109 (zu 45 1 [44,47,61] (by decide)) 109) 112) 126)
  have u47 := (R u63 (R u45 (R u43 (zu 46 0 [44,42,62] (by decide)) 43) 45) 63)
  have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
  have u48 := (R u112 (m.sepC 47 (by decide)) 112)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s29537 := ⟨⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 51 1 (by decide)),(R (zp false [27,30,51] [] 0 0 (by decide)) u92 92),bk1.1.1.2.1.2.1⟩,⟨(R Z1039 u92 92),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [26,41,59] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2677,(R (zp false [5,29,30] [] 0 0 (by decide)) u6 6),Z2677,Z2677⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1163,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),Z1163,Z1163⟩,⟨Z1996,(R (zp false [5,29] [40] 0 0 (by decide)) u6 6),Z1996,Z1996⟩,⟨Z2872,(zp false [9,20,53] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [28,31] [32] 0 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1362,(zp true [19,21,28] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk107.2.1.1.1.1,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u126 Z3193 126),(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (zp true [11,19,37] [] 0 0 (by decide)) u102 102),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1519,(zp true [21,35,59] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk113.1.2.1.1.1,(R (zp false [5,9,54] [] 0 0 (by decide)) u6 6),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3533,(zp false [20,23,51] [] 0 0 (by decide)),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 59 1 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z1095,(R (zp true [13,21,31] [] 0 0 (by decide)) u78 78),Z1095,Z1095⟩,⟨(R Z1780 u102 102),(zp true [28,38,59] [] 0 0 (by decide)),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2734,(R (zp false [5,53,54] [] 0 0 (by decide)) u6 6),Z2734,Z2734⟩⟩,⟨⟨Z300,(zp true [14,21] [32] 0 1 (by decide)),Z300,Z300⟩,⟨(R u8 Z1217 8),(zp true [14,21,31] [] 0 0 (by decide)),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z2046 u111 111),(zp false [17,20] [40] 1 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [9,27,51] [] 0 0 (by decide)) u92 92),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R Z591 u16 16),(zp true [31,41] [32] 0 1 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1410 u92 92),(zp true [19,28,31] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u112 bk107.2.1.2.1.2.2 112),(zp false [3,20,24] [] 0 0 (by decide)),(R u112 bk107.2.1.2.1.2.2 112),(R u112 bk107.2.1.2.1.2.2 112)⟩,⟨Z3322,(zp false [17,20,57] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨(R Z931 u90 90),(R (zp true [11,22,35] [] 0 0 (by decide)) u87 87),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1573,(R (zp true [22,28,35] [] 0 0 (by decide)) u87 87),Z1573,Z1573⟩,⟨bk113.1.2.2.1.1,(R (zp false [5,17,20] [] 0 0 (by decide)) u6 6),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3613,(zp false [20,29,54] [] 0 0 (by decide)),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z87,(zb 63 3 (by decide)),Z87,Z87⟩,⟨Z1126,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1126,Z1126⟩,⟨Z1853,(zp true [31,41,55] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨(R u63 Z2804 63),(zp false [6,23,54] [] 0 0 (by decide)),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u8 Z363 8),(zp true [19,31] [32] 0 1 (by decide)),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u26 Z1257 26),(R (zp true [14,26,37] [] 0 0 (by decide)) u102 102),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨(R u112 Z2092 112),(R (zp false [3,5,6] [] 0 0 (by decide)) u6 6),(R u112 Z2092 112),(R u112 Z2092 112)⟩,⟨(R u63 bk43.2.2.2.2.1.2 63),(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),(R u63 bk43.2.2.2.2.1.2 63),(R u63 bk43.2.2.2.2.1.2 63)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [38,55] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1431,(zp true [19,41,59] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,29,39] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3434,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),Z3434,Z3434⟩⟩,⟨⟨Z990,(zp true [11,28,41] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1589,(R (zp true [22,35,59] [] 0 0 (by decide)) u87 87),Z1589,Z1589⟩,⟨bk113.2.1.2.2.1,(R (R (zp false [5,20,27] [] 0 0 (by decide)) u6 6) u92 92),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3656,(R (zp false [23,27,54] [] 0 0 (by decide)) u92 92),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),(zp true [11,31] [32] 0 1 (by decide)),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1146,(R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u102 102),Z1146,Z1146⟩,⟨Z1886,(zp true [38,41,59] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨Z2846,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),Z2846,Z2846⟩⟩,⟨⟨(R u26 Z471 26),(R (zp true [22,55] [32] 0 1 (by decide)) u87 87),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1314 26),(R (zp true [14,35,37] [] 0 0 (by decide)) u102 102),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2201,(R (zp false [3,6,27] [] 0 0 (by decide)) u92 92),Z2201,Z2201⟩,⟨Z3076,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),Z3076,Z3076⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R (zp true [11,13,55] [] 0 0 (by decide)) u78 78),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1495,(zp true [21,28,35] [] 0 0 (by decide)),Z1495,Z1495⟩,⟨(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),(R (zp false [5,6,30] [] 0 0 (by decide)) u6 6),(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128)⟩,⟨Z3488,(zp false [17,54,57] [] 0 0 (by decide)),Z3488,Z3488⟩⟩,⟨⟨Z1006,(R (zp true [11,37,59] [] 0 0 (by decide)) u102 102),Z1006,Z1006⟩,⟨(R u64 Z1632 64),(R (zp true [26,31,37] [] 0 0 (by decide)) u102 102),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨Z2652,(R (zp false [5,23,53] [] 0 0 (by decide)) u6 6),Z2652,Z2652⟩,⟨Z3710,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 51 5 (by decide)),(R (zp false [27,53,54] [] 0 0 (by decide)) u92 92),bk65.1.1.1.2.2.1⟩,⟨Z1044,(R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u87 87),Z1044,Z1044⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [28,31,38] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [5,29,53] [] 0 0 (by decide)) u6 6),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1167,(zp true [14,19,21] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨(R Z2018 u47 47),(R (zp false [5,51] [40] 1 0 (by decide)) u6 6),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2879,(zp false [9,23,29] [] 0 0 (by decide)),Z2879,Z2879⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [28,38] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1382,(zp true [19,21,38] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨bk107.1.2.2.1.1,(zp false [3,17,20] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R (R u126 (R Z3208 u110 110) 126) u128 128),(zp false [17,18,23] [] 0 0 (by decide)),(R (R u126 (R Z3208 u110 110) 126) u128 128),(R (R u126 (R Z3208 u110 110) 126) u128 128)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [11,21,22] [] 0 0 (by decide)) u87 87),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u26 Z1525 26),(R (zp true [21,37,59] [] 0 0 (by decide)) u102 102),(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨bk113.1.2.1.1.2.1,(R (R (zp false [5,15,20] [] 0 0 (by decide)) u6 6) u16 16),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3566,(zp false [20,24,29] [] 0 0 (by decide)),Z3566,Z3566⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(m.conC 0 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z1100,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z1100,Z1100⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [31,35,37] [] 0 0 (by decide)) u102 102),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2764,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),Z2764,Z2764⟩⟩,⟨⟨(R u8 Z309 8),(zp true [14,31] [32] 0 1 (by decide)),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u8 Z1221 8),(zp true [14,21,41] [] 0 0 (by decide)),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2050,(zp false [17,30] [40] 1 0 (by decide)),Z2050,Z2050⟩,⟨Z2946,(zp false [9,29,30] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z613,(zp true [31,59] [32] 0 1 (by decide)),Z613,Z613⟩,⟨(R u26 Z1417 26),(zp true [19,31,35] [] 0 0 (by decide)),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u112 bk107.2.1.2.2.2.1 112),(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),(R u112 bk107.2.1.2.2.2.1 112),(R u112 bk107.2.1.2.2.2.1 112)⟩,⟨Z3339,(zp false [17,23,30] [] 0 0 (by decide)),Z3339,Z3339⟩⟩,⟨⟨Z936,(R (zp true [11,22,55] [] 0 0 (by decide)) u87 87),Z936,Z936⟩,⟨Z1577,(R (zp true [22,28,55] [] 0 0 (by decide)) u87 87),Z1577,Z1577⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [5,17,29] [] 0 0 (by decide)) u6 6),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3617,(zp false [20,53,57] [] 0 0 (by decide)),Z3617,Z3617⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨Z1131,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Z1131,Z1131⟩,⟨Z1862,(R (zp true [35,37,59] [] 0 0 (by decide)) u102 102),Z1862,Z1862⟩,⟨Z2819,(zp false [6,29,53] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),(zp true [21,31] [32] 0 0 (by decide)),(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1293,(zp true [14,28,31] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp false [3,5,20] [] 0 0 (by decide)) u6 6),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨(R u63 bk43.2.2.2.2.2.1 63),(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),(R u63 bk43.2.2.2.2.2.1 63),(R u63 bk43.2.2.2.2.2.1 63)⟩⟩,⟨⟨(R Z665 u78 78),(zp true [55,59] [32] 0 1 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1466,(R (R (zp true [21,22,37] [] 0 0 (by decide)) u87 87) u102 102),Z1466,Z1466⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,30,33] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3451,(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),Z3451,Z3451⟩⟩,⟨⟨Z994,(R (zp true [11,31,37] [] 0 0 (by decide)) u102 102),Z994,Z994⟩,⟨Z1599,(R (R (zp true [22,37,59] [] 0 0 (by decide)) u87 87) u102 102),Z1599,Z1599⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [5,20,39] [] 0 0 (by decide)) u6 6),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3674,(zp false [23,29,53] [] 0 0 (by decide)),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(zp true [11,41] [16] 1 0 (by decide)),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1151,(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),Z1151,Z1151⟩,⟨Z1890,(zp false [3,9] [40] 1 0 (by decide)),Z1890,Z1890⟩,⟨Z2850,(zp false [9,17,23] [] 0 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨Z489,(zp true [26,35] [16] 1 0 (by decide)),Z489,Z489⟩,⟨(R u26 Z1318 26),(zp true [14,35,59] [] 0 0 (by decide)),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R Z2206 u110 110),(R (zp false [3,9,27] [] 0 0 (by decide)) u92 92),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R Z3102 u92 92),(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z758,(R (zp true [11,14,22] [] 0 0 (by decide)) u87 87),Z758,Z758⟩,⟨Z1501,(zp true [21,28,55] [] 0 0 (by decide)),Z1501,Z1501⟩,⟨bk49.1.1.2.1.2.1,(R (R (zp false [5,9,15] [] 0 0 (by decide)) u6 6) u16 16),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3496,(zp false [18,23,51] [] 0 0 (by decide)),Z3496,Z3496⟩⟩,⟨⟨Z1018,(zp true [11,41,55] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨(R u64 Z1643 64),(zp true [26,31,59] [] 0 0 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨Z2661,(R (zp false [5,24,29] [] 0 0 (by decide)) u6 6),Z2661,Z2661⟩,⟨Z3719,(zp false [24,29,57] [] 0 0 (by decide)),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 53 3 (by decide)),(zp false [29,30,54] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z1065,(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u102 102),Z1065,Z1065⟩,⟨Z1744,(R (zp true [28,35,37] [] 0 0 (by decide)) u102 102),Z1744,Z1744⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [5,30,53] [] 0 0 (by decide)) u6 6),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1205,(zp true [14,19,31] [] 0 0 (by decide)),Z1205,Z1205⟩,⟨Z2025,(zp false [9,17] [40] 1 0 (by decide)),Z2025,Z2025⟩,⟨(R Z2888 u128 128),(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z565,(zp true [28,59] [32] 0 1 (by decide)),Z565,Z565⟩,⟨Z1397,(R (zp true [19,22,26] [] 0 0 (by decide)) u87 87),Z1397,Z1397⟩,⟨(R (R u107 Z2241 107) u111 111),(zp false [3,18,20] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u63 (R Z3237 u47 47) 63),(zp false [17,20,23] [] 0 0 (by decide)),(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [11,21,35] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1533,(zp true [21,41,55] [] 0 0 (by decide)),Z1533,Z1533⟩,⟨bk49.1.2.1.2.2.1,(R (R (zp false [5,15,30] [] 0 0 (by decide)) u6 6) u16 16),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3575,(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(m.conC 6 (by decide)),(zp false [30,53,57] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z1108,(R (R (zp true [13,22,28] [] 0 0 (by decide)) u78 78) u87 87),Z1108,Z1108⟩,⟨bk107.1.1.2.2.2.2,(zp true [31,35,59] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u126 Z2775 126),(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(zp true [14,41] [16] 1 0 (by decide)),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1242,(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),Z1242,Z1242⟩,⟨(R u8 Z2059 8),(zp false [20,29] [40] 1 0 (by decide)),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R u126 Z2978 126),(zp false [9,30,53] [] 0 0 (by decide)),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z617 u92 92),(zp true [35,55] [32] 0 1 (by decide)),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1423,(zp true [19,31,55] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk107.2.1.1.2.2.1,(zp false [3,23,51] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3359,(zp false [17,23,54] [] 0 0 (by decide)),Z3359,Z3359⟩⟩,⟨⟨Z959,(zp true [11,26,35] [] 0 0 (by decide)),Z959,Z959⟩,⟨(R u63 Z1581 63),(R (zp true [22,31,38] [] 0 0 (by decide)) u87 87),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [5,17,51] [] 0 0 (by decide)) u6 6),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3633,(zp false [23,24,53] [] 0 0 (by decide)),Z3633,Z3633⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [11,21] [32] 0 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1137,(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),Z1137,Z1137⟩,⟨Z1873,(zp true [35,41,59] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨(R (R Z2837 u87 87) u127 127),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨Z406,(zp true [21,41] [16] 1 0 (by decide)),Z406,Z406⟩,⟨(R Z1305 u90 90),(zp true [14,28,55] [] 0 0 (by decide)),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [3,5,30] [] 0 0 (by decide)) u6 6),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk107.2.2.1.2.2.2,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R Z694 u16 16),(R (R (zp true [11,13,22] [] 0 0 (by decide)) u78 78) u87 87),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1477,(R (zp true [21,22,59] [] 0 0 (by decide)) u87 87),Z1477,Z1477⟩,⟨bk109.2.1.2.1.1,(zp false [3,39,51] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3456,(zp false [17,29,51] [] 0 0 (by decide)),Z3456,Z3456⟩⟩,⟨⟨Z998,(zp true [11,31,59] [] 0 0 (by decide)),Z998,Z998⟩,⟨(R (R Z1620 u87 87) u127 127),(R (zp true [22,41,59] [] 0 0 (by decide)) u87 87),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨Z2628,(R (zp false [5,20,57] [] 0 0 (by decide)) u6 6),Z2628,Z2628⟩,⟨Z3680,(zp false [23,30,57] [] 0 0 (by decide)),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z183,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z183,Z183⟩,⟨Z1155,(R (zp true [13,35,55] [] 0 0 (by decide)) u78 78),Z1155,Z1155⟩,⟨(R Z1939 u102 102),(R (zp false [5,9] [40] 1 0 (by decide)) u6 6),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u64 Z2854 64),(zp false [9,17,30] [] 0 0 (by decide)),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(zp true [26,38] [32] 0 1 (by decide)),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u26 Z1322 26),(zp true [14,38,41] [] 0 0 (by decide)),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨bk43.1.2.2.1.2.1,(zp false [3,9,51] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R u63 bk45.2.2.2.2.1.2 63),(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),(R u63 bk45.2.2.2.2.1.2 63),(R u63 bk45.2.2.2.2.1.2 63)⟩⟩,⟨⟨(R Z773 u111 111),(zp true [11,14,41] [] 0 0 (by decide)),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1507,(zp true [21,31,38] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [5,9,24] [] 0 0 (by decide)) u6 6),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3505,(zp false [18,29,51] [] 0 0 (by decide)),Z3505,Z3505⟩⟩,⟨⟨Z1025,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z1025,Z1025⟩,⟨Z1659,(zp true [26,35,55] [] 0 0 (by decide)),Z1659,Z1659⟩,⟨Z2668,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u6 6) u92 92),Z2668,Z2668⟩,⟨Z3735,(zp false [24,30,57] [] 0 0 (by decide)),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 55 3 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨(R Z1090 u87 87),(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1771,(R (zp true [28,37,38] [] 0 0 (by decide)) u102 102),Z1771,Z1771⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [5,39,51] [] 0 0 (by decide)) u6 6),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (zp true [13,59] [16] 1 0 (by decide)) u78 78),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u8 Z1211 8),(zp true [14,19,59] [] 0 0 (by decide)),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2035,(zp false [9,30] [40] 1 0 (by decide)),Z2035,Z2035⟩,⟨(R Z2892 u128 128),(zp false [9,24,54] [] 0 0 (by decide)),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [31,37] [32] 0 1 (by decide)) u102 102),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1404,(R (zp true [19,22,41] [] 0 0 (by decide)) u87 87),Z1404,Z1404⟩,⟨bk43.2.1.2.1.1,(zp false [3,18,30] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R u64 Z3282 64),(zp false [17,20,30] [] 0 0 (by decide)),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨Z921,(zp true [11,21,55] [] 0 0 (by decide)),Z921,Z921⟩,⟨(R u126 Z1554 126),(R (zp true [22,26,35] [] 0 0 (by decide)) u87 87),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨bk49.1.2.2.1.2.1,(R (R (zp false [5,15,53] [] 0 0 (by decide)) u6 6) u16 16),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3589,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 62 4 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R Z1119 u6 6),(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u87 87),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1837,(R (zp true [31,37,59] [] 0 0 (by decide)) u102 102),Z1837,Z1837⟩,⟨(R u63 Z2795 63),(zp false [6,20,30] [] 0 0 (by decide)),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(zp true [14,59] [32] 0 1 (by decide)),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u8 Z2068 8),(zp false [23,29] [40] 1 0 (by decide)),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u126 Z2989 126),(zp false [9,54,57] [] 0 0 (by decide)),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨bk45.1.1.1.1.2.2,(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨(R u26 Z1427 26),(R (zp true [19,37,41] [] 0 0 (by decide)) u102 102),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨bk45.2.1.1.1.1,(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3395,(zp false [17,24,30] [] 0 0 (by decide)),Z3395,Z3395⟩⟩,⟨⟨(R Z984 u87 87),(zp true [11,26,59] [] 0 0 (by decide)),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u63 Z1585 63),(R (R (zp true [22,35,37] [] 0 0 (by decide)) u87 87) u102 102),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨bk49.2.1.1.2.2.2,(R (R (zp false [5,18,27] [] 0 0 (by decide)) u6 6) u92 92),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3651,(R (zp false [23,27,30] [] 0 0 (by decide)) u92 92),Z3651,Z3651⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [11,28] [32] 0 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1141,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z1141,Z1141⟩,⟨Z1880,(R (zp true [37,41,55] [] 0 0 (by decide)) u102 102),Z1880,Z1880⟩,⟨Z2841,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),Z2841,Z2841⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [22,31] [32] 0 1 (by decide)) u87 87),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u26 Z1310 26),(zp true [14,31,38] [] 0 0 (by decide)),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2176,(R (zp false [3,5,54] [] 0 0 (by decide)) u6 6),Z2176,Z2176⟩,⟨(R u64 Z3063 64),(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z724,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z724,Z724⟩,⟨Z1490,(R (zp true [21,26,37] [] 0 0 (by decide)) u102 102),Z1490,Z1490⟩,⟨bk45.2.1.2.1.1,(R (zp false [5,6,17] [] 0 0 (by decide)) u6 6),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3463,(zp false [17,30,53] [] 0 0 (by decide)),Z3463,Z3463⟩⟩,⟨⟨Z1002,(zp true [11,35,55] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨(R (R Z1624 u87 87) u127 127),(zp true [26,28,41] [] 0 0 (by decide)),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨Z2647,(R (zp false [5,23,30] [] 0 0 (by decide)) u6 6),Z2647,Z2647⟩,⟨Z3686,(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R (zp true [13,22] [32] 0 1 (by decide)) u78 78) u87 87),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1159,(R (R (zp true [13,37,55] [] 0 0 (by decide)) u78 78) u102 102),Z1159,Z1159⟩,⟨(R Z1965 u6 6),(R (zp false [5,23] [40] 1 0 (by decide)) u6 6),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2863,(R (zp false [9,18,27] [] 0 0 (by decide)) u92 92),Z2863,Z2863⟩⟩,⟨⟨bk43.1.1.1.2.1.1,(zp true [26,55] [32] 0 0 (by decide)),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨(R u26 Z1326 26),(zp true [14,41,59] [] 0 0 (by decide)),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk109.2.2.1.2.2.1,(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u92 92),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z809,(R (zp true [11,19,22] [] 0 0 (by decide)) u87 87),Z809,Z809⟩,⟨Z1514,(R (zp true [21,35,37] [] 0 0 (by decide)) u102 102),Z1514,Z1514⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [5,9,33] [] 0 0 (by decide)) u6 6),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3521,(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),Z3521,Z3521⟩⟩,⟨⟨Z1034,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z1034,Z1034⟩,⟨(R Z1675 u128 128),(R (zp true [26,37,59] [] 0 0 (by decide)) u102 102),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨Z2673,(R (R (zp false [5,27,51] [] 0 0 (by decide)) u6 6) u92 92),Z2673,Z2673⟩,⟨Z3765,(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 51 2 (by decide)),(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),(R u1 Z18 1)⟩,⟨(R Z1040 u92 92),(R (zp true [13,14,55] [] 0 0 (by decide)) u78 78),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [26,55,59] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨Z2678,(R (zp false [5,29,33] [] 0 0 (by decide)) u6 6),Z2678,Z2678⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1164,(R (zp true [13,41,55] [] 0 0 (by decide)) u78 78),Z1164,Z1164⟩,⟨Z2006,(R (zp false [5,29] [40] 1 0 (by decide)) u6 6),Z2006,Z2006⟩,⟨Z2873,(zp false [9,20,57] [] 0 0 (by decide)),Z2873,Z2873⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [28,35] [16] 1 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1365,(zp true [19,21,31] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u126 Z3202 126),(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,19,41] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u26 Z1520 26),(R (zp true [21,37,38] [] 0 0 (by decide)) u102 102),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [5,9,57] [] 0 0 (by decide)) u6 6),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3545,(zp false [20,23,53] [] 0 0 (by decide)),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z35,(zb 59 2 (by decide)),(zp false [29,51,54] [] 0 0 (by decide)),Z35⟩,⟨Z1096,(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),Z1096,Z1096⟩,⟨Z1781,(zp true [28,41,55] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨Z2750,(R (zp false [5,53,57] [] 0 0 (by decide)) u6 6),Z2750,Z2750⟩⟩,⟨⟨(R u8 Z304 8),(R (zp true [14,22] [32] 0 1 (by decide)) u87 87),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R u8 Z1218 8),(zp true [14,21,35] [] 0 0 (by decide)),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z2047 u111 111),(zp false [17,23] [40] 1 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z592,(zp true [31,55] [16] 1 0 (by decide)),Z592,Z592⟩,⟨(R Z1411 u92 92),(zp true [19,28,35] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3325,(zp false [17,23,24] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨Z932,(R (R (zp true [11,22,37] [] 0 0 (by decide)) u87 87) u102 102),Z932,Z932⟩,⟨Z1574,(R (R (zp true [22,28,37] [] 0 0 (by decide)) u87 87) u102 102),Z1574,Z1574⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [5,17,23] [] 0 0 (by decide)) u6 6),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3614,(zp false [20,30,53] [] 0 0 (by decide)),Z3614,Z3614⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [31] [16,32] 0 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1127,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Z1127,Z1127⟩,⟨Z1856,(zp true [31,41,59] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨(R u63 Z2807 63),(zp false [6,24,57] [] 0 0 (by decide)),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u8 Z372 8),(zp true [19,35] [32] 0 1 (by decide)),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u26 Z1258 26),(zp true [14,26,41] [] 0 0 (by decide)),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R (R Z2098 u72 72) u102 102),(R (zp false [3,5,9] [] 0 0 (by decide)) u6 6),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨bk43.2.2.2.1.2.1,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [38,59] [32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1432,(zp true [19,55,59] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk45.1.2.1.2.1,(zp false [3,29,51] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3436,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),Z3436,Z3436⟩⟩,⟨⟨Z991,(zp true [11,28,55] [] 0 0 (by decide)),Z991,Z991⟩,⟨(R u63 Z1590 63),(R (R (zp true [22,37,38] [] 0 0 (by decide)) u87 87) u102 102),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [5,20,29] [] 0 0 (by decide)) u6 6),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3660,(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),(zp true [11,35] [32] 0 1 (by decide)),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1147,(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),Z1147,Z1147⟩,⟨Z1887,(zp true [38,55,59] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨Z2847,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z2847,Z2847⟩⟩,⟨⟨Z472,(R (zp true [22,59] [32] 0 1 (by decide)) u87 87),Z472,Z472⟩,⟨(R u26 Z1315 26),(zp true [14,35,38] [] 0 0 (by decide)),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R Z2202 u110 110),(zp false [3,6,29] [] 0 0 (by decide)),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R Z3099 u128 128),(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u92 92),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z750 u47 47),(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1497,(R (zp true [21,28,37] [] 0 0 (by decide)) u102 102),Z1497,Z1497⟩,⟨(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),(R (zp false [5,6,39] [] 0 0 (by decide)) u6 6),(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128)⟩,⟨Z3489,(zp false [18,20,29] [] 0 0 (by decide)),Z3489,Z3489⟩⟩,⟨⟨Z1007,(zp true [11,38,41] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1636,(zp true [26,31,38] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨Z2653,(R (zp false [5,23,54] [] 0 0 (by decide)) u6 6),Z2653,Z2653⟩,⟨Z3712,(zp false [24,29,30] [] 0 0 (by decide)),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 53 0 (by decide)),(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),bk65.1.1.1.1.1⟩,⟨Z1045,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Z1045,Z1045⟩,⟨Z1731,(zp true [28,31,41] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [5,29,54] [] 0 0 (by decide)) u6 6),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (R (zp true [13,37] [16] 1 0 (by decide)) u78 78) u102 102),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1201,(R (zp true [14,19,22] [] 0 0 (by decide)) u87 87),Z1201,Z1201⟩,⟨(R Z2020 u47 47),(R (zp false [5,53] [40] 0 0 (by decide)) u6 6),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2882,(zp false [9,23,30] [] 0 0 (by decide)),Z2882,Z2882⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [28,41] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1383,(zp true [19,21,41] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,17,23] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [11,21,26] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1527,(zp true [21,38,41] [] 0 0 (by decide)),Z1527,Z1527⟩,⟨(R u113 Z2521 113),(R (R (zp false [5,15,23] [] 0 0 (by decide)) u6 6) u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3570,(zp false [20,24,30] [] 0 0 (by decide)),Z3570,Z3570⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(m.conC 1 (by decide)),(zp false [30,33,51] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z1102,(R (zp true [13,21,55] [] 0 0 (by decide)) u78 78),Z1102,Z1102⟩,⟨Z1807,(zp true [31,35,38] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨(R u126 Z2769 126),(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u8 Z310 8),(zp true [14,35] [32] 0 1 (by decide)),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1223,(zp true [14,21,55] [] 0 0 (by decide)),Z1223,Z1223⟩,⟨Z2052,(zp false [17,54] [40] 1 0 (by decide)),Z2052,Z2052⟩,⟨(R u26 Z2962 26),(zp false [9,29,51] [] 0 0 (by decide)),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R Z614 u92 92),(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1419,(R (zp true [19,31,37] [] 0 0 (by decide)) u102 102),Z1419,Z1419⟩,⟨(R u112 bk107.2.1.2.2.2.2 112),(zp false [3,23,29] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.2.2 112),(R u112 bk107.2.1.2.2.2.2 112)⟩,⟨Z3351,(zp false [17,23,39] [] 0 0 (by decide)),Z3351,Z3351⟩⟩,⟨⟨Z941,(R (zp true [11,22,59] [] 0 0 (by decide)) u87 87),Z941,Z941⟩,⟨Z1578,(R (zp true [22,28,59] [] 0 0 (by decide)) u87 87),Z1578,Z1578⟩,⟨bk113.1.2.2.2.1,(R (zp false [5,17,30] [] 0 0 (by decide)) u6 6),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3619,(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [11,14] [32] 0 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1132,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1132,Z1132⟩,⟨Z1863,(zp true [35,38,41] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨(R Z2834 u127 127),(zp false [6,30,33] [] 0 0 (by decide)),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),(zp true [21,31] [32] 0 1 (by decide)),(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨(R Z1301 u90 90),(zp true [14,28,35] [] 0 0 (by decide)),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [3,5,23] [] 0 0 (by decide)) u6 6),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z677,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z677,Z677⟩,⟨Z1467,(R (zp true [21,22,38] [] 0 0 (by decide)) u87 87),Z1467,Z1467⟩,⟨bk109.1.2.2.1.1,(zp false [3,30,39] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3452,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z3452,Z3452⟩⟩,⟨⟨Z995,(zp true [11,31,38] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1601,(R (zp true [22,38,41] [] 0 0 (by decide)) u87 87),Z1601,Z1601⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [5,20,51] [] 0 0 (by decide)) u6 6),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3675,(zp false [23,29,54] [] 0 0 (by decide)),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z161,(zp true [11,41] [32] 0 1 (by decide)),Z161,Z161⟩,⟨Z1152,(R (R (zp true [13,35,37] [] 0 0 (by decide)) u78 78) u102 102),Z1152,Z1152⟩,⟨bk45.1.1.2.2.1,(R (zp false [3,27] [40] 0 0 (by decide)) u92 92),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u64 Z2851 64),(zp false [9,17,24] [] 0 0 (by decide)),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z500,(zp true [26,35] [32] 0 1 (by decide)),Z500,Z500⟩,⟨(R u26 Z1319 26),(R (zp true [14,37,41] [] 0 0 (by decide)) u102 102),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨bk43.1.2.2.2.1.2,(zp false [3,9,29] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z762,(zp true [11,14,26] [] 0 0 (by decide)),Z762,Z762⟩,⟨Z1503,(zp true [21,28,59] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk49.1.1.2.1.1,(R (zp false [5,9,17] [] 0 0 (by decide)) u6 6),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩,⟨Z3498,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z3498,Z3498⟩⟩,⟨⟨Z1019,(zp true [11,41,59] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨(R Z1646 u16 16),(R (zp true [26,35,37] [] 0 0 (by decide)) u102 102),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨Z2662,(R (zp false [5,24,30] [] 0 0 (by decide)) u6 6),Z2662,Z2662⟩,⟨Z3721,(zp false [24,30,33] [] 0 0 (by decide)),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(m.conC 3 (by decide)),(zp false [29,30,57] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z1076,(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),Z1076,Z1076⟩,⟨Z1749,(zp true [28,35,41] [] 0 0 (by decide)),Z1749,Z1749⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [5,30,54] [] 0 0 (by decide)) u6 6),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1206,(zp true [14,19,35] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨Z2026,(zp false [9,20] [40] 1 0 (by decide)),Z2026,Z2026⟩,⟨Z2889,(zp false [9,24,29] [] 0 0 (by decide)),Z2889,Z2889⟩⟩,⟨⟨Z568,(zp true [31,35] [16] 1 0 (by decide)),Z568,Z568⟩,⟨Z1398,(R (zp true [19,22,28] [] 0 0 (by decide)) u87 87),Z1398,Z1398⟩,⟨Z2242,(zp false [3,18,23] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨(R u64 (R u63 Z3269 63) 64),(zp false [17,20,24] [] 0 0 (by decide)),(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩,⟨⟨Z883,(R (zp true [11,21,37] [] 0 0 (by decide)) u102 102),Z883,Z883⟩,⟨(R u26 Z1536 26),(zp true [21,41,59] [] 0 0 (by decide)),(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨bk49.1.2.1.2.1,(R (R (zp false [5,15,33] [] 0 0 (by decide)) u6 6) u16 16),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3578,(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),Z3578,Z3578⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 62 1 (by decide)),(zp false [51,53,57] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z1110,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u87 87),Z1110,Z1110⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [31,37,38] [] 0 0 (by decide)) u102 102),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u126 Z2778 126),(zp false [6,18,29] [] 0 0 (by decide)),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R Z348 u72 72),(zp true [14,41] [32] 0 1 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1245,(R (zp true [14,22,31] [] 0 0 (by decide)) u87 87),Z1245,Z1245⟩,⟨Z2061,(zp false [20,57] [40] 1 0 (by decide)),Z2061,Z2061⟩,⟨(R u126 Z2983 126),(zp false [9,30,57] [] 0 0 (by decide)),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z618,(zp true [35,59] [32] 0 1 (by decide)),Z618,Z618⟩,⟨(R u26 Z1424 26),(zp true [19,31,59] [] 0 0 (by decide)),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨bk107.2.2.1.1.1,(zp false [3,24,29] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3392,(zp false [17,23,57] [] 0 0 (by decide)),Z3392,Z3392⟩⟩,⟨⟨Z960,(R (zp true [11,26,37] [] 0 0 (by decide)) u102 102),Z960,Z960⟩,⟨(R u63 Z1582 63),(R (zp true [22,31,41] [] 0 0 (by decide)) u87 87),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨bk113.1.2.1.2.1,(R (zp false [5,17,53] [] 0 0 (by decide)) u6 6),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3639,(zp false [23,24,54] [] 0 0 (by decide)),Z3639,Z3639⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (zp true [11,22] [32] 0 1 (by decide)) u87 87),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1138,(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),Z1138,Z1138⟩,⟨Z1875,(zp true [35,55,59] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨(R (R Z2838 u87 87) u127 127),(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [21,41] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1306,(zp true [14,28,59] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2155,(R (zp false [3,5,33] [] 0 0 (by decide)) u6 6),Z2155,Z2155⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R (R Z695 u6 6) u16 16),(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),(R (R Z695 u6 6) u16 16),(R (R Z695 u6 6) u16 16)⟩,⟨Z1487,(zp true [21,26,28] [] 0 0 (by decide)),Z1487,Z1487⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(zp false [3,39,53] [] 0 0 (by decide)),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨Z3458,(zp false [17,29,53] [] 0 0 (by decide)),Z3458,Z3458⟩⟩,⟨⟨Z999,(R (zp true [11,35,37] [] 0 0 (by decide)) u102 102),Z999,Z999⟩,⟨(R Z1621 u127 127),(R (zp true [22,55,59] [] 0 0 (by decide)) u87 87),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨Z2644,(R (zp false [5,23,24] [] 0 0 (by decide)) u6 6),Z2644,Z2644⟩,⟨Z3682,(zp false [23,51,57] [] 0 0 (by decide)),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z187,(R (zp true [13,19] [16] 1 0 (by decide)) u78 78),Z187,Z187⟩,⟨Z1156,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z1156,Z1156⟩,⟨Z1949,(R (R (zp false [5,15] [40] 0 0 (by decide)) u6 6) u16 16),Z1949,Z1949⟩,⟨(R u64 Z2855 64),(zp false [9,17,53] [] 0 0 (by decide)),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(zp true [26,41] [32] 0 1 (by decide)),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u26 Z1323 26),(zp true [14,38,55] [] 0 0 (by decide)),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨bk43.1.2.2.1.1,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨(R Z774 u111 111),(zp true [11,14,55] [] 0 0 (by decide)),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1509,(zp true [21,31,41] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk113.1.1.1.2.2.2,(R (R (zp false [5,9,27] [] 0 0 (by decide)) u6 6) u92 92),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3506,(zp false [18,29,53] [] 0 0 (by decide)),Z3506,Z3506⟩⟩,⟨⟨Z1027,(R (R (zp true [13,14,22] [] 0 0 (by decide)) u78 78) u87 87),Z1027,Z1027⟩,⟨Z1665,(R (zp true [26,37,38] [] 0 0 (by decide)) u102 102),Z1665,Z1665⟩,⟨Z2669,(R (R (zp false [5,27,30] [] 0 0 (by decide)) u6 6) u92 92),Z2669,Z2669⟩,⟨Z3741,(zp false [24,51,57] [] 0 0 (by decide)),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(m.conC 9 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨(R Z1091 u87 87),(R (R (zp true [13,21,22] [] 0 0 (by decide)) u78 78) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1772,(R (zp true [28,37,41] [] 0 0 (by decide)) u102 102),Z1772,Z1772⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [5,39,53] [] 0 0 (by decide)) u6 6),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1212,(R (zp true [14,21,22] [] 0 0 (by decide)) u87 87),Z1212,Z1212⟩,⟨Z2038,(R (zp false [15,17] [40] 0 0 (by decide)) u16 16),Z2038,Z2038⟩,⟨Z2893,(zp false [9,24,57] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R Z588 u16 16),(zp true [31,38] [16] 1 0 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1407 u92 92),(R (zp true [19,22,59] [] 0 0 (by decide)) u87 87),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,18,39] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R u64 (R (R Z3290 u48 48) u62 62) 64),(zp false [17,20,39] [] 0 0 (by decide)),(R u64 (R (R Z3290 u48 48) u62 62) 64),(R u64 (R (R Z3290 u48 48) u62 62) 64)⟩⟩,⟨⟨Z922,(zp true [11,21,59] [] 0 0 (by decide)),Z922,Z922⟩,⟨(R u126 Z1560 126),(R (zp true [22,26,41] [] 0 0 (by decide)) u87 87),(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨bk49.1.2.2.2.2.2,(R (R (zp false [5,15,54] [] 0 0 (by decide)) u6 6) u16 16),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3591,(zp false [20,29,39] [] 0 0 (by decide)),Z3591,Z3591⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 62 5 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1122,(R (R (zp true [13,22,41] [] 0 0 (by decide)) u78 78) u87 87),Z1122,Z1122⟩,⟨Z1841,(zp true [31,38,41] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨(R u63 Z2796 63),(R (zp false [6,23,27] [] 0 0 (by decide)) u92 92),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z352 u87 87),(zp true [19,21] [16] 1 0 (by decide)),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1253 u72 72),(zp true [14,26,28] [] 0 0 (by decide)),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u112 Z2080 112),(zp false [23,30] [40] 1 0 (by decide)),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨(R Z2996 u90 90),(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [37,55] [32] 0 1 (by decide)) u102 102),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R u26 Z1428 26),(R (zp true [19,37,59] [] 0 0 (by decide)) u102 102),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3399,(zp false [17,24,53] [] 0 0 (by decide)),Z3399,Z3399⟩⟩,⟨⟨(R Z985 u87 87),(zp true [11,28,31] [] 0 0 (by decide)),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1586,(R (zp true [22,35,38] [] 0 0 (by decide)) u87 87),Z1586,Z1586⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [5,18,29] [] 0 0 (by decide)) u6 6),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3652,(R (zp false [23,27,39] [] 0 0 (by decide)) u92 92),Z3652,Z3652⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [11,31] [16] 0 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1142,(R (zp true [13,28,55] [] 0 0 (by decide)) u78 78),Z1142,Z1142⟩,⟨Z1882,(R (zp true [37,41,59] [] 0 0 (by decide)) u102 102),Z1882,Z1882⟩,⟨(R u64 Z2842 64),(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [22,35] [32] 0 1 (by decide)) u87 87),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u26 Z1311 26),(zp true [14,31,41] [] 0 0 (by decide)),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2177,(R (zp false [3,5,57] [] 0 0 (by decide)) u6 6),Z2177,Z2177⟩,⟨(R u64 Z3065 64),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (R (zp true [11,13,37] [] 0 0 (by decide)) u78 78) u102 102),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1491,(zp true [21,26,38] [] 0 0 (by decide)),Z1491,Z1491⟩,⟨(R u112 Z2479 112),(R (zp false [5,6,23] [] 0 0 (by decide)) u6 6),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3464,(zp false [17,30,57] [] 0 0 (by decide)),Z3464,Z3464⟩⟩,⟨⟨Z1003,(zp true [11,35,59] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1625,(zp true [26,28,55] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨Z2648,(R (zp false [5,23,33] [] 0 0 (by decide)) u6 6),Z2648,Z2648⟩,⟨Z3688,(R (zp false [24,27,51] [] 0 0 (by decide)) u92 92),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z191,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),Z191,Z191⟩,⟨Z1160,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u102 102),Z1160,Z1160⟩,⟨(R Z1966 u6 6),(R (zp false [5,24] [40] 1 0 (by decide)) u6 6),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2867,(zp false [9,20,23] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [26,55] [32] 0 1 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u26 Z1327 26),(zp true [14,55,59] [] 0 0 (by decide)),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R (R u43 Z2225 43) u47 47),(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨bk109.2.2.1.2.1,(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R u112 Z810 112),(zp true [11,19,26] [] 0 0 (by decide)),(R u112 Z810 112),(R u112 Z810 112)⟩,⟨Z1515,(zp true [21,35,38] [] 0 0 (by decide)),Z1515,Z1515⟩,⟨bk113.1.1.2.2.1,(R (zp false [5,9,39] [] 0 0 (by decide)) u6 6),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3525,(zp false [20,23,29] [] 0 0 (by decide)),Z3525,Z3525⟩⟩,⟨⟨(R Z1036 u92 92),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R (R Z1676 u92 92) u128 128),(zp true [26,38,41] [] 0 0 (by decide)),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨Z2674,(R (R (zp false [5,27,53] [] 0 0 (by decide)) u6 6) u92 92),Z2674,Z2674⟩,⟨Z3773,(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 51 3 (by decide)),(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),bk65.1.1.1.1.2.1⟩,⟨(R Z1041 u92 92),(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [28,31,35] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2679,(R (zp false [5,29,39] [] 0 0 (by decide)) u6 6),Z2679,Z2679⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1165,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1165,Z1165⟩,⟨Z2012,(R (zp false [5,33] [40] 0 0 (by decide)) u6 6),Z2012,Z2012⟩,⟨Z2876,(zp false [9,23,24] [] 0 0 (by decide)),Z2876,Z2876⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [28,35] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1371,(zp true [19,21,35] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R (R u126 (R Z3205 u110 110) 126) u128 128),(R (zp false [15,33,54] [] 0 0 (by decide)) u16 16),(R (R u126 (R Z3205 u110 110) 126) u128 128),(R (R u126 (R Z3205 u110 110) 126) u128 128)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,19,55] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1522,(R (zp true [21,37,41] [] 0 0 (by decide)) u102 102),Z1522,Z1522⟩,⟨bk113.1.1.2.2.2.1,(R (R (zp false [5,15,17] [] 0 0 (by decide)) u6 6) u16 16),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3546,(zp false [20,23,57] [] 0 0 (by decide)),Z3546,Z3546⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(m.conC 8 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨Z1097,(R (R (zp true [13,21,37] [] 0 0 (by decide)) u78 78) u102 102),Z1097,Z1097⟩,⟨(R Z1782 u102 102),(zp true [28,41,59] [] 0 0 (by decide)),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R Z2756 u62 62),(R (zp false [5,54,57] [] 0 0 (by decide)) u6 6),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u8 Z307 8),(zp true [14,28] [32] 0 1 (by decide)),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1219,(R (zp true [14,21,37] [] 0 0 (by decide)) u102 102),Z1219,Z1219⟩,⟨(R Z2048 u111 111),(zp false [17,24] [40] 1 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [9,27,54] [] 0 0 (by decide)) u92 92),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z602,(zp true [31,55] [32] 0 1 (by decide)),Z602,Z602⟩,⟨(R u26 Z1414 26),(zp true [19,28,41] [] 0 0 (by decide)),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨bk107.2.1.2.2.1.1,(zp false [3,20,30] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3327,(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),Z3327,Z3327⟩⟩,⟨⟨(R Z933 u90 90),(R (zp true [11,22,38] [] 0 0 (by decide)) u87 87),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1575,(R (zp true [22,28,38] [] 0 0 (by decide)) u87 87),Z1575,Z1575⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [5,17,24] [] 0 0 (by decide)) u6 6),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3615,(zp false [20,30,57] [] 0 0 (by decide)),Z3615,Z3615⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.2,(zp true [59] [16,32] 0 1 (by decide)),bk1.2.1.1.2.2.2,bk1.2.1.1.2.2.2⟩,⟨Z1128,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1128,Z1128⟩,⟨Z1858,(zp true [31,55,59] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨Z2810,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),Z2810,Z2810⟩⟩,⟨⟨(R (R u8 (R Z374 u6 6) 8) u16 16),(zp true [21,31] [16] 0 0 (by decide)),(R (R u8 (R Z374 u6 6) 8) u16 16),(R (R u8 (R Z374 u6 6) 8) u16 16)⟩,⟨Z1270,(zp true [14,26,55] [] 0 0 (by decide)),Z1270,Z1270⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (zp false [3,5,15] [] 0 0 (by decide)) u6 6) u16 16),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u63 bk43.2.2.2.1.1 63),(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),(R u63 bk43.2.2.2.1.1 63),(R u63 bk43.2.2.2.1.1 63)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [41,55] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1433,(R (zp true [21,22,26] [] 0 0 (by decide)) u87 87),Z1433,Z1433⟩,⟨bk45.2.1.1.2.2.2,(zp false [3,29,53] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3437,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z3437,Z3437⟩⟩,⟨⟨Z992,(zp true [11,28,59] [] 0 0 (by decide)),Z992,Z992⟩,⟨(R u63 Z1591 63),(R (R (zp true [22,37,41] [] 0 0 (by decide)) u87 87) u102 102),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨bk113.2.1.2.1.1,(R (zp false [5,20,30] [] 0 0 (by decide)) u6 6),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3671,(zp false [23,29,39] [] 0 0 (by decide)),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1149,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z1149,Z1149⟩,⟨Z1888,(zp true [41,55,59] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R u64 Z2848 64),(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u26 Z475 26),(zp true [26,31] [16] 1 0 (by decide)),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1316 26),(zp true [14,35,41] [] 0 0 (by decide)),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R Z2203 u110 110),(zp false [3,6,30] [] 0 0 (by decide)),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z752,(zp true [11,14,19] [] 0 0 (by decide)),Z752,Z752⟩,⟨Z1498,(zp true [21,28,38] [] 0 0 (by decide)),Z1498,Z1498⟩,⟨(R (R u112 (R Z2486 u111 111) 112) u128 128),(R (zp false [5,6,53] [] 0 0 (by decide)) u6 6),(R (R u112 (R Z2486 u111 111) 112) u128 128),(R (R u112 (R Z2486 u111 111) 112) u128 128)⟩,⟨Z3491,(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),Z3491,Z3491⟩⟩,⟨⟨Z1008,(zp true [11,38,55] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨(R u64 Z1638 64),(zp true [26,31,41] [] 0 0 (by decide)),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨Z2654,(R (zp false [5,23,57] [] 0 0 (by decide)) u6 6),Z2654,Z2654⟩,⟨Z3715,(zp false [24,29,53] [] 0 0 (by decide)),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 53 1 (by decide)),(R (zp false [27,54,57] [] 0 0 (by decide)) u92 92),bk65.1.1.1.1.2.2⟩,⟨Z1063,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z1063,Z1063⟩,⟨Z1742,(zp true [28,31,55] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk49.2.2.1.2.1,(R (zp false [5,29,57] [] 0 0 (by decide)) u6 6),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [13,37] [32] 0 1 (by decide)) u78 78) u102 102),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1203,(zp true [14,19,26] [] 0 0 (by decide)),Z1203,Z1203⟩,⟨(R Z2021 u47 47),(R (zp false [5,53] [40] 1 0 (by decide)) u6 6),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2885,(zp false [9,23,53] [] 0 0 (by decide)),Z2885,Z2885⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [28,55] [16] 1 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1384,(zp true [19,21,55] [] 0 0 (by decide)),Z1384,Z1384⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,17,29] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u64 (R u63 Z3213 63) 64),(zp false [17,18,30] [] 0 0 (by decide)),(R u64 (R u63 Z3213 63) 64),(R u64 (R u63 Z3213 63) 64)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,21,28] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u26 Z1530 26),(zp true [21,38,55] [] 0 0 (by decide)),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨bk49.1.2.1.2.2.2,(R (R (R (zp false [5,15,27] [] 0 0 (by decide)) u6 6) u16 16) u92 92),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3572,(zp false [20,24,53] [] 0 0 (by decide)),Z3572,Z3572⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(m.conC 7 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),bk65.1.2.1.2.1.2⟩,⟨Z1104,(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),Z1104,Z1104⟩,⟨bk107.1.1.2.1.2.2,(zp true [31,35,41] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u126 Z2771 126),(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z320,(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),Z320,Z320⟩,⟨Z1238,(zp true [14,21,59] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨(R u8 Z2053 8),(zp false [17,57] [40] 1 0 (by decide)),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R Z2967 u62 62),(zp false [9,29,53] [] 0 0 (by decide)),(R Z2967 u62 62),(R Z2967 u62 62)⟩⟩,⟨⟨(R Z615 u92 92),(zp true [35,38] [32] 0 1 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1420,(zp true [19,31,38] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨(R u112 bk107.2.1.2.2.1.2 112),(zp false [3,23,30] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.1.2 112),(R u112 bk107.2.1.2.2.1.2 112)⟩,⟨Z3352,(zp false [17,23,51] [] 0 0 (by decide)),Z3352,Z3352⟩⟩,⟨⟨Z957,(zp true [11,26,28] [] 0 0 (by decide)),Z957,Z957⟩,⟨(R u63 Z1579 63),(R (zp true [22,31,35] [] 0 0 (by decide)) u87 87),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [5,17,33] [] 0 0 (by decide)) u6 6),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3620,(zp false [23,24,29] [] 0 0 (by decide)),Z3620,Z3620⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zp true [11,19] [32] 0 1 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1133,(R (zp true [13,26,55] [] 0 0 (by decide)) u78 78),Z1133,Z1133⟩,⟨Z1866,(zp true [35,38,59] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨(R (R Z2835 u87 87) u127 127),(zp false [6,30,39] [] 0 0 (by decide)),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (zp true [21,37] [16] 1 0 (by decide)) u102 102),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R Z1302 u90 90),(R (zp true [14,28,37] [] 0 0 (by decide)) u102 102),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp false [3,5,27] [] 0 0 (by decide)) u6 6) u92 92),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R (R Z692 u6 6) u16 16),(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),(R (R Z692 u6 6) u16 16),(R (R Z692 u6 6) u16 16)⟩,⟨Z1468,(R (zp true [21,22,41] [] 0 0 (by decide)) u87 87),Z1468,Z1468⟩,⟨bk109.1.2.1.2.1,(zp false [3,30,51] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3454,(zp false [17,29,30] [] 0 0 (by decide)),Z3454,Z3454⟩⟩,⟨⟨Z996,(zp true [11,31,41] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1604,(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),Z1604,Z1604⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [5,20,53] [] 0 0 (by decide)) u6 6),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3677,(zp false [23,30,51] [] 0 0 (by decide)),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z165,(zp true [11,55] [32] 0 1 (by decide)),Z165,Z165⟩,⟨Z1153,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Z1153,Z1153⟩,⟨bk109.1.1.2.2.2.2,(zp false [3,39] [40] 1 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2852,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z2852,Z2852⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (zp true [26,37] [16] 1 0 (by decide)) u102 102),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u26 Z1320 26),(R (zp true [14,37,55] [] 0 0 (by decide)) u102 102),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨bk43.2.1.1.1.1,(zp false [3,9,33] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R (R Z3104 u92 92) u128 128),(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z764,(zp true [11,14,28] [] 0 0 (by decide)),Z764,Z764⟩,⟨Z1504,(zp true [21,31,35] [] 0 0 (by decide)),Z1504,Z1504⟩,⟨(R u49 Z2505 49),(R (zp false [5,9,20] [] 0 0 (by decide)) u6 6),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3500,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),Z3500,Z3500⟩⟩,⟨⟨Z1021,(zp true [11,55,59] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨Z1653,(zp true [26,35,38] [] 0 0 (by decide)),Z1653,Z1653⟩,⟨Z2663,(R (zp false [5,24,53] [] 0 0 (by decide)) u6 6),Z2663,Z2663⟩,⟨Z3724,(zp false [24,30,51] [] 0 0 (by decide)),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 54 5 (by decide)),(zp false [29,33,39] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z1077,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z1077,Z1077⟩,⟨Z1754,(zp true [28,35,55] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.2.2.1.1.1,(R (zp false [5,30,57] [] 0 0 (by decide)) u6 6),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (zp true [13,55] [16] 1 0 (by decide)) u78 78),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u8 Z1207 8),(R (zp true [14,19,37] [] 0 0 (by decide)) u102 102),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2029,(zp false [9,23] [40] 1 0 (by decide)),Z2029,Z2029⟩,⟨(R Z2890 u128 128),(zp false [9,24,30] [] 0 0 (by decide)),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z579,(zp true [31,35] [32] 0 1 (by decide)),Z579,Z579⟩,⟨Z1400,(R (zp true [19,22,31] [] 0 0 (by decide)) u87 87),Z1400,Z1400⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R u64 (R u63 Z3271 63) 64),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),(R u64 (R u63 Z3271 63) 64),(R u64 (R u63 Z3271 63) 64)⟩⟩,⟨⟨(R u26 Z894 26),(zp true [11,21,38] [] 0 0 (by decide)),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R Z1543 u62 62),(zp true [21,55,59] [] 0 0 (by decide)),(R Z1543 u62 62),(R Z1543 u62 62)⟩,⟨bk49.1.2.2.2.1,(R (R (zp false [5,15,39] [] 0 0 (by decide)) u6 6) u16 16),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3582,(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),Z3582,Z3582⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 62 2 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1113,(R (R (zp true [13,22,35] [] 0 0 (by decide)) u78 78) u87 87),Z1113,Z1113⟩,⟨bk107.1.2.1.1.1,(R (zp true [31,37,41] [] 0 0 (by decide)) u102 102),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨(R Z2783 u102 102),(zp false [6,18,30] [] 0 0 (by decide)),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(zp true [14,55] [16] 1 0 (by decide)),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R Z1248 u72 72) u87 87),(R (zp true [14,22,41] [] 0 0 (by decide)) u87 87),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u8 Z2062 8),(zp false [23,24] [40] 1 0 (by decide)),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u126 Z2984 126),(zp false [9,51,57] [] 0 0 (by decide)),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R u26 Z1425 26),(zp true [19,35,41] [] 0 0 (by decide)),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨bk45.1.2.2.2.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨Z3393,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z3393,Z3393⟩⟩,⟨⟨Z971,(zp true [11,26,41] [] 0 0 (by decide)),Z971,Z971⟩,⟨Z1583,(R (zp true [22,31,55] [] 0 0 (by decide)) u87 87),Z1583,Z1583⟩,⟨Z2574,(R (zp false [5,17,54] [] 0 0 (by decide)) u6 6),Z2574,Z2574⟩,⟨Z3641,(zp false [23,24,57] [] 0 0 (by decide)),Z3641,Z3641⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zp true [11,26] [32] 0 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1139,(R (R (zp true [13,28,37] [] 0 0 (by decide)) u78 78) u102 102),Z1139,Z1139⟩,⟨Z1876,(R (zp true [37,38,41] [] 0 0 (by decide)) u102 102),Z1876,Z1876⟩,⟨(R (R Z2839 u87 87) u127 127),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [21,59] [32] 0 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u26 Z1308 26),(zp true [14,31,35] [] 0 0 (by decide)),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2170,(R (zp false [3,5,39] [] 0 0 (by decide)) u6 6),Z2170,Z2170⟩,⟨(R Z3047 u127 127),(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R Z696 u6 6),(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1488,(zp true [21,26,31] [] 0 0 (by decide)),Z1488,Z1488⟩,⟨bk45.2.1.2.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3460,(zp false [17,29,54] [] 0 0 (by decide)),Z3460,Z3460⟩⟩,⟨⟨Z1000,(zp true [11,35,38] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨(R (R Z1622 u87 87) u127 127),(zp true [26,28,35] [] 0 0 (by decide)),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨Z2645,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u6 6) u92 92),Z2645,Z2645⟩,⟨Z3683,(zp false [23,53,57] [] 0 0 (by decide)),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1157,(R (R (zp true [13,37,38] [] 0 0 (by decide)) u78 78) u102 102),Z1157,Z1157⟩,⟨Z1955,(R (zp false [5,17] [40] 1 0 (by decide)) u6 6),Z1955,Z1955⟩,⟨(R u64 Z2857 64),(zp false [9,17,54] [] 0 0 (by decide)),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(zp true [26,55] [16] 0 0 (by decide)),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u26 Z1324 26),(zp true [14,38,59] [] 0 0 (by decide)),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R u126 bk109.2.2.2.1.1 126),(R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u92 92),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨(R Z775 u111 111),(zp true [11,14,59] [] 0 0 (by decide)),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1510,(zp true [21,31,55] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [5,9,29] [] 0 0 (by decide)) u6 6),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3517,(zp false [18,29,54] [] 0 0 (by decide)),Z3517,Z3517⟩⟩,⟨⟨Z1028,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1028,Z1028⟩,⟨(R (R Z1673 u92 92) u128 128),(R (zp true [26,37,41] [] 0 0 (by decide)) u102 102),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨Z2671,(R (R (zp false [5,27,33] [] 0 0 (by decide)) u6 6) u92 92),Z2671,Z2671⟩,⟨Z3756,(zp false [24,53,54] [] 0 0 (by decide)),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zb 57 1 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨Z1093,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z1093,Z1093⟩,⟨(R Z1778 u102 102),(R (zp true [28,37,59] [] 0 0 (by decide)) u102 102),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [5,39,57] [] 0 0 (by decide)) u6 6),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(zp true [14,19] [32] 0 1 (by decide)),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u8 Z1213 8),(zp true [14,21,26] [] 0 0 (by decide)),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R Z2043 u111 111),(R (R (zp false [15,27] [40] 0 0 (by decide)) u16 16) u92 92),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨bk49.2.2.2.1.1,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z589,(zp true [31,38] [32] 0 1 (by decide)),Z589,Z589⟩,⟨(R Z1408 u92 92),(zp true [19,26,28] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3317,(zp false [17,20,51] [] 0 0 (by decide)),Z3317,Z3317⟩⟩,⟨⟨Z925,(R (zp true [11,22,28] [] 0 0 (by decide)) u87 87),Z925,Z925⟩,⟨(R (R Z1566 u78 78) u90 90),(R (zp true [22,26,55] [] 0 0 (by decide)) u87 87),(R (R Z1566 u78 78) u90 90),(R (R Z1566 u78 78) u90 90)⟩,⟨bk49.1.2.2.2.2.1,(R (R (zp false [5,15,57] [] 0 0 (by decide)) u6 6) u16 16),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3595,(zp false [20,29,51] [] 0 0 (by decide)),Z3595,Z3595⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 63 1 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1124,(R (R (zp true [13,22,55] [] 0 0 (by decide)) u78 78) u87 87),Z1124,Z1124⟩,⟨Z1849,(zp true [31,38,55] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨Z2797,(zp false [6,23,29] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨(R u8 Z359 8),(zp true [19,21] [32] 0 1 (by decide)),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1254,(zp true [14,26,31] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2081,(zp false [24,53] [40] 1 0 (by decide)),Z2081,Z2081⟩,⟨Z2999,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z2999,Z2999⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [37,59] [32] 0 1 (by decide)) u102 102),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u26 Z1429 26),(zp true [19,38,41] [] 0 0 (by decide)),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨bk45.1.2.2.1.1,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3432,(zp false [17,24,54] [] 0 0 (by decide)),Z3432,Z3432⟩⟩,⟨⟨(R Z988 u87 87),(zp true [11,28,35] [] 0 0 (by decide)),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u63 Z1587 63),(R (zp true [22,35,41] [] 0 0 (by decide)) u87 87),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨bk49.2.1.1.1.1,(R (zp false [5,20,23] [] 0 0 (by decide)) u6 6),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,⟨Z3653,(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),Z3653,Z3653⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [11,31] [16] 1 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1143,(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),Z1143,Z1143⟩,⟨Z1884,(R (zp true [37,55,59] [] 0 0 (by decide)) u102 102),Z1884,Z1884⟩,⟨Z2843,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),Z2843,Z2843⟩⟩,⟨⟨Z455,(R (zp true [22,38] [32] 0 1 (by decide)) u87 87),Z455,Z455⟩,⟨(R u26 Z1312 26),(zp true [14,31,55] [] 0 0 (by decide)),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2178,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z2178,Z2178⟩,⟨Z3067,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),Z3067,Z3067⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1493,(zp true [21,26,41] [] 0 0 (by decide)),Z1493,Z1493⟩,⟨(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),(R (R (zp false [5,6,27] [] 0 0 (by decide)) u6 6) u92 92),(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128)⟩,⟨Z3465,(zp false [17,51,57] [] 0 0 (by decide)),Z3465,Z3465⟩⟩,⟨⟨Z1004,(R (zp true [11,37,41] [] 0 0 (by decide)) u102 102),Z1004,Z1004⟩,⟨(R u64 Z1629 64),(zp true [26,28,59] [] 0 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨Z2650,(R (zp false [5,23,39] [] 0 0 (by decide)) u6 6),Z2650,Z2650⟩,⟨Z3707,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1161,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1161,Z1161⟩,⟨(R Z1967 u6 6),(R (R (zp false [5,27] [40] 0 0 (by decide)) u6 6) u92 92),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2869,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),Z2869,Z2869⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [26,59] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u26 Z1333 26),(R (zp true [19,21,22] [] 0 0 (by decide)) u87 87),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u126 Z3189 126),(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u112 Z813 112),(zp true [11,19,28] [] 0 0 (by decide)),(R u112 Z813 112),(R u112 Z813 112)⟩,⟨Z1516,(zp true [21,35,41] [] 0 0 (by decide)),Z1516,Z1516⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [5,9,51] [] 0 0 (by decide)) u6 6),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3527,(zp false [20,23,30] [] 0 0 (by decide)),Z3527,Z3527⟩⟩,⟨⟨(R Z1037 u92 92),(R (R (zp true [13,14,37] [] 0 0 (by decide)) u78 78) u102 102),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R (R Z1677 u92 92) u128 128),(zp true [26,38,55] [] 0 0 (by decide)),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨Z2675,(R (R (zp false [5,27,54] [] 0 0 (by decide)) u6 6) u92 92),Z2675,Z2675⟩,⟨Z3774,(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 51 4 (by decide)),(R (zp false [27,51,54] [] 0 0 (by decide)) u92 92),bk65.1.1.1.2.1⟩,⟨Z1042,(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),Z1042,Z1042⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [28,31,37] [] 0 0 (by decide)) u102 102),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2680,(R (zp false [5,29,51] [] 0 0 (by decide)) u6 6),Z2680,Z2680⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [13,35] [16] 1 0 (by decide)) u78 78),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1166,(R (zp true [13,55,59] [] 0 0 (by decide)) u78 78),Z1166,Z1166⟩,⟨(R Z2017 u47 47),(R (zp false [5,39] [40] 1 0 (by decide)) u6 6),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2878,(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),Z2878,Z2878⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1381,(R (zp true [19,21,37] [] 0 0 (by decide)) u102 102),Z1381,Z1381⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,17,18] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R (R u126 (R Z3207 u110 110) 126) u128 128),(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),(R (R u126 (R Z3207 u110 110) 126) u128 128),(R (R u126 (R Z3207 u110 110) 126) u128 128)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,19,59] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u26 Z1524 26),(R (zp true [21,37,55] [] 0 0 (by decide)) u102 102),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨bk113.1.2.1.1.2.2,(R (R (zp false [5,15,18] [] 0 0 (by decide)) u6 6) u16 16),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3550,(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),Z3550,Z3550⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 59 4 (by decide)),(zp false [29,53,57] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z1099,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Z1099,Z1099⟩,⟨Z1784,(zp true [28,55,59] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨(R u126 Z2762 126),(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u8 Z308 8),(zp true [14,31] [16] 1 0 (by decide)),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u8 Z1220 8),(zp true [14,21,38] [] 0 0 (by decide)),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2049,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),Z2049,Z2049⟩,⟨Z2942,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z2942,Z2942⟩⟩,⟨⟨(R Z612 u92 92),(zp true [31,59] [16] 1 0 (by decide)),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u26 Z1416 26),(zp true [19,28,59] [] 0 0 (by decide)),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨bk107.2.1.2.1.1,(zp false [3,20,39] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3328,(zp false [17,23,29] [] 0 0 (by decide)),Z3328,Z3328⟩⟩,⟨⟨(R Z934 u90 90),(R (zp true [11,22,41] [] 0 0 (by decide)) u87 87),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u63 Z1576 63),(R (zp true [22,28,41] [] 0 0 (by decide)) u87 87),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨bk113.1.2.1.2.2.1,(R (R (zp false [5,17,27] [] 0 0 (by decide)) u6 6) u92 92),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3616,(zp false [20,51,57] [] 0 0 (by decide)),Z3616,Z3616⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [11,13] [16] 1 0 (by decide)) u78 78),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1129,(R (R (zp true [13,26,37] [] 0 0 (by decide)) u78 78) u102 102),Z1129,Z1129⟩,⟨Z1859,(R (zp true [35,37,41] [] 0 0 (by decide)) u102 102),Z1859,Z1859⟩,⟨Z2816,(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),Z2816,Z2816⟩⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),(zp true [21,31] [16] 1 0 (by decide)),(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨Z1292,(zp true [14,26,59] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (zp false [3,5,17] [] 0 0 (by decide)) u6 6),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨bk43.2.2.1.2.2.2,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [41,59] [32] 0 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1438,(R (zp true [21,22,35] [] 0 0 (by decide)) u87 87),Z1438,Z1438⟩,⟨(R (R u45 Z2312 45) u47 47),(zp false [3,29,54] [] 0 0 (by decide)),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3439,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),Z3439,Z3439⟩⟩,⟨⟨Z993,(zp true [11,31,35] [] 0 0 (by decide)),Z993,Z993⟩,⟨(R u63 Z1592 63),(R (R (zp true [22,37,55] [] 0 0 (by decide)) u87 87) u102 102),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨bk113.2.1.1.2.1,(R (zp false [5,20,33] [] 0 0 (by decide)) u6 6),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3672,(zp false [23,29,51] [] 0 0 (by decide)),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(zp true [11,38] [32] 0 1 (by decide)),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1150,(R (zp true [13,31,55] [] 0 0 (by decide)) u78 78),Z1150,Z1150⟩,⟨Z1889,(R (zp false [3,5] [40] 0 0 (by decide)) u6 6),Z1889,Z1889⟩,⟨(R u64 Z2849 64),(zp false [9,17,20] [] 0 0 (by decide)),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u26 Z478 26),(zp true [26,31] [32] 0 1 (by decide)),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1317 26),(zp true [14,35,55] [] 0 0 (by decide)),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R Z2204 u110 110),(zp false [3,6,39] [] 0 0 (by decide)),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z753,(zp true [11,14,21] [] 0 0 (by decide)),Z753,Z753⟩,⟨Z1500,(zp true [21,28,41] [] 0 0 (by decide)),Z1500,Z1500⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [5,6,54] [] 0 0 (by decide)) u6 6),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3495,(zp false [18,23,29] [] 0 0 (by decide)),Z3495,Z3495⟩⟩,⟨⟨Z1016,(zp true [11,38,59] [] 0 0 (by decide)),Z1016,Z1016⟩,⟨(R u64 Z1640 64),(zp true [26,31,55] [] 0 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨Z2659,(R (R (zp false [5,24,27] [] 0 0 (by decide)) u6 6) u92 92),Z2659,Z2659⟩,⟨Z3716,(zp false [24,29,54] [] 0 0 (by decide)),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 53 2 (by decide)),(zp false [29,30,53] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z1064,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z1064,Z1064⟩,⟨Z1743,(zp true [28,31,59] [] 0 0 (by decide)),Z1743,Z1743⟩,⟨bk113.2.2.1.2.1,(R (zp false [5,30,51] [] 0 0 (by decide)) u6 6),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u8 Z1204 8),(zp true [14,19,28] [] 0 0 (by decide)),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z2022 u47 47),(R (zp false [5,57] [40] 1 0 (by decide)) u6 6),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R Z2887 u128 128),(zp false [9,23,57] [] 0 0 (by decide)),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z559,(zp true [28,55] [32] 0 1 (by decide)),Z559,Z559⟩,⟨Z1385,(zp true [19,21,59] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,17,51] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R u64 (R u63 Z3220 63) 64),(zp false [17,18,51] [] 0 0 (by decide)),(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [11,21,31] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u26 Z1531 26),(zp true [21,38,59] [] 0 0 (by decide)),(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨bk49.1.2.2.1.1,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u6 6) u16 16),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3574,(zp false [20,24,57] [] 0 0 (by decide)),Z3574,Z3574⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 62 0 (by decide)),(zp false [30,51,57] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z1106,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u87 87),Z1106,Z1106⟩,⟨bk107.1.1.2.2.1.2,(zp true [31,35,55] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2773,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),Z2773,Z2773⟩⟩,⟨⟨Z341,(zp true [14,38] [32] 0 1 (by decide)),Z341,Z341⟩,⟨Z1240,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z1240,Z1240⟩,⟨(R u8 Z2056 8),(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u126 Z2973 126),(zp false [9,29,57] [] 0 0 (by decide)),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R Z616 u92 92),(zp true [35,41] [32] 0 1 (by decide)),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1421,(zp true [19,31,41] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk107.2.1.1.2.2.2,(zp false [3,23,39] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3357,(zp false [17,23,53] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨Z958,(zp true [11,26,31] [] 0 0 (by decide)),Z958,Z958⟩,⟨Z1580,(R (R (zp true [22,31,37] [] 0 0 (by decide)) u87 87) u102 102),Z1580,Z1580⟩,⟨bk113.2.1.1.1.1,(R (zp false [5,17,39] [] 0 0 (by decide)) u6 6),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3632,(zp false [23,24,30] [] 0 0 (by decide)),Z3632,Z3632⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [11,21] [16] 1 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1134,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1134,Z1134⟩,⟨Z1869,(zp true [35,41,55] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨(R Z2836 u87 87),(zp false [6,30,54] [] 0 0 (by decide)),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),(R (zp true [21,37] [32] 0 1 (by decide)) u102 102),(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨(R Z1304 u90 90),(zp true [14,28,41] [] 0 0 (by decide)),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [3,5,29] [] 0 0 (by decide)) u6 6),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R (R Z693 u6 6) u16 16),(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),(R (R Z693 u6 6) u16 16),(R (R Z693 u6 6) u16 16)⟩,⟨Z1471,(R (zp true [21,22,55] [] 0 0 (by decide)) u87 87),Z1471,Z1471⟩,⟨bk109.1.2.1.1.2,(zp false [3,33,51] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3455,(zp false [17,29,39] [] 0 0 (by decide)),Z3455,Z3455⟩⟩,⟨⟨Z997,(zp true [11,31,55] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1610,(R (zp true [22,41,55] [] 0 0 (by decide)) u87 87),Z1610,Z1610⟩,⟨Z2626,(R (zp false [5,20,54] [] 0 0 (by decide)) u6 6),Z2626,Z2626⟩,⟨Z3679,(zp false [23,30,53] [] 0 0 (by decide)),Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z175,(zp true [11,59] [32] 0 1 (by decide)),Z175,Z175⟩,⟨Z1154,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1154,Z1154⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [5,9] [40] 0 0 (by decide)) u6 6),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2853,(zp false [9,17,29] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨(R Z507 u78 78),(R (zp true [26,37] [32] 0 1 (by decide)) u102 102),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u26 Z1321 26),(R (zp true [14,37,59] [] 0 0 (by decide)) u102 102),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨bk43.1.2.2.2.1.1,(zp false [3,9,39] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3105,(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),Z3105,Z3105⟩⟩,⟨⟨(R Z772 u111 111),(zp true [11,14,38] [] 0 0 (by decide)),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1506,(R (zp true [21,31,37] [] 0 0 (by decide)) u102 102),Z1506,Z1506⟩,⟨bk113.1.1.1.2.1,(R (zp false [5,9,23] [] 0 0 (by decide)) u6 6),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3501,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z3501,Z3501⟩⟩,⟨⟨Z1022,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z1022,Z1022⟩,⟨Z1654,(zp true [26,35,41] [] 0 0 (by decide)),Z1654,Z1654⟩,⟨Z2665,(R (zp false [5,24,57] [] 0 0 (by decide)) u6 6),Z2665,Z2665⟩,⟨Z3733,(zp false [24,30,53] [] 0 0 (by decide)),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 55 1 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨(R Z1089 u87 87),(R (zp true [13,19,55] [] 0 0 (by decide)) u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1755,(zp true [28,35,59] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.2.2.2.1.1,(R (zp false [5,33,39] [] 0 0 (by decide)) u6 6),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R (zp true [13,55] [32] 0 1 (by decide)) u78 78),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R u8 Z1209 8),(zp true [14,19,55] [] 0 0 (by decide)),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2032,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),Z2032,Z2032⟩,⟨(R Z2891 u128 128),(zp false [9,24,53] [] 0 0 (by decide)),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z586 u16 16),(R (zp true [31,37] [16] 1 0 (by decide)) u102 102),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1403,(R (zp true [19,22,38] [] 0 0 (by decide)) u87 87),Z1403,Z1403⟩,⟨bk43.2.1.2.2.1.1,(zp false [3,18,29] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R u64 (R u63 Z3273 63) 64),(zp false [17,20,29] [] 0 0 (by decide)),(R u64 (R u63 Z3273 63) 64),(R u64 (R u63 Z3273 63) 64)⟩⟩,⟨⟨Z906,(zp true [11,21,41] [] 0 0 (by decide)),Z906,Z906⟩,⟨(R u126 Z1549 126),(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨bk49.1.2.2.1.2.2,(R (R (zp false [5,15,51] [] 0 0 (by decide)) u6 6) u16 16),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3583,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z3583,Z3583⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 62 3 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R Z1116 u6 6),(R (R (R (zp true [13,22,37] [] 0 0 (by decide)) u78 78) u87 87) u102 102),(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨Z1833,(R (zp true [31,37,55] [] 0 0 (by decide)) u102 102),Z1833,Z1833⟩,⟨Z2787,(zp false [6,20,29] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(zp true [14,55] [32] 0 1 (by decide)),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R (R Z1251 u72 72) u87 87),(R (zp true [14,22,55] [] 0 0 (by decide)) u87 87),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u8 Z2065 8),(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2986,(zp false [9,53,57] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨bk45.1.1.1.2.1,(R (zp true [37,41] [16] 1 0 (by decide)) u102 102),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨(R u26 Z1426 26),(zp true [19,35,59] [] 0 0 (by decide)),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨bk45.1.2.2.2.1,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3394,(zp false [17,24,29] [] 0 0 (by decide)),Z3394,Z3394⟩⟩,⟨⟨Z982,(zp true [11,26,55] [] 0 0 (by decide)),Z982,Z982⟩,⟨Z1584,(R (zp true [22,31,59] [] 0 0 (by decide)) u87 87),Z1584,Z1584⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [5,17,57] [] 0 0 (by decide)) u6 6),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3649,(R (zp false [23,27,29] [] 0 0 (by decide)) u92 92),Z3649,Z3649⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [11,28] [16] 1 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1140,(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),Z1140,Z1140⟩,⟨Z1877,(R (zp true [37,38,59] [] 0 0 (by decide)) u102 102),Z1877,Z1877⟩,⟨Z2840,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),Z2840,Z2840⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [22,28] [16] 1 0 (by decide)) u87 87),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u26 Z1309 26),(R (zp true [14,31,37] [] 0 0 (by decide)) u102 102),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2175,(R (zp false [3,5,53] [] 0 0 (by decide)) u6 6),Z2175,Z2175⟩,⟨Z3052,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),Z3052,Z3052⟩⟩,⟨⟨(R (R Z697 u6 6) u16 16),(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),(R (R Z697 u6 6) u16 16),(R (R Z697 u6 6) u16 16)⟩,⟨Z1489,(zp true [21,26,35] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk45.2.1.2.1.2.2,(R (R (zp false [5,6,15] [] 0 0 (by decide)) u6 6) u16 16),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3462,(zp false [17,29,57] [] 0 0 (by decide)),Z3462,Z3462⟩⟩,⟨⟨Z1001,(zp true [11,35,41] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨(R (R Z1623 u87 87) u127 127),(R (zp true [26,28,37] [] 0 0 (by decide)) u102 102),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨Z2646,(R (zp false [5,23,29] [] 0 0 (by decide)) u6 6),Z2646,Z2646⟩,⟨Z3684,(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R (zp true [13,22] [16] 1 0 (by decide)) u78 78) u87 87),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1158,(R (R (zp true [13,37,41] [] 0 0 (by decide)) u78 78) u102 102),Z1158,Z1158⟩,⟨Z1964,(R (zp false [5,20] [40] 1 0 (by decide)) u6 6),Z1964,Z1964⟩,⟨(R u64 Z2858 64),(zp false [9,17,57] [] 0 0 (by decide)),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z512,(zp true [26,55] [16] 1 0 (by decide)),Z512,Z512⟩,⟨(R u26 Z1325 26),(zp true [14,41,55] [] 0 0 (by decide)),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩,⟨⟨(R Z776 u111 111),(zp true [11,19,21] [] 0 0 (by decide)),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1513,(zp true [21,31,59] [] 0 0 (by decide)),Z1513,Z1513⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [5,9,30] [] 0 0 (by decide)) u6 6),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3519,(zp false [20,23,24] [] 0 0 (by decide)),Z3519,Z3519⟩⟩,⟨⟨Z1031,(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),Z1031,Z1031⟩,⟨(R (R Z1674 u92 92) u128 128),(R (zp true [26,37,55] [] 0 0 (by decide)) u102 102),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨Z2672,(R (R (zp false [5,27,39] [] 0 0 (by decide)) u6 6) u92 92),Z2672,Z2672⟩,⟨Z3763,(zp false [24,53,57] [] 0 0 (by decide)),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(m.conC 2 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨(R Z1094 u87 87),(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R Z1779 u102 102),(zp true [28,38,41] [] 0 0 (by decide)),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [5,51,53] [] 0 0 (by decide)) u6 6),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(zp true [14,21] [16] 1 0 (by decide)),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R u8 Z1215 8),(zp true [14,21,28] [] 0 0 (by decide)),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z2044 u111 111),(R (zp false [15,30] [40] 0 0 (by decide)) u16 16),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R Z590 u16 16),(zp true [31,41] [16] 1 0 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1409 u92 92),(zp true [19,26,55] [] 0 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk43.2.2.1.1.1,(zp false [3,20,23] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3318,(zp false [17,20,53] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨(R Z930 u90 90),(R (zp true [11,22,31] [] 0 0 (by decide)) u87 87),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1572,(R (zp true [22,28,31] [] 0 0 (by decide)) u87 87),Z1572,Z1572⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [5,17,18] [] 0 0 (by decide)) u6 6),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3598,(zp false [20,29,53] [] 0 0 (by decide)),Z3598,Z3598⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 63 2 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1125,(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u87 87),Z1125,Z1125⟩,⟨Z1850,(zp true [31,38,59] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨(R u63 Z2801 63),(zp false [6,23,30] [] 0 0 (by decide)),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u8 Z360 8),(zp true [19,31] [16] 1 0 (by decide)),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u26 Z1255 26),(zp true [14,26,35] [] 0 0 (by decide)),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u112 Z2083 112),(zp false [29,53] [40] 1 0 (by decide)),(R u112 Z2083 112),(R u112 Z2083 112)⟩,⟨bk43.2.2.2.2.1.1,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [38,41] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1430,(zp true [19,41,55] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk45.1.2.1.2.2.2,(zp false [3,29,33] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3433,(zp false [17,24,57] [] 0 0 (by decide)),Z3433,Z3433⟩⟩,⟨⟨Z989,(R (zp true [11,28,37] [] 0 0 (by decide)) u102 102),Z989,Z989⟩,⟨(R u63 Z1588 63),(R (zp true [22,35,55] [] 0 0 (by decide)) u87 87),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [5,20,24] [] 0 0 (by decide)) u6 6),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3654,(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z141,(zp true [11,31] [32] 0 0 (by decide)),Z141,Z141⟩,⟨Z1145,(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),Z1145,Z1145⟩,⟨Z1885,(zp true [38,41,55] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨(R u64 Z2845 64),(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z459,(R (zp true [22,41] [32] 0 1 (by decide)) u87 87),Z459,Z459⟩,⟨(R u26 Z1313 26),(zp true [14,31,59] [] 0 0 (by decide)),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2197,(zp false [3,6,23] [] 0 0 (by decide)),Z2197,Z2197⟩,⟨(R u64 Z3070 64),(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1494,(zp true [21,28,31] [] 0 0 (by decide)),Z1494,Z1494⟩,⟨(R u112 (R (R Z2483 u110 110) u111 111) 112),(R (zp false [5,6,29] [] 0 0 (by decide)) u6 6),(R u112 (R (R Z2483 u110 110) u111 111) 112),(R u112 (R (R Z2483 u110 110) u111 111) 112)⟩,⟨Z3467,(zp false [17,53,57] [] 0 0 (by decide)),Z3467,Z3467⟩⟩,⟨⟨Z1005,(R (zp true [11,37,55] [] 0 0 (by decide)) u102 102),Z1005,Z1005⟩,⟨Z1630,(zp true [26,31,35] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨Z2651,(R (zp false [5,23,51] [] 0 0 (by decide)) u6 6),Z2651,Z2651⟩,⟨Z3708,(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1162,(R (zp true [13,38,55] [] 0 0 (by decide)) u78 78),Z1162,Z1162⟩,⟨(R Z1969 u6 6),(R (R (zp false [5,27] [40] 1 0 (by decide)) u6 6) u92 92),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2870,(zp false [9,20,30] [] 0 0 (by decide)),Z2870,Z2870⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [28,31] [16] 1 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1360,(zp true [19,21,26] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u126 Z3191 126),(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨(R u112 Z822 112),(zp true [11,19,31] [] 0 0 (by decide)),(R u112 Z822 112),(R u112 Z822 112)⟩,⟨Z1517,(zp true [21,35,55] [] 0 0 (by decide)),Z1517,Z1517⟩,⟨bk113.1.1.2.1.1,(R (zp false [5,9,53] [] 0 0 (by decide)) u6 6),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3531,(zp false [20,23,39] [] 0 0 (by decide)),Z3531,Z3531⟩⟩,⟨⟨Z1038,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z1038,Z1038⟩,⟨Z1678,(zp true [26,41,55] [] 0 0 (by decide)),Z1678,Z1678⟩,⟨Z2676,(R (R (zp false [5,27,57] [] 0 0 (by decide)) u6 6) u92 92),Z2676,Z2676⟩,⟨Z3793,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),Z3793,Z3793⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
