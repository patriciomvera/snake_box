import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s33952 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441009) (lf 8560081977201117233194) (lf 90117)) (node (lf 34637770743847) (lf 109960827043886) (lf 34637770743847) (lf 34637770743847)) (node (lf 53331750412365) (lf 109963645616174) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946225) (lf 140746615259144) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 900799099506311300) (lf 138548129792067) (lf 1062950674377441336) (lf 900799099506311300)) (node (lf 100617327796375) (lf 900803493189894168) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973385289) (lf 9150593966940080570422) (lf 5973385289) (lf 5973385289)) (node (lf 13872496543862660726840) (lf 8707745983091911983112) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10268876933) (lf 918841538581725238) (lf 8781695128555888640080) (lf 10268876933)) (node (lf 12953575601) (lf 927825093638864920) (lf 12953575601) (lf 12953575601)) (node (lf 1585320401457348688) (lf 9298276011418640646208) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17249018081) (lf 140753863868428) (lf 17249018081) (lf 17249018081))) (node (node (lf 11611185285) (lf 112163273179212) (lf 11611185285) (lf 11611185285)) (node (lf 128107668971721) (lf 116555749425182) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047274569) (lf 116009617293350) (lf 7047274569) (lf 7047274569)) (node (lf 3178813) (lf 8707691955289546227748) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1597587) (lf 3187075) (lf 1153055656434892842) (lf 1597587)) (node (lf 12886352044) (lf 105565599694912) (lf 12886352044) (lf 12886352044)) (node (lf 123709085573265) (lf 927851479636181038) (lf 123709085573265) (lf 123709085573265)) (node (lf 16443662515) (lf 1153011673687425032) (lf 16443662515) (lf 16443662515))) (node (node (lf 147335430619140) (lf 1008889885857701912) (lf 1153035866164822072) (lf 147335430619140)) (node (lf 8120705081) (lf 819738698689396760) (lf 8120705081) (lf 8120705081)) (node (lf 16711885001) (lf 109963645943880) (lf 16711885001) (lf 16711885001)) (node (lf 9445854497302812360888) (lf 882786895388639244) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1253401) (lf 112163273785420) (lf 1253401) (lf 1253401)) (node (lf 46734412161093) (lf 112161729380382) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 1117004865827897420) (lf 1876131) (lf 1876131)) (node (lf 3178765) (lf 1153018271159943182) (lf 3178765) (lf 3178765))) (node (node (lf 7046750245) (lf 1117015865977405536) (lf 7046750245) (lf 7046750245)) (node (lf 15772278987) (lf 102266796605494) (lf 15772278987) (lf 15772278987)) (node (lf 7449976939) (lf 116010288382000) (lf 7449976939) (lf 7449976939)) (node (lf 3293509) (lf 1153035864822644772) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221666949) (lf 13087408158) (lf 140749300006960) (lf 13221666949)) (node (lf 12416606373) (lf 1135012668878323776) (lf 12416606373) (lf 12416606373)) (node (lf 1728659) (lf 864793395250855990) (lf 1728659) (lf 1728659)) (node (lf 136905641320661) (lf 792708305234821128) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 113259362508938) (lf 11543273518) (lf 1071964470836232252) (lf 113259362508938)) (node (lf 855786745484361882) (lf 7822239225953552613400) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2056413) (lf 1117015865373425760) (lf 2056413) (lf 2056413)) (node (lf 16846250171) (lf 1044931877552914444) (lf 16846250171) (lf 16846250171))) (node (node (lf 2080595979) (lf 900825489529700416) (lf 2080595979) (lf 2080595979)) (node (lf 8412670172895966150788) (lf 900819985864507422) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693637) (lf 950350789967396872) (lf 7315693637) (lf 7315693637)) (node (lf 3473689) (lf 6494001592850987663380) (lf 3473689) (lf 3473689))) (node (node (lf 7046897673) (lf 1008889889079164952) (lf 7046897673) (lf 7046897673)) (node (lf 114912724082885) (lf 918839888643194944) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 1062965522885083192) (lf 1941613) (lf 1941613)) (node (lf 3359063) (lf 8560081975002093977638) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13356032135) (lf 112159850332227) (lf 8781695110963702595632) (lf 13356032135)) (node (lf 34638441930803) (lf 1135020365459718222) (lf 34638441930803) (lf 34638441930803)) (node (lf 974919) (lf 7600959378354602573878) (lf 974919) (lf 974919)) (node (lf 7986896951) (lf 8781478916191355863048) (lf 7986896951) (lf 7986896951))) (node (node (lf 3422740499) (lf 105557613084718) (lf 8781532989073698357310) (lf 3422740499)) (node (lf 106115691405495) (lf 7600923333064909127704) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101305037) (lf 9150503900445091135552) (lf 15101305037) (lf 15101305037)) (node (lf 1139548161054703836) (lf 130849266171916) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1843353) (lf 1116998268757762112) (lf 1843353) (lf 1843353)) (node (lf 57729796874249) (lf 918839882200645662) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 116011630624780) (lf 7449944167) (lf 7449944167)) (node (lf 3522857) (lf 8781397866791225835556) (lf 3522857) (lf 3522857))) (node (node (lf 130304007577771) (lf 138548129792030) (lf 130304007577771) (lf 130304007577771)) (node (lf 100949364644900102929465358) (lf 116559776186452) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135037413930401964) (lf 1098994320709419076) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3228003) (lf 140748628918310) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1106053) (lf 3539313) (lf 936842186350624810) (lf 1106053)) (node (lf 61027123585067) (lf 9664593966) (lf 61027123585067) (lf 61027123585067)) (node (lf 62128917192783) (lf 12483166254) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695761) (lf 8707502788712033533960) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1138699) (lf 94568939978776) (lf 8560145035292481929272) (lf 1138699)) (node (lf 9076653869361651925158) (lf 1008889885857398808) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120967257) (lf 900825491073204288) (lf 8120967257) (lf 8120967257)) (node (lf 136905775456441) (lf 8781587002582412951560) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1745045) (lf 1008906378532118582) (lf 1153052360450097232) (lf 1745045)) (node (lf 141300197695665) (lf 954846691403137048) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214430691536) (lf 8265069196502723313736) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3162371) (lf 6789149494732342476814) (lf 3162371) (lf 3162371))) (node (node (lf 3691372583) (lf 1008919572671741987) (lf 3691372583) (lf 3691372583)) (node (lf 7969930299079227113608) (lf 1135030259721961502) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8121098345) (lf 1098994318696153126) (lf 8121098345) (lf 8121098345)) (node (lf 3326269) (lf 936838887815741476) (lf 3326269) (lf 3326269)))) (node (node (node (lf 1409359877) (lf 3441021) (lf 7231952435987167510576) (lf 1409359877)) (node (lf 1466419) (lf 116560715972692) (lf 1466419) (lf 1466419)) (node (lf 123709085524113) (lf 954875276826345518) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007157) (lf 7010510420318724866056) (lf 2007157) (lf 2007157))) (node (node (lf 1207006482449645572) (lf 100066497314846) (lf 9003074058645175894072) (lf 1207006482449645572)) (node (lf 12416639129) (lf 918817891967942680) (lf 12416639129) (lf 12416639129)) (node (lf 778333) (lf 1008918479200059468) (lf 778333) (lf 778333)) (node (lf 9445854496202495295672) (lf 1062939679260966924) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10330573028832560988180) (lf 123157785346083) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 97926681079912863791333380) (lf 138550008840222) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 1117005965339525198) (lf 1892515) (lf 1892515)) (node (lf 3293453) (lf 1071934784022216718) (lf 3293453) (lf 3293453))) (node (node (lf 3825524745) (lf 138551552344176) (lf 3825524745) (lf 3825524745)) (node (lf 42336231399437) (lf 1008906383632629814) (lf 42336231399437) (lf 42336231399437)) (node (lf 7181262891) (lf 1044951123838697520) (lf 7181262891) (lf 7181262891)) (node (lf 3539273) (lf 8781713118765142343716) (lf 3539273) (lf 3539273)))) (node (node (node (lf 2617319431) (lf 13087408174) (lf 7674728336952530599984) (lf 2617319431)) (node (lf 16443138213) (lf 109960827371592) (lf 16443138213) (lf 16443138213)) (node (lf 102762974726248130400632900) (lf 1008908583326974006) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104933028069) (lf 8560081958509419560968) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 97316511015049) (lf 105564660326464) (lf 1071971067906097212) (lf 97316511015049)) (node (lf 1126002723126591642) (lf 9297978751853001097240) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1728667) (lf 1135043458022473848) (lf 1728667) (lf 1728667)) (node (lf 14020088513050675347548) (lf 140749299908620) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12550627475) (lf 918841539252813888) (lf 12550627475) (lf 12550627475)) (node (lf 13893181639) (lf 100063074762782) (lf 13893181639) (lf 13893181639)) (node (lf 6778560549) (lf 950360685572194312) (lf 6778560549) (lf 6778560549)) (node (lf 3408159) (lf 1062930883168141332) (lf 3408159) (lf 3408159))) (node (node (lf 1342130966160039970) (lf 11543904286) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 130306960662733) (lf 105564659908672) (lf 130306960662733) (lf 130306960662733)) (node (lf 13429788191944845590604) (lf 116011630624828) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3359067) (lf 6789203551122010554406) (lf 3359067) (lf 3359067)))) (node (node (node (lf 40133852209159) (lf 116559172468820) (lf 9003074054247129382960) (lf 40133852209159)) (node (lf 93694038668630720082395158) (lf 1135023663994601556) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777875) (lf 8265060179407863906358) (lf 1777875) (lf 1777875)) (node (lf 16712130743) (lf 882780298319200264) (lf 16712130743) (lf 16712130743))) (node (node (lf 7748434236364146507923) (lf 116561319460910) (lf 1153049060707205182) (lf 7748434236364146507923)) (node (lf 105565935583414) (lf 9150449835259330035736) (lf 105565935583414) (lf 105565935583414)) (node (lf 16980353237) (lf 927847083871420480) (lf 16980353237) (lf 16980353237)) (node (lf 17249001711) (lf 1044939574134423564) (lf 17249001711) (lf 17249001711))) (node (node (lf 15100747921) (lf 1135014321366990912) (lf 15100747921) (lf 15100747921)) (node (lf 99135754527523827993837576) (lf 1135012667535654942) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040927463) (lf 134154579509260) (lf 16040927463) (lf 16040927463)) (node (lf 3260715) (lf 792723698397610020) (lf 3260715) (lf 3260715))) (node (node (lf 1062946280693907620) (lf 105564660170816) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912858300559) (lf 136350985551984) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856929871) (lf 1062977069569114216) (lf 62129856929871) (lf 62129856929871)) (node (lf 3441003) (lf 8707745999584586399782) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 7231979454286396899370) (lf 1597573)) (node (lf 61026049777679) (lf 864791193677463606) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192777) (lf 918839882200645678) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510992464) (lf 6493992579054663139336) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5033271307) (lf 107214867202072) (lf 8560172056890246201400) (lf 5033271307)) (node (lf 1515577) (lf 819749700382408728) (lf 1515577) (lf 1515577)) (node (lf 8120901657) (lf 1008911882130292800) (lf 8120901657) (lf 8120901657)) (node (lf 136905641238745) (lf 8781695088973470040072) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3691192343) (lf 1135007169977434147) (lf 1153052362060709992) (lf 3691192343)) (node (lf 1597507) (lf 9150593950447406153752) (lf 1597507) (lf 1597507)) (node (lf 827427) (lf 9298167929425630068808) (lf 827427) (lf 827427)) (node (lf 3252619) (lf 6494019603950962294798) (lf 3252619) (lf 3252619))) (node (node (lf 100066766635142) (lf 1135020368882270286) (lf 100066766635142) (lf 100066766635142)) (node (lf 8560262142083443753096) (lf 100067101294638) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835899593) (lf 116009885728810) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440961) (lf 8560145024297365651492) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630618117) (lf 10939924547) (lf 8781478938181588418608) (lf 4630618117)) (node (lf 1378164161560985618) (lf 138550948528252) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 1008921229322158224) (lf 1117005965339246638) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 68727597867093) (lf 1153012773199069192) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 43432789794827) (lf 112163272884254) (lf 882809985133166652) (lf 43432789794827)) (node (lf 12953526425) (lf 83570400280600) (lf 12953526425) (lf 12953526425)) (node (lf 680011) (lf 1008919578711687246) (lf 680011) (lf 680011)) (node (lf 2072827) (lf 93462515236876) (lf 2072827) (lf 2072827))) (node (node (lf 10268893321) (lf 12483166243) (lf 10268893321) (lf 10268893321)) (node (lf 125907840344261) (lf 109955994992670) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990851) (lf 1117009263874408532) (lf 1990851) (lf 1990851)) (node (lf 3326223) (lf 8560226076996030562318) (lf 3326223) (lf 3326223))) (node (node (lf 3288637449) (lf 83572547764248) (lf 3288637449) (lf 3288637449)) (node (lf 59928551661581) (lf 109963646435400) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 950360688390766642) (lf 15906726091) (lf 15906726091)) (node (lf 3359055) (lf 765703200144965670) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9597689991) (lf 12483584144) (lf 9002893910262034235440) (lf 9597689991)) (node (lf 16443187349) (lf 954875280852942924) (lf 16443187349) (lf 16443187349)) (node (lf 134704470204565) (lf 7379562420672666271798) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712114389) (lf 7674647250169005228040) (lf 16712114389) (lf 16712114389))) (node (node (lf 114910844559503) (lf 11543642179) (lf 140753058463804) (lf 114910844559503)) (node (lf 173731159212093) (lf 927843788020891672) (lf 173731159212093) (lf 173731159212093)) (node (lf 1126020867216195738) (lf 8265042170506912530496) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 14020088509751603462204) (lf 936849882931986444) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 14765211796) (lf 954870336271843392) (lf 14765211796) (lf 14765211796)) (node (lf 13893165191) (lf 109963645616158) (lf 13893165191) (lf 13893165191)) (node (lf 15638241445) (lf 1062965519663857672) (lf 15638241445) (lf 15638241445)) (node (lf 3522847) (lf 6494001601647080685604) (lf 3522847) (lf 3522847))) (node (node (lf 129205167038635) (lf 105562780467230) (lf 129205167038635) (lf 129205167038635)) (node (lf 1062963875027697860) (lf 1117002670294368328) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 130307900154029) (lf 17180549180) (lf 130307900154029) (lf 130307900154029)) (node (lf 3375457) (lf 7674674288259443916838) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9740205143286557491204) (lf 123158389719136) (lf 1153055656837546032) (lf 9740205143286557491204)) (node (lf 93696104730989123407757334) (lf 136349106503792) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728711) (lf 8265069186607118663734) (lf 1728711) (lf 1728711)) (node (lf 2023607) (lf 140746615652360) (lf 2023607) (lf 2023607))) (node (node (lf 1243006692703223812) (lf 13087146030) (lf 1153035866970128452) (lf 1243006692703223812)) (node (lf 35738222010417) (lf 8265042148516679974936) (lf 35738222010417) (lf 35738222010417)) (node (lf 2072797) (lf 954868681635692608) (lf 2072797) (lf 2072797)) (node (lf 140754267586798) (lf 1044949469739221004) (lf 140754267586798) (lf 140754267586798))) (node (node (lf 352291) (lf 1008916274136809507) (lf 352291) (lf 352291)) (node (lf 128107132035271) (lf 109958679560222) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577847527) (lf 950356288330924052) (lf 16577847527) (lf 16577847527)) (node (lf 3162419) (lf 8560081973902582349860) (lf 3162419) (lf 3162419))) (node (node (lf 26941189349415) (lf 116559776448596) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405532717199) (lf 864791188308672558) (lf 131405532717199) (lf 131405532717199)) (node (lf 13503521126143666995246) (lf 1099008065611399276) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3260781) (lf 8707908129171172032550) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 8560172049193664806954) (lf 1597575)) (node (lf 7583703087) (lf 1008906381753581622) (lf 7583703087) (lf 7583703087)) (node (lf 123709085573325) (lf 105560632983598) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312605488242360368) (lf 7674584199774221926408) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 13624270987) (lf 918841536568459288) (lf 8560226100085774745656) (lf 13624270987)) (node (lf 3825655833) (lf 1008900884732313624) (lf 3825655833) (lf 3825655833)) (node (lf 14564368537) (lf 918844287629230152) (lf 14564368537) (lf 14564368537)) (node (lf 141303956185273) (lf 1153055654153191432) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12282175639) (lf 105565599850560) (lf 12282175639) (lf 12282175639)) (node (lf 1614019) (lf 100067101294622) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 9298113888429124780108) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 7674638246268285353998) (lf 3350935) (lf 3350935))) (node (node (lf 1035927981061849222) (lf 1135023667417153620) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5167996939) (lf 116559775957038) (lf 5167996939) (lf 5167996939)) (node (lf 1117020816129425608) (lf 1062965521945559082) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3547567) (lf 1153029267752779812) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 83572547936280) (lf 936845484885508144) (lf 10000343173)) (node (lf 12550824083) (lf 954868683783176256) (lf 12550824083) (lf 12550824083)) (node (lf 680003) (lf 1117015860944044078) (lf 680003) (lf 680003)) (node (lf 13724918087124272316500) (lf 7231889363602151653384) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 9961593105863866925062) (lf 123158389325854) (lf 140750239547452) (lf 9961593105863866925062)) (node (lf 105015911276715) (lf 7084369463003828371480) (lf 105015911276715) (lf 105015911276715)) (node (lf 1007643) (lf 116560715710548) (lf 1007643) (lf 1007643)) (node (lf 2056435) (lf 96761050169356) (lf 2056435) (lf 2056435))) (node (node (lf 14563877001) (lf 136351925076035) (lf 14563877001) (lf 14563877001)) (node (lf 8412670172896167502018) (lf 7516569630) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852597349) (lf 9298276029010826690656) (lf 7852597349) (lf 7852597349)) (node (lf 3326229) (lf 8707908115977032499214) (lf 3326229) (lf 3326229))) (node (node (lf 7046733833) (lf 900803498022076440) (lf 7046733833) (lf 7046733833)) (node (lf 100344827885064449117683724) (lf 12483657840) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943787) (lf 116010825252920) (lf 16040943787) (lf 16040943787)) (node (lf 3293521) (lf 792724797909237798) (lf 3293521) (lf 3293521)))) (node (node (node (lf 10134610055) (lf 107215269789760) (lf 8781587024572645507120) (lf 10134610055)) (node (lf 134152768077972) (lf 1135019265948090444) (lf 134152768077972) (lf 134152768077972)) (node (lf 9003002017000365523092) (lf 8265006136212335362102) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443547861) (lf 7231952413996934955016) (lf 16443547861) (lf 16443547861))) (node (node (lf 14027202705) (lf 12483584046) (lf 140753461166140) (lf 14027202705)) (node (lf 35738356211759) (lf 1116994972370796568) (lf 35738356211759) (lf 35738356211759)) (node (lf 6241820749) (lf 7600977398250670227520) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513900345131228) (lf 140749836845068) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10551960982613777367054) (lf 105560632983587) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 57729259986953) (lf 12483166238) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 116010288283660) (lf 16443547845) (lf 16443547845)) (node (lf 3309861) (lf 7010510435711887654948) (lf 3309861) (lf 3309861))) (node (node (lf 1053936882281627786) (lf 116557896908830) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1695823) (lf 112161729675340) (lf 1695823) (lf 1695823)) (node (lf 139104127393965) (lf 1044951124778221630) (lf 139104127393965) (lf 139104127393965)) (node (lf 3490145) (lf 1153022670817132582) (lf 3490145) (lf 3490145)))) (node (node (node (lf 110511187370117) (lf 136349106503715) (lf 8707908135768241799218) (lf 110511187370117)) (node (lf 105015777091735) (lf 83565970964504) (lf 105015777091735) (lf 105015777091735)) (node (lf 1630359) (lf 954863184077553718) (lf 1630359) (lf 1630359)) (node (lf 66528306077753) (lf 8781505937789120135176) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1220755) (lf 107214867447862) (lf 1153051260133146692) (lf 1220755)) (node (lf 1441187619047669808) (lf 9150503878454858579992) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1843297) (lf 9150593972437638709312) (lf 1843297) (lf 1843297)) (node (lf 137455464202430) (lf 140753058463756) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 1400995) (lf 1135017070347386952) (lf 1400995) (lf 1400995)) (node (lf 114912455598217) (lf 1117004865827602462) (lf 114912455598217) (lf 114912455598217)) (node (lf 15503777959) (lf 950352991003951142) (lf 15503777959) (lf 15503777959)) (node (lf 3359031) (lf 7010564478907416199204) (lf 3359031) (lf 3359031))) (node (node (lf 26941189316623) (lf 138550009004156) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071971074416623758) (lf 100063074762798) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16040911055) (lf 828737101985054728) (lf 16040911055) (lf 16040911055)) (node (lf 3285391) (lf 1153051258119880742) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 1153018273038991402) (lf 155653)) (node (lf 25841409253391) (lf 112159850332206) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843434573) (lf 112162668904494) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913489) (lf 6493893499862860808200) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 900803497552822404) (lf 138551552508028) (lf 1071957873766400056) (lf 900803497552822404)) (node (lf 135801968418983) (lf 918817891967811608) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120901717) (lf 9298167919530025418806) (lf 8120901717) (lf 8120901717)) (node (lf 13872496542763149099064) (lf 1153029265873731592) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14295441557) (lf 927848737836482614) (lf 1153049061915164752) (lf 14295441557)) (node (lf 141300197744817) (lf 9150512885654113337368) (lf 141300197744817) (lf 141300197744817)) (node (lf 1585320401457315920) (lf 8265060189303468556360) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17249018049) (lf 6493992582353198022670) (lf 17249018049) (lf 17249018049))) (node (node (lf 15369347237) (lf 1117004870861127756) (lf 15369347237) (lf 15369347237)) (node (lf 119311039013001) (lf 1135023662652096542) (lf 119311039013001) (lf 119311039013001)) (node (lf 66528037642341) (lf 950367284655325222) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244349) (lf 8781478931584518651940) (lf 3244349) (lf 3244349)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7674647272159237783600) (lf 7158066364012550996100)) (node (lf 11879678096) (lf 109963646206024) (lf 11879678096) (lf 11879678096)) (node (lf 123709085556937) (lf 1008916274136809518) (lf 123709085556937) (lf 123709085556937)) (node (lf 16846348531) (lf 6494001586253917896712) (lf 16846348531) (lf 16846348531))) (node (node (lf 1207006482449645572) (lf 1116999920173121560) (lf 8707908139066776682552) (lf 1207006482449645572)) (node (lf 66524816023577) (lf 102264782307352) (lf 66524816023577) (lf 66524816023577)) (node (lf 14564270233) (lf 1117002671233892424) (lf 14564270233) (lf 14564270233)) (node (lf 9445854497302812229816) (lf 792723697592205324) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 31337759285257) (lf 113262785413198) (lf 31337759285257) (lf 31337759285257)) (node (lf 46734143692805) (lf 116559775957022) (lf 46734143692805) (lf 46734143692805)) (node (lf 1925351) (lf 8265096221399022469198) (lf 1925351) (lf 1925351)) (node (lf 3195149) (lf 828740400788733966) (lf 3195149) (lf 3195149))) (node (node (lf 3825606695) (lf 1135030259721961507) (lf 3825606695) (lf 3825606695)) (node (lf 13893197963) (lf 864791195556511798) (lf 13893197963) (lf 13893197963)) (node (lf 7315742763) (lf 950363986791481392) (lf 7315742763) (lf 7315742763)) (node (lf 3342661) (lf 8707908128071660404772) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221798021) (lf 11544060048) (lf 7231979457584931782704) (lf 13221798021)) (node (lf 12416606357) (lf 918844284810657864) (lf 12416606357) (lf 12416606357)) (node (lf 1744981) (lf 900822192269885494) (lf 1744981) (lf 1744981)) (node (lf 16712114419) (lf 7010555456314998652936) (lf 16712114419) (lf 16712114419))) (node (node (lf 113259362508934) (lf 12483657891) (lf 140750642249788) (lf 113259362508934)) (node (lf 1126004372998078634) (lf 8264961083723387158552) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1810587) (lf 1135030263882940512) (lf 1810587) (lf 1810587)) (node (lf 2072701) (lf 1062946276330831884) (lf 2072701) (lf 2072701))) (node (node (lf 1269907) (lf 900827140743299136) (lf 1269907) (lf 1269907)) (node (lf 1630279) (lf 918834384642424862) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 950352988990685192) (lf 7315693605) (lf 7315693605)) (node (lf 3490073) (lf 6494019607249497178132) (lf 3490073) (lf 3490073))) (node (node (lf 10920940896786848202760) (lf 83572548304920) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 130306155323595) (lf 927847087897952320) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727060930661) (lf 1071972722139840568) (lf 68727060930661) (lf 68727060930661)) (node (lf 3424599) (lf 8707655927592038826022) (lf 3424599) (lf 3424599)))) (node (node (node (lf 7305658333200028598407) (lf 112163273441356) (lf 9003056039848619868208) (lf 7305658333200028598407)) (node (lf 31339772796967) (lf 1008922874427998292) (lf 31339772796967) (lf 31339772796967)) (node (lf 581655) (lf 8265042165009354391606) (lf 581655) (lf 581655)) (node (lf 16712130803) (lf 9002839845076273135624) (lf 16712130803) (lf 16712130803))) (node (node (lf 3422773267) (lf 107215269134382) (lf 8560226103384309628990) (lf 3422773267)) (node (lf 12953575611) (lf 7822284261949826400280) (lf 12953575611) (lf 12953575611)) (node (lf 16980386013) (lf 9298077853035035983936) (lf 16980386013) (lf 16980386013)) (node (lf 1153060609204256988) (lf 17180360716) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1581201) (lf 1116999922857476160) (lf 1581201) (lf 1581201)) (node (lf 99135754527527676485877828) (lf 1008911876090232862) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449927751) (lf 116012436029452) (lf 7449927751) (lf 7449927751)) (node (lf 3162411) (lf 1153012775078117412) (lf 3162411) (lf 3162411))) (node (node (lf 130303739125925) (lf 11543904302) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929432590) (lf 123156845953120) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9298226494919463764140) (lf 140751649931332) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3260771) (lf 8560145025396877279270) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1138821) (lf 3178869) (lf 1062942977796046890) (lf 1138821)) (node (lf 61026049810447) (lf 136349106503726) (lf 61026049810447) (lf 61026049810447)) (node (lf 53331750395977) (lf 136351925076014) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722695729) (lf 1152999579059339272) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1006739467) (lf 107213927677976) (lf 8707718987882426777656) (lf 1006739467)) (node (lf 9076653869361651925142) (lf 83570400149528) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288921) (lf 918839889582719040) (lf 6510288921) (lf 6510288921)) (node (lf 141303956283625) (lf 9002947931467330224136) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14295408773) (lf 1008913531129298998) (lf 1153055658985029712) (lf 14295408773)) (node (lf 17248559289) (lf 9150539907251877609496) (lf 17248559289) (lf 17248559289)) (node (lf 843877) (lf 927851481917931592) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 7010510423617259749390) (lf 3187075) (lf 3187075))) (node (node (lf 30239724199943) (lf 1008919572671742019) (lf 30239724199943) (lf 30239724199943)) (node (lf 8560226109437932765320) (lf 136347495825438) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7584161865) (lf 950356289807319082) (lf 7584161865) (lf 7584161865)) (node (lf 3350935) (lf 1044925280483246116) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3506557) (lf 7674674293757002055728) (lf 4630585349)) (node (lf 1378131176212152338) (lf 123157785739360) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 1008921229322191048) (lf 1008918473160097838) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 66528306159701) (lf 7674593206973476683784) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 147339658502148) (lf 107214597963806) (lf 1153051259327840312) (lf 147339658502148)) (node (lf 16711622839) (lf 927825091356901400) (lf 16711622839) (lf 16711622839)) (node (lf 761931) (lf 112162669199436) (lf 761931) (lf 761931)) (node (lf 2056315) (lf 140748494503948) (lf 2056315) (lf 2056315))) (node (node (lf 10330573028832560988168) (lf 123157785895008) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 97926681115941660810297348) (lf 100059182383134) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 1008922872280514644) (lf 1990891) (lf 1990891)) (node (lf 3326221) (lf 140747018305550) (lf 3326221) (lf 3326221))) (node (node (lf 7046897703) (lf 1135043458626453624) (lf 7046897703) (lf 7046897703)) (node (lf 59928820162629) (lf 1116992774689718326) (lf 59928820162629) (lf 59928820162629)) (node (lf 109412288176133265261412394) (lf 1062965522348212272) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3375437) (lf 9003074047650059616292) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4764803079) (lf 100065222352950) (lf 8560172052492199690288) (lf 4764803079)) (node (lf 16443138197) (lf 1117002668415320136) (lf 16443138197) (lf 16443138197)) (node (lf 102762089264516544363790356) (lf 102266796113974) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104933028053) (lf 8707655911099364409352) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 114908697059465) (lf 105564659540032) (lf 140751447654460) (lf 114908697059465)) (node (lf 21206925373) (lf 864793393237590040) (lf 21206925373) (lf 21206925373)) (node (lf 2056395) (lf 7527172407557188288576) (lf 2056395) (lf 2056395)) (node (lf 14020088513050675347516) (lf 101159096745996) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12550627467) (lf 927848738507571264) (lf 12550627467) (lf 12550627467)) (node (lf 15503794375) (lf 1116992771199516702) (lf 15503794375) (lf 15503794375)) (node (lf 15906709733) (lf 116007604027400) (lf 15906709733) (lf 15906709733)) (node (lf 3440927) (lf 140747420958740) (lf 3440927) (lf 3440927))) (node (node (lf 10994736874783047434250) (lf 9664053278) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 130306960629957) (lf 1116998272247857216) (lf 130306960629957) (lf 130306960629957)) (node (lf 13429788193594314358860) (lf 116012436029500) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3391835) (lf 8560090982201348735014) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1677795333) (lf 116561319952468) (lf 1153051258790969392) (lf 1677795333)) (node (lf 93696104730989123407855654) (lf 123154966904928) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777863) (lf 918834387058524214) (lf 1777863) (lf 1777863)) (node (lf 2023667) (lf 936823494652952584) (lf 2023667) (lf 2023667))) (node (node (lf 1220629) (lf 123151745138723) (lf 1153055657777070142) (lf 1220629)) (node (lf 1581121) (lf 9298023787849274884120) (lf 1581121) (lf 1581121)) (node (lf 1810645) (lf 9150512907644345892928) (lf 1810645) (lf 1810645)) (node (lf 17248936127) (lf 936856480001851404) (lf 17248936127) (lf 17248936127))) (node (node (lf 123158188458128) (lf 918844288233209928) (lf 123158188458128) (lf 123158188458128)) (node (lf 99135754527527676485877768) (lf 918844280247222302) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577798375) (lf 17181597708) (lf 16577798375) (lf 16577798375)) (node (lf 3309867) (lf 7010555471708161441828) (lf 3309867) (lf 3309867))) (node (node (lf 129754184655018) (lf 109962706681928) (lf 129754184655018) (lf 129754184655018)) (node (lf 131405666967751) (lf 138550008840304) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856929839) (lf 1099005866588143720) (lf 62129856929839) (lf 62129856929839)) (node (lf 3457387) (lf 8560226090190170095654) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1138823) (lf 3375481) (lf 8560145027595900534826) (lf 1138823)) (node (lf 91277957943850287122169870) (lf 900819990696493110) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12396644407632502292552) (lf 927847081589604398) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 13577312605488510992432) (lf 6789140484234552836104) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2885804043) (lf 864774695634100248) (lf 8707746009480191049784) (lf 2885804043)) (node (lf 4362543159) (lf 102266125352984) (lf 4362543159) (lf 4362543159)) (node (lf 15101272277) (lf 105565599432768) (lf 15101272277) (lf 15101272277)) (node (lf 136905641238713) (lf 1153049057083326472) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3691241495) (lf 1135007169977540662) (lf 1153055660595642472) (lf 3691241495)) (node (lf 565315) (lf 9298167903037351002136) (lf 565315) (lf 565315)) (node (lf 942187) (lf 8265069198701746569292) (lf 942187) (lf 942187)) (node (lf 3260675) (lf 765690006005432334) (lf 3260675) (lf 3260675))) (node (node (lf 126456052375714) (lf 116555749425219) (lf 126456052375714) (lf 126456052375714)) (node (lf 1663051) (lf 12483657774) (lf 1663051) (lf 1663051)) (node (lf 1117020816129425608) (lf 950363986388828202) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3473729) (lf 8707718976887310499876) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483200005) (lf 13086605347) (lf 9002839867066505691184) (lf 2483200005)) (node (lf 12550856883) (lf 900825488254632000) (lf 12550856883) (lf 12550856883)) (node (lf 1008921229187940496) (lf 1008922871206674478) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 66528306045013) (lf 6494019600652427411464) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 25840603750407) (lf 113262784528414) (lf 936853181466918972) (lf 25840603750407)) (node (lf 16711688377) (lf 1116976278525034520) (lf 16711688377) (lf 16711688377)) (node (lf 679963) (lf 113262180827214) (lf 679963) (lf 679963)) (node (lf 16980599027) (lf 1062942977795899404) (lf 16980599027) (lf 16980599027))) (node (node (lf 10268876937) (lf 12483166275) (lf 10268876937) (lf 10268876937)) (node (lf 112713432342661) (lf 112155286683678) (lf 112713432342661) (lf 112713432342661)) (node (lf 8929278100447367282850) (lf 9298276022413756923988) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178773) (lf 8707800029585975410702) (lf 3178773) (lf 3178773))) (node (node (lf 7046832165) (lf 819738704729260056) (lf 7046832165) (lf 7046832165)) (node (lf 59929625468941) (lf 112162669690956) (lf 59929625468941) (lf 59929625468941)) (node (lf 15906726059) (lf 950367285460631602) (lf 15906726059) (lf 15906726059)) (node (lf 3457359) (lf 7231889380094826070054) (lf 3457359) (lf 3457359)))) (node (node (node (lf 10134560903) (lf 12483428419) (lf 1153029268558086192) (lf 10134560903)) (node (lf 16443023509) (lf 1008918476381487180) (lf 16443023509) (lf 16443023509)) (node (lf 9003002018649834406084) (lf 7527136373262611120182) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664461525) (lf 8560090965708674318344) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11879456905) (lf 136350985551907) (lf 1071986461069115452) (lf 11879456905)) (node (lf 21207416893) (lf 954865385785163800) (lf 21207416893) (lf 21207416893)) (node (lf 6510321749) (lf 900825486107148352) (lf 6510321749) (lf 6510321749)) (node (lf 141304224768237) (lf 1044936275599491084) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 10551960965571011592206) (lf 1008911876090232867) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15503777927) (lf 112162668904478) (lf 15503777927) (lf 15503777927)) (node (lf 16443613413) (lf 1098994316682887176) (lf 16443613413) (lf 16443613413)) (node (lf 3178789) (lf 6567788577942053109796) (lf 3178789) (lf 3178789))) (node (node (lf 129204227498123) (lf 109960827043870) (lf 129204227498123) (lf 129204227498123)) (node (lf 1062970472298815690) (lf 927853684967718988) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 139104127590605) (lf 17181597756) (lf 139104127590605) (lf 139104127590605)) (node (lf 3408225) (lf 8560118003799113007142) (lf 3408225) (lf 3408225)))) (node (node (node (lf 110510650499207) (lf 9664593955) (lf 1062947375842558002) (lf 110510650499207)) (node (lf 105015777091763) (lf 138548129792112) (lf 105015777091763) (lf 105015777091763)) (node (lf 2023635) (lf 9150512902146787754038) (lf 2023635) (lf 2023635)) (node (lf 16577781943) (lf 7674701293364533772296) (lf 16577781943) (lf 16577781943))) (node (node (lf 1243039678052057092) (lf 136352529055790) (lf 8707908145663846449220) (lf 1243039678052057092)) (node (lf 11806208975238779568176) (lf 9150485864056349065240) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 794719) (lf 9150539929242110165056) (lf 794719) (lf 794719)) (node (lf 140754267586750) (lf 1062963868517138444) (lf 140754267586750) (lf 140754267586750))) (node (node (lf 417827) (lf 1008916274136809539) (lf 417827) (lf 417827)) (node (lf 114912455614601) (lf 1117002666804314142) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911047) (lf 950352990869733412) (lf 16040911047) (lf 16040911047)) (node (lf 3227955) (lf 8781442902787499622436) (lf 3227955) (lf 3227955))) (node (node (lf 34637904994347) (lf 123156846215264) (lf 34637904994347) (lf 34637904994347)) (node (lf 1071971074416656582) (lf 918834384642424878) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 110620845065368920025317422) (lf 140753327775852) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3309933) (lf 8781695105466144456742) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1204363) (lf 3473785) (lf 8560226092389193351210) (lf 1204363)) (node (lf 62126769446959) (lf 100065222721590) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912858316945) (lf 1116998268757737518) (lf 114912858316945) (lf 114912858316945)) (node (lf 13577312604388730732592) (lf 8560027915313891016712) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11476885643) (lf 927831143637172248) (lf 8707800052675719594040) (lf 11476885643)) (node (lf 8120639543) (lf 94568201453592) (lf 8120639543) (lf 8120639543)) (node (lf 15101272265) (lf 927851486883987528) (lf 15101272265) (lf 15101272265)) (node (lf 141303956054201) (lf 792711602964119564) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12282159251) (lf 105565599064128) (lf 12282159251) (lf 12282159251)) (node (lf 1630403) (lf 12483657758) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 1008918474234003532) (lf 1925349) (lf 1925349)) (node (lf 3514795) (lf 8560081961807954444302) (lf 3514795) (lf 3514795))) (node (node (lf 3288653861) (lf 123152819290147) (lf 3288653861) (lf 3288653861)) (node (lf 13893214411) (lf 123156845821998) (lf 13893214411) (lf 13893214411)) (node (lf 136355080093896) (lf 1098994318964588586) (lf 136355080093896) (lf 136355080093896)) (node (lf 3178821) (lf 8560226089090658467876) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074084997) (lf 107212585435160) (lf 1044931877553012784) (lf 11074084997)) (node (lf 16308986035) (lf 1008911879311720512) (lf 16308986035) (lf 16308986035)) (node (lf 1745107) (lf 1135030259721961518) (lf 1745107) (lf 1745107)) (node (lf 13724936101522781798484) (lf 7674611221371986198536) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 113809185431691) (lf 13087146014) (lf 936856480001851452) (lf 113809185431691)) (node (lf 105015911211163) (lf 7379517368183718068248) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825608356753915930) (lf 1117009268303659092) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056427) (lf 855780690384781324) (lf 2056427) (lf 2056427))) (node (node (lf 7969822186296669536392) (lf 136352529596536) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 7822338331541218279556) (lf 136347495284766) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258181) (lf 1135043453861691504) (lf 7047258181) (lf 7047258181)) (node (lf 3375385) (lf 1153049057485979662) (lf 3375385) (lf 3375385))) (node (node (lf 3825606665) (lf 918817896531591192) (lf 3825606665) (lf 3825606665)) (node (lf 100344827939109294114947084) (lf 136351925502072) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846250155) (lf 950367285863284792) (lf 16846250155) (lf 16846250155)) (node (lf 3391829) (lf 7010555472807673069606) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11208351879) (lf 109960827043907) (lf 9002947953457562779696) (lf 11208351879)) (node (lf 134152365310100) (lf 954876380364570702) (lf 134152365310100) (lf 134152365310100)) (node (lf 729159) (lf 864791191529979958) (lf 729159) (lf 729159)) (node (lf 9298276040563618513108) (lf 7674674271766769500168) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 936845489248256136) (lf 12482797614) (lf 140753863868476) (lf 936845489248256136)) (node (lf 35738356211743) (lf 1135009370880311320) (lf 35738356211743) (lf 35738356211743)) (node (lf 8389369941) (lf 7822338327135587500096) (lf 8389369941) (lf 8389369941)) (node (lf 1153060609606975724) (lf 104457765879820) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 86441664369572064459407374) (lf 105560633008192) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 57729796874309) (lf 136351925075998) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 116010422517772) (lf 16443547813) (lf 16443547813)) (node (lf 3326245) (lf 7674593222366639472676) (lf 3326245) (lf 3326245))) (node (node (lf 8633913990596238000266) (lf 123154966773790) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 61028331806735) (lf 1117004869317623884) (lf 61028331806735) (lf 61028331806735)) (node (lf 1135037413930598604) (lf 950373883738456132) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3514795) (lf 936839987327369254) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110511187435657) (lf 136349106503747) (lf 882806686598266936) (lf 110511187435657)) (node (lf 101717107859607) (lf 819738698689265688) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023575) (lf 9150539923744552026166) (lf 2023575) (lf 2023575)) (node (lf 13872496543863466164312) (lf 1153025967338799112) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14295408787) (lf 864791188308672547) (lf 1153052359644790852) (lf 14295408787)) (node (lf 1441187618913452080) (lf 9298077831044803428376) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 12986944728738600517712) (lf 9298167925027583557696) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17249050873) (lf 1071986461069115404) (lf 17249050873) (lf 17249050873))) (node (node (lf 1466531) (lf 927853686511222860) (lf 1466531) (lf 1466531)) (node (lf 128107668906181) (lf 1135019264605519902) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870068535266164902) (lf 950356289538883622) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424567) (lf 8707664933691781955620) (lf 3424567) (lf 3424567))) (node (node (lf 61026184060967) (lf 100065222246446) (lf 61026184060967) (lf 61026184060967)) (node (lf 1071970524325265550) (lf 1116992771199516718) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 131407344877774) (lf 936823494652559368) (lf 131407344877774) (lf 131407344877774)) (node (lf 3342703) (lf 6789194546121779052586) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 155659) (lf 3482023) (lf 8560090984400371990570) (lf 155659)) (node (lf 61026049810471) (lf 116557896908846) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750412361) (lf 116560715481134) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856913457) (lf 6789041405042750504968) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 900803498022609030) (lf 89620398456856) (lf 140749836877880) (lf 900803498022609030)) (node (lf 105015642742935) (lf 927825091356770328) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385241) (lf 1135007169977909302) (lf 5973385241) (lf 5973385241)) (node (lf 136905775554793) (lf 8560226073697495678984) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1220741) (lf 954870335600754742) (lf 8781713142954398154832) (lf 1220741)) (node (lf 17248559295) (lf 9298086838244058185752) (lf 17248559295) (lf 17248559295)) (node (lf 17248821465) (lf 918844282663174216) (lf 17248821465) (lf 17248821465)) (node (lf 141304224751841) (lf 8707601871202370748430) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1026915284114751620) (lf 1135019269370642508) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107132035209) (lf 123152819290142) (lf 128107132035209) (lf 128107132035209)) (node (lf 7584161893) (lf 950373881725190182) (lf 7584161893) (lf 7584161893)) (node (lf 3277117) (lf 9002839860469435924516) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1089541) (lf 3391869) (lf 828759092486406192) (lf 1089541)) (node (lf 105564995944592) (lf 112162669461580) (lf 105564995944592) (lf 105564995944592)) (node (lf 114912724066449) (lf 109958679560238) (lf 114912724066449) (lf 114912724066449)) (node (lf 16846315699) (lf 6567788562548890320904) (lf 16846315699) (lf 16846315699))) (node (node (lf 1207006482449645572) (lf 11544059934) (lf 9003056044246666379320) (lf 1207006482449645572)) (node (lf 8120639513) (lf 864774695634190360) (lf 8120639513) (lf 8120639513)) (node (lf 16711884953) (lf 1135017069743407176) (lf 16711884953) (lf 16711884953)) (node (lf 9187586568371679461560) (lf 90163980304396) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10330428896601853558792) (lf 116560716128340) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 46734412128261) (lf 123156845821982) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990887) (lf 9150593980134220103758) (lf 1990887) (lf 1990887)) (node (lf 3244301) (lf 7231952417295469838350) (lf 3244301) (lf 3244301))) (node (node (lf 3288653833) (lf 136350381572208) (lf 3288653833) (lf 3288653833)) (node (lf 8634004080183119200394) (lf 918834391085056054) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960491) (lf 950367285326413872) (lf 7449960491) (lf 7449960491)) (node (lf 3424585) (lf 8781695104366632828964) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1105927) (lf 13087637648) (lf 8560145030894435418160) (lf 1105927)) (node (lf 16443187379) (lf 927851484065415240) (lf 16443187379) (lf 16443187379)) (node (lf 64327672045637) (lf 918836590779400246) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980549875) (lf 7231916385199915925512) (lf 16980549875) (lf 16980549875))) (node (node (lf 113259295359110) (lf 13087752364) (lf 1044949469739221052) (lf 113259295359110)) (node (lf 1126004372998078618) (lf 819738702581776408) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1728715) (lf 136351925076080) (lf 1728715) (lf 1728715)) (node (lf 68727732084797) (lf 1071953475719790604) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1269899) (lf 918839882200645667) (lf 1269899) (lf 1269899)) (node (lf 5302198343) (lf 954863182198259742) (lf 5302198343) (lf 5302198343)) (node (lf 7852564549) (lf 950356287525617672) (lf 7852564549) (lf 7852564549)) (node (lf 3522841) (lf 7674638249566820237332) (lf 3522841) (lf 3522841))) (node (node (lf 1400875) (lf 1116976280136253464) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 954868685662224448) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930637) (lf 1098994319904112696) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490135) (lf 9002803832771928522790) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1122313) (lf 113259361976387) (lf 1153049059767681072) (lf 1122313)) (node (lf 34638441930791) (lf 116557897138260) (lf 34638441930791) (lf 34638441930791)) (node (lf 974871) (lf 9298059833138968330294) (lf 974871) (lf 974871)) (node (lf 2040055) (lf 1153022668803866632) (lf 2040055) (lf 2040055))) (node (node (lf 10134659219) (lf 109964249595950) (lf 8707800055974254477374) (lf 10134659219)) (node (lf 12953575607) (lf 8265006119719660945432) (lf 12953575607) (lf 12953575607)) (node (lf 1843421) (lf 7822347334334842257472) (lf 1843421) (lf 1843421)) (node (lf 17249034479) (lf 882809985133166604) (lf 17249034479) (lf 17249034479))) (node (node (lf 1843345) (lf 1135012667535654947) (lf 1843345) (lf 1843345)) (node (lf 99135164195684672269221896) (lf 105560632983582) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449927719) (lf 127557509644300) (lf 7449927719) (lf 7449927719)) (node (lf 3195179) (lf 6567806592340562624548) (lf 3195179) (lf 3195179))) (node (node (lf 130304007577765) (lf 100067102031926) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644899552838074382) (lf 1117015864433901664) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1135037413527748780) (lf 1062965524495695952) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3309923) (lf 8707718977986822127654) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1204357) (lf 3228021) (lf 1071950177185005610) (lf 1204357)) (node (lf 34637770711055) (lf 138548129792046) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843418185) (lf 138550948364334) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722499121) (lf 7674512142180183867400) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1812045835) (lf 83565971005464) (lf 1153025970560024632) (lf 1812045835)) (node (lf 9076626847213796245654) (lf 1116976278524903448) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901705) (lf 927847088837476416) (lf 8120901705) (lf 8120901705)) (node (lf 141303956283609) (lf 1153035862943596552) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1237015) (lf 107214598438966) (lf 8781713156148537688168) (lf 1237015)) (node (lf 17248559281) (lf 9298113859841822457880) (lf 17248559281) (lf 17248559281)) (node (lf 876645) (lf 8265096218100487585864) (lf 876645) (lf 876645)) (node (lf 3219847) (lf 7674593210272011567118) (lf 3219847) (lf 3219847))) (node (node (lf 88859811120685952352403462) (lf 1008919579315667022) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8560262138234951729288) (lf 138546787516446) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8121032777) (lf 950357389318963242) (lf 8121032777) (lf 8121032777)) (node (lf 3375425) (lf 1062939679261163556) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409392645) (lf 3539325) (lf 8560118009296671146032) (lf 1409392645)) (node (lf 1378164161762451490) (lf 12483428464) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 941365585509941392) (lf 112157702848558) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 68727329415253) (lf 8560036922513145774088) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1171471) (lf 13087752222) (lf 1153052358839484472) (lf 1171471)) (node (lf 136902151184567) (lf 954846689523777560) (lf 136902151184567) (lf 136902151184567)) (node (lf 1007709) (lf 1117004870257147980) (lf 1007709) (lf 1007709)) (node (lf 8389615731) (lf 792724797103849484) (lf 8389615731) (lf 8389615731))) (node (node (lf 10330573028832560971784) (lf 123157785346115) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 97926681115943859833552900) (lf 12482625566) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 9150593983432754987092) (lf 1925315) (lf 1925315)) (node (lf 3162383) (lf 8707745986390446866446) (lf 3162383) (lf 3162383))) (node (node (lf 7046750217) (lf 83572547633176) (lf 7046750217) (lf 7046750217)) (node (lf 44535388872717) (lf 1135007173199233078) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 1098994319367241776) (lf 16040960235) (lf 16040960235)) (node (lf 3391821) (lf 1153051257985663012) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2617368583) (lf 107214598701110) (lf 8707746005082144538672) (lf 2617368583)) (node (lf 12416491669) (lf 1135017066924834888) (lf 12416491669) (lf 12416491669)) (node (lf 102762974726248130400632852) (lf 1116994974384062518) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980582645) (lf 8781442887394336833544) (lf 16980582645) (lf 16980582645))) (node (node (lf 11879456911) (lf 107215270019136) (lf 1062977062656868412) (lf 11879456911)) (node (lf 173731159212093) (lf 900822190256619544) (lf 173731159212093) (lf 173731159212093)) (node (lf 1663131) (lf 7600959383852160712768) (lf 1663131) (lf 1663131)) (node (lf 14020088513050675216444) (lf 855785088431357964) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1269909) (lf 954868679756480547) (lf 1269909) (lf 1269909)) (node (lf 13490512007) (lf 1135007169977434142) (lf 13490512007) (lf 13490512007)) (node (lf 16443580645) (lf 950367282642059272) (lf 16443580645) (lf 16443580645)) (node (lf 3473695) (lf 1153051256911921172) (lf 3473695) (lf 3473695))) (node (node (lf 1342130965958639626) (lf 100065222246430) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8707854109071898132676) (lf 1135012670757371968) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639757) (lf 127557509644348) (lf 139104127639757) (lf 139104127639757)) (node (lf 3440987) (lf 828753594928267302) (lf 3440987) (lf 3440987)))) (node (node (node (lf 40133852209157) (lf 123156242235488) (lf 9003083061446384140336) (lf 40133852209157)) (node (lf 93696104730989123407855638) (lf 1117015862554853472) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2023641) (lf 9150503894947532996662) (lf 2023641) (lf 2023641)) (node (lf 16577880247) (lf 1044909887320457224) (lf 16577880247) (lf 16577880247))) (node (node (lf 46730922074131) (lf 123151745310766) (lf 8560226106682844512324) (lf 46730922074131)) (node (lf 35738356260921) (lf 7527172385566955733016) (lf 35738356260921) (lf 35738356260921)) (node (lf 16980353229) (lf 9298086860234290741312) (lf 16980353229) (lf 16980353229)) (node (lf 16846282943) (lf 1044942872669356044) (lf 16846282943) (lf 16846282943))) (node (node (lf 303139) (lf 927851487487967304) (lf 303139) (lf 303139)) (node (lf 99135754527527676485861384) (lf 927851479636181022) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257863) (lf 950352989393338382) (lf 15638257863) (lf 15638257863)) (node (lf 3326251) (lf 7231916400593078714404) (lf 3326251) (lf 3326251))) (node (node (lf 129753983303844) (lf 112161729937484) (lf 129753983303844) (lf 129753983303844)) (node (lf 131405666967695) (lf 1135043457082949752) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856897103) (lf 140753058463827) (lf 62129856897103) (lf 62129856897103)) (node (lf 3178861) (lf 8707800042780114944038) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1204359) (lf 3408249) (lf 1153025969620500522) (lf 1204359)) (node (lf 1450033) (lf 918834389206007862) (lf 1450033) (lf 1450033)) (node (lf 12396716465226540220488) (lf 954868679756480558) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 111225344864161882050265136) (lf 738665109706276872) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10403045515) (lf 864780748853870616) (lf 8781532985775163473976) (lf 10403045515)) (node (lf 35737953558553) (lf 864785696656195608) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564368585) (lf 1116998273187381312) (lf 14564368585) (lf 14564368585)) (node (lf 136905641107641) (lf 8781713103371979554824) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10268893331) (lf 1135014320695902262) (lf 1153052362329145452) (lf 10268893331)) (node (lf 581699) (lf 1134990677303492632) (lf 581699) (lf 581699)) (node (lf 876611) (lf 8265096220299510841420) (lf 876611) (lf 876611)) (node (lf 3285391) (lf 792711603769704462) (lf 3285391) (lf 3285391))) (node (node (lf 126455045701766) (lf 116561319690324) (lf 126455045701766) (lf 126455045701766)) (node (lf 5302231115) (lf 105564659515438) (lf 5302231115) (lf 5302231115)) (node (lf 136355080093924) (lf 950367284923760682) (lf 136355080093924) (lf 136355080093924)) (node (lf 3506497) (lf 1153025969217847332) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630683653) (lf 83572547674136) (lf 1153022671488221232) (lf 4630683653)) (node (lf 12282388627) (lf 918839886764146752) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 116555749425198) (lf 1728595) (lf 1728595)) (node (lf 68727329300565) (lf 6789167505832317108232) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 43432789794823) (lf 116561319460894) (lf 1044939574134423612) (lf 43432789794823)) (node (lf 16711622809) (lf 1134990677302951960) (lf 16711622809) (lf 16711622809)) (node (lf 1007691) (lf 1117005969768775758) (lf 1007691) (lf 1007691)) (node (lf 16980599019) (lf 1098971775351734284) (lf 16980599019) (lf 16980599019))) (node (node (lf 101715094446217) (lf 13087752304) (lf 101715094446217) (lf 101715094446217)) (node (lf 117111478853765) (lf 116553870065694) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876069) (lf 1117015860944175200) (lf 1876069) (lf 1876069)) (node (lf 3227925) (lf 8781587005880947834894) (lf 3227925) (lf 3227925))) (node (node (lf 3825508361) (lf 102264783110168) (lf 3825508361) (lf 3825508361)) (node (lf 100344827939109294114947140) (lf 116560716202068) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846282987) (lf 1044951123972915250) (lf 16846282987) (lf 16846282987)) (node (lf 3490127) (lf 8560054953404329705510) (lf 3490127) (lf 3490127)))) (node (node (node (lf 11208302727) (lf 13087752336) (lf 8560226095687728234544) (lf 11208302727)) (node (lf 101167016476820) (lf 112159850627148) (lf 101167016476820) (lf 101167016476820)) (node (lf 8117540287063797563540) (lf 7600923349557583544374) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16980549861) (lf 828737102253850632) (lf 16980549861) (lf 16980549861))) (node (node (lf 14026940553) (lf 136350985551939) (lf 1099008059235991612) (lf 14026940553)) (node (lf 173731159212093) (lf 1008908581313708056) (lf 173731159212093) (lf 173731159212093)) (node (lf 6510321741) (lf 9150485886046581620800) (lf 6510321741) (lf 6510321741)) (node (lf 141304224719085) (lf 1062950674377408524) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10551960982613777399830) (lf 1008911876090257472) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1646665) (lf 116560715481118) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 116009617113100) (lf 15906676933) (lf 15906676933)) (node (lf 3227941) (lf 6789149506826970382372) (lf 3227941) (lf 3227941))) (node (node (lf 837764100167843978) (lf 112159850332190) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1062970472097464516) (lf 954875282731991116) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104127590573) (lf 17180647484) (lf 139104127590573) (lf 139104127590573)) (node (lf 3440993) (lf 8707691956389057855526) (lf 3440993) (lf 3440993)))) (node (node (node (lf 110511187370119) (lf 9664593987) (lf 140749434224690) (lf 110511187370119)) (node (lf 101717107957927) (lf 1135043455203901560) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728663) (lf 9298086854736732602422) (lf 1728663) (lf 1728663)) (node (lf 2039929) (lf 8560145008904202862600) (lf 2039929) (lf 2039929))) (node (node (lf 1243039678253408260) (lf 138551552344110) (lf 9003056050843736145988) (lf 1243039678253408260)) (node (lf 1441187619047702584) (lf 7822338305145354944536) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778319) (lf 9298113881832055013440) (lf 778319) (lf 778319)) (node (lf 140754267521214) (lf 140751447654412) (lf 140754267521214) (lf 140754267521214))) (node (node (lf 1351843) (lf 109964249923656) (lf 1351843) (lf 1351843)) (node (lf 128106595147913) (lf 954875276826345502) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 950356289404665892) (lf 16040911015) (lf 16040911015)) (node (lf 3277107) (lf 9002803831672416895012) (lf 3277107) (lf 3277107))) (node (node (lf 26941189349391) (lf 11543904368) (lf 26941189349391) (lf 26941189349391)) (node (lf 936862535504150670) (lf 954863182198259758) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 13503516619794991923246) (lf 140753864646772) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3342701) (lf 1153049059096592422) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1335435) (lf 3506553) (lf 1153035865225297962) (lf 1335435)) (node (lf 7583834161) (lf 1116992772810670134) (lf 7583834161) (lf 7583834161)) (node (lf 123709085573321) (lf 1135012667535654958) (lf 123709085573321) (lf 123709085573321)) (node (lf 1990771) (lf 8707601867903835865096) (lf 1990771) (lf 1990771))) (node (node (lf 13624500363) (lf 927848735823216664) (lf 8781587028970692018232) (lf 13624500363)) (node (lf 66524279136281) (lf 1116987275789402136) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711950553) (lf 954873084648259656) (lf 16711950553) (lf 16711950553)) (node (lf 136904835801273) (lf 828740400519954444) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12282159239) (lf 107215270133824) (lf 12282159239) (lf 12282159239)) (node (lf 1663171) (lf 105564659515422) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 9150593979034708475980) (lf 1990885) (lf 1990885)) (node (lf 3547567) (lf 8707655914397899292686) (lf 3547567) (lf 3547567))) (node (node (lf 3825524773) (lf 123152819290179) (lf 3825524773) (lf 3825524773)) (node (lf 15772262603) (lf 136350985551918) (lf 15772262603) (lf 15772262603)) (node (lf 136355080077512) (lf 950357389721616432) (lf 136355080077512) (lf 136355080077512)) (node (lf 3227973) (lf 8707800041680603316260) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221568645) (lf 10939924510) (lf 1062946276330930224) (lf 13221568645)) (node (lf 133603213631667) (lf 105562780860480) (lf 133603213631667) (lf 133603213631667)) (node (lf 1728707) (lf 136347495825454) (lf 1728707) (lf 1728707)) (node (lf 13724936103172250566740) (lf 8560054936911655288840) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 113809185431687) (lf 136352529055774) (lf 1044942872669356092) (lf 113809185431687)) (node (lf 138001528610987) (lf 7527091320773662916632) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810643) (lf 1135023666813173844) (lf 1810643) (lf 1810643)) (node (lf 2056379) (lf 882802288551657484) (lf 2056379) (lf 2056379))) (node (node (lf 1269787) (lf 138550948364323) (lf 1269787) (lf 1269787)) (node (lf 8412634141899923931268) (lf 102266795638814) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258149) (lf 116010825539640) (lf 7047258149) (lf 7047258149)) (node (lf 3408153) (lf 8781713106670514438158) (lf 3408153) (lf 3408153))) (node (node (lf 7046897713) (lf 927825095786348568) (lf 7046897713) (lf 7046897713)) (node (lf 100344827939107644646129676) (lf 138550948757628) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15772246187) (lf 950373882933149752) (lf 15772246187) (lf 15772246187)) (node (lf 3473749) (lf 7231916401692590342182) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13355835527) (lf 109964250185800) (lf 1153035865627951152) (lf 13355835527)) (node (lf 134152767963284) (lf 1008919575893114958) (lf 134152767963284) (lf 134152767963284)) (node (lf 974937) (lf 9150449851752004452406) (lf 974937) (lf 974937)) (node (lf 2023543) (lf 8560117987306438590472) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 13087752238) (lf 7674728344649111994430) (lf 1204243)) (node (lf 35738356146207) (lf 7379562404179991855128) (lf 35738356146207) (lf 35738356146207)) (node (lf 8389369933) (lf 8265060184905422045248) (lf 8389369933) (lf 8389369933)) (node (lf 1153060609606975708) (lf 114354578489356) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1253521) (lf 107215269527616) (lf 1253521) (lf 1253521)) (node (lf 44535120437257) (lf 138550948364318) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 116010825220108) (lf 15369543845) (lf 15369543845)) (node (lf 3211559) (lf 8560036937906308562980) (lf 3211559) (lf 3211559))) (node (node (lf 1053944578863022218) (lf 9664593950) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100949364644900102929465414) (lf 1008919577772163150) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135037413930598572) (lf 1044951125180874820) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3539297) (lf 1044926379994873894) (lf 3539297) (lf 3539297)))) (node (node (node (lf 684626317392527492) (lf 136352529252472) (lf 936849882932019256) (lf 684626317392527492)) (node (lf 135802102669479) (lf 102264782176280) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108004269683425430) (lf 9298113876334496874550) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 13872496543863466164280) (lf 7674728314962298044424) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1253525) (lf 864791188510081078) (lf 1153055658179723332) (lf 1253525)) (node (lf 106115691389105) (lf 7822347312344609701912) (lf 106115691389105) (lf 106115691389105)) (node (lf 12986944728738600517712) (lf 1116998268758130752) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17249050849) (lf 140753326931980) (lf 17249050849) (lf 17249050849))) (node (node (lf 1351717) (lf 1008918479804039244) (lf 1351717) (lf 1351717)) (node (lf 119310502109321) (lf 1008919572671741982) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 950357389050527782) (lf 1908841) (lf 1908841)) (node (lf 3473719) (lf 7674674287159932289060) (lf 3473719) (lf 3473719))) (node (node (lf 34637904994319) (lf 12483428398) (lf 34637904994319) (lf 34637904994319)) (node (lf 1712209) (lf 1135007169977434158) (lf 1712209) (lf 1712209)) (node (lf 62129856946281) (lf 1044909887320064008) (lf 62129856946281) (lf 62129856946281)) (node (lf 3375473) (lf 792726996932493354) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506545) (lf 7231952432688632627242) (lf 77978150488493595035746308)) (node (lf 34637770743823) (lf 123154966773806) (lf 34637770743823) (lf 34637770743823)) (node (lf 62127843434569) (lf 123157785346094) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856716849) (lf 7674485120582419595272) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 900803498022609028) (lf 107212584501272) (lf 7231979461982978293816) (lf 900803498022609028)) (node (lf 7010591510958326464662) (lf 954846689523646488) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288969) (lf 9298276005921082507318) (lf 6510288969) (lf 6510288969)) (node (lf 141303956300009) (lf 8707800026287440527368) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14295408773) (lf 1008906378532012067) (lf 1153051260938453072) (lf 14295408773)) (node (lf 12953526449) (lf 8265096191712208519192) (lf 12953526449) (lf 12953526449)) (node (lf 17248821457) (lf 9150503904843137646664) (lf 17248821457) (lf 17248821457)) (node (lf 1157563659344150720) (lf 6494001589552452780046) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 1368103) (lf 954876383787122766) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769540) (lf 1117015860944044062) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642313) (lf 1062965521677123622) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309885) (lf 1153022670682914852) (lf 3309885) (lf 3309885)))) (node (node (node (lf 872488965) (lf 3416479) (lf 7010591507102250238000) (lf 872488965)) (node (lf 12886352016) (lf 113262181089358) (lf 12886352016) (lf 12886352016)) (node (lf 123709085556881) (lf 927853678659469358) (lf 123709085556881) (lf 123709085556881)) (node (lf 9224480056519836713138) (lf 6789149491433807593480) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 147339658502154) (lf 13086605342) (lf 1153049060304551992) (lf 147339658502154)) (node (lf 12953526455) (lf 900803493190025240) (lf 12953526455) (lf 12953526455)) (node (lf 9150593986187708924056) (lf 954875283671515212) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 9445854497302006923448) (lf 936838887815544844) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10330573011789929414664) (lf 116561320296532) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 97926090784102505085681668) (lf 11543642142) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892547) (lf 9298167932724164952142) (lf 1892547) (lf 1892547)) (node (lf 3260685) (lf 1062927584633257998) (lf 3260685) (lf 3260685))) (node (node (lf 7046832167) (lf 136352529055856) (lf 7046832167) (lf 7046832167)) (node (lf 1679437) (lf 954863188104085558) (lf 1679437) (lf 1679437)) (node (lf 8255266859) (lf 950373882396278832) (lf 8255266859) (lf 8255266859)) (node (lf 3457353) (lf 1153049058962374692) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1006706695) (lf 9664225326) (lf 8707718983484380266544) (lf 1006706695)) (node (lf 12013838485) (lf 1008916277358231624) (lf 12013838485) (lf 12013838485)) (node (lf 64327135043605) (lf 954865387798429750) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662549) (lf 7674638242969750470664) (lf 16443662549) (lf 16443662549))) (node (node (lf 9731956873) (lf 105564659515427) (lf 1062963868517138492) (lf 9731956873)) (node (lf 1126004372998013082) (lf 9150404799263056248856) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2056403) (lf 138550948364400) (lf 2056403) (lf 2056403)) (node (lf 68727329366077) (lf 1098975073886666764) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1532059) (lf 918839882200670272) (lf 1532059) (lf 1532059)) (node (lf 4899528711) (lf 1008906378532012062) (lf 4899528711) (lf 4899528711)) (node (lf 7852564517) (lf 950357387037261832) (lf 7852564517) (lf 7852564517)) (node (lf 3359007) (lf 1153022669609173012) (lf 3359007) (lf 3359007))) (node (node (lf 1342097980609806346) (lf 1134990678645768216) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 130306155323589) (lf 1008911881190768704) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429734148749317144652) (lf 140751649833016) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3539287) (lf 1153018272770555942) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1677795335) (lf 113262785069134) (lf 8781713125362212110384) (lf 1677795335)) (node (lf 34638307680295) (lf 1117009265485086804) (lf 34638307680295) (lf 34638307680295)) (node (lf 103367511432038938879508502) (lf 7822338321638029361206) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16712130791) (lf 855758700152324104) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013707411) (lf 112163272884270) (lf 8781695118660283990078) (lf 12013707411)) (node (lf 12819325111) (lf 864774698855563288) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 8265069192104676802624) (lf 14832804045) (lf 14832804045)) (node (lf 17249034431) (lf 936853181466918924) (lf 17249034431) (lf 17249034431))) (node (node (lf 1843393) (lf 1135012667535679552) (lf 1843393) (lf 1843393)) (node (lf 99135754491495030974873608) (lf 1116998268757737502) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 6912794663) (lf 129756532932620) (lf 6912794663) (lf 6912794663)) (node (lf 3244331) (lf 6789194542823244169252) (lf 3244331) (lf 3244331))) (node (node (lf 96768634470564) (lf 12483657872) (lf 96768634470564) (lf 96768634470564)) (node (lf 131405666967755) (lf 1135030262943416416) (lf 131405666967755) (lf 131405666967755)) (node (lf 1957999) (lf 1098994321514725456) (lf 1957999) (lf 1957999)) (node (lf 3342691) (lf 8560172046994641551398) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1335429) (lf 3277173) (lf 140748897353770) (lf 1335429)) (node (lf 61027123585063) (lf 102266796376118) (lf 61027123585063) (lf 61027123585063)) (node (lf 62128917192781) (lf 900825483422728238) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129454063665) (lf 6125057697579801018376) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2885787659) (lf 107212584632344) (lf 7674728341350577111096) (lf 2885787659)) (node (lf 9076653869361651826838) (lf 1134990677302820888) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973286937) (lf 954868686601748544) (lf 5973286937) (lf 5973286937)) (node (lf 141303956283577) (lf 8707908112678497615880) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 2080579607) (lf 1116999922186387510) (lf 1153051262549065832) (lf 2080579607)) (node (lf 1153027620231119024) (lf 1008889886931681304) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 942181) (lf 9150593976835685220424) (lf 942181) (lf 942181)) (node (lf 3227907) (lf 8707610878401625505806) (lf 3227907) (lf 3227907))) (node (node (lf 127005875298439) (lf 1117005970372755534) (lf 127005875298439) (lf 127005875298439)) (node (lf 8560262142083443769480) (lf 1135043453861691422) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835915977) (lf 950360687853895722) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408193) (lf 140748494700580) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 8707691961886615994416) (lf 2483134469)) (node (lf 11289920813158002606098) (lf 136351925272696) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1008921229322190992) (lf 1008919572671741998) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 68727597867109) (lf 8781397851398063046664) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 25840603750411) (lf 109964249595934) (lf 1153055657374416952) (lf 25840603750411)) (node (lf 136901614297241) (lf 1008889885857529880) (lf 136901614297241) (lf 136901614297241)) (node (lf 761883) (lf 1135019268766662732) (lf 761883) (lf 761883)) (node (lf 8389615723) (lf 792726996127137804) (lf 8389615723) (lf 8389615723))) (node (node (lf 84122774184073) (lf 123158390063200) (lf 84122774184073) (lf 84122774184073)) (node (lf 117111747322053) (lf 105557411610654) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925283) (lf 9298167936022699835476) (lf 1925283) (lf 1925283)) (node (lf 3211535) (lf 1153029266276384782) (lf 3211535) (lf 3211535))) (node (node (lf 3825606693) (lf 94568201715736) (lf 3825606693) (lf 3825606693)) (node (lf 59928820162573) (lf 105565599924288) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846266603) (lf 140751649767472) (lf 16846266603) (lf 16846266603)) (node (lf 3457357) (lf 1153055656032239652) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4764852231) (lf 12483428387) (lf 8781532981377116962864) (lf 4764852231)) (node (lf 16443187365) (lf 927853683088670796) (lf 16443187365) (lf 16443187365)) (node (lf 134704738771141) (lf 1135009372893577270) (lf 134704738771141) (lf 134704738771141)) (node (lf 16712114405) (lf 1153018270757289992) (lf 16712114405) (lf 16712114405))) (node (node (lf 14026940559) (lf 112161730093132) (lf 1071984262045827132) (lf 14026940559)) (node (lf 173731159212093) (lf 918836588766134296) (lf 173731159212093) (lf 173731159212093)) (node (lf 2056347) (lf 7822320312737077985344) (lf 2056347) (lf 2056347)) (node (lf 14020088513050138345532) (lf 882806686598234124) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1810581) (lf 954868685058244672) (lf 1810581) (lf 1810581)) (node (lf 15503843527) (lf 105565599039518) (lf 15503843527) (lf 15503843527)) (node (lf 15638241477) (lf 950373879711924232) (lf 15638241477) (lf 15638241477)) (node (lf 3490079) (lf 6272640672762163413028) (lf 3490079) (lf 3490079))) (node (node (lf 102815948431499) (lf 12483428382) (lf 102815948431499) (lf 102815948431499)) (node (lf 990906280989769924) (lf 1008916279237279816) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 139104127639725) (lf 129756532932668) (lf 139104127639725) (lf 139104127639725)) (node (lf 3318163) (lf 7231952430489609371686) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4899151881) (lf 123154966773827) (lf 1153052358302613552) (lf 4899151881)) (node (lf 93696104703966975552176150) (lf 1135030261064368224) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1777815) (lf 9298077847537477845046) (lf 1777815) (lf 1777815)) (node (lf 2023655) (lf 1062924286098374664) (lf 2023655) (lf 2023655))) (node (node (lf 46730922074117) (lf 123158389325870) (lf 8707800059272789360708) (lf 46730922074117)) (node (lf 35738356260913) (lf 7600959361861928157208) (lf 35738356260913) (lf 35738356260913)) (node (lf 1810637) (lf 8265096213702441074752) (lf 1810637) (lf 1810637)) (node (lf 16577847487) (lf 140750642249740) (lf 16577847487) (lf 16577847487))) (node (node (lf 319523) (lf 954873085252239432) (lf 319523) (lf 319523)) (node (lf 128106595147973) (lf 1008916274136809502) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 140751649488910) (lf 15638257831) (lf 15638257831)) (node (lf 3522863) (lf 7674638258362913259556) (lf 3522863) (lf 3522863))) (node (node (lf 129754184655012) (lf 113261241565262) (lf 129754184655012) (lf 129754184655012)) (node (lf 113813078204559) (lf 102266795638830) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856700463) (lf 140753059340392) (lf 62129856700463) (lf 62129856700463)) (node (lf 3244397) (lf 1153035864956862502) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1335431) (lf 3424633) (lf 7674728333653995716650) (lf 1335431)) (node (lf 4362477615) (lf 954863186225037366) (lf 4362477615) (lf 4362477615)) (node (lf 114912858317001) (lf 1008911876090232878) (lf 114912858317001) (lf 114912858317001)) (node (lf 13577312605488510795824) (lf 7010501413119470108680) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11476787339) (lf 864774695835664408) (lf 1153029269094957112) (lf 11476787339)) (node (lf 66524816023607) (lf 954857689203769368) (lf 66524816023607) (lf 66524816023607)) (node (lf 16711885013) (lf 1135012671696896064) (lf 16711885013) (lf 16711885013)) (node (lf 141303956185305) (lf 1153051256106614792) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10268893319) (lf 105565599039523) (lf 1153055660864077932) (lf 10268893319)) (node (lf 614467) (lf 11543101470) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 954875278705459276) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293443) (lf 7231916388498450808846) (lf 3293443) (lf 3293443))) (node (node (lf 1035927981061849222) (lf 1117009268907638868) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7181279307) (lf 112161729380398) (lf 7181279307) (lf 7181279307)) (node (lf 128108541542600) (lf 1044951123436044330) (lf 128108541542600) (lf 128108541542600)) (node (lf 3522881) (lf 8707745998485074772004) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630814725) (lf 89620399390744) (lf 882802288551755824) (lf 4630814725)) (node (lf 16308953267) (lf 927847086018904128) (lf 16308953267) (lf 16308953267)) (node (lf 696403) (lf 123152819290158) (lf 696403) (lf 696403)) (node (lf 13724936103172250681444) (lf 7010528434717234380808) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 43433863667727) (lf 123156241842206) (lf 1062953972912341052) (lf 43433863667727)) (node (lf 1116998273120780440) (lf 837769596450029592) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 614427) (lf 1008922877246570580) (lf 614427) (lf 614427)) (node (lf 16980598971) (lf 828759092217905164) (lf 16980598971) (lf 16980598971))) (node (node (lf 12416393353) (lf 136351925428344) (lf 12416393353) (lf 12416393353)) (node (lf 117111747289221) (lf 123151745138718) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315726437) (lf 1135030259722092640) (lf 7315726437) (lf 7315726437)) (node (lf 3277077) (lf 1153035863346249742) (lf 3277077) (lf 3277077))) (node (node (lf 7046897701) (lf 864774701003046936) (lf 7046897701) (lf 7046897701)) (node (lf 100344237589254090412032012) (lf 123157785968736) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943819) (lf 1062965522482430002) (lf 16040943819) (lf 16040943819)) (node (lf 3539279) (lf 6789194543922755797030) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13355786375) (lf 105562780491840) (lf 8707800048277673082928) (lf 13355786375)) (node (lf 134152768077988) (lf 1117004867438575692) (lf 134152768077988) (lf 134152768077988)) (node (lf 9003002018649834406036) (lf 7822284278442500816950) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16980549845) (lf 7010591485112017682440) (lf 16980549845) (lf 16980549845))) (node (node (lf 114910844559497) (lf 107214597963822) (lf 140753326932028) (lf 114910844559497)) (node (lf 1564735) (lf 102264782848024) (lf 1564735) (lf 1564735)) (node (lf 8389402717) (lf 9298059838636526469184) (lf 8389402717) (lf 8389402717)) (node (lf 141304224653533) (lf 1071957873766367244) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10551960982613777399822) (lf 1008913531800387648) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 40136939708425) (lf 123157785346078) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 116009885581324) (lf 15906676901) (lf 15906676901)) (node (lf 3260709) (lf 747687702123823140) (lf 3260709) (lf 3260709))) (node (node (lf 1053944578930204834) (lf 113259361976350) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1062970472298815684) (lf 1008918478260535372) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 130307497500845) (lf 950373883335802942) (lf 130307497500845) (lf 130307497500845)) (node (lf 3473761) (lf 8781478932684030279718) (lf 3473761) (lf 3473761)))) (node (node (node (lf 110510650499205) (lf 13087408240) (lf 8560145031993947045938) (lf 110510650499205)) (node (lf 105015777091751) (lf 94568200781848) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023623) (lf 8265096208204882935862) (lf 2023623) (lf 2023623)) (node (lf 66528440393785) (lf 8707718961494147710984) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10268876947) (lf 102266796531766) (lf 1153049061109858372) (lf 10268876947)) (node (lf 1441187619047702576) (lf 8265060162915189489688) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 778271) (lf 1008911877164236864) (lf 778271) (lf 778271)) (node (lf 140753999085758) (lf 1062977062656868364) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 1368227) (lf 1117002671837872200) (lf 1368227) (lf 1368227)) (node (lf 128107132035269) (lf 1008918473160097822) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 950373881590972452) (lf 16577781927) (lf 16577781927)) (node (lf 3309875) (lf 1153018272636338212) (lf 3309875) (lf 3309875))) (node (node (lf 61026184060971) (lf 136350985748600) (lf 61026184060971) (lf 61026184060971)) (node (lf 1071971074416656526) (lf 1008906378532012078) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16040943823) (lf 792708304429219848) (lf 16040943823) (lf 16040943823)) (node (lf 3162479) (lf 8781713119864653971494) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1597579) (lf 3539321) (lf 1153049059365027882) (lf 1597579)) (node (lf 106114751766673) (lf 1135007171320184886) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912858284177) (lf 918844280247222318) (lf 114912858284177) (lf 114912858284177)) (node (lf 7852679219) (lf 8781388844198808289288) (lf 7852679219) (lf 7852679219))) (node (node (lf 909820593553129611) (lf 1008889885857439768) (lf 9002947957855609290808) (lf 909820593553129611)) (node (lf 4362543129) (lf 1135001674298916888) (lf 4362543129) (lf 4362543129)) (node (lf 15101272217) (lf 1008916280176803912) (lf 15101272217) (lf 15101272217)) (node (lf 9445854497302812360920) (lf 792714901499052044) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 819738705199775878) (lf 109964250529864) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1613893) (lf 109962706092062) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 9298167931624653324364) (lf 1876163) (lf 1876163)) (node (lf 3227913) (lf 9002803819577788989454) (lf 3227913) (lf 3227913))) (node (node (lf 2617548809) (lf 123158389456992) (lf 2617548809) (lf 2617548809)) (node (lf 13758980235) (lf 138550008840238) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 950360688256548912) (lf 1925227) (lf 1925227)) (node (lf 3260741) (lf 8781587017975575740452) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11074183301) (lf 9664225310) (lf 1071953475719888944) (lf 11074183301)) (node (lf 8929061901273685835922) (lf 1116998270368809024) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1990867) (lf 138546787516462) (lf 1990867) (lf 1990867)) (node (lf 139104933028083) (lf 6789194527430081380360) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 79174434898054) (lf 138551552344094) (lf 1062957271447273532) (lf 79174434898054)) (node (lf 102816351084699) (lf 7600878297068635340824) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810635) (lf 123157785477216) (lf 1810635) (lf 1810635)) (node (lf 16846315707) (lf 936845484885409804) (lf 16846315707) (lf 16846315707))) (node (node (lf 2080595987) (lf 138550948364355) (lf 2080595987) (lf 2080595987)) (node (lf 8412670170696942895236) (lf 864791188308672542) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852630117) (lf 116007603634184) (lf 7852630117) (lf 7852630117)) (node (lf 3424537) (lf 6493992585651732906004) (lf 3424537) (lf 3424537))) (node (node (lf 7046832137) (lf 954846693550620696) (lf 7046832137) (lf 7046832137)) (node (lf 100344827939109294114897932) (lf 900825490133680192) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9224444023324234301610) (lf 1044951124375568440) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490133) (lf 7674638259462424887334) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11208417415) (lf 112161125957708) (lf 8707908134668730171440) (lf 11208417415)) (node (lf 1499191) (lf 113259362254926) (lf 1499191) (lf 1499191)) (node (lf 729111) (lf 9298023804341949300790) (lf 729111) (lf 729111)) (node (lf 8121147447) (lf 8707691939896383438856) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422724115) (lf 105557411610659) (lf 8560172060188781084734) (lf 3422724115)) (node (lf 34638307647519) (lf 7527136356769936703512) (lf 34638307647519) (lf 34638307647519)) (node (lf 15101305045) (lf 918839884616663104) (lf 15101305045) (lf 15101305045)) (node (lf 1153060609606910172) (lf 129749620326412) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1581209) (lf 1116998268757737507) (lf 1581209) (lf 1581209)) (node (lf 57729259970569) (lf 900825483422728222) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 14160461836) (lf 1892455) (lf 1892455)) (node (lf 3457321) (lf 8707610890496253411364) (lf 3457321) (lf 3457321))) (node (node (lf 97318390292645) (lf 136349106503710) (lf 97318390292645) (lf 97318390292645)) (node (lf 100948774286038799349235726) (lf 1008922876307046484) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1067481769849749676) (lf 1062965523690389572) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3162467) (lf 1062940778772791334) (lf 3162467) (lf 3162467)))) (node (node (node (lf 7379382255801213173892) (lf 138549405024380) (lf 1044936275599523896) (lf 7379382255801213173892)) (node (lf 105015642841255) (lf 864774695634059288) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288981) (lf 1008906379606097974) (lf 6510288981) (lf 6510288981)) (node (lf 13872496543863466033208) (lf 8560172030501967134728) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14295441557) (lf 878307492667850806) (lf 8707908152260916215888) (lf 14295441557)) (node (lf 12953575609) (lf 8265069170114444247064) (lf 12953575609) (lf 12953575609)) (node (lf 1585320401457348696) (lf 1135012667536048192) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17249050817) (lf 140753461166092) (lf 17249050817) (lf 17249050817))) (node (node (lf 1315106069256880132) (lf 112157702848579) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 128106595131529) (lf 1008922871206674462) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642343) (lf 950360687585460262) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506487) (lf 8560118002699601379364) (lf 3506487) (lf 3506487))) (node (node (lf 61026184060943) (lf 105562780467246) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535523156041) (lf 105565599039534) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856946257) (lf 1062924286097981448) (lf 62129856946257) (lf 62129856946257)) (node (lf 3408241) (lf 7231916403891613597738) (lf 3408241) (lf 3408241)))))))
set_option maxRecDepth 524288 in
private def p33952 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45740fb81950aea3a223fac72101411c6638c87f497a715a434585948fcf145c38c87e68eeb176c3b2c5af07af16c426842cf9bf60afe04781c6831b46140c686391c760afc7398175059e061400481950aea3a242d2819104fe39446fd808f04be1d941eb8e0d03aa1dcc388876703990afe0c68765057d0b3e0c6851902ea064c12f83d71c1a156c7459185031a2e5c2a8838b23062f4c72d8e850cf214d43b282bf1ce609fc167463982ea18e40c285190a36461a3b2d18502ea05c40b98e3b1ca218e40c285190a36064c11981d68c73002400581950a46076215fd185031a05d415f800b0026061428c8194859f394430f81d50c721dc4410880a857f0f5c7069185031a2e5c73e87651d16111c0ba82bf04be2f542ab81850012064215fc3d71c1a46140c68b971cfa1d9474584470a8a2f4c72d87751cd60bb45ea8557057e0b3c3c18711101a18f433a86791d0a233e2b785948eeb38347458447006a394406f81d50ee21c2c39980f28ecb0f5c706918517a6396c1248e511cd6037c13082ed04561dc438583038f020b2a117c5b303b106360c68e6a83ab037c115418da30a06341818e3b045e3a2c0ea9185045e3a2c2ad8175001606123aec7150ee907560ba81d522a60924386c14705890c0e8c28bd31cb6063473982ed1c5605bc1008dfb041f023c16581c723321e020c6c22f1d160634743820f1c76168c715816f07ae38348c28bd31cb6092472880df04c608ac3b987110ece233c0e6420f845e3a2c0c6855b1c5646140ba81851d0e05d4005804303b237ec73e83d10b720ec41078e88831b38ac1178e8b1d1a156c0b7918517a6396c18186d50bba167c2d685b31d1238ec2b28205232e381c049804d03961d94386875d031a098c1248e50a33f4664390519d8632010c2ae833ca3373a343758e88a307110c2238e7d0bcb0c64021855d067d08be715918517a6396c11781ab1d090afe1eb8dfb0aae39f42a2918502ea1b0c74682bf0bca38ec1d3808f230508be1eb8e0d230a2e5c73e84470a8a08bc728862902ea15440c2800b1bf63a345ea82bf233638ec361808f0bca0e9c8c14bd59bf639f46a78e8707a20ec45ea84eb08b1466e8c28b971cfa0f5c70684470aa208bc7288175030a37ec746800b0a8a05bc15f8e3b011e460c1d385df0a46167c2d685951d1219d4102863d0396202c8ccc8210ec50afe2d985dd03b61b5c15f8150845f05bc1eb8e0d230a2f4c72d80df0c3e098c11787710e161e6c4058b971cfa0c4c2a28035088e18e419586750cf20d542cd8e84a32f033411243d7a30a05d401f83d71d0e463e2ab818487af37ec1eb8e3b007e46140ba8185230a2f4c72d81750a32146c2a88e85035638ac8c3c195002607621ebc08f230e39aa1e8c3d7097e0f428c4d14902a146168c28e7d0aba07947438e6b1bf6077c71d8181011e168c8c38e0d231239441248e8b0a7e3a2c3638e0d005a023c2d18d4f231e46562e49193815246463f987298f9e1ca28c7c319074e0cf41a0918d892a462e2758456a31300b418c808f02e2037c0e687630e161c8439980a901e60e9c2218340a30f168c0b8824d048e094c72d8e511d1614fc363861f039a1d8c3b3870b0e221e044058773059a18dc14b822ca30b37ec0ef8e3b011e079474385a302e20ec401881cd22e745cc3b1518380620c4c12382491c1a3a2c22380a9065a4606392917f90221e728b9c70b22e52f4e5cb8e7d17a6009401f8e0d0482093c7288e8b02e6037c30f844722fb03cc5d28732a2f7023c0544bd3972e39f40ba8185049a090412785350aae38347288e8b1cd63a1c06f844702e6187c363863b10162e96385877104612e5e0ba80430aba0612467c08f1bf5083e5cb88cf040a084471d8e07041e025c0ea420f8b723a245cb8bd31c56083c739818905ce2e928bcc8110ea92f4e2dc85bd172e2f4c29188cf22ef016c0ca4bd39c0e0fdc5e980b7164145d62a1803302fd45ce39080a88fc31c443f08516a2df16e40ec45e18bc2146c2f240c3905e1d1a060c0c10026030a1ffd17322de10341ff8a5ea2e745bc5248403148945c614d82a5157139fe73f8e8f076237f28b7ca4f14aa101c521516d8302041412e516b813a13428b4c6210a9a196a8b3c09909a1459604b85b303b9458e17c8b73902e20643c8459d8b3a2dcc2c48b70a2c3206c8afc8050f4d45767158e4703e238ea2cec58b0b1a2e2a2cdc59d0a32166a8adc1a70336386a8acc41907360fd21b7c37b06de11f28abc5b90bf5455615c823f0a5607728a9c5bb03b145468a8860f0c1a428a8a8d02d0c1240ba8a7c2c907231b0435f853287170e44235838aa29b0c642288559068116d62db85b509a1452e251813aa293050c0a28022a28f1f4c8a2c8270f75450e41387d28f6b31fc2e28c828e371c6c3da51418936107489c913d097e1bac284513f86920e6c20b83f4a27b107489dc34907f144e61a4841d07e944de35e86f4a26b108c2708508a2671adc37051319c4638fc0d58e48a25f16e40ee512d8e8e20bc39d42c383aa07640a385bb0b7a1342160c2c3099e0b02895c5610b4a17ca894c54d0b2517362e685d38ba614ca893c5cf0baa14ca892c491053a19fa891c2db2239448630185ff2199447e279847f09a613fa88ec11302a9446e7448e870c02391a88cc48b09f5) (ReplayFast.packedGroup 6 0xbb45d1829904ca0a6c0db8a951c562f2c74284a50ade065c030805f08fa1a1c746479f846639cc00687111cb639ac1768763175d1e162d981d68ec70c3474647558a96233a36dc17b04fe15bc0c940dd8b4a082c04981ca801b46c4715800d00b60372130c56f22ed03763888e5b02f6063470c81b722ba0652006c00d1c76381c06e82070416202a06ec00d1c76024c3888e5b031a38648d88e2b001a38ec0b681b71d0a15bc06e81c70ec620841308dfa8c77016423e444f8ff21e121a0c6b10db90a0e0498203039503760bd827f03250036388817b031a38640b681e11cd63a1c6fd8543005e05fc3aa875710221fe43f78737235645547068341050608fc00d800d0042037412e81dd225e03cc28d859f1d12110c22785c90b8e1b0c2fe865b1d1a1a2c742444f874e0ec43cf4341831a38640b68543005e05fc3ab87f9101e1d54408872502f6147429585310c3a18840ee8e8b00160224363863b0db602a2141cdfb031a38640b681e11d0e150c01787111cb605fc3aa88110e4a05ec141800b003e02240e980a904ba0e9c1d88e7d0ab20d0419e8533089e0d2c1c7856f235d0a0e0bd81dd225e16ec8d691b11c560a0c37c51b18e22396c0c6819d1c3146b60c68e190e22396c13f91aea2ab1c4472d818d1c3207847438dfb1cd646ac073824b1d1646b47399155235f0674715515582f609fc11f91550a4a004c0cc51ad8d8e063470c816d0a8600bc3888e5b02fe1d54408878305da0b528d5c18d1c3205b42a1802f0e22396c0bf875510221e0c15c8e7305da0b2a8d4c09703b1466e27886dc8e23063470c919b0e223a1c0c68e19048a3a2c2a3816d02fe1d544088783065a39aa8d3d1990ea51c46388817b031a38640b68243048a383474580330a8e05fc3aa88110e4a37ec8d491a68f431f3c3d051a98112023c71d81e1045d469e0c68e19005e02828cdc033048638328cbc16d02fd460e0d08e2aa2fb15ac299515385fa089a8a6c34d00453946189844706551c46723818d1c32066c715827502f606cc8c1450f81160282130c08f031a3864017816d0ea609840e5850d02fd09863a9818d1c3200bc739816d0ece1c443b982611c5605fc2878547033a3a2c72d82451ca2099c1164281892a11f2130c753031a38640178e73229a3a1413082811ca11a162a68596850315bc0bb818d1c3205b46a7817f0a6a151c2a48e8b1cfa16542cb868506de0a0402f819684c34534742856f0ea6063470c802f02da05fc28785350a8e08b474582611cb61a4c2ca514d8ea6063470c911b805e2f560b6853d02fd2e9603081968d5301048a646a18d4211b4354482382960524011420f82e20bbc107472390461c8a405d19b1ce51fc641788128ee31c24003474582920b122e5c5570bb90cb636382d2859f0c4c2a28447065907561e583c509a106360ea8e8b031a396c2e582cf007e38340ea8e8b008639f42238025031a396c1208e5102e6037c8be471d90421dc2385c12b0dc71c743a242cf83aa3a2c0c68e5b059e172e30f85ca859f063472d82cf0b97090472842cf8b9638340b9822901be2e940ea8e8b1cd60b3c74386c70a7e172c70687ed101618ec22184471cfa0c642ae8341074e446a167c5cb1c1a063472d81d51d1605d42ab818503c6090471d91531ca205c430f80df04620b3c3b988110ecd1b6e1d387f08b9706341268e5a8a231b6c26086e2831b075474581751a9e37ec2e58557031a143428785110a7215147428e7d172e078c71d9153011e072c3b187670e161c44390877317aa38341238e51045a3a3412f8263230e38aa5eacdfb011e1e7601680a0831b063472381d51d162f5401f8e0d008639f422381bd1d0a39ac18980250b96155c17881a31c5615bc2cb835506561e7438887830595461e2b781970b2a017c03086970d0e11f25eacdfb0b96461c0f18e3b02e2454c735818d1c8e0bc410747f58ec61c2c3fa47f18886111c3cfc3411cf91c5618c83408b971e7c0218319031a391c73582f103aa3a2c74386c717aa060c29f85cb074e0d048ce8443092a1c541238e510c3e465c31d47159a9e462a2e5c18d1c8e39ac17881d51d163a1c3638bd5030614fc16a87830f0a1c4438a880d0fe217242e58513234d446e18c81d51d1639ac74386c70a7e063472381751a9e17242e5859f0c16446c74285690a66165433191a18d72189a3cfc18d1c8e39ac17881d51d163a1c3638bd5030614fc6fd8e7d062600c41d891a11c1a091c728861f0f3e0ca41aa91a90e2a1fc42e5860b22363a142b48596a35339f41898dfb00623a1c1d881d51d1614fc0c68e471cd60bc43638bd50306468470682471ca2187c3cf832906aa203c31b86750cf23a142cc856f034638aa3cfc1d51d1639ac74386c70a7e0634723879d0f3e1c4438a87ef101e172c8d3c6370c16446c33a8e85234b15a42ca51a38f3e1fe440751a1876200c418986c70a7e111c16a832d22fe1e0a5eac1d51d162e5c8c38e7d007e38342238bd4a32f2034388878305a9461e0c68e4702ea06142a881bd1d09075673581d51bf546160c881930026148c0ee41d5831a391c129824f0492383472d8e51005a0bc40b980df05961e043c1870b0e221dc439a81d5053203c28c1c19322bb15bc74251539c760634723915d03ea454c02d8e06a2a738ec0c68e4702ea)) (q (ReplayFast.packedGroup 6 0x2f2c2c682a51792166c2088e5d213203540425253821e2c7227dcbcb09f62a54152918f97920884929903489f712545e28bc70e0e13c454a8bcb054a122c464911f0fb21f6c40e86b117921624341927f0c522e8c8c7834184662eba092ca95178e0d0438392a3152a2f1c09286b117962f242c484d309e20a9424584f309fe1f643ea87db1032207439f86830d0218a42328129025603ac22380650dc209744f48557172e42442ca85230696177c212838886832f2c152848b09e60d045e684d71b8e2f242c490a725524a9485786830a9a205c2ca88190a4615a43ea85dd215a13ec2ff90aaa5532f2c5e48589214e2f345e28631215e4a9e2a6865b0a4a1652952c4eb0c52042422b434197960d04951d22d178946b6088827086d319bc8d6434189e20a942458bc90b12447c3ec87db103a1a0c3148340824b2a545e58bc7177e16341b48bc509d60492950c58d024948b6275843b021248b2908d2110d050da65df8bcb152a0da488f529f869211f294ec6290d494a6e18f838886eb0dd423e51bb888e36b25cac2df17291e9e05686f924c21e9a415c32117811efe3df882a8f4f179c30847438aa2165a3a0cbbf08a713cc8dd83698fb21f543ed8819103a1cfc9444125887601bc24882a5024a1194230812b0e821d0c40287db0f4e20741b48683063e18a4229528989220a94037858d25114a660dd861aa52f13cc27f481b8536197c33f412588761244152858d252e1a04231881b103a20143ed87a70e860da4092831f01d6115294bc491054a01bc2c6812b0f3e1a0294ac4e108320f3230ac69f0db215f42e08614a52713dc087815496e72dcc179529181d6478a3f8c7f10f611ad635a86b30a654a3e26786e08f4b20643d2528da3ee0492945c48f02554a2693b812aa50f085c5c9477390221dca942ce8b0d01474e334864d23a54a0e33482af0d4d4a0633882e8a4ab179c92a527f853649f632f8680a3ab12648ea527b886e112a908d211102d49e61ca83baa45713dc915527788ca1a0293ac5ad243d49ce15082f8a4e30d141b5518f8dc2095c12c803f231d200630d8817103220028fec49723f949be149926d843a0be2935c17504ad49a637d92678cca1a8a932c32106c5498e37d880ea4c3103c208840917822efc89f8bc2a4bf1dec138525d8eee1c5e00387cf0e2d39ce1738e728ea313dc3a851d58cae47528b7c17922dd496e2a58532a4b3043c094525785ba2e4292ac61924a708645ca5251816e2e5288ec4f705be44723dfc7db0f7d493e7488e1f034238ba926c82f0f6108be35b864d0db904b60bc822e824b04b422f8124a497488c3c65249a3ea1e428fec43b23f9478621d91e09c0f10ec7035247842e278a401c805100539ce1198e72a48b1bec921c6650de547f632591fc8ef309c43bc882f0f1a0be28eac43b09d24752898cfc1038244c23b7c7990edd49060c482709ce70aa473942898512209291fd1b50f1d48de2489236a3df489433f410b821647ba91ec39b09a148ee35e91c5828e471291cc39309a1485621d84eb242948de094879f0cfd0a264138814850f0a1c23d8288a46b19c4919c6ff241d48c626084c3058948be21b8631089948b632b8456901f0b9c407522b82aa3a2417c522987da0302913c5fd0d9148968a28814a35713cc24484d72355463621d918ca44720bc3bc5221902a19fa3e0c82f0f82119a90fc66b0cde14ca90ecb9704b9486e8df82f8a43313c41a0518b8876462a90bc43b242b03fc24c8456a4232064908521389361422908c7d509fd1e5e3cc87968f6720143d9520f8d621bca906c65709d21b72905c48d2413161c3404e2b8466096412b81051c55481e243841109f5481619083b4a40710fc26852018ade165a8ffc463024d47f627484568ea346ec08787dd02aa1e643a851fb903203ac39f81288ef720643bd51f9825247de3ea91f590321cfa8f9c5c5222d47c633386630a6547be07d8022a3db13c435b86dca3d71e343ca882f0fb61d1c3ec8155095e13fa8e1c82f0ef209b2406c811101946f68e187468d731aec35c8532a34310fc8d0474f8e9e46f417b503f841640fa8f4c43b09ce115a8f3c14723cb13bc0a851e38876115a8f0c32f08a5477e277841b07360f3a8eec54b0bb9476e21d8452a3b31f6c3ec51d789e21b628eac0ff08ad474e15586a2a25b12140944087a25a04a2042c0850012021a8e8c29505f1473e2b491cd8a96165a8e5c6430c9e14ca8e4c21b05f1471e27886dea38b08cc16251c3905e1f4239ec485086e1cf28e0d11f05ea46fe3ec91bd8fb61e528ddc48b09fd46e61a4838ea36f450c36651b5904e20928d9c43708fe11348d8d147223d1cf622681290f76209c39e51af8d7a199438182e30de546b62b486f0a3571b3427f9143a28620928aec63f0c9214ca8aac7db0e9d3a2e3ec87db10393a263a3882f0f1939ce08c8671051538ae2a881849c1b125427584549c0f139c19784549a9f0a8c248812a974b0e8c89c48cf8af215dc23e480f8d7a19c4379480b82ee15e45d2479f903a1d8e3ed87428e23152c2ca46db8a9a1652132c54f06de1662006c7111cb6063470c800d035e391a04dc09b09a1003600687111cb6063470c819d036e38ac36d8e84801b1d8c0064197894211f2006ce73001a1c4472d817b031a38646a7879f1cd6) (ReplayFast.packedGroup 6 0x17ea40cc81908b145de35886f4a2eb1c5c3e451238dfa448a8b8c6fd101d0d661ac87c0a2cb153c19e509fa13e19ea8adc5c50c2144d62c3836c9c331f3c70c8ea7063e18a422c512f8ee21cca892c6311745448e338920ea2333a2c281509f88c20d8a753c5870d0538ae35b82c49c331e943e7858706c611843404e0d8d621bc25e6c39507b92f2e1198286979311dc3524bc780820cf25e2c3c309a120be09f9292904f1c3c39248218eb21ca40554819a33a097240bc2992231204608e805780ae11f2402c4df0a111fee08d80228ff313d495547f782ee461a3f5c4f323d50b0e0bc82c28fd3134c8d9420f83e6083a3c2c1770f091f960bc91848fc705e43c2428382de0a0a3edc2a122e11e660d2915a857f05c415f416d82da45d20abc4f702ad140e2798502845b05cc116423182e608c2115c1730455072e0b881ca838f05c40e341cd82e207320e4c17103910ca6189832886570c4c195432786260c9a1efc4f507bd113621b844c889310dc224450189e614020adc4f702b5054e27b815282b313dc0ac43e589ea0f921f1c4f507c50f7627a83dc87c313d41f047618f321d82389c7db0e251c3e408870e8e6b204439a471f90221c7a2d5c8050b551ebe40287ae8ebf20143af47c390321f0a3e7c819102d1f1641387c48f5b209c3d647c7905e1f1a3c5c78b0ff51e8e3c587a28f731f3c3dc47378ff21cda3e5c8210f951dc641087708fbf20843fb472d90421cb22d5c7eb0b551f363f485aa8a2f1f8c28b47cb8fbe145a3e4c7e50a2d12ee3e684ba8f8f1f2425d47c58f9612ea233c7c708cd1f0e3e184668e271f1423340078e26001a387c70f000d2f0e27992069783044c0aac4f702a92efe24584fd89e613f25d7c49509ce47825d1c65f22492e5627b9122963b12949414a9588763832167c035059d03760b880dc919b05e48d448c982ee45da415c17922c920962ba91568fb305e4897433986320ce219fc319067d189e21f862681d31104074418582ea06120ccc177033106560bb8194832705dc0c9419182ee064222cc43b08b1115621d8454874b0c741d2433b86320cea19ec319067907760bc81dc83af05e40eb41db82f2076a0ecc17903b11eee0c68e18847f05ec11f47b18d62491239fc2e5246918e633591a084c305dc13044ff83be18e222bc49b22690496092816513d105fe01e83ce824b13fc0928a9513d22f1c0bf8bbf08ae01bc24584d3223e1f4c3ea882710321eec39f87d905322e8c58e806f021e049c07587b1175d1f66929812a8f6310dc0a3823304b2054431484ef1056112222bcbc50897125c225417f82fe115a3a3c5e10b8a42aa22bd18f05322e8c4078bae82ff12840bf8bc5089713ac21d810908ad05fe58e817f0df62f320bfcbc9178e1b0c0bf83fd0812103c5e18bc106920e6c27783d307e60f3c2aa85f70bb905fe087911f0faa206439f87d3104e20943dd87ad0fa220bc3d8874709a62f24245817f0f4e049c14c8ba30896109420f8bc1178617141ca83b5088e1b2425c86ab25262ebc16b91c48897043c269848b09e62324225868b1c562eba225c665086e1284352862908920c7c1c3834306922f0c92892aa82ff2f24225806700d60194361911f0fb21f6c40387d3104e1eb42698bc9084a107c5e085e1178617141ca83b502fe070494c417f821e447c3ea88190e7e1f4441787b10e8e1f4c41384d30942122c279812901da111c0bf868b2151112e033806b00ca447c3ec87db100e1f4c41387bb09a610dc24588cd024607040dd844b0c360c7c2e085c507a22f02466c10f223e1f5440c873f0fa220bc3d887470fa6209c26984a1091613cc09480eb01da05fc345909f088e487484748cb869611f2463c32106c913fe5e3812517960d0427f8a948e13103c2e2910689ff122c5e684d709e613fc3ea88190e7e0a441558ba3022204a40758709178a10ec908470989e6122c5e684d709fe0aac5d1811105221f5440c873f025204ac032806f177e2f24033806b0fb21f6c40387d3104e1f4441787b10e8e232446680ed0cca2c745ca817f0afa163c2c886990d724954378417f93d21eb446388cb24c22f0c9528343255602c4003870910421d4c39080a102fe10945e085c524f105fe21b87bb118e0e2c18f8b97089218d40bf8ea6a557054c25b83dea54b49845e1838f071a109418f92a5178149861a4841f071d2e562799261015a2e540ac52a58b8a4a8e1ca83b4a42313ac22bc65108ad4466088848b09e604ac8fb911897972a542508bbf092e2f1414882ab00de2e8c08887a7891613ec88f474187360f4a27dc70b0fb90d06278864d0d621bec36e4125978e2a545e5812506822f3426b874109ae0a9424584f30f4e13ec3188bc508764a923d3c4d7054a122c2798495178a18c427dcbc90b1248421a0c2b717962f1c54a84f109f62efc22984d3178a10ec084865708b22e5c1a0825a89f72a545e387a7245a2f1488f87d510321cfc3ec87db100e20743e8882f0e8e13c415b8bcb054a122c2798bc90b121ac433884fa8f4f2f1c24a8bc508da2a542788bcb054a122c279911f0fa21f643ea882f0fb620643a3881d100e1cfc5e485890d6213ee340868308ca18a409486e101d6170458e8151027a4a4c0a982d70f4d04965e3812509f64a8a954c4d708a54a8e54a8bbf00de))) (q (q (ReplayFast.packedGroup 6 0x396072811ea69f12249a75353821e021c949535180821c529a7c48309222c1a1c0c4d908990dc61c0837108f94d362b6856b08f94d2e269844ca69311fc242848115e14d1e585848b1a594d163d683baa64315349905343882e0f3a9a0c11102514cfe190927aa67b19fc99dce8b09f94ce631892d6a66f12443e791f50d021194094533580160762999c1d10a654cc6241863109b64b5a997c2db02261fac17a4a95884a036a19ac1471085041e19a810715294c7e98f8386a65b46640e5532b872a4ca605b92caa64f47d43ea911ea64b18c433f522189024882991c09700454c862a585108f971f2c3cd45cb8b66172a117c4f1045d4c7e01e8714a62f4c6c27886ff0d621b7c2a9814705c644dc16392330b5a05e4239921f262b0c74268530fa24a3a2c88f450b8a164c3c092531389a613f2987c16313e922268de911e8a1704940b38125262a142c44481248a17142c98a8124a57318c495e47478d4e1bcc37b864f0b0b15a435c450b824a16143a38125261e049498b850b02c6447c3e987d5228a1f3c3d291f509a627e44f5863108221134753812325714c462b4854d0a651616092931102c646bc4f3450b824a142c98993150e8e1284988930f0e7e447c3ea87cf263618a45d18584a63b16f404e81d8a627049498a8125262e4c4c28581250e8e0494237846d263a0b94145812502c608cc4f3531d824a4c3c09281630942447c3ea87cf13f2161489293109117030c88e450b8a16049498a8889a63a2224445927505c62a4a98ed31d261e4c6c39f911f0faa1f3c98f5275a6361ac437f84f10dbe154c91992750de94c7e2c2864d17464c4298ec62926371bfc90c5319848a0b12933c553212316b4299450b824a142c987507b8e06499a285c1250a16058c4fc500789fe0b027e7c00b2469211611988438d7a0b123fbd181065117d615285f48fbf04f40a845c389de1342285c125262e4c4c3a38125262a142c2e182a526211b3627783d48b87049488f87d306aa0a642c286690d9a1a8c31482e50de61aac2e146cd8e0604922e1d1b5228a136c224844d0d9a1b2401a82cb0b8a170c3c1917f06511d1e0b189ae8a17049498a911f0faa1f3c28593110c6217d62c486828a17447c3ea91f5024a401c08787f709b6447c3e9914508920c7c3ea91f5024a401c087812b0fae200c28586690e0642bc35386430c9e15f42c785f50e8e178485585c502c627b23a3c301042a058c42188450a661d1c1fe86190bce1bda3a3c39d09de0f3a2fad035036206947c38fd9030a00240ca450b89b6447c3e9914508921f548fa8125200e043c09480ef02560d5438190af0c9e3f3c81a8301211a42142c2850b074e1d1a2c2c16313c9142e88f87d710060b7c16587830f0245fc3ef83290a1614342e185850c26186c20485f49f9f06c40d281bf1f0e3f6485381850ade00240cc47f7825218a43fb86690d461a9418683050b1e16447e7500782c627227e7c62901d6111c12c825d02f608dc5cb81852052421c83d80110d8e14cc76790930b66083c80347f78c523f3c09480eb088e1fdc90e90968fef0c343fb4fcf8222043c58c47f78c5204a409580eb088e09745cb90291b7606940df8fcf212216443fb5317a62e2a5c2458bdea62f121423f8a98a6274c3c9899315223e1f543e78291054e1624341927f0c622eb298ac16313e54c4e159931182c627da3add1970f461d6a987c16313e14c362fc85f70a654c2e2aa833ca6130c8487c53078bde185a389c71310394c1618f83d4a5c74b8c0a953038e02499a980c39f07a94bfe35e86f8a5fb0d241f952fb896a0eea331c6630c4d4be626683d2a5ef156419f52f589a611fc2058321240d4bce27791df07364bc619f855507a54bbe96786e0872f0e641cb9174a5db170430d52eb8df61ac4974c6650de108f611e8626a5cf157438a52e58f661f5a971c46307bd27a62008bcc824b04940ae89e8a5c30d2421752df85ae179c37c52dd8b5a177a96dc4cb0dc14b662b485faa5af47bc22647bf8f7e1b228ffc36d06d6111c8ff52d5889e001a969c4f125a304240a852cf89960f52963c1470d6e4b1a966c6bd0de548460a386bd24214b2e37986f105ae179c0ac83e125931ecc3a652c78dbe1b7426885530b62177a962c4950212381a961c4650cfd4b061ce8532a57f19b411b8626a45b124c9164805892620123cfd2ad0f3e49f211ac5250cb5046e08d8234a2df025c8b752bda55a1e7c5d1529b890a10dc08784f70cbe2e8c40988150f8245141a1929b08914aee2e186c8a573122c2c3836d06d6118c2308127088e19ea95bc31f07a14a46314929087e316d41f883a4a4fb0a7493e52b586920fd2959c49524594ac61909252a55f0e7c1e752ad82220a74095529da53a1b22955c03d06751fee08e87faa54b12743828508a53304f4941c0eb02a149e606187d1252d495631486e0a4a7134c318911f228f451c22452518d621342922d27b228a1f4c94b523589de4622910c32124f60ed43d787bca4231bc41f384d0a40f49ec8a287d309f91c6e38d8806a3d7122c2814bc997920e328f0c57d0d4908d611a80e8a38b489422451b38bde0f8a8d4c4850c62136c226873d228a119491051a18cbe121421b863109b62e8c40988150f8245141ab8448a31f0e541ef518789fa451c22651858b6a) (ReplayFast.packedGroup 6 0x4c4a3d7c7af0fad505618c831b00f6128c1c45413976639247b8819f1f81504624b940f89d61152a06c4a5087a0c6c334940b823211f2a04c1e10bbd49a632684a5056a49a2a03c2a326e9501605d83a307e9500e2e985db0b5e1bc23dfc4db0f7e113226fc4df08a91d1e228833e8da3127438086650e8e4c0a365c6cb095a1b42a00c9ef016e278a9ffc4ad09721d429fec009001603129fdc24705894fe60bd817905914fde3138532a7eb16fc29953f380aa01f29f8c7eb05f14fbe2b78192a7db187c11853eb8a8e4fa601793b6a7cf15bc13b8192a7cb15449f053e38e4602929f0c03b03094f7e29185dea7bb00bc04593b7a76e465a9edc0310a1d4f662b78198a34f469c8cb53d78ade4f5602a8198a7a7168c0e553d18aea064a16ac2d501424f3e3948786a65b1694102932ca79b016c0c853cb8b42171a895c3db22554f260ff8aa4a78f01540ca53c580aa06429e1c055278315bc0ca53bf8d16196a9dec35508554eee22782caa76f4edc3ac53b9832a006429953b78e5202829dac24905194ece28d81dca76301549d7c57503294eb630f822ca757081c04981caa75316940e553a780aa008a9d2c5d10a654e5e04b87d8a72b09340a8539384a60542989c47f26254e468de8158a14b15d44644f8580b60312135cf85214a06cc819426984d61194134537b836606e471f533d89421294041518180620ca48c080a2a4eb018402d83f4a46716cc0f088cca38f023c0f881caa0ef0d1420283dea02b17bc20483e08ba716b42ed412f80a604bc2e95005892e13a432591da9fcf0dfc2a7803d067d2f262508bc89f97152c2a9869e9f93121c9bc4fb5890e140a7d9c45b08c613f48de81549f6307bc0eb4f79807a153c1bf833c9ecb426c815860b2131243e2d9855703c6177a001c6ff0d62471c278815f0005231607f84548007231435886ff0dba000c93a92330cde11dc23687b1262e059c37a831900220c74296801f0a3e00642ef890f0e223d9410f807d0bf602fc1c6843307e93d96296801f1ea707740f348c5800649d4296801f0bb207642ec88c49ca7122472985029e9f200c3eb48c5800649d491980210cd61cfc4629317047d394e9be87d6918b000c93a82c11189000e0b192330cde1bfc3d8939b000523e60bc817503cd003e1aa85928007000c0bc817b058205d40bb800f1eca3de47298f52801f3d3c007817702f6005c0d088f9036e01f41588fc89e9f05e40bd82c102ee3f2c83b90051ca7080446c4e0f88ee11b47074e258aaa15642884e0f871a0e1c06a842e97672ecc0d981a7037e383a5d9cbb3037206847114bb3a726384247cc8f90372068471248f99f96067c72945d38072020a001c2290d621bfc37a80031e9e16b490688f9058248cc337866b0cba1ec42e98bbb17662ed45dc85df09b219542ab86dd04ae138c1489285176d3dae244840f2679230e0d081a71ed1174e46188c50ba53d3e37f890d8d62471a47cd37b272d23de099807c859b005c00c921e84cf05342684003a46619bc335865d0dfe1ac43d8873f09e21b7c36e85d90cae243c388800302f20784893830f05220b3447b826711f224160d081a71ed523e6822819b1f2123de482890109b224340b3890a859b1cfc919866b0cde1bfc35884f10dbe4e9c3d887110dba243c2ea85d90cae1bd42d693910e2a1b0c17588f71fce3f747ae80370a924e8c16648f78d621bfc27886dd0dbe000c0f0830f04a248cc337866b0e7e4e9c48786c305d63d8c47b8757089e0b547f048f78a7a465c019802f03663a7a001c73f246619ac33786ff0d6213c436f93a70f621c4436e890f0baa176432b86f50b5a4e4438a86c305d6000c47b8fb51f623d3c9d28fb291ef08a416086df11f24052001c22905821cfc919866b0cde1bfc35884f10dbe4e9c3d887110dba243c2ea85d90cae1bd42d693910e2a1b0c17593a911f2000c9d58f9080071b0c9d68003272a23da9d6c8f921714ea69d48fe11ec6000e29e8002a7533f9c7ee93a91eb94eae85a90df27531524001c2cd00061e0c3c091792332465c00081cc91f3099c47bc8f711f2449a9d3c1770332006489340038a261434166878322f21dcc8cb800304614e96166853d006e4e8e3c19179232d243e0f2824f061d24364869285121d4e8699e88bca30f11fc8c3539f85364a129cec4190a114e6e9908594a7330b7c4fe533ba6761a029cbc5b903ad4e567ca82671ec54e4e0d68f50a50b12242c49285252d4e460078011243d4e3e2449296a71b0f8425584fca7171bd437b866f0d714e2626a84fc8f87135420784fc896312c43e153878a4e14b42fd53858a3617ea9c1c4eb23b54e0605b8158a6ff00a494981590966050409f80470f8603cc18a912ea5231f3c8fa9290a2331224208911924114df64018616a68b4d143e9537b85820b140a581d8a6f3135c27e53778e6e03ca9bac49102514a462488ba3252204a29b9c34907da0e3a9b8c8cf03314dbe1d180229c0f1254703525da4ba08c29b6c48b252d22264448bc0a6d70d4405e83f4a6d32b5c2078409159e2b448ef89b48ba716b42e9536789da4d962ec86dea6c70fb4217536188024d7e1ca83e08e271c4c340535d8bce1bc28f7c63123dd4d6e0328388a3df47bc22440878226021c5e053598cbe4cc29abc6bb0df14d560f3882b03dd)) (q (ReplayFast.packedGroup 6 0x52ca00ad00702c60bac43985c51e9a0e9c182830d002a45a4a45829b21c545a61758f4d10e617140b19007061a0e9c1828015295e438e7d690a8802b00540a386bd058e243c12e40158d8614742f0867504ba09648b681e30aae1c542ed85d30a4616c42d787110df211b423b8671047e005400d807d017e4b841fd84330b120ffc80d90c51de2438c1079054a00f058c80382ff048a0cd451550078cea3d3436183a70ace058c17588730b8a4a9c803830114560cd48b48589221d401e855830f200e52ca953c6751e9a1b0c1d3856705d60c14186850b254e0cd412481eea54f0bac7a688730cea1b0c1d385670b8a4a9ca57858921453eb63188a628acf14742b34f4d82ce058c22182eb074e21cc2e29473296252b47a690d7060e41ac153946f1f5a00cc165878322f21cd48cb80f5036218bca5cd2bd143152de0b18a2aa95b1b0c27594ad0bb616cc2f0946f060e079aa37c4eb049e51baa58d47305d621cc2e2816309d60e9c40c8659296228ac803d007296b42ac4e0829d143152ce1728ad5053a3122a58c6c30ba6176c29185af29620c0437a54b18cea0c3c38890ad05ca0a6a856d035215a181485354738616058c1829472a95f0a9456a5473874e13ac40c86470cb210eca398a2b028e1af419a8c85058e13440bd81d1063a0e9490f9460a8e713ac21d9473176d0a6e152829b158552b62a9855508b1147628e852b0bb551ce0a386bd190a51cc16354ab82ce21ca9c4c401271152a60899463053a47dc9ba4289851219faa53c2a524b152960e782c6a94717040f554a182c629baa37d18d28dd159e2a9865a8a2f09b413882310ace145aa4fc29d0cbe1f3c3bd8ba304da18a41148258a93b06b4138549b8d621b7aa4cc4eb09a1525e1a880bd099a0fd2a4ac4eb08b1524e27886dd2923133c0a8548f89aa4a5aa46c2df1409046e0a1811aa9170b840a3823324620542a44c2e32599520e2008ce8a8ff3ecc1b152e1871a4b841c54873a8fe21cc0ae8a3ca8ff21cca41887315ce51fc67f84f116ca33dca3187d523ea122414e92591926521e0759485828e0542a33c4d50816519aa3fc87316ca33dc33a86c30e0e518c3ea87d1018651fca41cc5b290348ec649547fa3ea1f3c087848909e6256432f829d0e8e4c3c5d1925926fe33c43148c9301d60b5c8c5846d259921ce0af8872a8fb15549a8547b86925012a34c0550101451e2058321228e13f2439d46910e651d2a3cc3f707f60d2421954778ba64d5c2ed547582c629aaa39c43b09d60b0a642c6bd22d60b1a439cc8510e5478e0b189c2990b058c64248199032478a803c2a705c208cc1878287200e0952642d23b145921ce642816309ba122494b87d523ea1f4406184f71386286c439810f261e1d1c32f829d24b24dfc16f8a08a8e30a7492c4819892a2062a30d30d25fd3216a308b8d190a057c58a4c859a6e518c3e8922328e2321491d8cc6a8e3043c32f829d198e0b8c19a822904da0b7c61f546fa33a1162a30c15f28c151b60ba8254a8d7102c5245461a8c24c5c56b54618e7e5182a34c16313b9519e1af83bea8c34c5c65f9463263618a4a30546589e2042432b8818a8c713549b654618faa1f3c5d18c4aa8bf4964a2ed1f726d9516e2e09254a8b3086c506545790061e4aa2ac0b728a1514e31891c4a8a317bc9ae871b0c2d4d762f7935ea47f48fc17b51b9893610748dc52fb8f221e4c3e788030cfe185c32e935ca497492c13644ad895a4beaa27d0d70a0e431a22ac4e509261152a26c3b12091483e37e920e85130a24364544b863610f423e53df8e22152c9ef40e9847203a275bceb7075a40aa074c11501d1512684b8ed9075a4282a23c17b02ee0a327a3d0af1e8e111c84b5445869a018aa21c54f0e291a0e207840314b9145e3ae85168cfb19f422e8682a38b136424185870642471434147bf89061efa310c25d04aa188411f48ab915222ac011544185b6283a95ac41f256950fe314919aa87b48ec56454098c524ee627284930212478a99fc4d9267d4e7e0bb93b8a2a3197c9cf4f65a2a23d9295ec49125794ac624392b08beb12442fa5209890e48223cfc4910f3d0fc625f83f09d4f121c753537b8b6650225e9c54d17a523de01c88f6a68f06dc9bd518789a6461a956d34f268d494e23f9252908b0b9c422527d892249f23a3c491255915662ac8746a87715a4388539d89c24e72957c4ef255d48ee173923aa6071274981478583c21e12903c47f09a6481a26fc49309bd4a9627192a4a87308ec31c536f87f20fdc1a8936ea86f2f0c20887d71006186a140c43b050150d6202834507b950ce26883f181320fc2a18c31909d611560848454a85f10f418d84a50cca11f2a16c3fb0855493e18c831b0a4e147c24a924ea857125c9c1542989de5082421c14705c6210aa13c631222d50968da86c8918b13ac462529586320c7494a442986320c6c293851f093610a4927c595070d3fce7f9924f035a06e47b05423863223123dfc6310f7d508618c831d07a9440687f90550c024402a09c425079d3fce7488ff3033e3e927b5c4d51ed51e665d994130f323d740d88e2c85770aec268541f8d6e1b7aa0ec43d0636502e338940aa83713c418e843d2833051c35b84d092d725ac200840b12d925ae4bd840512d5231624c88c4a82f13542008395268a) (q (ReplayFast.packedGroup 6 0x45ae323923b028e227c087849109ee05945328a731492286c8d092b8a29b0be492494069117126c1a4841d07111fc618d914c810f191c27292d702ca126c04386fd23da142431483fd083a28f4087916b13fe28dc5d187f126b9021e043864709ca05940a3923b0922284432f829d263d021e916864725ae05941d38087147a4ee497d8629148228444ff84dd0b8a222a043c4e5028e1af421d84d1063a041c9fc849b0ce20b9c04386f9190a0b1c2dc83a4a63f28e499c8a40a5af191c91d816525f64c7c3238165028e227c96b8a32a67313649419338a5af28e48e2862925ae1bf48f6531f82ca28f297dc29d14214b5ea298a40913f042427281508c8f12442728647113e0a8c96b931f02ca126c37e86b10a121b7436f83fd0c521704a2092fb12a60be2a20c21b13f9509605b89fca63f4b5c15184e50dfa1ac436e862902ca288c8e2922d14514b5e0b28a2ca37310741a4849b263e46e28b5c6b10dfa284451b8671072a4b2c05b89fe8c8f191c8b552a1a8b229ca8b5c1651461191e44f864702ca45ac3188a28a2d70a8c26e810f145a17143d589fc900308742c488010be944f63c882f88f570b7410d82f924561e3c25c94248c8f115418f83192772191c32c84dd22d6059451685c5227a289c1ca8403076a1eac926935d13f944f60b28851020e124c21d82a3021e1394043930d141e510489e9291015a1d2c0ac516b892613940b292a11445254e16e89fc91430b74604489f82ca28822d5d30d0de1145e33886f0810f19c4272929f0692107408e87fb0a1245241d184d10dca0fca027c015010e2b944a9804f1626532458384d905422b9427894c9160e10dca6980eb269e228444f84f724762b0c32f82db02264b5c31486330c5644cc2e08b0f155e086c17c922b0f1a1e4c25b84b9027e030c91187c10a2e056413885eb040616aa161d16b0585013e4a980871142227c00a8ae509ee1374a64934f160e10dc318923b1586197c14b82db022619fc96b91ef102600d406187c102aa0564027813f02825316003873701e1530e32f82972661527632f82970cfd48de2a5859292a7021c56a477985461f3c8fa877b24fa52746a7408792a61de404382a3021e52fc91b94d301d64dd48fa87910f9a0be2a59c21b180d48dea5f84f10546043c3e6922b180e312409e865f298248da40fc81f05f148de941940692a748ec3bc84f1010e0a8c08780152966301c65f821b24560be409e881f8f2205448fa80eb280d1f3610b821d186d1ed626094908ef31f340438953297e0a8c0878491002a19d415b877929921ed432f923718664ae43188ba31026207c911879704e2069417c52378cbe0a8c08794c1280e03aca4f8791042e0be23dad4bf0ef213745fb8c770c62085c91582f909721e3c8da87b50d911de66418c3b0cbe085c0c48778a38702cc96a82d292ab204c11491c292a748ec3e6c0870546043c00a94b3125a24a46618c07042e48ac17c813f02821e343c880c30f9e47d40ac94071a9e02cc01487710e6603cc31885f5197d021e15294c3298a005460b923b18b20b7c32f84f112aa254c087849109ee532c89985c110e6534c075810926ea021c91b8cef0e7647d425984b7097204fc319862b0186488c3e0851702b209c42f582030f99534e0a394d189e20542a65c2df0cbe043c31494caa99f19bc37c54cd899a0542a63c0bd06a211f495a84a6a98b005467d94c518b2531c648865f021e305ca648cef0c62532e5d1881324464902a64c14725a313ac968488b8cbe12445d18289102612e444554c7802a531462c82df182d531691d94c3802a3242a60c2db0e7647d406192230f22056413881f905f152fe16e82db17ed194e32985d50dc152f620f913aa6bb100c05b935ca9771f647d694b9828a1342a5ac629231952ce64894b185ba301aa57c06f025500560af8014a95b13141fd4faf8a323ebaa55c51f0a4e164aa50c6d503dd522e1908c9ea8e707842f053a380a202fa00ac16700294b9e02192e6a7370c8456952a786d24e6a912c2ff000545969118270802b005498b94b6a22f050c11f4015802a5282857c4eb02a142a62758109103141c60c8819300be233a7d6c09d03b91bfe1a6828083b716cc0ed43bf8dfe1b7a1dcc3b909560efa3dfc6ff29350c16236846f051900560b39071002a18c40b18a6285c30ddc8b2401582ce005214dc2cb006e15249d1426b890648ba00ad071002a3eb42e280eb09ba05343df86ab222e09ac17f8243058909ae26e80eb0b8a1efc88b86ab029a058c36183a705c20b8c163829b215e42a418685e103c616cc2ed854b04d50a6e91d829a85c319d42b3824b058a0c1417094b4a22f4d3c65b8ad5245e48942fa47bf8f7e1b24583882921d71f3c2fa50e3828e1af416350a38aaa16c42ed507182120052810c6bd058e321416150078b66176a7d7c5230bb53eb617594aa9f0316cc0ee4f4d821e48da00ac16700293c06028807c841f428c7c081b91cbd00567a686c305d60e9c43985c502c6401c00a830b05fe0c1c7d6911721b641c487585e1054e3ebc0f18f01041e40827d7cfaf036252e44e04015a00e0bac43985c51e9a1b0c1d3801521c609748b49117215618c41528b06a2d307942f050e382c60c3c12e90e31f5a445a871c6c30cea155c2ed85d30a461c44856829b2916) (ReplayFast.packedGroup 6 0x26d40b183cd145a0efc4398a31144a283c98d865f053a54d2439c3cd02c61cfc51843e1a23e140ca8e8a6907fa10245268a610736550a1dfc4ef02c628c435883bf0bb2279a1e6c16305d613e41e683e10ff321cc52a43e1879a058c24494cb0faa1f3c51283e1141e44945d1927d295228a4314858701d6463451143e187c218a4318954d14510f8624494cb21d61f521e6c163145a0f340569425144e44fc9548a22879b13bc24494cb0fa646d43e880c309ae043c0b1815309720f84513839b2552288c20b9543145218c492986c9063e0f321f0c48929961f440618153097212dc3ea87cf0fa646d492684d708121fe483b83e108c2288c91386290c622ebc514411b81f2046aaa6c2a72151552e23183e282ff05fc0a85227a44e19eaaa4c39b082e4bf2a92c39b09e2176436f851107a6105c26784cb2a4a0542901c5330722480aaa3c4af09f9551633882e50ded550e277832f079d4e363a680c30f661f449c6554182125212a9fc4ef0892113418f80eb2a7b53341e7553b9d0a3e6c0cf8feaaa73161ca1b5483881e520a93fc58924fd54de32f8c40aa6b18a47b5553395c202dc552545fa8be315aa98c411081e332aa97c5550e2954b64398cdeaa57051c9fc5151957245445715529a4b247d43ea9523223e336aa93c0eb0c523d3236cc369246e44a436c4bf985ba2fe2a92c3d50ab301042ac5523a8c60052a90c411091a13a470c551f8f2a47647da4b9385ba2e4aa8ec4110a05546e37e919aa2eb4d4c92c84af28b917ae2f59174aa330d147da87d113d349344f4551787fa0eda93bc7d10faa030c3e7927702a9545610b8bf8aa271044a868fb4a7374afc2e686e0a5e7106c9794821a7362b3a07bc5471042465a074c0f701d1544608982db02b145462699150a9db0b6ca76550daa1a1f5aa87cf4f0c3154364019502aa1706040f34b73843a16245b955098cf2186aa83c7950fd64764089911f1581541616d94deaa07162410e8618aa0305ec0bc82c09c4b389438a4c67a476319aa75cb9529d61d2aa7fc2dd239153f616e8c00a2bf457c3eb516186c6458490554fb8a9e1652920c11305be490238dc407068a02dc2f7871a879b17041e654f989220a7432f8712a6bf100405b935ea9ef314c88e8c10880b53dc2088405196553de64d8409194105fe27784cd02fe45228d9c345236518ee27784cd22920cdc1e7405d80ba18ea3a8c4d70ea151160399444a8bf0b7c60a532589ae517a3dec4832649052631887bc81d3052407452f1a5e20f3aa7ad43d15b553ce16d8113245530fe10e8217187d53c69939258a9df1224a6587dd0f2e51563ea87cf0fa2488ca2a54ed85ba2fbaa75c10f0cbe0b6c3bc54e9988e381c62184111c31539e0759336a9cb00544dd54e38a92465aa70c05b017d1d3e3a78154a9bf0b7455054dd8912532aa6dc4db04d5536619784950fe201cc1c454d7891a161c1a284370e252dce5b9867ca9ab086c9f854cb89ae4a5aa62c7910f9e19f25fec2dd05b62ff238dc6190e360f8aa60c13d28b30b7410d922aa587117c96154558cbe0a5c16d811304e21a040d382f8a8a7137436784b50769512610e82fa8f7b10343de544185ba2a8aa1fc2a12509463e200918e809f086c5024015809e058400a47bd89b20c842c387bca703120c26c8448a6732004268516b864a531207fc4eb01fe0542465c6731195458e35491ec9beb1c1c6fa49b18ce20b9c97f4015802a45ac51d89b114c6120c99c8a19052e0b6c535821d0b12458c93f5339a2d6013c7398a2a936345ac4d8804ea63f155419c47bd891a1ef24d8c4eb01fe26c294dc21d24e545ae0ae804e9363521451543ff8caa19142994289a8b619ea027c015009e0a2404384e507fe45ac0b289bd0d621bf44e184030dbe26c42e0929aa5f702dc4d8529b843651528e2c0b7156145ae144808702ca270c27286b10dfa48b44df91c522d6427c4dc51c58d6220ec41b82971366466c33886df0aa619142d5516ba87e47121ffc01507fe013a144c087051205944e3509f8936107428447bd88921ef48a2915f102a427a8b2c5890cf932168b1867e90031af464282c7074b16f41d24289810e059440089bf0c62120c26e83ff138617144da923b1366197c14b82890cfe12e4409881f81862e52400c3ff010e50240b289c30b8a13744da923b13660a5c08987ab1361191e0b289c288ab0c7c22a43ff810e05944db408789ca0e9c3238147010e1af41ff81650936207ca0d86fd22d64fe48f686df0a1218a42e085530b9e0ff420e921f021e2004504932b14bd207e1ff81650c8e021c0a391652476207c151810f092227ec506865f05b61de426e85c50e96055425c82890c5218c49dc8a04a2cb126c0b282a3021e124453984dd2476286c32f82db141253046a7940700ca459453291ef088e4a6c5d1841d1026297c0619380a2cb0b6c32f82a3021e13949dc92910c521d2c3c88ba302b20be440981f922c9227e16e8a0887ff227c32386fd23da1af427286df0aa6051c9fc941b010e0a8c1d3916b02ca173c90f86f10c8a4c3421683ff214209440a852d787fa51228b5c6fd23da1af427286df0aa6177c96385ad08e61bc244fc0870c8e45ac0a382a3103e227c0b28a0c913f051c44f81651402514c502481f8546043c27282dd0436207a924c58724f9))))) (q (q (q (ReplayFast.packedGroup 6 0x13bc0a8813d08b24e6c88f87d10fba4c9c061879705224c5490e94ff11b24a229cdcad31972301408782a328b14c9e67284ef02a204f43e8932701864876448921d11b94c9e2778151027a1f44061931508b21f743cb8bb9280a4a26269848915464a242298c00a62b2b5c604921d85ba4a4a5dccad31972301415194fe88b313bc959865729d6116490e829115262ee43578bb085130cdc35883e124760f3427783bf091213e40b580fd23aa4c5451484d3223e1f443ea80c30f9e479409e815702aa02b42328a2d13fa086c05b8a27227e288c2c382892a714c561f0923b12a60f32961c43d26290cde1f0932702ba48ec518848929961f543e787d1018619d41f0932702ba0cdc07e83bf09f21c1c91d8671079a479409e84cf0de60b5c0aa8a290c624b0a993c3bf07c20f3491d825f273603ac084944529ea4c9c65e54458912135ca6587d30faa45148fa922f29d22b4a9cdd23b04be13bc9cd8cc729ea043c1518151027a5164606539b8cea13e4383848929964e6c3ee8797247613bc0a8813d0ea2509656b8aa3280b0a84a7f539b8ce213bc16b94910de54daea749305a5324a4a969c7950fd6476408794cb29e94ade26b86ce866f046433882a9288e03f4277843b09322314a118336a2cb0a848b2528fa23e29a293fc2a904a948d62c3861088630f541e8839b0861489e2bf8150902348ec510433782760cdc4089234929f18a4318921514710f361e680fd02ba13bc1df894e99cb05eca36494fa90a288231dc07522950f361f0811b077e122427c816b256e18ec1e6911f0a0654744a78951199e0ff42048ce523be0e6c1a4936b280a0ccc01143cd8faa47d43e783bf07c20f3491d9226879b1f548fa83bf07c213e40b592b70c76122493f923b191e322448e89191596325c94480eb07994a263e9914509a61094a9f8629021e1f4406184ef02a204f426684cf028a4a4c0a983cf27360b5c05683330cde1be48c487fb0aea511293fc7d309de25040759485191e322421292889283135c3e99145091248bc947463b89120424703927f2996140ca8e8cd707fa10244a1894125a618eca4b8ccca5b70854a5152c587360fda95bc3bf29020f82947d23b191d4a262699145091241da93fc4ef2a8204247038c890faa47d43e79227a5122b2a5d0c5d90dc10f861f08ba11c33122414b82db02261fac17c865f28aa4a5c257922717292e861df8ba102ba46345104ba187c20efc27c816b174203ac0848e1922a2122414e925922ea47d416f87d5223e305270cc48915ce33c414e94f0974313bca428c9317422b2c277865f09120a7488c8e19223e140c4a8894f199e0ff42048ce502a2477c1cd8349280a050c199936b0045386624487d518cb1f3c93f4ba19c0e2b2c14e86af191111461e883d308a24b6a1f0d28f02ba13bc1df848917423194075814d02125234a738c792a6a1f4c3ea914523ea53a45648ac10bb20f8426983fd256e49ea632cba1251e05742778489290a479409e930518ca4b1462595350fa21f4c3ea9425018645143e784d31c3209ac31882a32a7e3a9c2128c4298cb13bc24484431c0e53ac6259425299654746325425a84a1f52a75c6570b052e86947815d077e2e840758109291a31e4a75953589124a5c88f84af1582043c151945917e953aea4687d523ea2a44a74c10f280d539e244826b05464c92a53ca4d159131e65628c79264f043c9939406a91b2ae462b911f0faa47d41e6542589122adc15194e8974313bca428ba0a60b0efc27794851881495626b94cb230f450c36743e18bb213bc1f091870996495297dc2dd13f54b8e2bf91e4a58b13bc24485d90b064794314813d099a0f4c1fe85030fa21f5406187cf29da0554961c2a125854aa62698448a51f0efc27c816b231a283a913c74b0f9e1dec34081a704e109aea77848929961f4c8a284d7156e5214aa080eb04d62b028c6c0fd23cd42a635e84d0a0ef18c4a9f4e19972a313a526c48910e647d43ea9297223e12bc67a94eb18f921ce087940724b20a7462f4835a5f626f225ad24d018612e425a92e28ff3197c14e930f0e8e0b7c9bf93248f13132c26083d28d5f12242c3951d08221f54a738e188d5b432c36391068aff13bc2bf458389de176494791e48aff13341ea43e18bb2479427780eb260a481a1e6c489294d0efe1df86bd05c6057c0b182eb09120f3426b94cb0fa61f548da87cf0ff220e441a89c307c226cc32f887313761714526867b0d961b242bf85830d5e1ab43f38789059529360b1815f0c5218c485489be90e7197c24494cb0faa1f3c0a388730cf6161c4dc8a4d258a26fa526c48929961f4c8a284d7244d21ce3188a4d137d1fe61e683bf02c60bac27c83e120ee1fe41e6848929961f543e785f502c60efc1e683e120ee1224a6587d124460b8c19a82290d7a18a431888732153057c0b1867521520424183830b28de463437a93d1010a166c3cc50778912532c3ea87cf05c60cd4114907717461f4c8a284d7028e293450b9227a45e43ae07591e4a0ef1224a6587d1244618c44398a4d89de5502439c10f142e197c14e948d04d90f8691d83be879b0efc171833504524c5c0af8163138e29cc087923b143e197c14e83e114b20f34a9143e182c6057c4e3829d0cbe043c24483e1079b1f44911826d05be28321dfc15f02c6) (ReplayFast.packedGroup 6 0x122416b86f90bce18ac26a92970fae200ca7e840b2a062282315cc992a2632aa1dfc4f109122adc6218c450546518c20587d518961e942c391190d5e11849328c4684d7001c0c5804b077e13c414484f902d603f431584a30c660464154941d19ca09ac8a546339c32283a315c489144a135494b87d50f4a1f4c8a287ad23aa1ac427889531452288c2058321145a12b42c385eb896e51fa256d38128b60ed20c5c0070e6e062a232c40f0959062e14480072992012c27884891c3248ec0c580eb18f254d43e987d50fba1f5c8a291f50f2e200ca748ac1157a4d2c207862922661704550821b2a1253fa135c07500f24622025c3bf04d6012c0ae8a208097001c358826b077e13c4144848909f205ac3fc84d5252e1f4c8a28739103610dc23280eb070249ec314862b0c660c4c19286e12a5a03ac2e0867b0ce2103c24484d5252e1f5c40187d523ea1f44061804b0b12184430d85e70df20b5c94993c902ad158e20f947a809713dc0a0813f122e2b2c0879259024e19e433b86110f82158c02585eb17fd19ee56594a91881119639c848909aa4a5c3ea87cf09f221cca96891d08ca05ec0ba889504b618a42fa446589e205440a2813d2566122426a92970faa1f3c3e880c30d62224c44b815508ca162433d92850c520a448b68124912f103c338848909aa4a5c3eb88030d620b5c37c85e70fb21624308861925b60492449c67102a2051426684c9027a1f44061867509f21fec8c494c711264a4ca998156912719c43e8924d05ae1be42f3894c90e713c40a8813d0912135494b87d10186224c9498bc11571206e9598c8e8e73206c39c80eb191e4bd4644473989e2054409e84f90912206ca96840f09aa4a5c3eb88030faa1e943588c8f0e7219c464485870642451c1b186291f661b8416b85c1215e1be239cc40f0912135494b87d50f4a54dc64491190e724bd40918aca9037122426a92970faa13e40849465052254b4a908c888ff30efc1358289191509ae003873704d51ce619091348e6f03f4a69426b877e0a2427c818b01d6042491d952d22a212243ed95288317534c003c73904d6062c00380eb0512122407e81090e6e1f548fa94e915b51ce61df818b04d6325a39bd297223e135468c426b877e001c0c5826b01d603f40848e192476529a135c0eb01fa0424575923b1499062e003826b031603ac07e8109288909ae003814f031603ac24494cb0faa47d4a7480fd247609aa0c5c4d70912001c07594cb0fa6451491783bf0316116607e810915c5062e24480eb29961f548fa83bf28e2135c24480eb0fa6451491781091282315a003c0071036062c22c815d05122b6c08782a3195e548c3e887d50fba030c8fa879729d2353c606893d127e00a416e929305ea05640a0813f238518be16e8158800f11640c5881b02ba0a2470c943d0912043c151923b17fa31bc488891325a645d417a952305a61f443ea844f018647d494981591a9e050409f80470052001a22cc4590912532c3ee87970316206c0ae83bf0e6e509424494cb0fba1e5c3ea91f50fa2030c08782a31a9e45ac94982f9027a0544275921d0912532c3ea87cf0c5e301239bc48929961f743cb94ef17de53b490e462f8c6206fc33e44598912532c3ee8797031653bc40d815d05120efc91d84590c5e2a84a82921c8c5f48ec24494cb0fba1e5c3ea91f50fa61eb43e880c329de135c08782a329d2353c01487f90c5e18c4439929305ea12dc0a0813f0d8e03cc39c87370f461c9c05083bb077a102c195487385ba53245fa47f98912532c3ea91f5021e353c15187dd0f2e1f3c33a84f90cfe19f432e87f9037e0be23fcc6bd05ae253a22ccabd17e60a8ca7f8c6a8317206c0ae8289077e122422c87d10faa030c91187cf23ea1fe45758c1d192e043c4b289672476317c439865f053a2e8c3a382df04da09c488e80290c3e037c0c5814124b91fe624483bf051211643e991b5228a1f4406187d5103605743fc9253112e2b2a857c5e72469225e3ea87d10186225c08793ff252605645ff8917123604f40a0813f016642bc64789410c6203bc8d587170f0e0b2a929c3bf0512206c0ae848908b21f543e880c30fa645148da87f9112e45ae338867505ae1ed427c894f8e0e1bca4a6cbff26be323244bc893159647d424484f7021e310448b865f0e8e4c3c4a7489398820b7c5ff47f982ba0a241df923b0ff2253455c889711262a94089911d05be050409f815901665324571925322d6536a4a6c3bf0512057491d87f923ea1f3c24484f7021e5324a4284bf2512315c4a6945f24e54a2627c863125121714a965289821e135c5d186c917e2315c25c92b102a6314405680b7256a3152939c65f0e8e253e9bf94708ff347d424484f7128a30446298adf02261fe240dc289077e13e40b5881b129e283416e848914b213549399296929f206ca77894f05ba1224a6592738fba1e5c90ec21724e5253e4fd923b13f9206e5208a21091211643ea87cf247628444a7881a8d571aac36448d9852e0b6c17c4459a9964a5c26a8ce287c30a8c35743cd873e027a19bc5d903d90a2619b86b107c248ec1e684ef09120a240ae845901d6042446c9297223e12bc9cd48d989121f4c3ea87dd0fae45148fa8797100653a45dc8ad71546134c9a5821b29fe49ec3148679063e1b849b492ec88b3)) (q (ReplayFast.packedGroup 6 0x1734553533b93e2294299cc06103294a7694e8a171ce628a294eca29056a12944ec926914d229940b08a630cca013c94e832314a14a7616d811309ae103c2e28bef0fa21f4c3eb80c3236a200c0aa861b097215f494e51d3800e299a382c49d0e0a474a993c4870822186c40391d92a394c960b38a62a62b044414e812893e313c4358931514ce1bec9b289f0a62b27c435884f10bb21b7c37e930594c6012c4ec52f3824205aa976c64f0a961a82970c6650ded4b6e21e843f098a131c9fa463d8a8a18f2969c54f067d4b1e2d193aaa3470eac1ae83288c7b111c72891a30c7910562ff83db08294aa6237827b25514ae608c84a311954ac62d181cca553202c0cc805f08f94a6e1bf8106a523078c9f2528f8c024f2a944c5ff279549de2a29197088e4ddc3ab5273852a4d02936c0b70b33044c0ac41078a9e166207dc425020e381c19792af01f6536408540f181be03c2929c19f03623f1a90ed21d25c210ca917ce7106be430a90ec4a1093a10ca1d0c3a107f547fe504821d13fd47e67d78710a3d3122499d51c5872a10042e293450a01470e8e190650c0641728e1c6070c0a440a8dec13700f946ae04b81dc88bf1af499c436b88be118c1b5467f89220a8c33f51a1a0ba42840d78fa0a2d712742728508a2ab16cc2d782c6a2a30fcc1fb8351017d452e0098194a26b129435150af9ece3dfc0d38f54a1471ac4a8d4fad89e2507a1eec7fd100e49348ec85010a0612ac22d83dc9a9f0b648e44d198ce21be2679c6bd0de133ae13b819099330d7c1944c7b85721f62466c5b311990a2e08e828a98d704643348c6a974313bc5d04c7985d21ec2635c2af288d312e2c8858f0d71310e0ac815708be551a5fac74d271a1ecc22d83e297df135c2804017802e007405f40e580b203921f8c4cd07e12ee623f934a962b11fc954423d8cda08f2586c3c521452c06240933e8b7b16f47d64afd853a4a42555c48f23fd2a9e27892c692a704448d0494d89064ae23f8c32f020e381c24a92af01d603ec3f8935b024d0c8e8c68322928303f4a42488d8b1e0d2c1c347c9a3f2140a33bc5750bf518ce2c594368c57163c35345eda3ee049a22cc6bd25860f4c1e7855524050c8e27c845905d605ac025867709de48eca4280eb2a8225341919505128217b40898a4d162a2c345828ab508fe1f222f6cac109a6254a2f4c29305f10c8e4a68677247613bca4280eb2a821b0c26b950512a6044c315847f223e541c3e887d3018645140ac927b26962bf4191829124d90c8e88f87d101862e5409f8141096e044c0ac924d06462aac14994fe8647151423f8113074e1f2420480b5111a0c8c5539181084a0a4c768432386260c8ca1a87170bda17a43194afda38a2c02315caad161218ac57e467789de521408295410cee5524979462b816e10240ac91bd0c55254e5608ac5154211fc88f87d10fa649348a2927b063e477c55f87c9016e10242f7954a929b13bca4280eb2a82122c4a689531772447c3ea91f5053e49625dcd23b18f631f4526c64d0df647b24a9c4ef290a03ac4a7c48b053e4c924a6c48b052a0b6c8ba4941aa0a2c2c5598b03158e447c05b8113272118be05b862e90e71cec8fa80c30faa21ca33bc4ef290a04140a386bd27f2550496191df073617dc97985f90662480a1efd2e507bd116622c86768f93102405b85ef271a056222cc16309de48eca4280eb0f92116455c8aa508fe134c88f811305be1f443e980c3228a056493d80b7063e477c57047c989de521407595412476058c087848b0f920b5c8ba894109a6447c3e887d3018645140ac927b129a0c7c8ef494d85322fc405b8c5492830a6462b489782c604923e4c4ef028e1af49fc948501d6012c0b1923b2a82225c332848b021e041419a82c70f624bfc11d824b048e090c3e485b90faa47d4093806512824f444a680d903c20f4c1e8839b22ae14642b4833f09421a924a6c065258607bc2eb85330ad21e624a0c5b909de0b0c46684690d4a15a411085fb0836036a44bc48b021e306c6798c5d05be134c88f87d10fa6030c8a2815924f602dc18f91df19d519de27c816b235e012c4e284f902d648ec0a391af262e13bc025848b02a2550407586770faa47d492c82991439225626b84d31a65224e8ec915510e74db425792929037125c8f447f989164c923e4d11f299633d239cc06f102d19ee03680ef024d19dea65928e8c6718b431a87c88c57447c28185010916135c58645eb8032007c18d80bf07e9114e0878158877f122ca65428985ba5352135c0eb29a5062e08281508097001c144804b031609ac0ae83bf256613c4244845309aa4a5c3e887d50fba030c8fa87970bd64a6c2448ad705464c1492c45eb800e012c0c5826b02ba386414483bf25661ac422985eb0ce2122426a92970fae200c16b86f90bce228420795028bd7122426a92970fba1e5c55b8c4b054612b6a7f8bee88a72b3c6558ca70546447c3ee879729fe300a1dfc4f109120efc31584d5252e1f443ea87dd018647d43cb8633095a0a4417c821d08a62b5a256c40b0912135494b87dd0f2e1f543d287d3228a1eb43e880c30d6213c4a3286770b0e2ee419085eb095919de20584d515ae32e49498321096e12b2319d36b159918ae2448acf193232ac15185872a3a45d494c9276877f38641df86710d62) (q (ReplayFast.packedGroup 6 0x26c405b951114350f7645d886707ba17bc45343dda412219c45888bb0cca252c448840106320c6ca8c83dd115e1844250857d272201ec1c652098a5a149c45685fb136147462598bc0923b06f40db8e1090c7101443188a2912322c42e288be910712841c6486985b24742431c87710ce218c200885509f20c64296851f085e252c44185db0b8a43bc8d78859112221a4462816a91230c6418d931306421f5c42e880309420e1c2be821d0c3510162e1885502c6170c48e85c302ba22444b6891f080a3ed43e89209021e22b2904c0c310ce22b431788dc917b162c93848a3914622f28a3c4e1079d228e451887d1276059419189a08b871af418e843d028e170a451c87d02ba260c433887d02ca2684451848b02c64e244b188bd0fa2043c061862f11e544f62238f48a253265431889a892f318c44bc4bed9176122426b84fd0faa1f3c18c93a124121ef431488af116a12549c14991917200544be498f82125252273c4e7284526363188950930f124ca18497b88fe451a4b6c319063a25ae277941292974e1c975492382c62122481c70325c10bce149821d05e522ce14f9448913b1af427281472585219e44e816510cd227644e898f227a263244ec98d12462644894889d1166248c35e866517da252c24584d729961f443e980c30f5a051c96184eb09de261c4bd923b12064e4414a8b95265e128425b896d12d6451c19091f78d8e0ed28ebc80f27212646a0d8990a27b012c459512982ba219a6f6c49d28952fb60b1886697d7131c23e4be789c614225dec78b0ed917ce2d085f28a7314e41af8e5097771274380869e9763077c9f047e782220a749ba91f7271d1e7e0b785650fcd1c1614a8d4e86af059c5cf870506ae1d1a36cc64b0db90d5e0b0816513ea2ec44f284f90cea049427b84e30226197c14b86fd0d624fd44d7845709221b644f5858724161e7c6f68813102a53e40619145245a466c1ab8b95009e18a4257844897630d044fb4bada27a04aa5cfc16513911b6635886d88e0b05943a386fd0d62145c39f91710e0a049411289f50dfa13e450b84e304362e7c5d8849b0a1248a420e93691e412e7e358867506aa161c8328369246e44a48eb4705a2e21c145dd4b29833a40b254fc645260927e60b28161135d1d1e3a38bad24762ef2156c2e50ce20ab4381938d0de51d1e4fc816516522f9c3a3804b17d91d1e594941d153e122c0888bbd235e049416d82950fd62faca7f8b9e86b3044432f927d06b21d1aa0ec15d13f1209e41380a0a80b27249fac9ed002a27da9e4c9ed081627aa9dbc66908f94dfe26d937ea75738fc713819b1c254e6e1909028993300ac64c53918032008408f944aa71b19942508c4b0d4d4e067e981b31f6d4dfe240844ca6fb0b7c936537781fa33929b5c42507a5161633292e10b0a1bca945c06f25154da6a0089c8a6cb4f4483884c725d14d7e0d98f58a6b709dc9e8515180820cea398d1f724e5025604a9151018117ce2ff856507b602e42f9878b0e614d2e0b88093008e1dc2728c0351ca14d1606f93eca61700f49855341804e0eb464c4afd875a290a003c6c3000d1ede0888afc8d0b19a42528b1d0d0a1a8a3b7c76f0f6d4cfea8f82f8a677367c6ce82631af54c966d086c71b594c1635992bea4731c047d6c6652599206e328881a9d6b129415a813a98ff4d342cb4c5b85ae0bda1ebc4f1028e0f5c7d64bf9a4724b2a5a4c10923152b163e787bc9437286c5a4815d15892d265a48eb518b62fe40878eb518b60a7c50d816518fe122c3f5951505f144f68fa913c8b570acc250866520f61a9c3278643189616aa977c4a10d4d4a7e250929e9d6b058c50d4eb389da17649774eb19d623acc3638eb4a54f05ec0bb8286993314ec64c5017a02e3d6c0d6953aa02f05f40dc953a9c77405c1af8e3aa53b064c9e894cea51b012c00a51d38a96176a258d0d9201e08147f043e58e9a1ecc3a584f7068a02dc25883e4a2434a3494b50cf85b22cea7ddc6e709a12efe8cf81ca9737086c5054a6993a2005451a4a67a9da2cf416c8b2c920b24147dd4a6587624602531c543276d296e3188b5494a304641744a398dd640c250bca17173528a62479272942f05944f1456b8ad64d341b7833f092e166a0cbc5970b2a19a40cb4a05940a448486285fd218d281686490cf0c12434a4f8d0851f1e06747f049d98d624a9a4dfc02310465292331c4ed0bb244ca1c8c5330b2a0e44321823b0cc521ae09a803901923c02027c9d910d2299c0278a3900964c92434ca29009e46bc51c4779881e1402335c29d2415021e0f88270809f28144358a6714ca21a450b8779010e013c53189f1253a29444df840f052a19ac5df486990d2299c435c04f260921a6043926314511de6043804f14c6135499d466f855603f408c84a504aa04ec146818128d119ae8df8d4e810f27640278a6323a6013c175929d02d5013e5148a65010e299c4ec8161009e26fc2e6923b142d173608782db0cbe23643bc8790810f021c53486650e024b34679880f05ae179c5028a1714ca276424e821b02c245ac4df83fd052a53fc3c68797018649b452d8809273a185c2e28a50810f45c450b86fd14ca3eb42e085cd1c1a28142f3821b13b20bac4f8816114a226fc043829514ce353c952879307fa4df22e6c86b10d211cc335866f224e) (ReplayFast.packedGroup 6 0x54ba6f6cfd31f9223d46c78d43098e11cc0cf8ded1af24f9c37948f3808223ca7e4cfc91b1623d46c783071f92362c1138fc901b2362a7e9cd970372350a7e4c1b11a852bf62b48afc9bdb350c47a8d8f08e211a40dc819f1b2e35e434c859b0ade53ec1c44ddb9bda08846ed4eef8d321c1a6f6cddb11ea0c1c6c74ddf899212f40a84ddb9b16376c0d98d969bb7376c0cd8d789bb7364447a8d8f0362350c9eb82771b260bbc153812495fb10fc21e854b2121248e2d685fa91eb06746bc81b71b2e15bc9e381b51a8523ce262843b097a4bc419d48f188d213421f7c3b11bb502561f9809507dd23be1d78dde91d3060c0f648e788765262472c019003e02fa471d21b17dd229e4538eef21e20ebc87c48dd86ba2bf21f7c47107de134246bc4c507e5229e4539107075a3bf2453c3ab07623bd2445ced111163b52447c51705d1222e1d58ece86030c04066822689c312fca4242bd89c2138c2e942bb857a0aea2f9c04d0422022c2f9466d8cda45f2424ca07043629aa30ac50309ae461a26fd30d25d51206140888f0902239c26cc41906320c748a3448189023f4c4794481911e0a0438084d911ca12044748849100913661408319063a007c89c888b018e4e8a240c88f0e0223c424088f50b8a147c29683a70bb60c649844481911e23c4140831909c61ac437e92c3027a137c33292eb254a127480287b11bda179c1fe8421083a229c47482d7021a239426c848102aa0c843a4874d228a200c224862926061854912885889bf223c37e88f10a4e147c47984df11d223745f3849b11ad237647984df11d2223c47882810a4e147c20e88d791ca164c2c3832111ad137e44784e30d624b0c18c814d09bd235e44786fd063243da424c4211091223e7f588a710920a0418c888f23be239a447c51f0a5a23c447788f51092248c471888f11ca10447e487d710061f440618281063a0c6c1d385c50bb6237485788d707f644c62f3858b0c21235e14080ad07da54444d888d6a15f0a0418c831d06360fd41f990ef0bce031c3088ff786be3a1a447c4d705020c7420f92b5282a02b4447936d0fa2030ca8888dd2476235a7f5d41b11b93f4e94688a690b3216443b821b10913f3e140831d063603641fa4fc186be0caa7c3c35713ea17144f6463d806a18f27aec47b25513c3e5338bfe806700cc93b4a63805e298a241c4db09053c2e24893149d5b025c9d14e518a82468a4b6c0d3237903ee4b680fa9c5b4acca32497b89aa25ea00ec01f0039172e0f185ca977719945dd4e0f8b5a47722f5c5451ca10fc618e85ea874b13141f8409d813a0e925f6d29505012f36088949e900312fc4004baf8b7252ea228c4e908a12dce1508b729653100ca284483890647ba33dc4850cf5267e245917492f31364910401d803a3f3a2f5c5eb050125be08494ea92af121ca8e494b89164962497c10928dd245630c8f4f262508f635f823c921713bc2758714917f06940d193aa916b22d445f8f6f034e3e6a45fc1a10336415245acfeb1f7e06cc7ad48ab915622d489881bd037638b245ac8ab1c4e3edc0df8fd2915722ac45a81a5034e397245ac8ab1c7e06b481648ab834606ac0d48e48914722ac45190af034606ac7b848ab91564e040d781b71f8122ae7aa8f51037a3d72451c19b03422ca2448ce65033e3e1a433c40114bd218e4318ff703fe3c3a431c1fb03f23cf2426cead1d8a084474d48339f86419c1088f1c8f8307dc2d281c88cd702dc16e81568b87440c88385fd22110c46318867c850319ac3e08281062220cc00a85c312f920ce44e87c18cd620cc497466b8502012c188445d8cbe04443e043dd92f225ba140c281283622b2140c84d110e0f74433845d117222ec2048311091222b418c80110042007c00c88bf09ae13f43ea87cf101e22ac32f912524fa2e8c33588b50afa18a44578281175e383a426c3dd062222b445d8675063214b4298851f118a170ca0d88b50bb6224445f865b284d0f7622e8311115a19d41ee941b02be1c1a1eec8ad10ce117445c88bb08120c4444383dd0cea0044010801f003226c4a0d88ab117e197c14e8bec87bb219c22e88b91176102418888ad0cea0044010801f0032179c37585c3283622c445f83dd17da0a7419a823311550a06443801100420c6c00f80191156047c32f82810cd622ba22ec89d11590c46188816510820c440b2884d08ba2162426c16706211176188845d1067059442a445d91460c4422e8701101d1176188845d02ca213222ec31108ba0594424445d8032149c0cc801f018a0b6c1758867016e117417481891e15117644e83118622228c433892f08ba0b9c47788b91216044c8d789570b8625f4317874d0f664d744cf445d862224bc45186650a5a149c2fd92fe880b122c38291bf0f850f7620084d508ba118427e92e517990c46431840511460f7418888e710ce260420489210bde4e1c05b866513624bfc48082d710650c46451840510c60f7443384d50802482418885010fa249349ae88dc8623228c202886324120f744a591af0cca219c200938713624bfc16b831111ea245405b85ef10672fd493643118b8a100426a8395062214048e287d10fa6030c92687ad26ba0ed4471883311ae00c4a888b95016a02c409f8826a413219c20084d507ba24d48d7895d0a021f44061938711e2)))) (q (q (ReplayFast.packedGroup 6 0x1ac4528849f09c62f9c36f8dd32742145ca05857327454e8678793a094a3057c93b940309e2129497587b10cca1ac46e986df0dba3f2c31f92dd14a20ba4a17847d18d615cc8935403a8060574a11ca6d283f4a3452953f5802a330293bd27727ea0584a01c15d13b54fd693b816102ba294c00a93f521ae29b42529294a74716b49d15277a80649daa0ec5e12796435aa01c167296d49dea01927702ca2d5aa01d27702ca32a465f8cc3002a171486b8cc10cca500c2a985551f96430ca1584a1291632da93bc16b24ee273a17ac2f513be0a8c4d65277944a00545168a251462171486b8a2f0cca127493b541396c217145b453f7a10a3e3c4f881b5276239c29faca6f14a6171453553cba7961d1a3fac90f0aae403c2e9808f0fea43629ebcaf71512005458853cb97c617145eb53bf834a3d8a9d5c9cb043627729d4c7910bd14e961a18362a7470fac2fd53a185d242e29ccc65f052e32129cad4c505f54dbe10b91fe97372e6c51f4801899a20028bad1c526dd450e29b914286130c247774fc18a763f0289cc0d126c5405e30190169ebb11d47ae512b876244e235fc6bf22e9379e2a68de69ca300ac7284ceb80b633aa00ec01300390d6624883588cdf0574337456b8a3215aa2d5c7030b552006262880088bb124422e5017841644aa360c065202d0f5e36083d68297052c1cf920299b70c6c18e8cdaa30b48f48c2539384f231fa15ec7010cca12747e582bc8f5f1ebc1da538f890e4a5a6f8c3491be14e3633482ab0d494e1e50d8189186d4e0e615818918d14e061fa8280a5df17149774f538ba23d4a446c42511194da6080818104a949962059264a69f085c5505345a6720a3262dc78f18b54b0681f83d107a60cc4960533988fa4cd64679338a3c3478430d51b79046046411980e9051a008c9e381cf0af22fac164503f8bae4e922f4c2d9042e17a2745c64528712e6e5cd8a708f53101c74546f78dee1ea437c4ffd9c1a173c90f4f159e2a40fc7fe452ba36e532a292c5250a551a1634292e8a63b1ae49745315a61a0302988c369098e4d32984c0d707a114ae29585faa60b0b6461b52ef881e185a367c21b0b8a1b3a972c5c50c2522f614b8d4e8f531ac4383470b917a01bc38587a8a55b086483252a98a5214bc2fd52958cca49de7e59402a4e3162465c526d8996133416252678ad21a9a89ac2af0cd244d292dc4c109960f3a8d9c4ed0bb21efa745c0b72365345e745949c9a2b15442ad86a499b70fec1404ca7810a3992633c6650df12bd65ba8af519b530a6829835f1c9d2dd60b1804e95eb2dd46538c6724b6345461482dd1a2e013c933879511262bd2933c70515eb057457a525b82ca013a91fc09d057522f6247806f117948de2058fb4a44339c47c7920b83724342904c3af11153ade75b9028a243122c89051e989860b22806c65f23d13c4e80681ff1e2547be35b82c8a3b712fc261809ea38b0c6c18e83f305011d1611c8744a37f4cd40c251bd821e1e9a8d1c40d06420ee28cdc48909f908d628c8234a30f051c163428b8cca4bba143c28b050d2f2e5e589b104660a2e2ba828aa2fb233c9e3428b83260654338828a8c77045c31d51758476189a7bfcf7f036a06ec7b84f7fa05a06c47bf5173a68a06b4137515b881e456a785c6b10df61b7a5e6d1f5179a03ac78541d783b24c740eb814b09a1451e83f902d05de4222787ca671e1e310416f8b4e8d6b0a8414f8293158d0ffe1ff86b52335450e2fe93caa27315040188328a15f07945cb5091814a1c948bc8bd4a00b169410281ca9fd7125c19f45b78b6e0f4a63dc17918f64fda7e9c059017d16562a885949be312841c44deda55a4d3c23f84851621232e0ba855d0bca232c2994deba732283a39cc4110e71379603787a6963b450c36448ef8a9e15348ed46cfa47e1b3a342cc6b281a131c08c82af094a2c749c6934d0d090fbe47783ef1bc9379e21f843b277d366e6f48df10cf237026ccc6010b420ec42e34a638116298a6c9c179087e10f46c94d978d8e37aa6cac4c5087612f497385e506ee0f4a6c9c5b324b5364613a93d09b1f10fc21e93109b1b10ec23884692a5e4c7c01e838e9b1714dc2e348ef875a23ba6bccde50d8e379a6b9c547232d1e2e21f843d24cd17c628a81ca8ac316946ab86050ac21db43c585f09adb1b1c6a547f58fea355e0fb93a89a8707dc2d2917303950b563d1872b015505f60be8d73099212f49ca8d4305aa362c6c78d5703464f0c6bc4d579b1e0b546c581bd1b2d350e6a182d51b1637b40dd8d8e91eb031c78042d59bda05f46b98d8d1b2207946cc8d951b361b1c6c788f51a86355c013817508e611a40d481c11af2365c130856f0aa235b496d808b0b2a1a8c3758d9305da0b526cac17d1ae6132425e93929b1b23d46ef817d1ae600fc6a1824d030a363c2a881c11b2d31be0ae804e91eb377c47a8051019223da47acded1b1e05f46b988f527c24f9428c8fd31b2d23d60be8d731bbe094c6cd8ded007605d426484c7098a10f421d8441097a079404f8d910dc2366401186c700aa23d46bc8d991aae363c0be8d73098a11cc23a84bd1b2a0f541d88247051a36341318c6e9fa706ac9e38d789bdb05f46b9824d1bbd23d697385e506f20f4a0bec17d1bda034c47a8d8f1bb70c1c113417d9bb605f40f34fc9807a) (ReplayFast.packedGroup 6 0x22c86c91391e55113689587a10fe615048c09289011e022c86c900f1e56077c8b7438386e23b8c02483551f1e15241c190410856432c1c28d04885700c41d687f701550e0e771804906e210ac86b83271f1e15241aa8dd323020eb4865838507064344226900f0eb61f1c6e98051036e06848428fe11192064413d88ce8f8f43642a48ee300623cac8d380dc8eb74ec42efc1a11fc111360f08aa728e510ae7c7854900620d543ad912a86e30dc48208e7127463b8c024837120820d547388bd908560ff416a90d70062000c6e98dd11baa243c3fa900f09e2023c05087250e4245fc8cc81fd0a1a169c2d483290656135423f93130fa21f4c3e39145027a0544075844d0c521b74265925088570d5416a90d700620c7c865838b075a02ac392872122fe4664194850d03fa243c80741fd811e471c0e58fe103ea07f216ac03105a90dc67388ee30092000c27c8dd306e210ac0f2855725ba482c8b485df09e216bc2d880d90eca1b742178145049e51e4a70908503523f82905c1e5064e0c7c1aa90cb07164e0c2a2916927be193486d442b9dc600c4024835521ae0b561d882d522550dc67388ee300920d547c785490856435c193938306e2432a553caa70fc50dc69058dd3033e06d47f090850eaa15bc7ae868906e14e0e1d6918088573e3c738803122561e8c910819f0e563f8428781fd84c23caa024c049208207f421590c3233a3de46828f8ea683078c0c2520d80a2032c0404d99a01e023c6ab4d0583664342215c42b1dc607f40249041000613e4682890f201e366486580d50865366604780311b321c8c39090d1233223746ab90d89a0b41046828f8e9b3350940554d058366066c9c190d088573b8c86b83b10a820124820803103fa02ac392872b22f21c646cc90d9085623748688573834e15ca46ec5690e8510ae8cb8f8e83fb01248208e71284e3b8c02490411ce223740fe90d72196009c00184f908560f6460f890f201e023c050872123321cb46ab90d907da3cac02381f50171307e7388bd9a7ea41020fed0cb004e000c27c8541076202ac39287210e5645fc39687191932366486890d908560f641f68f2b008e022c05c81f903fa3f8485c93e7178f06ec84248dd91ba39c4024816320823b8c6e98bd9183e430c8ce931f0aaa13ac5e387b502a2051c17e81e7241a178260fc35d075a332c60f821b1a092f668208ee321ae18341d78bd92682341246ec0491ce2000c27c93a111ba10cc86548dd9dc6374c46e90c3233a4c7c2aa84eb178e4f24a4287b505fa079a521ca43081e51aa9d0cee32742435aa13d0c3233a4fd29d0d42700054d060f7835d27411c8e1ad87229ca302ac8c8928880930124771800309f24d0486594251ca14d0606b84329ca3034c5214723875a127e29d91808093000c27c80492196036421940499dc63944193804921a239c4a1a802701461c948bf9341218646740dc8f8e864f023c045849f201d01267388027000613e42a5937b2402403c7f0808f00920c9c8658433085603441ec8f2b040602e439787230a1d0c9e1939435875a50d2193ce710a9648047f0804926f6403c0478171004e028c392872122fe1c7c1939435a1864674a0143279ce20c4c1ae83270ee20ca403880ed0a8a500c7a5825321b539467388ee30006435ca138e5101b2432a728d0d7075e3944868860906c23412728d0d7075e009c055872522fe3944861919d0a9e3e3c9008a50a84f13e421990cb075e290e52a8411148550961d783ad21ae4c2c8615277a4ee1c82a11c3af0762432ca0ec3792185500e7388f8f2442067c9c1c54b24023f8207ac12301e9000e00181652706000a9fac1b11f1d4e8e0df90d0a7074e8c820816126de4e0c0428e71037e06940dd90d11fc242142cd82ab27dd4dbe175936ea70713940b39382a747059c11353a1a33a430a9c1d09f018222e479552e598b2062460b5277a3320afa3e6c2852671127e9198f2a85eb30ac00a8c3885e7078c0964003800641049d08163043d08be1f69156843f1f3467b8219182d000e9d0800324ee087c17a830100064e844079277043e0bd47958ee31ba6057411780d921964e8c9c18203075e403c0f090d6845f1af416b9277043e085461b8c2b182e2fdc24f82f325d21e4c2f393d11006034c7f0822f1ce230ec0d692e4a7473f849e8907108da33ca9d0c00327424e8c820884914750bd685c93f5101e52fc7d682f4a7eb2cdc5b182d9101e2d1a9d1c2272743276c8d79422a4ef374c553941c8b7716ec8d54b73881a294a528c19f1fc122e64e889ff016e28da24fc6b5056e421217bcc69002a320217accdd002a33e2001d2770682000a043d45705ed000e93b849f0006021c17a8165145e4a3451247bfa9ca271217ac7bf02ca274435893a12246145c2f389dd05ae138c35886df0b82428c31482f50f221e4c3e7880313be4eac151867d0c2e22dc1fe849b17cd22de4e989df0b0e27723dfc1651359021e1a0808709e21ac436e862916c62e145c393a10ce21bcc16b8b728ae74ec47f0400382ce000a17ec5b30b7a026e04d81dc800749dc24f80030682021e9fa8ca880074c6c27887bf0aa618a439f86b10006374c54488b9116e2d1c59b8b251ffa2ebc807808706822e1a043c11105ae0a745d1865f210a204c17e9223010e410224fc15f24ee)) (q (ReplayFast.packedGroup 6 0x7f4390919901ba072c795820905e64f32167cf8f02960b3c0978f8f21a2000c1d3812d1dc60224017909082973e3c09790d9020e000c1d3814b201e169432084b11dc60c9c5df81fc8c83436400183a704c23cac06e876b0e520dc20a5c107025e3e3c86c8003074e48cc795814b27863f8402682111dc60c9c01780a90e4a1c84396857321860f1c86583db017115ce8bc94e28297000c0978f8f059e041c2d991dd09da05e42a58e71033e500c7f095490f0a15bc140814b02590b3e09790d9020e000c1d381e11dc6403c19385a503fa1c848cc81cb01ba12c41048f2b2172098486881b91ce206dc0649153210904d6277923c825f436486b810700060e9c09790d122861fb43f7919922fe04d42b98e710c823f84167900f200a023c77142cf9762156c2ae90db218606ac1679085049a3d2a320c03b1ba613fc02a900f01ba3cac06488c91e0202049e281190946233a2b9c13521b2000c1d391430fe61ca42b981ad1fc115ce0838003074e13fc8078ee3011e009c0544135826a43621b8cee303fb00bc8bd413580060e9c8a187ef22f23e3c88d8ee2825f435c86c810700060e9c09785511dc604d47388bb1201e023c9e18fe10ae6401209ac1071dc6436400183a7004e04d42a885a109fe077c7f08185172e05bc2b2803f0352430c7a5908506261504127824121b641d40b6c2cf0c3e1f2a097d0d721b2000c1d38f8f1dc600bc0978135a01e023c0548721233203749e98f2b04c212c2097cf8f0006041c86c90d7025e39c4771802f074e4f0c7f081fd1e56022c2f980a921961c9406b838522f202144f8813502da3d2a0fec0c91d5904be7c78ee3033e3f847c7826114c63caa083d04103fa1904097810700060e9c7718bd9201e0dc40479277014d190682090d900060e9c320900f1dc6023c2b98d568c8307f40978557154e041a2b9c6410ed515ae0478d42825f041c8208003074e435c09790d10ad6432c77185730a6e450c72887f30002190639480a68ad704bc8689041020e15ac2b9c57321b115ae86b8003020e07f40978ee30ad643441d391430fe61ca401d8003074e4834795808b014d15ae08387f5283904be0fe8175020e000c2a893e503d604bc2b482650b720f4418c8fe7253614cc320881b092e47c412686a2825f07f408385510076000c6e990d90d220f447f3837f0b2e166c2b5812f10351a4686b90411dc6041c0fe85510076000c1d383850d223f849068f2b0116029c0d1872b210a1c64127928f0a7e436a348c385240109961c288dc83fb41047c782651fc207f46824265833641020fed3c3020f39c482093a30006307c08390411ce207f47718027074e02ac390919904ca1fdc2b485ad214a473c336d13f0bf50996771904121b2366486c90cb03c6233479580db258a0f6c4f741fd80060e9c1e390c31dc600ac05587250e4245fc8cc8c9921a21fdc77183c7218605d41d3856f239a1c441aa841706520a04286854503fa436c80785b32395041e60f8e712082000c1d390d71dc6009c05587210e56466438c87a1201e041c1e8886727463b8c0138003074e02ac39587190e4246643d0900f1ba61fdc0ba855d063216e42b4853300864fbc8a587fb0cda077499c82650d221afa433d0cb21ae410486c92890a7e436c1278bc68f43168c0fe90d10c16362a083c3a7020e43649d18569045e1e843fbc1a51fc11e862b48551104a44fc2cb4107a51e06948a185410a7e3f8486890c321b615bc0218377020e194497b45958d861d0c2ca8185172e0d5433a864d007e430c86d863d1e951586042808100aa3f840d585608d13150453245c786ee46722b0c13721090e0e38f807086df3d3c3e142f384ee42e207ac27d08f901264338a548007000c86180490aaa03d47e48f7921a20dbc3d09041037a0bca1b8c1f503e23cac8528fe086df3e3c00190c301ea3de4868803d06de06cc820436f836e06848428fe100aa25b2179c92f210903d67388ee30006430c1b792e7004e012407a80a10112023c179900e86df39c400190c300923e3c1b88e710aaa0c6477183271f1e009c0508721233206e4868836f1e560984528436fa6f6403c7c780dd033e06d486c8fe1210a46940bb935b0b09012600190c30632012477190d706de0de401e8f792846432c8688609070605d42ae92e7121629540398560889b023c2d18f4b0b8e00b48c94383a1a2435c8658ee31f1e00bc29b8e51034237421b7d0d70006430c771804906de1574021890b25ce05d473883190706432c1bb90d1089a3cac0d68fe100b615860849188889b000c86192e71dc6009c07a850e8707000c8618ee300920dbc9738e71004e0ebc05580f58e4a1cd4221892f0212421407a8f4a86e306c4820436f86de432c1bb922086df3e3c2a18e71004e374c1d78e5121b248840cf93f70a9e46942b48fe11eba1a241b7400380920dc41aa8383089a3b8c82087f521ae1fdc1c290d1000613e45ec900f011e375479580cb26c643640fb85609bab023c018850f0e4246640d38d571ba33f849d890d897b3155c553c03b26811fde8208ee321960eb4018842b0156143429d872121a2466494881fd201d1fd61aa82d4889b0e0c1b8844d21ae1f1e2ab87a183ca4f82226c38306e201241aa8ee328461134865838521a244ac3d087f30a82000c27c91812286) (q (ReplayFast.packedGroup 6 0x488c17b924105e937561378d3982be2702562cb891a3e005469c426f854e09ba465d45d129509be137816313c246bc0258dd484df0acc137816305fe0c2c1488843259a0914236865d16922874a6e804b0faa2b145a2426f82c63854148830b11960bfc2458843259a08a432e94cb02221f44911826f1415232e088848b05d6197ca6e87d10faa488c3e791f517461a049ba812b00060b2c46587829ca34c3c0274e1582c60ac44e28e0f809626b200dc01f0026002c00d89be84df06241374df189a64a126f2c9cd002a28526eac16314e9374e2be88aa937f54044df44fb8916043c27d936c8bdb122c08785ed26d93746207915b1e9e2fba6ccd50f252d362e5f586f89ad7287488e8a0a9a87091c0f343118b120c42682c5c5240931ee2c492ac983f18d495d4bd98c9e0972343c17b24d50dd6343837497872f0c208858b2a1d2f2e2fe9058978f107c6f84bbf856e0962465c77322e51e8e14e87a28f8f0a7c3e348bf804e143a446c4a11119061e10a81868d9f1374367476f8b7231ea385c31911950f8e247870a812b02541fb4187830e22fa03cc4a300f10a2608782888427084c3b783e2977b33240258b5c854b124415294ae8387162c03781c29763112c0274915843224525d7c4471f8914ae26b852a972f0b9c5e54aa780de10442c58aaa94d30a646f24a65844240ba48ac4090bde2452528c643257d27c627791848f8b1cd40794437886e136c3e2496da23a27fa467c21910cd1fd676487f520d5233682983ad1d91219e0c48fc282030a1caa24079855204640808079027520ae14c94ae9037378c6f983b11ad51fde7418e0107623a5a3fac3b120a51fce0d08e308fdf19a408c82af05191fb6a2393a7014d1f8e813908b0c1642223e5c29918a51f1e09087db053231723dfca69147d13d627a94d68f47197c8d647a1a9fe3a243174785821e1d3e10d84dd05ba1b3c25c874e8eb7502402747558f5a46d4a294743a0a20ec4763472d8f7e26b2395c47926691c8e0f18b968d2316b41f692d887d30fa4348427b83c6233207ac27b01e901260248a6a8e3300ac7e04711a5da4c72351c6ed059d1a468628e6b06be42ea336c4ef2a79190618d831d270117ce2d98179243e33cc41545eb89e250620bfc4ef02fd177e2ea8ffc8b9715440cbc19727dd04b60968f14825f04bc81d902503823902083c1071ed239040dc903a832f15bc9e08061032d165601d805501564ae40404573977a405a02bc6b126cd014e02980568acb17cc7914497892e12842f2456389824b3a2b0c4c325f114de608818918a5065e02f8196896315d49e881950026203c3ec449f833a4202226cfdb2012081486443e987d242f41b08e6887d30d6c1ae8e6c879716e496c4139827204c423e43838b72455c2b181dc8137027491f809a86e34dbc51e43278aa246920fec55d03f90bce00e91e703b90b3e15d8bae84cb112c973423da2fe17aa055c03b27e5029e3fd828c8003029c00080aa844711cc26386f083fb010c225833e83ef025c7e9414b87d20aec8d5412f825e39b40dd907e825f06fc0de8e54825b3c4c0fb81f51e51041e0838e15037e3e2a083c1b3036239b2044c3550679000e083812f029616b400187c703ca155c73885dd011243440d681851fc200249d740898ad21652001c12f0296000c1d38f8f025a39c49d88fe1034243448e78355070a0dfc86590c3011200dc2a48329201e1e8c3958370825b3e3c2d68065033e4884a018fe10ad209843364089829604bc08380031ba6078409681d71dc6022427683cb1c1e430c39190d083af16b40f087e30d7a075a0a5c12f020e000c1d390d70296434429b8ee303fa099473893b11fc206ac842822321960f44304855d17620934226900e844704bc08382651ce24ec47f081fd0076000c86b814b21a23b8c1d380d7047a088c795900f0116080c9e9876b0e5245ec018941d0ac109960fe8003020e04bc86b814b21a23b8c1d38027035a07047f09085214a13fc9ad8f2b201e42e48bd919f258d088e0ef8222847b035c91441fd829643440978f8f0eb648820a5d0d7025e000c2b48ee302961d0c11e8107025e15440ed900f011e000c1d3802722f61c848cc92b08297000c083814b1fc23b8c86b83a71f1e067c7388265201e07b42d181fd0e4246641418f2b0192088a132c14b1fc23e3c0cf8e710006041c0978ee3005e4fdc2b483a722ae0994795913f0116165c054854f0e4a05b486142658192376a11ece7104ca0dfc1e841db83be16e48df416d806e15ca0a5c12f0ad2041c0018dd327a20654009806100be065c28d85510bf6203c1cd92750fb2106c0f68222825f05b48688107025e052c3e381e500060e9c5cb8ee3218648bc193849e82db041c097814b0f8e39c42ab81e521b2000c1d38185172e00fc8618f4b0626076c80781710b4a08f47f0856503524214127824121b641d42a2816c847b052c097810703ca155c0c2803f1e9600243e38e711dc6009c1938003074e09843aa920127b23cac1558355008e4214051812307061c920edc14b025e041c0f28557030a004400587c71ce2000c11e85cb03b63f8427686b70dba093c0d49084847b1d542b781770a9616cc3c291dd273e4fbc8ae823c82973e3c0a590d1059e403c2ef812f21b216940838003074e06dc8428ee3064e) (ReplayFast.packedGroup 6 0x13ac21d814705c640821abc04b15390b0e20588c68567102c19080a1076d089623f84d30de90886110816102ca26bc1108357044a2454159812509ca0a8c8d480eb290a1784110422584420594112870113ed08961128b9f044108961128221112e123c27b816504420d5c4f289f7280a245431892bd08ae254c4f54225912e123c1598125044205942f089e5248e049414a86bd22d60ff40b28665093a0d5c36184e529e612dc161939d242208947c392951b55225e110880f0bc305944f3448f93f20882161c10f28024b2c4f742b382ce0886159822113e50ace0ae89f284432c9444b822124762eda110c2b304422eda159cba905b62a641a08be517c60bac15b926f179a1e42110ca9924762ea414a874713ae2ea4225883b090a0b6c14a810f05d62f8c161822124de1e343c880c323ea5444247812b015a2f3c4f9806509422a549e585e10565275e4eb8be490cf112c41d42c397c6087417582211486367c5eb84ef176e051c35e923d17ba1af40a38d9f206a285c16185ef1472438a159cbe305660aac092821d175208846d58a1720e2219a521c341074e0bac5f193cb0bc2087453249d7802a2f5c2779485299203ac8d4883a93870a7c17c49c18fd649ba4a6c6290d8e478248ac83b02ca53244f3483b809e20ec0b28bde90772c8c41d8b75024920ee48a8ba717c220ec14a8c6f152d20ee48a8ba71732013c16d8d4f0f2a224c41d4915a4762ed241dc15d152d194e10a883b108513a62748652920705e499948e59d26067c7fa48958c0617fc7d18ff1033e3a3a43cd1c320de44443079108909f213c82a905f0bfe4182427c84f0c12180c833484f9796415a421d1010c0e1834886483b8c0a183c88247bb8d8254ec8c187ba90572d840258ce09033380475581b91df11cfe1ce83d2891f123c415470389164de2333cf5303dd006e0b1801a8b3b0a0420f91c4861f0c648ef828085cb107c92742ad9486291c5b98a6a8473199c933410191ca336a00dc01b068204020c5d16d03025282080c01b0e7e062c08089cc8317059c00d91b30202057c98d8629135a277c4ed89dd13aa197c14e8f6a8203040400d91b302ce4c5c15841018096006c98b8a2e802f005c47293148037059c00d881914da46bc515401b9032006c2ce8a748037135c11c801b05ca4a9c42191af0e06240c921830f0bce1304267815f042a04040c582ad26da1f5c4018a2525de28b2156c4d70559062e0c5844b0e06006c8f2824b20f61a8425092d3239e10c2156c2e51206179c4e1883b17860ab44dc4843847248ec517881984722064420d23b1455185631884db09de45148da8614903308e432cd23b0cb1185630a94da8cb3012c4e7461588921b24075831f0b82489a11cc167047116ae07780ed0e1d0a2e6a1948484730a2c50c82390516276c69c801b0e06057c2d58a47003619622d5ca0710da21c438184a10b564d940608a5d0532062405b8f08851708e414591af141d0a2e14582390b3b46bc518428b84721674225801b009e18544e5828b13a604445344659853201bc653428b908220f4381828b0b5615f44ee891513ad1856225804f0b3a044426b8703235e0bac9b6885510a2214c42789fd1bd61f443a88873018604fc0a0815926fa02cc51385ab144619ec38787830596000a2ced1af02be26d2166cfd91c6206d47b142398b3a1854517810900363394275843b028e210c35e82e321c6479c0c5823b04724b0c0e8881908be26fc32c82cd28c116762ce89db0c2a16740848015112916762ce804b1399167630a89c10096278424484eb29961f543e787b724fa12542ce46158c2a29b430a8a190c2a29bc30a8879053a197c02789db26620054075889594a6479c51548799a7218564a68a75129a277c4a68a1d02be25346f68895138a4a5c3e987ad0fa2030c175887910f628bc1918a71141635ac52b82df096e12e409f8141081e1714229861507760ed405982cb00624b524a6c04b13c2012c4a689c182be383a4a6ce5113991bd62e28b1d0f851a0693683ce8c57199c250862a89870674710428f851e368c99c437586ea31fa23dc4d509a62bd2236c01514a9006e912801a8623507c4ed4307809629ba158ccc105622d5a00dc2b300350a9e207900c80370a9c00d42b1802a32a200dc163003628bc0b181670622287c158831113660c1c1488a190212286c27586af29ba1f543e78a13296a17d2188c1670622006c51543118622012c4ee846d0faa53744f0446d89223192188c2b1135a0ac402589c0860f058c183430ba352013a183c3070036059c515430780360c1c0b18a2e860f0ac400d829102c613e46f683071436287ca6587d50f9e0c4402743078cbe28c4a6587d50f9e1ef4938868085ef197c6f842f5899a130c1e7401b85fe0bd400d86b7028e4c6217ac01b061647b2137c2f504de494c9df401b82ce006a17ac26f1c42066c718426f9c9e494c7bb4245878e07ba00dc16305c60acc153830b003648c46ea8121048213ac6f684ef098209bc148929d060e522437a865d03de50ec3cc806505ea2cdc5c38c7b1709006e17f82a7061637540a3818b05660484a80826f05221af442194890dea006c961929d0e8a090c122846d08f611cc23b865d004647945a494331bda018c03282f5170e2e245a3894d16fd0bd6087812b0e76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x142ca8840bf802205e4991407f9c5e3f5c0da8f608043044c16d847f1381007e245810f05b60a54439812a80331f3c9244011804204c400d8101003e0a0429685270a3e176c00880190b2602fc4a189691292257420685870b8a43fc03f910e817f004400c8131020202fc18c88c509d6261c0af804b110e22bc1f088ba80ff10843834019817e007c1728280802302fc18c88c5017e261c098801b017e007c3839431017e007c18c80110a4e147c00c849500fe0ab42c98433220643c4746835f10b904c605f83190502477c00d84e7130e05aa080c01f017e13ac0849485127502fe08080bf0a3e008429684d90bb5040605f801f05020404a558429083a0fc2080c0bf17da147c14091b90202227448f4101817e2fb4010801f02020c6444e8149135626644d485870642103409890ec8293007c49a893b0292249a080c0bf113a248205fc021003604044b4801f12c6254431880bf129214c428f865b0a5a176c38391f312b9040624081d90202179c00f801b00421c1c05f823f0296001c0f688ba84430dbc97741ed84361224a6587dd0fae1e5c40188bd25de2484407890083b304042f3823f0296122405f8021135226143e1840f2a19040666d91c5019e04020a5c0bf047e007c010801b05020c64296851f132e26ac4c1847f0bb61c1c4d387090f86171410d87d721f2200c19092ef12ee179c20f8100817f50a42e083a705020c64008831d23be13bc05f92f107fa052c0ec8531003e147c010865b0a4e164c00d8707222608fc144848909fa1f4c8a281ed135226544ba937f290e24d20f6c58710b9052e1fe851f0a4e007c2c9801b00421c1c11f828905020c64296843d03da0764244822107ba434487b8ef9006213f4a1b87d7100648d42f3856b19b6407c0a590e905de26344b442898042134c26b8998847f21c4187815e844300842c383dc83db008400f9129134d04c628390f6804304c4a0d8021061e057c456801f009624ea0f5d52501f5076600f887c830b0b5c37986711e1d057e00f8991134104c60b28021a836215200fc021003e3f3c00f80cd0041020e2788f0a803f147c010830f0a5a007c1a085da803f14b400f818503d60774010815d02620c3c0af831d087a17ac240866501060a440ec8949130225f444c88b109160a220ecc48103b20c6415593910d36085c3fa41d9890204c4293801912ba25a42e282ab032a233c47f40838cca020c966802102ba19940088527003248ec0ca93910d2e4cf44554083804206140ae81eb0022149c28f801903b20b9c0cc8597010622aa0ecc0210502149c250841f282a16741c186650dd6475a0c2c52d003e0764331415f850212740af8701273905a6725835f2099057e01082810a5a147c210849d254a19048e285db0cca1c040b491d7019a4e5c331413182c6008601084e505021c04332916b087a484442a40bf85020c6418e84ef2685008600d816b281a14c401080bf283608fc0f640bf87e205840c2841706322314140831d0636007c00c83fd285e04c490e857d017e057c1fd85e710ee186440391d90441105e07e82b506320a04a068011063a0084293851f003213bc8f39421079e188420b81e5033202042cb88aa830b14b428f818509de1774a1041858a5a147c2f181850a5a007c0ec8124830b147c00881848cc707ac07d44d989b20a021abc64d0cc50886027931310e107b615a80fd0c9a09620afc8590037006c07d412583da03ee092874701f608840af89af1392012c93489f682bf0574092874701f6057c110804b06822a720afc0fb02ba29da092c15f024a05744e44125824a20ec0af8221000e112c0ae89f682bf03ec1108a7706ae219c092c0fb02be049454e8221009629da092c0fb02be049491d8a92824b03ec0af86d9024a46bc54946d981f6057c54880fb02be29dc16d8a9b0442447c367c7dd0f2e49ba0afc221223e1f5c40187d1018605740af89c9024a012c4fb8665094a0ad44fa86d913ca0b6c5ca89e709720c8c4f689e3081e0894367821b12991b6673989e68c9f122468b94dc876f193c68a825c85c713ac36c40fb85c648ec07d42e385c60edc09246d98d621bec36c42e385c608842458b1b021e1fac14f928705f10b8e5c98b1a81f703ec11084f905c64bca2f0c79110d1123e398911e81f703ec1108b1900962eac43380fb05c6123c09292571631123e110911f0fba1e5c07d82e3024a270c10b8b9081f70b8c09282210916044414a80fb223e1e9c3e887d50fba030c91191f50f2e49cc24782db172a544417c814102de1784285416f82de05cc13445e191a21c14460450b808e03b401481110e2e488c28581a504e1142e3bb866104620694134448f84420b8c09280fb223e1f743cb85e9162d03ee110848b05c6049441d80fb091e2c8426a92970faa47d493980eb09d6521458d448f90760b8c09282950222088424582db009621cc4cf812b0052123c3a394cb0ea21f440a0813f018603cca888733008e112c46988d50ee1123e11082e3024a0a5416d899f01d6012c07d91fd17b62fa42028b9c81f713ac17181250442122c07d927301d6381c0a8813d028e2c6c0258b9505b6030c3a887d10e8e47f45e8895717d103ee110873b23ea030c3ea9297095e2e5411088a5164e03ec4ab8b1e85c70b8c1dbc16313cd0b8e17581210a16) (ReplayFast.packedGroup 6 0x36846c081a51a9523fe6cf8d7f034a3522131c01b11fe131c26481c50592098c17888f7a67623da131cc412676098c0dd8d4091ff36746a381a51af923de620829f01fa2ada0d5c1830036377c1238253049a02ac1aa81750992131c2398475097a077c0f2817d05921b840d588ff051a23dc6e08db71ace361c1318c4507de06a41c28d5091ff11c4234856f25b64ec411380d9071123de47b8dc9124e357a47bc47308ea0a3447b88ff0d8e25244938d5b128635524a4cdb31b06250e1318c4e91ff37844938d6891ef35744938dba8357377c12984c7097a079437084c9048e077c164817d049a0d5447b81ab11fd23de2388469070e0e3406b8ddf0cf3015447b41ab88e611a435281ab1292249c6b48d5d1aca250c33c8cc8929311cc23a828d08d21a946f08dbb1b66360c6ee86c704c619e464341ab9b7237340d58d8091ff377c12688ff1bd1250e6af86c71ad124ee26484c5088201cc0658935813e008a493c08f0d1102ae4938423084a05d426484c5087e11c42398475097a11a400d83d5052e149c8f280fd049a094c123893b071a1a940558934927711cc23a856f0b1e24d614687070f8e371a493c4c5097a0f3a490cb07150e012c585491d8382247248fc0e7004524561b0835d1dd91dee1b0877b211d240e76985fd1dad24061fe804922760ab247fcdc10356361a47cd08103563f7a448c47508e21104448446f88d611bc03148e9828e42a246ad0cd1cde0704840487d80de21f2469c40125451cc62458731077d234614f928a919f0a5490d48c78bce170472948c58bce08823a6c39508020b7405b874d02b2310c23183de91831bec02b48bd8e024ba23bcc4d50ef10bae175816a9177121c93248b189b6307a457cfb102bd00de01b94e28bbf05e42ef452d855214b21f1c40707c519863348660915b013c4dd83211371229698f92e722a20cec19c8125001652149d9489d898247a23edd3b9009d1f1e3ed86b50f8d22660d08e288f8f1f1c5744897803628fa448c0630045221e6c38d890d8e360242ec4c7098a21746cb8dcc90fb39c474c86c71d2d21de08280f9004521ce07c8105017d21c67f28f93033e39da289c29707a108ae8cc871d045608b400285130399219e21482c890bb37a4268482d9a8a13422efc5690bbd0bee17d86cb0c1218349ca42fb905220b43e787970cfa183c17d4859846649fa3d9c66905111d3606187d10e9a1ecc9c4845b231d215642a86070c1a445242ad1070c024422427c1a726bd210e20b8cf290770fc437c4823a0a60d6c82e477b86be0d6c72d41af835e392231ccf7f0ef606e47b34279a0623fec1028fb684e709cc13c86392622149a1e4c3c917891fee7cc8fa706be38823f6c0cf02d51dee0df8f7e8edf28ec2078a3c86330c6457a42cd859a4bfa3a3c45b13d21ff235bc6b7230d12c637584b08b9346442e445038c363d3c2814653909e194c30588428e770c7c388d1b11629191e54591e315ce191c1388ad70e2248eca648a1b16122ac4089847f0e671fac2f4471783523ee2388cae705b6178c56b435782ca012c13840fb86ae03ea0c5c18b01f513a627480fa8023004407d45dd8bba03ea333c66701f50a2e14580fa8deb4d5407d4245848a03ea2cec59d01f5015e02b80fa8db34da407d452d8a5a03ea293c52701f5147e28f80fa8da34d9c07d46b9aa1603ea341c8e901f519be75980fa8cc319bc07d464192de03ea2c1c58301f517ce8b680fa863b0c7407d45d18ba203ea2e7c5cf01f507960f280fa8303060407d41e383c603ea0efc1df01f507860f080fa83a3074407d41d383a603ea0f7c1ef01f5175e2eb80fa8bab175407d4183830603ea0f3c1e701f5073e0e780fa8bb32e8407d42978bb203ea0bdc17b02ea03f415a825484e351d45c282710cc232fc35c8a1b0cbe33dc14b86410c5209c4278948501d63d342f9464184e21ac407d84f10dba2e8437d86408cc30d0469a42718be61ae450d86d10d0633dc4cd899d186e2e1436c844b1a5612149c386f52a222e5405980af027e4ea408891f50ef604ac134827100d6198492e46f581861e342f446d9970a32fc0a386b9143634dc3418d35002a346c8f294c901d64d6469546d1a60a33da35cd23b197d1a0e14f8cf68c8334d400a8d1a8be72c3c0ae8a6a895f52140759353095e1cf22f0d27323ea178219bc33701f5178e91d8a1a88ef11ac23c84772689177e2dc831a8023004448145dd80224b022cec011137d165e00887ec8b2700443884585802217ca0bfc01102fd14ce008938a814f0044053453180224c72296c011236d149e008903e8a3f00442ef43ff80220ffa27ec01123e1139e008876e89bf004426f44d9802216121c8c0110721130e0088c4a89130044901448180221fea21ec0110da110a6008882288430044986441d8022472a085c0110215105e008921e87e3004435c43e1802246221eec01122910dbe008914e863b0044893431b802214ca011c01100450c665bf80151a590c3e50d8c5f0b8a314a172c3550b2d0166008847500b2208c8b38022859b44dc33287068513129435242819b4a46ec6b8423f8aea248a0f6c2cd112206a4261404980921a0c0f6840914a507b63418a4e83d31af4a9541d991f203ea0afc1e901f5052e35b952a829314649c2413191121f440a080c30203)) (q (ReplayFast.packedGroup 6 0x51c35e84e507fa26f441a8d6f17f108b6115870122d619946799229247213948a08419242222944568de28457006c0b541f3803605ac35884f1106e13e485186fd135a1b7c36885cf0baa26ec20b8015241e27148b5863f07fa137c4de8835072a4b2c08989b505ce26ca0d5c4a50cd2046475a8c6b046621643f7803b00aa14b20bec83f02fa06ac025887a835705f441f8313062e214c0d5888109ae0c8c43088750ef2171420787ae835749a40d5888103e6215c98b885283e705f427c82ea835707cc425817d1072122c27c84f308720c54a6587d110a6117443d91af02d505f641f81ab10f605f41a0888082fb06ac43d886f02c21c0441c916b021e0ff40be841910ca214c33283170d7a4b2c05b884682fb21bc0b08839021e06ac43d84e50e0245ac33288750d8612741898861252a17146f990f910a605f4966921125ce48fc09241ab90ea06ac32f884b03e748ec42941ab907e08b40d5885703e62204115883905460c4c241804f092221bc4188439062a13dc08780150a0e119c38988610dc6161c3f8885a845b21bc0d5885703e62204115883905460c4c241804f092210e418a8805107e13dc08780150e2621842c3842310b508ae0b0886e83e707cc42581ab10ae21bc0b090a310721244314865f062610e418a8657009e19fc409881508ba4514254844883e721bc8b888528357059c437417d8e0245ac1fe8665062e051c35e88e7117a211c1f3932910c904ce14f807081c70fbc6b08d670756358a04fc4c9098a027c44840e1862600d438c934b0f3502ae07081f301550386055804308764b9c0ba847308ea11a400d80e301c21c8c0be837f0456094c12386a502661e7c14688f682671324220805500460f3409988f482fb02ac070872302fa10ec9738175087e149c1e380e3099211c4234838f0ade47942398475048e0a3413140e18156006c07086c308764b9c2ae84c508e612f42348d9507a6108c11582530d4a1c1c11681ab000508ae11580aa81c702ac00d843b25ce131425e90af01c508b621f843b0cb637d20d5c6c71be5038607080ab0876094c0d5422b887606aa070c0ab01c207ce21d92e7099209348f240e18156038421d824703574b9c26491e481c310ec05592e70992131c07082150bb206ac1e381e3059207cc115822d1b7e36f43078cc6845b06ac070821503e608ac00d847308d21a943e380fd04b108ae0f1817d087602ac9738175087e149c7f3856f04c609620f9c43b01564b9c0d581e302ea10fc29383c7098e176400d80e100861324220847108e611d4234828d031e15bc011838f079a031c0f8d2a1148106ae0f8843b01564b9c26385d9003610ec05592e7098a11cc25e84691b2a0f4c3528423035507c621d80ab25ce131c2ec801b01c2131423984bd08d236549b583d30d4a108c383800305e22902070c0ab01c210ec97384c9098e006c2ec81f11b3e36846ce8dab03c605f41648c9705a61e04149822a83e310ec97384c70bb213242398469215e077c6ca82c90d4a366c66441ab8e0e371a070c01b097a1704055843b25ce131407080e3a6d6089a070c01b098e12f4370843b01564b9c262847308d236bc6ca83d30d4a108c38340ab86aa02ac6ef824d04a6006c0d580e1045a038c0f88da5264a07cc1d88d5883e7338c14f80fd15f507c61aa8ddf049a094c070822d01c6170426484bd03e206f40dd81a310ba221c2b793c71ada354a0f8c3550156377c12680e1045a038c00d835503e20bc46e482d51abd07c62e08ce3037a06ec0f88d611bba35341c283ee83e30eac1d88d631aca0e1469f40e39b760b546ae40e18356377c1238253049a0d540ba84c7087e10d425e86c30dc20c740f1855f02fa05c41818db91b3e36ec6e28d3d1b62357418985450c3e023c01882d30f061e043b9917f101a1f848cc822b04620cac31b85a90b4e071c07080e3088a197c25d81f303e2497a181c4c71bbe091c12984bd0dc205d421f831d049a0c0c2398475051a006c2cb858f11ed165e00d847308d21a9447b4303898e377c12984bd0dc2078c0ba843f063a00fc23884690ade19e2116c1ab1bbe091c126847308ea1db4146822d02fa078c6d58dc1037a06ec6f493c31aa108b623984751bbe0934123876d051a097c0d5818304a600fc0558175038a165c1818dc51b8236c430f893b045a2bf43ae8dc30ed21f022cbcdad1b3a36ac30f822d1ab21d740478769039a167c2ed43039bbe091c0e2847308ea09343b6828d007e05d42388469060619e40e2847308ea0a3426484c5088215bc464809f0b2e23fa181c25f007e0c0c49381bd1b69249e0e2847308ea0a3426484c5088215bc464809f0b2e249a181c2f104560c0a3b6c9430eda05f24a1c1ab1bbe09340f18dab1b82250c0d18d86928711c423493ef278a0e3249dc47108d219e23b6c1750156377c01f824d04a6091c0d5876d038a11c423493ef0cf1249e0dd8d4691ff06ec6a54679871a0e1c49d86788edb006c23984690eda1a943cf88f781fa1f1a3cfcd9f1b7e069c6bf476d838a198c00d8afd04c60e1447b8d5d1b3e36ec6e28db11afe370c04783130a8a187c2d2879f0eda355a47bc8ff11ee068c4938d5491ef131c26481c5059223da493c4c70992071416482f10346360c6c283ad191523fe6d08db903463602131c8ff04c6) (q (ReplayFast.packedGroup 6 0x16549e640e18172004c0ef900b00a200ec0408379217e0e1486683551fbe23e4802824f10d61d9c86a823d1e91035e09b9080817307bc052c013044e0c3486b40a386aa1562026c3ad0145004e00990cd014a3e340af81b901c1004e05281251f1a057c6e782070a32146c2a6804d1cde02e47ef8193032a004c03081dd036a420413b80f504ea1a74918859b2266126c18490d6817302947c6804d033e39ba026c0a51f1a4f0c7ef804d21a609f424f404d82c63c9c0af93c31fbe013406b90c7040e153c85f8edf014a3e34017814907b202e41068651216d02e61d6808b01724f8c397427d840e153c85f8edf02be035c86383ad27863f7c98481631e4e179c10883db184e52f421c90d6840f057c0708dcf032e3f7c052819f1f19080e06e85310ed502960af80a501c3034c73740a582be02940ef900a814b03848668edf004e058c79380470116081c7ef81a9040642041268f4904fa110c12790d5088e42fc9738241074e41cc06f8171014909f607090cd040e3f7c0d49081049a3d240b18f271dbe009c120907301be09f428a82830f8a1d9a13ec0df02e2009c023808b0ee2157a103c5511b9e065a070c0650afa06b446a8fdf02be058c79384ff20160904839820702e23b7c0138047011609341278f4921aa037c07090bf04fa110c97383a7014b029439287210e1e46642f8427d82be058c793827d01b2431a13ed00b040e0d8429790d326b64ebc9e882c100be09f460086ff1809038622380e0840f082c101820721a63f7c9ad90b682bf058c793903d02be434c0ff8383219a141c0d981a7037e06f47c68fdf1cde42049e2827504ee093415e8c08870740f41c18fdf0336068c7c69081049e006c12681650f6a0bac77790d68707373c2e581ee82bf373c0af8fdf03de172c0af8fdf207a43349d881bf1cdd057e31f856902be07bc33188dd0aa216e41c883828ca31bac86b4163819e431c76f8651217e0eb41e88163019a40f432b8c2d043a304232bcedf0ca20f440b180cd207a086486390bf075a085c66f4651818e39bc066866303de40f40af8043034a3f7c02d80bf0aba010c48580f907c118fe86681a7207918e6863831f075a068c840824f0c72263c57a4639849e093489e90d48c5706940df8fdf04c243322efc111043621a416c924a8b5316cc18d45a7822e014c09d4289856a0a222cbc74320d1164e0ae86468ae739f41d88e868acb06c40c38f54895318e4254455f8e4222fa2a0c1d52a5d14be2b980dc8a43148429785db02bd14c639488be8a5b1afc18d4523a1f2182c87b44d989b23e42284c8631065141e81e90cd0c0a434a279c14706dd137e0ee87d926ad13667f1819b2089130e44583ad2412424a260c48b0f9112ee628897b18a50da60ae8368895339749a38e12893b0abc3d9448d891a18243018fa8891b3e742fe8f9e8907161c246916088cf067c7304449a7ae2be40258a82888b105c37c402b805200ac750443d806215041d8919488731a642cd443590aa41ac83785ff20b910b616b8d191e1d0fee0f382fd03dd0fbe2a3854921e90eae030805f276e41c211cd0111c6e0d7c809415f82ea05e40af41f7847207da18bca3b062e28fc225804f08fe2844a6587d1018605ac07e8a3d13a228841d5847f29961f4c8da92b70b8a479c51a43ab897225b21cac5ad082d0da651f8161062f28ec02589d086071bf4a4d42eb89e21b82167c82b19b90af63da870c851b41f47659083210215947e64273882e1bc211cc2391fc6067c73a4239837222620fbcf911eb206b470b41ed9f4e3d8c0d68e2081373d7c7d181ad1c3902160b3808502ca089a042c4e5010a07bc380849d04e6199404d824f0d4d026e139855b0e020a34349809b093a142404281650ca2190c0f6831b06d215a42b6934d0c56132c2f2823903ee0fec1ea842c8473021433141ed8a4614c42ef8662813709cc14687010446026c6c782eb0156237204dc2730e02199424e86a7049e07bc042c0850e0212743328fcb04e60a349ce92950c7e137a042c701093a09cc15e8239062e079c04d80850b660c0a04dc5b3252a1ac404d87b0810b0c5c0f382390e02127415e85090cca059414686a7087a0b3c21683c30d46164c2b78161010a07b2167c28d087a127433287010d4e115c261809d059e22f218bc273062e094c3da432b9c821c5c8124317862e127433287010d4e22f41b48922857b130415e88bc862f093c139431583e6043c08889cc84731c0424e8273051a088c3c58239049e1c04111849d04e60a343c582390b5a0c543269294862b079c181c25105e509ce0b2827285ff0e5405b840325950bae2dc85ad02bd09ce18182eb177609cc45e91cf11ba07ba139c30305d62eec38086bd0d760c54380849d0d761af4263830305d64c0c5dd90a3051a0bfc18b82ff252a09cc1744317915e0ba42a89392862b4b848e788dd115d0c0e6ed930285d74c0c5dd828d0e02164426c91530cca2eec2c8858f051a130c38084d90a620bac24e90a308ae4a5433142eba2ae139c04b8ba4851b07a40b2885084c718a4119c6310fb508b608491e483e708ac27c822d138a1cb44da801b136e07cc4e3814723ce2114a6480eb1366530c027422d936a08ac380916b0cca13941199211087608b2119c9ad04561c0440789b3022645ac3328cf32452) (ReplayFast.packedGroup 6 0x291411e81651a1108f65b68c9b04ea08f4577427582ba291211ec01b199a08f416e8c20847b043c2458d0b0fd6006c666923b18c21c14610420d842e0826089848b052a4fc2103c47108ed068e10d9306833701347dc81b31ead059e12d868f04a902d60a391168163006c0b3815d016a0a4415b844b0336068c08780b118be31f42428a1b043a059400d8c5f19062ff49f840b18036059c0ae80b5056e066c0d1844b052205941048a1b047a006c1918a1b09ae4db43eb88030fba1e5c245810f01620874103820c8163006c19184d7016108f600d8c4109ae4db43ee8797052212b2104c01b18b20a442258c77090a043c50d820918e21e845fb42098036316410e8c49021e52fc17c8bad0f1a1e4403780c323ea318c2299259083e0d2405680eb09c20fd20d1c1a302ca2b0a0d1c01b08962b045648ab9052211fca6587dd0f2e068c9a782f88337057453d819b02ca2d1a0cdc0b502ce006c50d848b05222d3459f83bf043a1f743cb82f9167a0b5c00d8b4d143613e419a82cd0486179c8f38221168502d60ae816702ca066c05a8b4d168e2d1453d823d1696082459e423d877e1f543e786310bea286a104c01b016a059c5a6819b168a057453d8165168e2cfc1df87d3228a122c14f84d7115208248f380eb0fd2448493d862900ca01bc18f8b41111a2f244b58591073a0e42104c01b167e2d345a383bf0fba1e5c245829f16861af43328b2b042e0be416b86f9118a286a05ac01b02ba02d455c934f02ba02d40b28ac302ce2b240cd8ac108fe2adc00d8ab929961f743cb81a305f20c8c55e87d71006012c56384d715421d3405c8a1b081e171411086330c36179c55d857d0942107c89d80c724c1068e00d94df157102d60d180b5041208ce00d8c408413299c14f848b021e08ca05ac1a3033605940b3832308f602d41048913122231f414f848b252e232c27d87d101de03b403380c317fa470494982d302824b52104c29f0916043c1df87dd0fae1e5c401820884674fc410e8a1a84130c8c1048a1b041b53fc5f942098036286c10e82078b8a103c30b93f10bce0b5c16640b58036066c0d1832308f6059c62f80b198ae0c3c00d848b252e1f548fa87a50fa645143d6832318a623ec47e810f0162314425d806f0cf62c04190840b0c5a18d41b680ed06ca0ed42c08347072d02c600d848b252e1f5c40187d3236a45143d687d10646314c0258c5d11f623f410380eb290a12fc1048c550802234c22386cb0d920b2c25a8783016202d42d542098942107c95a92fd018e179c9b9857d22b6286a103c01b09161fe42f6927b00ca06ec0e0831f178e286ca41861a83fb1c9405041a382ca066c63b84850036316414f89071212043c5fb94bf042e2eb491582f900de019c035813f02821e343c88c630e1e030c8fa872508a618bc92c879d015a31c47668ed90dd652f20cdc16508960424275948501af035c624416b8e9a2a820b3c15d02ce05ac53d834102ca2d1c59e8b4b09e253245a2911f0faa286c2c49487266d05ae0b58167053e29ea0b5c01b167e059e00d816702d6059462c416b82d6059c0b28c4882d7059c0b28a4d1902534c0758a1b0b1208740ae8ac3053e4cdc3c894bf05f1059e1a0801b02ce012c62e416782ba012c35a84f1189a2b1c0a3832318da135494188ca82c7006c63c415fa08a390c1af9042827305d40bc8336826f088c3788765082d045600d82e881e3423c84d83b1111503868ab812481bf051c2b193fa81af31340258b3c817f0e7ca5c40b9853e0a4c55f40a5828a0f32040cff3112a1eea03ec35308fa017c2bd404d918640ec0cd8f8a80931af42dd4045a59218ba01dc4e30605004e009803b0ca2434a009c04509ca004c85b8303009a012403e8a0d05ba2782024c04d216e01240098a0b05ba277a03ec04d002601140b081f3216e0a8ca27826305f6227c4ee404d802601140b081f309ca0c0c0b38049147e290402686290d9620a43e78ba310222842026c045002608cc86a4049810a011600d801302d6011486b803b21a6004c6e786eb0dca1ba403e90c7055a01242518349009901f601d90d321ae1ba437286eb008a004c6e78433085e128c1f5804da81604e4113929d1cde40f40d28fde808b0114009816b009a06fc0de80d71cdd0136113903c808b00ec86990d7219a15a40228dcf0dca27c42b083770afd011686b801309de10c4022822703dd01162f281fd0c821c1a01dc0a5207a0204737803b210206f40d190cd27863f7a01dc0b9010239bc01d804d1e4e3b7c009824d04823d2483980df02e600b40be808b0a1e1c9439a870f01e20114090807c810340f405c81bb037e069484090cd1fbe4f9c12690b70172179c00d8241057a1ed4216404d809a39bc040862b207902060268e6f002602041308fdf0352376c8404081809a39bc05c8013219a23540d68fdf09fe33ac120900b216e0b0410489fc809b02e40098dcf02be3b7c05c80e1017e004c0ef900b011e431c01d8f0100a202047ef90050ed61ca409b88f9219a0dfc85f8031009902fe76f801300763c0402880810946373c81e8663017e04548be8fdf034e43341bf90bf07a218e2070cedf002602e401d8f0100a202042518dcf070a0dcc86680e1207a06f40d390811fbe03d49e640e18172004c6e781df2016023c070815f9192)))) (q (q (ReplayFast.packedGroup 6 0x11b21f2c4f90436005419b8a028447428c01d85530dfa0b5c11183e50df21b8c85186290f1605840f9849109ca45c437f829d245a013c1ebc10f095d088e35886f104461e7c1eb841687cb05840f982d70cfa27740878a090d621bf427286ef07ca126c84f845717ce297c52a83fd26550f9616b867d14121e2c51680b10bce05840f989dd021e428c01d8553092245c450d865f07ca1e8c52f43e587ca18ba33ec16103e61e2c151849109ca197601d85c1214618a437e8c8505f219743c887931c1a1f3c40185e70cfa185c2c383fd242602c23c5ca2f24761e2a3d1ce8b08411e2e44b87a3143a28bc505878b02c207cc088829509ca21a43c891f5290a5324075912d009d1fa61fe840d05f51e8e11587a309e22504517407981fa01e40a847a3945e19e44ef8a6d14e2225c4078323143a295c3bc87dd14161e5c2f44781824208aa3b7c76f0dcd0dc63c0821906e11dee3bd9098872b00ec85185530dfa483c1ca917683f30b7c32f829d0922043c5d18c851026030c91181f902b1130e3db874a83f307e43d144ab896e12ac93c8b9481e3130c07843698722038a00dc01b06d114de00d8536885b006c21641f1803607c2167c01b059d0c5e00d83168f8f006c3e347e180361fb2166c01b05991dbe00d876e830b006c0c247db803620aa3e5c01b177d1f2600d94f68f8b006c3e547bf80361efa3e0c01b2825087e00d821e8f67006c45c437180360dc23d7c01b25c91bde00d86f68f53006c787479f8036223a3cdc01b25011e2e00d8b9a8f03006c8ff476d803623823b4c01b11bd1d7600d89668e8f006c4b247438036256239ac01b12b51cce00d89608e5f006c4af42278036089a396c01b18bd1c8e00d8cd88e2f006c5b047138036314a386c01b19bd1c1e00d89468e0b006c4a247018036337237fc01b14211be600d8a208dd3006c51d46e7803628d2371c01b13a11b7e00d8a408db3006c51e46d1803633a2367c01b18251b2e00d8ae08d7f006c64646bb803628da35ac01b18a91ab600d8ce68d4f006c64746a380362b8a34ec01b18ad19fe00d8cee8cf3006c383466b803633b232dc01b19fd195e00d8cfa8ca3006c67a46418036340231fc01b19c518e600d8ade8c6b006c574462d80362baa315c01b15c917c600d8c948bcb006c48d45e38036245a2ddc01b191516e600d8aca8b2b006c6484581803624622afc01b1839156600d8bfe8a9b006c608453180363052297c01b182d145600d8c188a0f006c5f844ff803627fa271c01b1549138600d8b668977006c5b144b580362d92256c01b167d127e00d8b4e8887006c597443980362da2218c01b14fd0ade00d82b6885f006c62e4409803633f2200c01b19f10fae00d8cf087bf006c64b43db8036324a1ecc01b18b108ee11d8866879b1ab4885439789423faa1c8c43b015617921c2c2190bde08843a392ee80f701ec05842878dd60a1a1c1c24f27690de60d481bb1f7d02d61c580b080f303f49bb863b07ba01e405a86d8868f006c5a782a314f90c3e16e80b7081217bc5fa81590cd6310c23184b707bd0bee97e80b0808b01143d440958dd61b9c04a428f8036306a13ec66303ce09d62ab85da83d7006c113828e816302c4650834703d609d417d80b116e230942f1810f09160b7439942758162059452441eb8162191c0ae8a48816302c44e980b1061e09d40b282fb01622cc40a381eb068e0a5408884050e0a122c5b5879123f6479213ac0b116a108f646791ea83d707ac5a080b183d602c41bc823d02ba09d4566423d868e08f413a837909f20b6c13e838315da1b3c3bc438382ba0de613a89b9068e08f4511814701fe0dce010804e84eb08f41a382db043a082211ec2fb010a05841a38275047a086c0b285cd149509d61bc82fa847b0dcc17d41eb84ea08f40f5800705f6059491d8a22847b09d411e80852476328a11ec23d24760d1ca7e834705f6112c64e911f0fba1e5c1c18acd043a270a1c1c15d144508f600d81eb0d861c1c4078ca283d748ec511923b070a0e4417d81eb00962d420f5c38503d6179c9758ca283d70e140f586fb194507ae1c28391068e0bec1c181eb047a086c600423d870a24342e0839105f6185c40391d923d60d040ae8af283d7103c204823d068207ac6834383870a0e441a382fb00962cc410d8383081e10245b581eb04790e468b8816514450e1691d8ca487071ac448688c70a2d0de60b281f286e705945004301883248f42388dd71b4e0c048ac4347803628cc00d834705f62d7c0258cd5068205742258cd715ba333c26b911f0fa21f4c06187ad19a63224191923b199654c462885c5181e0b7c88e93ff096e08941da844705321fe21b2c4db20ed0d1e00d816514650cde37e8056835703f40d540b18162284a187c15d15010bee00d8cd116de0bec6878c9f002a340c13e8a46861b006c383880e85f7006c64f8cd112e625c461182fb1a22112c91d8d0d18c6291c0ae8af126922dbc13e8d030607044414a84db04e25164a7f85c5096e12e40a0878d0f1e1e4406187ad236a47d4a8886c924e602cc22385ab077a1c943ce42fb949a327a174c4cb05d50a0e8658ee3075a430a13ec32304e20c8c0ae8af104fa0a5491d8c6284fb0c8c6118323028e0574578810f09de05443d0823d0d7a477c20d88f3247909d691d8b50847b) (ReplayFast.packedGroup 6 0x1e2c150802d0552046c11383710046062c81a4159823207cc07e809500361e2c01682a90c7602c4113859b05420dc42c6902c805b04640f9801723aa013c07e8095003603a43c582a1005a0bda08cc121045603a604a878b002e13e4060883d0272005442f40c184460e5204ac341002d024695980b0806b0a5c0f7402d8c52160a00bc017012200b40f88035139a0254060878b000e06aa060c091006a021450d8091006a286401689cd25f607c400b83bf0fa646d426b8095012200d44e693ff064628542e286c90c52030204ac091141e00d600b8121012a03a401a822a81d302540748017005a07c40be8085145604045d84095802e048401680e905b604640f48017005a0a540488121062a07c43c5865f0456025419a822904da488c4098ba30f7a1d6a074c017005a0a5441e89cf13ba03a404280950f160cd432f82290bbe272a074c781002d030600b812103d64ee4115401783e6030400b878a818307e40b08091005a07c400389cd06b2193a00bc1f90896013c00b80e9046d005e01681f90896013c88f87d1018611fc252866501fa0ad41db817b02c202441188237028e1af4113828103020ab42ce802312820b5c0e784bd097e0b2411d91db0cc6092405680c1002e17047d782890afa473494f92fd021a0ff40ac89dd2756140a156c5a70c7610cc1568da71b960bc46de428183de401c0f34237945a02440168a0f0042273a118c0fd23ce479400e8621099206042d3802283f305845158161012228640168293005a05844ed80fd012228640fc878b04e207c48f38a530226281c3a785c51092112c02784db094a199415a83b705b621b4a7982f90f4212e43c6878f0f26297406191b510065444364894d015a18a44809439084107e60b08311231a28aa0f5c04f005a043c09081eb05b604640fc4101852a0b6c444911f0412224c398801f02821f443bf80c302de04020fcc02d052a1214090809103e21e2c31882e70cbe52744aa87ca83d7024401681f1141e051c4fd81eb0f16001c0fc41eb824204620d5cde505460b9c8f34119810a08aa048c091010a04620adc2ab0d0e17cc9c6815b063e4b4c93d858f01d6177411b825882b7496c1e892af079e29442938481098a4d3208cc09104560abc08c84a50cd2112c07e8eb5009e0edc0ad81ab093a44d47f3822706ea0dc414041ab805a02441578669094a03f41db81ab02f6190c4e78a2d13fa0c3c51384210d0a1a2c04881ab145a00b44fe821b139e0b741578119094a19a411381eb0462092413f88a2846303f41578119094a19a412a9345015619820adc091045606ac5154091812207cc0b088410cb21e2a048c121045648ec01ac02d03e208c4516402d83e200b401a878b012205840f986f923ce48ec37f829d05cd024601a878b0dc6012c3744035805a1b8c04286e906461be2016c6e3005a00d444b80850edd00d6373801509f21dba016c6e70dc600b43c580150f16012c371402d805a1bfc91d86f8805b02140f8825f0dd2112c02793130fa645143d687d1018611fc37386d90b8a0c5c371811309ba0b2c27f878705be1ca401a86c502b649ec1dc83b5005a0244050415b83e21b9c37486d9009e4c4c3e987ad0b8a137437184f702b60eec25b888882b70c941d480a1011a10da01ac5c5162a08945dc8035097211940ad80af01410b9e0758109061507c61f281f306ca29cc1738a1f0dbe07c4537844b06e627821b2c3650f15104e90d91ea85cf1b7c0f889e114de283416e821705ce07cc183c10f09160a7c9f842e7860e1e2c50686df042e278416e86710232129415781eb05ce28c21f2c121045607c604281f086930d2405843d789be074c8d543078cea07c4183436582c20c1a153c9cd13ba27542c482a685ef0d944e689dd05ee276a1b2ca2b223e38643ea8a1b0f9e45921acc629045648540278631060f0c1c4f041f190fe07c45394301a53e02c2118c9cf04621e2a131c4c3172908c60b081f309f20054512810f054612444fe945929fe0f5c25c878f0c2a013a0f8c095072a28c40b081f30f160cd411481f12476287a0f8c6df0546197c2ef8a0c812b1e2c0b081f30922139427c82d704460254151826306ca278427b810f002a296451881470d7a0b9c50f81f1141a197c46c94f327321e842ef878d0f2212cc09f861f14c208c43e791f506b20c043bb87b908250d9604a878b0446098c0b081f3054613941b282e707ca013c4e7810f235227f407587df28b10f963c5816103e613e44e783d7854600540878a2513fa5304116436584c605840f984e509f20d941eb804f0926273c00a8a25141e08b43db813d0e962e521ebc9cf0c620a8c8d48a0f01d62e8c0a88813027a207a1b2c16103e60a8c16b849109ca5324027863106ca0f5c4e543658c62051c0b081f3092213e410d81f9273227320fcc631054600540fc91a921d62852131c16103e627745398a2d028e211450d8a0904c607e219bc49b0161025611186df05ae1e2c0b081f3092213e437187bf021e025422b84230dd655243d984530e921d2c8a291f50fe20d9402740958162025437f82e70df102560b081f30dc6043c36c84e504be0a7432f8115028e1af419b86bb08320e6c04a88f127390cde27a8407068a013c22a84828447088c27c83370f7d088e11193ab04461e2c27c83e5066e)) (q (ReplayFast.packedGroup 6 0xd741ba806d00ae286c1c383da80af01b428a822706ea09c402b806d0cb6135c323936d0fa2030c16f8453016602b49be86d1223a050425b93ff07b61f4c22583eb0f5a122c3a18735025203ac07785ab06461c943c1870d01420b2ca428edb1dc614ac25f86eb088e545c1fb4129844e0dd4138805700da196c26b864726da1f548fa810f02510e3e1a483f486eb01b4042840906ae089a00bc375002d0dce1b9801680ef01dc00b407380e6005a03dc07b002d0e3621380168717106c00b40d981b2005a068c0d1002d034e06980168197032c00b40d581aa005a05ec0bd002d02ee05d8016818f031c00b40c98192005a0cfc19f0d810e263bd80b4815713140554133804e04ca1c3d2630609082616d8208837706ec2b241ab852e06aa11cc47f047102fe27780be8057009c01543818a7a0fba1aac355094d0ce61aa8338867f0d5419f433b86aa0cea1bfc3550b3502c61c780b086fb0e1c058437b871202c21bbc37701610cbe19780b086670ccc0584375884a02c21b9c41f01610dc61bd80b080ef01dc0584331866202c21a6c58f01610d2e2c880b085670dfc058420d86fa02c2039c073016101d603a80b082df12540584165869a02c20aec34b016104ae25080b081b748c4340406d802e05940368a1b044e0d5c02b80db0cf2203c66240db84e201b450d822702560d74323815d247622840368a1b044e036c1df87d1018648ec655894f01d61f4c3d684d70ea2114c09e84b70282054425f8c09015a03bc4998931002e1d340598cb30b564ad439282b3016105760368a1b00ae0c142258cb8825709c400b8227064613bc06d815d0c8e253c0758151027a22843a840db844e015c1ab8d3b010a01b450d8305198d01b600b8165044e0b6c02b827100da0d743238c3f041101b6138801700da0a542c9406d844e005c03680db09d6164c079c2db0e624a643a840db844e0b6c00b8c3502ba0834323406d80da02c400b84d702260b6c23f911f238212ac9f887d10fa61f540ae821501861eb48fa86472a2204ac08080ad00ca0c4c54a80db0e2225fc1fe91f680db005c26b811305b6121c25593f129964cbc10a87d10fa61f540ae80c324461eb48fa8647252654440b78a29025604f409f8141015a011c075806500da47940a880db09d60ff40798101062625fc8fb871081e703cc4c9912e86af0d5c00b422786e212d402b8b8d044e286c1ae8647077e1f743cb85e91671089e91d8b5880af005c0b28057044e09c4025834108110a7614a82db290e267a02bc4f100ae089c37d86fd04e20d741b9817b0c8e012c69084d5198a521407588cb24760a721b9c0570dfa0d7413886fb044e012c1b9832319890dce3148647091613c41b98d210fa64514662948501d60e04a648d3080af015c90c4373a6da518c23d864b1a41015e32286550c9a015c1b8c11904e1015e02b82270096269469084f1036a108461e874d1a51089e5ac8119149a2e2c91d8a1b29922e04278827109a609c41ae8647290e1f9a0dac51f293504e60da8e8c80130d540c98191279a0adc83885190012532412682510d360e5c40c822702721fea0f6c1ed11ca06e43f9419d88e252b203fc07f033a387c0d48f82833b0674233436587560652070c92301c105ee276829702f50d760ae801686b3036c00b433d807a0d6419e92ab09d204243da435989e20d6401e92b30e2a19540bd43599f924acc9854325848e09fa14eca1b0c8e0a5414e8408862f38ec1ad83611c710c4680d901906ba38f20f9c38b01620c4418b81f31c8d0c5e1ad83611c890c461c58311016108de11b8e4c862341541888e48862b00b448a8dfc86230d74825430b878e54ba0dad10306be43c20cfc19f1eb63e840d486991ef9067e0da819f1fde1a647e8402d9dd637ec778838b005907ee78681fb1e310c16407867905562e5a17bcec120be0ec482542e784e21ab42f7852e855f128c05842ad83ce090416442a989b2213c48242a7883a13f429642a1899212f46bd8d75033e20b20d7c4a9123a3dfc0d78e1a851315b42b483f8815711c4055942c84ff051c164426d9fee43ba135c17510ed08ee44180b08473134c9224237a0c20d7c82742318472057c1188e57037a39d2118c2311dd20d7c77242318002009c392856b22fe439c64c90e082d305a482f422b86be39e2113ce0b1e5e0d7c79d422390ee0f820fcc4c70f6a091c1268477268a018c3118673273d07ce824835f20a903162ae839102ea03a427e8497018907c61c892bf060a1c2a0f5c27f279904a62458299025106ae275856108a205420cdc38d0161033e0678016818b0174062418ba33a4acc973417d8d7a051c1e4417b8d621b82066c0cd002d05860f785530501056608a87a90f8e423209cd3dd0a6a151c2a4833f21f9029e08a879b014d04660b2801681d319e435882ea818318e42e2862c809b01340cd8fdc812b388c1af8fbc80f30e2c1f480b0809f43041d68ee0805b0d7c058401b84d64bd200bc017012a1e2a00bc0170036052c33a80c10456005c39b801b802e02543c580e9023207cc01691d5009e006c188847b0096447c4ea89dd0faa01e445b87a5016222ec230943e80f302543c580e9005a005c08c81f30622012c8ea847b003613c415082a7153e0aa403c402d82b204640f980fd003a025400d80170272) (q (ReplayFast.packedGroup 6 0x197410d8c0282f704440ab912305ae13c4152813105461244596821b0cb9055e09882a50922085c02282b116a6523c3eb8803081e044435882a3165a086c209842d0bce540a088c2a503fa04c41518491008a32bc5ae8015291e1f743cb8156808b01140884157a9fe3032022c04502ae05ec1878bbc82af04c415282a3091613bc1fe801723d6015c2c386af22321f5499b84610f9e1e947538363088e055a022c2a502622d6c087830f1992015c0bd8017071632d40228c0a82f705ec31481ab0a261cec0ab430f83fa015a158c04b042d09e61be833d016107f60fe8b5b026212440908347054a1b0c08c82170cf2532c13c87dd0f6a1e5c0c291c9165909e609882a301d646a40848b5483fb09e415286c30262046410b86790916532c00381fd0fae103c2e28803056203ac3da85171816179c10d8616856304c44a7821684f304c415286c309de046410b86790916532c13c87d502a247d4075829f1295050e21083f281e7050c1998023090203ca152c1110be2012c24f4279827a133c0c2875084e301bc4ab84110b161f543d291f506d6234211cc39b071d00f601e833a844b17143d5413186ba04c20feccad00962d4a0abccbb00962d520a9d2e717b21c52098c057023216e410b813115a229f41878aa2826329f410b81fd15b616e40038ad908962b4c23f8153159e055c2f381310441055e2dc8153159e085c0fe8adb000e2b642258ad3044a1de43ea87a50fa2030ca208153159e103c26a8fb302ae02b4113858b1175089e1a4837307f1089610b85b9000e2b642258ad308fe054c56787790fae200c3e987ad003e2adc15586690b8a103c26a84b709720ed41129255104204ac10e894c83fb29f40a98acf251a0d0456c415b82b618a4a9f4153823229f40a98adb0b72085c00f8007156e2b6422582ab15a6089c0fe831f04721c44075862923ca09742f985610aba0cfc00b42278b72085c53e815315b6001c56c844b15a6447c3e9914508fe007c55b82ab09ae13bc0fe831f078e08e438880eb0c52097424b815a83fb2a8c2dc821714fa13bc1878ad107360e2c1e741538232085c460804b15b104c610d8aa2815f02bc088c119042d02be05780570ab20d742dc849f021e112c35384850b0213e426992970fa21f4c1a08665018649343d683df08a6054c16b813d096e405435f813102220f5c05e80bb10ee47943da80cd085a17dc13e413187fa0e2c1b98d050b7502be2ac849f089602b405780b3016e1afc08c834107be085c02b835d0b72127c08786a70bc6179488f87d30faa1eb48fa811107fa0e2c1b985bb0cf64bd419085c50b5607f41dc41118d4e085c88f87d523ea1e943e9914509a6015c1ae85b9090a0d6410a81110b76171411086330bce04a2088c4d3090a0e6ca9f83f5154e0d22080c4110b160b9482a40f382ca11f200fc35d01e6085c08882db0202112c1138adb127e24f465e8295003e08244cf8131223d089e0888271020104461ab82168203085c70c810115b103ce10b835d056204440038ad9127203cc275822682230ac410b835d0d8629f4152827916b60a5408842b186ba085c1588357820229f2158c35d0896085c158810115a50ac610b80218042015a152c6c316b6296c13c428788fe123a088d4dd0c521f548fa8a7d022204248c5928b02dd09e65ad864f16b9098e2f38c66845b0d241be421780ae16541ae8ad516ae043c10b8cc1056209e414f821d04c619e462486711986043c2ca828701d605348d4822d196d0a1e3da91e50de604f416b922a84f30a5c0bd80570c5217d440e8763280e0a9407580170ac2479210bc2170682330a10bc59504f2085c6034279872a0d5c2ca835d15aa0a7c5ab810f089632dc2428279019a036402b8c0729625164a7f87a1175a04f43c88cb100de47d41a483f524b212fc9414279889632dc26d82ab0cd21b0c2ca829f1256409481a8d9f1c7e01bc095828720661a94363834b069a40bc1f88a510a4e301c1b28281121e174c13c4287855619a4314868b0e7a06bc45580eb04921ed414387cd18cd0e562ca835d15aa0a7c5ab810f00ca112c65b848529622eb21bac15d06f90d5e2ca835d1892006456a412986920fe200cc11900ae04040948295003232dc242835701d649648fa87911a9e301a1abc057020204a41ab8cc3003232dc2428929125a0dd409e91e519520c0c6034375852a0444a2c8c0684c73304a5985cc803313ac22581091982054409e8b9504c61d2c00c816e86af0a5412f811906ae0dd40b18cc086eb19d432f82b1052e15843c491e52a4e0baa1abc11905b613dc1388cc10562005c1c592491962204c1a280c323a21172138c25f02c504a6080811916ad0406080805709160a54088812904e20b6c104899f0fd653fc0758c3f09e2054409e8889180909c614a8b55223e1f743cb8d4f165904a602b8295022213ac0948b5d04e22d4c0d583fd002e130435780eb23fa2d6a138c48b02221f0c20787d5098203ac8fe8b5b0cbe44640b787b6825313ac02b848b052a0b6c70c899f01d6054409e8b9501861f443e1895702de503c197812905c632b2094c10102522d72080c057052a0efc3ee87971a9e236c596810101e613ac602422796b6040465d4129987e0822077c12b069202c2036c0b128860dea02bc22700da015c1ab840880af) (ReplayFast.packedGroup 6 0x36472d41cb81a207946fc8e13011e00bc050872522f235cc73180dd17aa397206ecbd31cc9034673080d11cb6037402b85ff0c06397c72e81e503d503760688e5b03963982068ce6101a238fc0e28df903ce023c6ab876b0e5202840008031074e39642e381fd1cb9034673081c501a2015c70280dd1bf2024c3b58729014200040178031074e384c72c81e50b8e397c2fe8e5c83d707ac0e28d491bf20494047854b0142065c390932d1c4d07ae709802f1bf1072e71f81778c0e015a012ce131cbe150c2b491571bf200bc8cb87590e52009470283ed1cb60ebc00040259bf2298c72f400f9c7e37e40078e5f0cc607bc01281d71cb500962a88569045e381404580250b8e39641728688804b0b9400b400f801e05dc702400f801e16b42b48025071617ea012ce3f1bf20094000872123321c948bf91790116003c2a5856903d638d40f381f50b8e072c72c850d00620b9419441eb8a96081c2e94025801e152c6fc83a70ba605dc70280250e4a45e40f58207921e384c0178d731cc61b5473241eb9c7e37e41d380250e42466471a81db83ea0afa0bbc691001d00969ed850f1cb20094170400f8a9637e472d8e6502ee00041d385d30daa1b5c00741779c7e395473286eb1cae0bbc054d3bb0e4d003e2b486870a9616b418d861d07fa37e41ac8e6302ee174c1d284cf0d86076c0f1818b1c6a396404783ad0a8a00c405491810e4a003c40686750c6d076e6a485eb07f5075e306805681ef398c72d81d71cbe14fc72a86c701ee384c2a881db1bf238d41d785a30b92000207bce5b1cc6075c72f8df9075e00bc07b41d79a92075c71a81e51bf2384c04793ea82ef38fc6a485b50ad2396c34380570c1a397c2a5877506361acca19835881bb381471a80dd1cc102660bb820708d609841ac805b214a07ac00f88c904b20f7404c823502a21ed444e879e84b300fc9fe815707e508d61ac826103d6007c4648ceb00b6081c0bb83dd01324b441f0825909e21a3411a41eb86b209840f582610cc6155c1ac820702ee16bc3da8625007e026418d420784c20d641038ddf0f6a09ec0f5c1eb04ff461c00c427b803e09fc675879b279a0a149a24207849a091c00f88c9279a081c2bb828517d603f613f8018813315d40bb851900b621dc04c8045029e0534129824d01fa0424478827b067e4abc08c83550d421b4c7d7430f862e0c4213dc045016a04ac19b92e7052e015c33c887884c309841ac8055275e4f0c0f1804484c3429413d826100890bfe279801885830de472342b19cce0d7c85842a584a607ba119c109067d0886346869b04ad085e633867883fb181402b41d3aa0200620decf351e6217f479941ab855e126419f417f869a04f20bdc7c71ec9058e2b782e482b73a543048e9082ab1b2c2f784e2827b057405841318aae0f1c0c585d2823715a4172411185ae03ce871801881af059402980b0815f26c400c40458ca6015a00fc2c1003304c408c82170032007c01ec27100ad006602280af003100ee1a4837306f5007e02b80190cca04ac08c82170076447c3eb88030fba1e5c3e991b5228a134c01e81310916007c10e88b305f20b5c3d88111167a2d7415580d716a6103c07985c5129a1aaa06bc12b01ad044600c8119042e00ec88f87dd0f2e00f410e82f905ae1ec426981310916232ca7f80eb0f6a319c2f38c0d044253b400c812b0232085c01d911f0fa6451426981310916300c06bc017022100ee01e81310232085c245803b0d4e2d5406b847b252e1f743cb815500ad03ce3348057043a088496f82f881af006401d801f188e19a45aa8925007a046410b813109de035c037812b002e046c65e87f901d6377c0a8801d01e619b208dc8c10031035e098803b16aa00f408c8217003213ec26b80d6808b00f40988119042e00ec00c8065008a2d5427d84d708f6035e4608cbc808b006401e803b0232085c03280450cd2034c0ec80c701aa04c424584d3223e1e9c89084fb0fa61f54086846301d645143d287b51bbe046c1558a5101ae2d4c161812b00ee01cc1db847d02a60f84011815d01e216a48ed40d79bbe035a01ec1310232085c245803b003e0064148829f0b0208cc24f86a7015e19a4269911f00ca03542f687d301d645146ef803d01af05fc06b8052807b006400f8131053e08cc0578065093e046410b803b0d4e134c2f680eb0f6a294488f87d523ea1e9406980c701aa19a408d8581052216ec01e812b00ee01cc1db8153027900f6032803d12f6102c1908aab037a41220aad4ff180901a697a832100d22aaa09ec3e10046476c0e9831b02470d341ba411189de112c0ad406980d2048c7678f25117e022c2d5872481af54fc3368629092e0972022c01f0262311c8de8b3c8077112c00c401f803e097c00c8131093e02140b1821707be135c14c84fb00ca02ba00fc119003d006609882a50032046406b81310ce201140888937195a2d6c0878c0b007604445ad82a518160b7409e80eb0262085c14f899e827b0444605813102222d6c0878045195a24dc338813d042e00ee02b81fd19921ac437e803b0a2e17542e782ff196a17e41ff413d82222d6c15282dd0262043c0228cad09aa4db43e880c302aa04f4a68830f19910446088805682af12fca66411182620a941518491008a0444278815709f2448c16b817b002a))))) (q (q (q (ReplayFast.packedGroup 6 0x48c153401f89de002c00e8297078a00640a380d3003e06ac02981e902fe1162022c1470089014e0a386790d7a01169fc8272803f1af4478401d803e002c277801d0e820e6c1e78555023603449d781e10086034c0f686eb00a5007627792a90292149400e8569124616dc18d401d829213bc00e8045038e0542022c00b008a034c3758147028a15843ec81e5047e014e08881f6808b002c069801d0356010c2fd857503d9007600583d124b607940f0823f01a609fc37581ec8017007433684ef079e0e6c02284c5029a496c4f88569003e046402b800b00a61bac07f805d080e1044356821b185d014e02a81e324b60b1c00c400b803a19b427783cf0736029c02284c5029a496c4f885750ad215c4005811900aa0a5c33380bf01b61bcc07386790b3a014c34d88a2817f0114277801d079e1314336814d24b627c42ba8569003e046437580be81ff208c83240bf80ae162c45a811720c9029e9fe803906b101762c59102803b011402a85ad0086079c179804500aa175c0a68041003e4b4419f400b808a01542eb800b255e0074119801e80ab07c41e84045808a015402b805d086a002c95785d7046603fa02ec04500ae10d402e804303c602fa02ec667008a076402b84350bae06ac421405589de054400e866d028e010c33340458232076427780450cc6079c14b804305ea19b41e792af24b600fc1cd821700aa0d641238f85049a0b2405340558232198c14b821703ce076412680c5007e21dc1238055014d01160d5811903b213bc1798045079e0f4428992af24b613142de85d703c619e420b8217057221dc110805380a601741ac41238256048a022c14d0356046409d8041008607bc01a83c50cf208cc0ec84ef008a0d340e58fbb02b103fe0228057086a152c07f8131056616141ac4131808a015c21a854b0356076492d8272823b087402b40ff83ce010c05fd25b018a0062022c119008a03fc05f80ff03b213bc1ae846908e2110405880230262073c00c4045808a0a5c03a807302ca02c4095867881ff01dc19980b4817f076427783dd008a0a5c08c80750eca02fc92d83310cf2105c1f8812b01fe057406e857a817f076427780bf044503fe00f80450cca04ac0ec86a50c86149c09e815d0af602bc9e240d186a202f41fa401f802e13bc0ee801f0cda0f3c957925b029a13144f88569016a00e4068401f83ba005c2778333040e0f1400f846908e2110457e80b1003201cc0638223039e05ea00fc207065e0ccc00f854100931af400c401f803e0ccc0ee814707ba07543d481650239007e1038297023204ac33c801f099e051c0c281d4803f08341038297023204ac33c837100860cbc19981dd002e47942a08049019a078407f8239014a0b5c11f801f08de247a024c5410086079c0248358840f0ccc0ee801709de0f4c3c48561098a0e7c4f885710ad215d4111807301ae11bc06681f1808607ba0f5c0430b7a04920eac1dd002e0ccc27781d507ba133c2b0807300860fec0668239124608fc2b4846f027907560ee8017066613bc0ea83d30f120e7c2de89f10cc605742b48575019a034c058846f04450756198832f066615040ea86e50086005c07f86f503ce08e441286ed055103fe06986ed01fd077600b81d92552033411c41d58ad21bb40e983f0839710fc6f38699069a1a1c18d41c7808208ca0d5c4ef0ba21cfa0c5d4c9003105ee214893482b3105c41d413b8aaa153c0224135828e117a081c5ad074103d66d48d750372351206ec0f520e102260448373008603640f381ef002e037408186d70da6155404e81350bd60bf209ac43b26a2377a081c089002e010c06e810306e603640f3809d03de3e04005814506161ac4473410389e2458ca42408981b2010c12281ef03ce15542d980890672002c02084eb290a077207fcf9521d206e473d40dd81b207bc2aa828080eb21e402b4059813a051c15d845e808704d402c92e70aba010c044807500b24b9c09a81030aba010c0ba890b01ba0f8203ac17500ea0f7407f413580b2099402c92e7021204642ae8043121652140ba83e1125e1574021808902ca4b9c0b7818b072219e40ac811d8ce2047423e413191ea01cc0528222822f104410f405980b2006207bc36708b60db2062c32523cd016602c80c481bb010c2ae81ab022e485c081824f0275031635e80430aba0e4448591e7028e0374268824707820b240ef835880b3015c35e80430aba0e440ba890b23ce051ca6480f9026a0d7408c80bf00b213443f0824d04a6091c9fd81d5067e0334111839d05923e140b280c503e2105c679847d09ce15a424b817a81bb010c2ae839102ea242ca6480bf067e03460398222813317ac00c4025861e02d2007c0991c6a00940688e5f03c606bc6fc80991c6a034472f81e31c26009471f8057001e39843038e5b1cca0374731854727ba033c70240dd8a961b543458281071a19e2068c0251c7e034402b402583d6026471a81e11cbe077c02b85ff0c1239840128e5c81a318043058e61001e397204cc1c501ba03440f38df90cc603dc047800f1c7e429404c8e05026207d472c93db0e4246640e340f781ba034400788aa81bb03441038e5d01ba081c72e81cb1cbe03440e281251caa398c36385690b4615446fc82e5011e10f472c804306ee242c07b42078396397c02b860903d7) (ReplayFast.packedGroup 6 0xbd6856805685e72ca402b42e7a86e015a170c0091ef10b363848056859300242e942c780124d42162c5f500ad0afe00483a4857b3a9c02b42bb80121aa215cc58900ad0ace2fe80568563182c02b42af8c02015a156c5c500ad0aa600485da854f002457b42a18012347214ec0091a3d0a5e0048b42851b002457a428b80121c5a142c00916f109ee0048b7684ef002455e427380121c4a138c0090e0d09be004870484cb0024634426180121c0212cc40300ad095e206805684a7183c02b42458c12015a11fc60300ad08e62078056846b002468942338c22015a118c61300ad08be30b80568457162c02b4221801218fa10ec0090c71086e0048afa84330024541420d8bde015a103c61900ad07ee10c805683f3086c02b41f78c36015a0f5c00917e507a60048aa883bb002461541d5801215320e9c00916f507460048b32839f04ac34f41cb80c6433c5a541c78012016402481bb849603f20d8c015097506be16f8598835700240d585370e2e153439180b71e1906ae26a85010fa249340d585010fa2030c40b84310d964df427141ab895a141c35a80b703f64d82030c06102be0bc4007914706be421a0c7c38127b9017e03f805f056d061e05e8876802b002400a8700824f03ac093806506b1005600a8400830b0d743e341238086048c0cd84710e55048e02193c701aa048a0bfc5050d2e19e20bec33706f904d60b2819a803304d400c405980b200620bdc29d0031058e400801882b30a9c00c414b870e00620a4c3050031051e15680188037006c00c4145861a006209dc2bd003104de47480188263219c00c41179c56006208ac2cd0031044635b8018821b07a400c40ff82960062008c011003103ee145801881eb1d1400c40df8b3a006206ed1ef0031036e91f801881a33eb400c40c599e6006205fd1550031029e2448018814b521400c40a3a9a6006204fd2ff003101f619a801880c748ec00c405f908a006202ec80f003101561b78018806b0b1400c401785720062005d34d05c9002600580d90012029c01a400980c6002c06c805f00ba022406a805500ae005c004815f00fa027c73a81b11f21027e302822a80fb437c30290e08013002c06c805f03de17440f382f306ba035402a8017035e1e6413b87e50012031407a40638016036402f81e701aa01541c588250f31017e005808901b2017c97185630d9a198c2bf85bd27f6002c06c805f0cc60224366801700aa035406792e30b7a015c129824d0b1622ac09780c520be12c476090631e36412c830808b0d8e168421e405f83c6028c02f4061856242d202fc557001603640ec85d1082e033c0f180a50b82017404484ef01aa01541c58017071a0ff41d386b90446017c08a848100c2063c491831b07e209cc528867880c311bc1c1806303f20d4c95f831a80bf076420b815f043e017c04f846f00c201f40ac40619f6a1f5c401913100ad017e030805f0cee076420b85330dee362c34d8230814f002c044866f052e094c971405d85ae03cc02e82d7001602240f192e30d9a037c2de405d8016036406a805507160e340f781e70ba2175c3cc81d9104a0b5c20b8533088a056437b84c70af206bc34d80dc80ab002c044801700aa19bc326837e80ab017402a80a70cc613bc005808907aa16f426285cb25c6093498080cf01aa0d742a88175002e0e9c129811b05ca21dc2b68063021a031405f8509109a0004393844f01a20cb419540d1a0da3c7c1088fc4817f002c02b838b002e0e3405f80d1185e2abc14f83e281a3002c1c680bf00ae005c191827114f102fe05f852e818b002c02b838d043e047410c80bf8646110a053c05d03c60064051c6bd018901fe0a3801880bb002c06c800b01aa01740f7854b002e058c137405d80160e3433c869900ba07bc00581e71b2615bc06a83c30b8215f402b838d002e01fc99381bb030e350203fc4c7043e0a8202ec00b03de05f400c405581b2002a012c1d10031007e2b48922803b0abc03d837a8017002c02b84ef003a007c01283d30f121d041e8815701460d7408c80d30bb2015402e85c3080e104457f887d1a4d0176277802507a60f440058057003a046402a8043024a16f43c4801f02ae028c2ec80d306ba131410b89b105720204004825680ab13bc01283d302ae0f44020801f0a9e08ca012c01f003a175c012801903560b9429488430016085402b801f0b8200942be801902324c9c2eb81e505ca15bc1bf801d019a4b14069835d052e0c2434589b104ae01fc1738053080e2bfc05c806f001d014e0cf800c804b01541e280530016078401281e5003e007402b83a70b160c54000808f0e4246640e6850d0b4a4fa47d240558bae007c27783cf038e479c00c405381a6002a00fc00b003e0cc41e8854b008b034c05a401f803a002c02b84ef074e007c1e984c502ae0d740668053008a1b0c07d82e904a226c43e38055032e0a3416987870e521ee40008ed51dae3a7420a8ed080ab281416987870e5200044818ed4808b007c2b08789023213bc1e9815700a64fe41ce839f098a007443b80450cf2105c09582a7069a035a029c1eb07a1007e08c801d001613bc14b801f079e496c1ce80d3016a014c02a8679042e1a2c1848123022a1a1c528852680ab1e7c0e9844480a713bc08c801f079e13341ce925b052e00749fc81370cf2)) (q (ReplayFast.packedGroup 6 0x62c69682fd0be60ca484b8f47075a0c840a7815b21421d942a580d906e617ec17a41458d86017c0338679055a42ac33c83330572429a033c067000e0d7414f838280cf06c4003c161251a001c361867900ce01742174067800e1ccc397816104721374156828f05be0e743e887d301861eb45e081af096e050409f80b3076a0eec0188826800f05841ce87dd0f2e001c16d8334800f0514033800717f50516361814480cf0584361867900ce01740c24007800e058626e823902f2466c3ea87cf02c21b0c33c818b06ba2cd453c912500ba2caa0bccb3b02c3058436184e106ba2a3419f814916950586156823909ba466c3eb880300d707ec15c81f680cf07e416e81608043019c031823906ba062c01087030fba1f5c3cb880302f22cac08e806b066905e6033823900c60d740c580210e061f5c401811d060e01ae1c082d70bce0452010ca7915420084556406786ba1374156829100c6062c5fb88eb11da2cdc5578c33297e044c242821f29e60be45d684b70972050409f878f0f22019c03587ad236a47d43b886c924b21c8422380a10779058611c88e280830ab43aa4039808200e405a415b829a053c19d413b827a1eec058847106c904e6039813481970dcc17d409b8136017e1ae805e81930c540c9409b849e0aac34786930d2a026c064907103d9032612780d302c1026e1288dde813300ec0cd815d0bf5025e2a982a880eb198c0f780430fea229c03a83a721f21544157809721f501d60f78043114e1fd433180751dfa0ac41578ef91dfe154404bc3cb02360dca03ac1ef0086206c45387f5076203543fb8075037e443a03ac551034a065c7fc4051827202d201bc0d500a2034c01b81ef049e010c1e68511114e0882028c0d301aa3bd401b80c71e6e014488182e121e200c49ed87250e4245e48cc807503c6538c7d04075a0ba3bd40ed901c80a315f4011807503ce16b4126824f292609d201bd05d1dea00dc0f783b7220e010c15890f122060b542a8811a806f00dc0638f36806f468477a905d0086078c878901d27b607d493b4023800a06cc011822b00e6001406a81fd03c6026c7cf93af034e3d6a011c22b000a07f40f185b303c2026c2be802306b235dc7cf80b501320f02011c00503c607841b98023104a2eca011c1fd037e387a002c1e303c2026c0028f6f01123db40118e1106be0dcc04e80cf01123db47088f7700663dd47518d751e0622fc392917f0a723cfc024802f829e099a011c1e1000a078c04d80d51edd001600281e101363afc0dc80d51bed00160f0809b000a008c0dc8e468047008c002808b03c206e40678e02800b078c0f08005006641040f181e1000a058436185b30786026c011808b006e0322011c53d27d1001629e93dd013607842d983c3019214f400280d51e31001601781e102f2032c04b905b1ae64fa43a980050e3a008a019c6d502c1008e02880331e8a00e401180e727da408a064d04901963c5a04dc25302fa026c0f085b303c603241e18ebd1eda14f49ee80c71e2d032604d81e30b660784129823f07fa15f40f983470aaa0aa41ac80991ee606e47264099857e026204dc25302fa091404d81f12099026e0be81df0192091404d8f9702764ec40d08fe8827709141fe857d06c23a0204dc1df048a026c75480d3037237fa04dc15b013614f49ee409b83be0324122857d04be034c70e81c1041e026c6c884b10275097e0ef824502b60aec7d580d303be0324122857d1c3a22fc39287730382083c04d8d9127a23dec12f93ac82b7077c122815b019a3c120adc245037203340698e08819308fc12283fd0afa3bec1d4853d27ba3cf406481b902b50d861b080b486b704f42fd417d8afa0c7c1fe835b016a034c0be824504a614ec1ad842b1d8505f61ad853b04a608fc0f0842b1d8a094c0f181e10a760d6c2158ea31d7205f43618037806e1d5c22782d282fb078c0f0857d063e0ff41ad80b504a60c54491834906fa05f409581450cf24f547e381a11eed0f0e19e83c18aaa0aa21dcc555161a0b2417d405789e224340da85c10bce08ba00cd32700ad00260048018876f10d402b4059801201621d7c0092779054e00481528103020402b415582aa015a080c10100ad08961128056837b06f402b415b82b6015a13cc00904f1058e004816280db0024036433d80120cf20b0c00902c10eae3f480568503002414040c18012030402b427d801209f2055c00901550e161c280568347068c02b4275801209d21d4c48d00ad0e9e2918056874b002422443a1801214821cfc0091c490b3e00482ce8633002418c439d8ef2015a1cdc00915890e5e4a68056872b00243ed43919162015a1c6cbc300ad0e2e6cc8056870f374402b438380124f5a1c0d2ef00ad070e0e1805686f32a9c02b43778c66015a1bac73900ad0dbe00487c886db00243e2436b8f0a015a1b3c7a100ad0d8e3f1805686af00243e0805686ab468c02b40db8012036a1a9d15b00ad0d1e0048d8c867f101402b433b80121dd219cc00928f90cde00491d2813b002404e4335a4de015a199c00923f10cc66a78056865f255c02b432d8d5e015a195c71b00ad0ca6004952e864b54e402b4323aa06015a18dd4ff00ad0c5e0049472862b00247d74311a6ba015a187c00928ed0c360048e2c861700248b443058012147217ec0090acd) (q (ReplayFast.packedGroup 6 0x9a43be875f038604ac1b983b901a600ea02dc001042a017c0018015010a195c156814b07b21ebc1ae862b0532016c12b822b038607dc3b0880880b7000400a80850006052c1ec835d0c560a643d7852f042a00a4356805f0cae0ab41b9805b00ca3f5202dd3d10322016c09440658002000c00a80850a5e085401486ad02960f6425d82df0f5e017c32b82ad1ff23f943758309002100a6000805f000600540428657055a12ec00cc001016e0bca001c0630002017c0018019066e09d418a823900520c5c0c988b501aa1e62014c0010006017c1548555066e170426a827d042a0ddc02240198052012401280fd0486053c0018029009201fc2d888e70672017c01280fd002a199403285c10eca23c423886a50afa03ec10a80d901a600641bd40658092025c01281ba80bf0d0400a4029802a0d0400084d500fe00a49c787d50f4a47d40a8835d09d6017c32880ad0c59017e03f815109d60d74014806500c6017a032c00109aa4e3c3e987ad0006170411c92f506aa0c841da80690081017e00084d50d460dd434e40298002000c01482a90aaa0cdc00a809704ea170411c8157073a1f443eb924d1006011413e802300be08cc059806480bf0004024825b002e098c1a9404581b20112014c001002a04ac0018049047201fc28d85ad004a16c405780fd00d6032c6ef802900be11e40b29371011a03640f28052811b199402482810492051c352406b800215f400185ad0b62170411c80cb06ba0e743e887d7249a200c03281f704660554000839d0fa2030c024807f000616c447380bf05ae16b405785c1047213540fd84430eda1da436785310a0e043c3a88453282e0a6440b84c1011a142a034c39905964f3c3ce4065800210e42af83110cd500a6000835d0472019406980c701aa4f140d5401186e6089c06380ee80070004014800306ba0e743e8924d018201ac0678011087218b42af83110cd60dcc0fd80010eba1d1c0f78043073a1f548fa87a50472005411582f70d321a2ca15859700d21942008c00100d6035401480c103de010c1ce87d7100608e400a82ad002208bc72581f7209a179c2be835f015e04ac11d813502ba06640d68fc280230004156801300d603540678029018207bc02180111c1237fc74080a927b5004600080150052000c0608663004a07bc021806b01aa0ab4008857d019e049c04c86eb00fa091c009839d0fa61eb4015946706be03dc796409982560262093c1fd037e3a52008c00100d603540678029018207bc021866300920d741ce87d710061f440618239002a08cc2f38c6705ae005c00890f31cfe3bdc79c9079062600c4023850f011607fc0b987250886138c417870e8023000401484f90006030433180150092319c00b806b019e07bc05580430cca0d741ce87d523ea1e9434585510b9650ac3138863002214c4271834d015b0de44bd406b800200a406081ef008608e41b480ad055a415c093818d00d643fc0d285cb1fd901ae2be806a824f00041568ef3008643bc0188013018e3ccc07bc0a90a1d02b6000804306ba0e743ea91f50f4a1f4492680c3002a10e4316855f021e122c188866b015a0d64093806502ae50441c783f50ca20d0c16140ad8abe10e405681af00c61cb2060c00106ba0e743e8924d0472005410a80d9019a034c07b8dfb1de60ab41ab80c10abe122c188806f00ce19aa07bc001073a1f5c401823901ee0ab40fb8e870afa06e47ce804300d503de000839d0faa1e943e8924d0472135400a84390c5a157c24583110cd6019c1bb806f04560ec407b4067800208e426a812b0692089c05880378bce019a001c001047200dc001807501b203341668e8d1dea3cdc16893cf117d0486000944d20ad01ae13680b48053020c00ac001002a4a34035401580c60464014801506ba18d200ac00100d6005409094630faa47d403f94d101d61f1c4a5406b89c2000408c835d086206c411c84d523361f5c40187d50f9e001c21c806b0c520b12035c44309e21ac437085c100d5044e26281428167179c06540918baa192417540678afa0e2a02fc0b10112066a014c001000e1902000c029023200041108341059d00a602f8029023209ea02fc02900be04641ae82a680bf0464014807f021e000414e94d101d607740fc82dd00be0d04150405f85464532014c029016600a400081d300be0a340338063052d019e14380eb0145017e00081d309e200a4171828505460cb40484029805213e41ae83a4805300041ae83410435000602f802900be018c14b811904f600041df82950fba1e5c19881d080bf018c03380010232062c1468485021e047414f811303ba52fc02f831b06ce2eb4075878d046a01bc0ab80c306e6114c056838e8227019c00080b3853e0474031818b051a1214087820927e20b740f5406786ba000408c82a7074a112c146911f0fba1e5c0f4831b00c60a4c13b405f8002077413281f90bc100a61ae82188003017c1ae821d06da04641ae821d04c2135c145936d0fa646d402f82730fa2030c1b784b903160a341c881d5035e02cc09f814105be122c089826f04e2019c3d3850b005216ac3b887250ece1e0c3a980010596465c92a852b1d723a942e092b10c52077c758406785161fe4130405f823209840a58394800f1b0c156867900be001c0338dc721560c540a2807f1db2) (ReplayFast.packedGroup 6 0x4001825700920c8408e8001000e095c82e8ebf0cf20484a088557062a04046974049800e000c61f9048808300040018257023a08ac82a403f85120b92012c001007e046402082570692013401285570aa2156c05a837d01d201cc99e402580060004020804d03b2093401281d702ee012417782f1009e0eb484386eb2129013e76686eb1dad01260008013009e078c024805c804b0004020824d00ca015401240659d6e000202ac00300020104026825703b20bb4032805520850196001800105da0104026825703b20eb475d80558dd60eac09483a3030d013600180010506093402682f11199013696b800080830004001804120ba0a0c178824d2141010602081e30aae053c0a6803f03b2013402e86d300be13441d1818707f245d41a780e700a9017e23888d680bb056c18284710225013602081e30aae0b24024c6eb02210106010800300020104178824d01e1010602f80128043048475f40118002437487283b11dcd00360318bfa800f046400082ad0d8600340098011011a001c2be854b066e0b242cf85b30b620084024903903ee40240f281c90ffe3e243b3816d00810126000823904b20eac61740218002000c156800d00261b0c00383370b6216cc2a582c90022008411c825907560132010cdcb032e1132003c001011a004436182ad001a004c18a80210092432c81c81e1000e01e49e39009089a3f6c37582012165001e0008003001a01241568013011a001c18f85550082316c01440498002000c0108011055a003400986c304ae08e412c8049077201365be836b06ba2bfa024c0010006001c12b812b04b208e40108011001a01e4116807b16fa0dac57f402180020044156800d0026001c361802104ae08e412c812b00d230ba010c00300021b0c010808d00220ab4006801320fa40e486281e5036e3e22012d037075a3ae2008c00100060ff4012857d000e0ab40068013002200a416b811d0002000c00682ad010e07da012c00300020ab400680130d86004415485b30592036406a80cf025a0084097401180020ab400680130a96155c06c80d5020d003e59b820d16f9003600186c300ba00440a4800d0dd6179c024827f00ca003ca5f8b3705b22d1a007c00300020174361800d0dd6179c008804904fe01940128149055a003c84582f1208e034c0ef93d110e1003e18b8023066e087c822400d80060474000800306ba013408280f90d860434057806b022a0b5c008804909ba0ab4007807d001a036406a8099053e0a4c0548ac306ee089a006c001098a0ab436191750152027484d902b01fa2c340ad80d3001a152c1c4407d819a031c06793cd00f9003e000804d029e001c225807f015e01ac02484d1001e03340678da6801f02bc035835d0022067400780a901aa36f2026c35d015e01ac0088157011a013406980d5018e40ac1fb80a8809b0004003844b011a055c042800f80020d7436180af00d6004400382ad009a03641fb80a92136003c18a81e50326067a054c00300020a7c14980b914f605ac561404d80061b0c057811505ae0d640268099053e0a4c55040998002000c15686c305f240bc3c983151006064c6e981f6809b000400180890d8602bc08a82d709ba0ab40268bef06ee0e143ee83730f2e02e417c404d8002000c36180af022a0b5c0038665055a01345448b47053e062481780c91f6d01360018001000e0ab400c804d15862c1c57f82932736032a026c0010006137414f810f05f208943c988030099023608e8002810b000c057806b0022033406793cd023a01f6160902a80d70d7400082590472001c03e8c2f089601aa03ec001000e095c09583fd0cca032c0948349098a055c072847c80d70004001825904720212008c00100061b0c02e80070522008415a8699055607e4225806b022a0b5c17c879523b20e7403e825704b20044042cc711312348c57f898b16fa1214181407d8002017403f800705561a6c34c804900fa03f40a38243048203640698ddf20e21eea03ec00300020ab4361802103f20a4402e806b022a0b5c17c8793100607dc086800705561a6c15a809b002e008c03e814f01f2093408281ef01b203348ba8d7900b101f6000800303f20ab46ef825b20e2077c82b87e10a1101ae00080030d8600840fc800705561a6c34c82b50522012433282ad0bce1bac03e80f504fe090c0128ddf00d608bc403880923b21e5c5f7831b06622d1a035c00107fa095c06b80df023e01dc180835a80bb000c0008007055a1b0c332805d01a2031416b85e700d60a44010809b03f20be43c98803046208bc2be8257039d01ae0008003055a1b0c03590ab05e2000415690ab20d6034c9e88e9703523fe2035d2ed059101a61dc822c80cb00040018239055a2fbc1c387d70afa008c4018013045e085417782f106c5017e0008edd076242ea02dc39d0001013600082ad03ee0e5c115812a805319943d8830e802b08141088f108007000400a80030896017c02480850296195c33f82ad00521ebc10f804d0086060c02d93ef03264f14405831502d208ea02dcfc31f7a35ec0f1815b01fa3d041248bae809b00540428003043e052c3d7802900be0a040f785190a9615540c9804d1f7a0a6c7a840298092017c02d831701fa08a407982d700060054042852f042a00a4356814b07b21ebc1ae862b0532)))) (q (q (ReplayFast.packedGroup 6 0x1d437586e5002e077c13f4017824a03841e5813c8027004c33c8181020a04943da8217002e059a009c6790256001c06980d900ea01b4238815d02ca004c0a78059024a1a0c0ba824707e204c2009c00701b219e409580d300da05743da8157042e004c09285bf0d0605d40ac401383be004c347801704b5004e12e81530d160112003c00706ba004c2e08075018e00ac2be81f70ffa201c06191d900b600940248037021e021c014402b802600bc04480cf01aa01740f3827d0b5a02ac2ab808100623a6c75e8df71d5e056c04983130056011c0b880971d3e1d9c8bf871f0e1e1c640768070806300bc06780d50026022402e827d0b5a02040f380311e42380c33c81ad0256048c7834031802600bc04480cf01aa01740f3827d0b5a02ac2d7855700ea031c04580310e4a1c848bf871f2332025c8018e331ffe085c0ad802b008e01c4189871905ae3d0c05680bd00ce16aa04bc59f039900c604588bf014200c47224081a0023c6c7608e490406418202ec5b303c6001419b80971e363b040c78f70805f004c03a80c720ba19e401785b3000a0cdc82a402f8cea369c18a83a103ce010c2ab904902b60bfc7a282490102416a010c1ef00860082009c013074201d406380010cf2001c09586750cc602740f780430042033c06a805d1ab23af4064868b0aa20d3476383f1010200bc74f40c99d82066c159815d22ae3b1202ec12b00e6391478b8047117e1c9438f80ad20521a648258139033606b40ae81951f79004e003801300ea031c82b8ec3019e035478e8e4b117e1c9c227805c818f0134028804880eb0dcc005400180ea0002001c1cb000503162b9800080c30184001403d807a000a060c17b000502fe1838002817b104c00140bb847a000a00dc01b000102e617b8000816b068c00140b381e20002003c003000e30fa058c0e3000102b60998002815300043a680028147001c1cd4099914e0002048d1470005023e001833f0001021e3178002810b4a340004083a67e000a040c0070c7901f6191800280f70c44000407992f6000203bc979000101ce1d8800080d70c84000406989aa0002033c0071345019614f800280bf0a8c001405d800e0b4a02ac00718e9014612c8000809f095c000404d84720002024c0071a4d01060038d2e807f001c582403b800e2a3a01cc007156900de0038b1280670b740014029800e30ea012c0071711007632285f90639002e01280cd0002000c003800b023200a400e8b890472009410a82270bce0d74069839d151e1f5c245880300ce0c8c5c7401d803a00940058349006609e40b780cd071e055c15d833905d100ce01280cd0065007601280cd003a009400580450067002c113834113b250ec028401d800e00040058349003a009410a811900522e2454784d50472122c0668045006e089a005c00b0082002c01981d905ca00fc08d834f017602f41f9887702ad00ce2a5855103dd002e000800704ae00a410a800b0bce00cc2be811b0a960464103880723b248dc5c48051264100ce00580290bce00e4000821504ae08ac87f8ef102320d7406983b300660e3454440398002085412b85c102320d74069822f100e476491b80331511002e000825700be03341fc8351069e00e40f281950016034c3dd4039819a0fdc1d183f9069e0d4401c819502ae034c1358080807303341fb84cb097e0fe41a1846b000e00042be8029007e0dfc477811901222e245c1923722be22ea005c47908d6152c0054029804a00e401d854b009200e4027803b004a01342a586eb0052469201dc0250232033400380030002009401c804f00aa014401d857d042a095c2f38207100e476491b86eb18760b74008854f007d0146358805080ab00e401280cd05120fdc265805505d6020c36d4055804a03341fb815700720fe41d183510232013c33c83090d161a1c43b403b804a00ec026c0cd025100ee01280cd00720134027838f097e132c266805100760542028cbd305d500ee08c867902fe0d2c34580550075013e0008039004a013c12b80cd044e0e3c0ab8051114e153c1b882bb00ab2d2416340518a960b241a089d8809f00040128ef5009e43c445381e503c23e8480e8549011e4fa2027c04f0072153c01280cd071e055c08482c6809f00e42a780250093033401f403980020094024803904ae034c74680512206010c0dc8fa08073001c000804d016a0c7c1a480b102de03bc08c8049004a4a34066838f02ae03ac01c839f073634cc11c92068093009402481190692013407780b1016a05bc066838f02ae0aec19c80e8809b034c01240498232000401280cd251a0d7412b82150092013c1a0804d1621013e003800104ae2c4c026c4d5065e121c115838d06ee1f5477885e707621e949d283f88093009406980338002095c115806f1d090096012804900660004003800304ae07bc0f385b300460cdc61f9054806700940f380490066013400081ef0baa095c0f3802306b20cf401f8f9b1de2063c798404d817a21cc05140338002000c12b81ef0066047482e404983b201241ac838f00e601dc25f83a304450126012804903de079c2d981d9018e02ec05e80b500fe0cdc43b94d0809307bc0f385b303b20f0c1dc8359017602f4051810b06710096021802502ae0124065838f018e00ec05a812b064d012608c80250146) (ReplayFast.packedGroup 5 0x4e00084f10d62004a007c35d000a08543e382b7017a003c84e4011800213c435880d90022036c009c0fb01f900461ae87c7056e02346cf400780020d7437d84f1014a01fc07482bb0496037408b80590dd602c406c87e1015607ba002c00100221bf41ae800514f207ec003801300ea2a12009c20d0025001e000800506ba2a240268007151a01a48cd87d50f9e0c942e080e90c520af403c8291061a2a1a009c001000a0d7400886fd151201340038a8d00d2466c3eb880300f90046008800506ba2a1400981191511004e000835d000a24342e08051000e2a34034919b0fae200c05a8a7880230004002835d110a13c4358890d036a007436e400786820002002c35d0002021400283411565001603f92d100020014003800b06e6046400d835d06822482003c001000a0d7402d80a903f61f5c401804d1136015c37d804b160500161ae800102320d041c1400182320014000803d000d00060008028800b0d7401c8001800a170400b8033023207ec003804f06ba00040448043024a07140088345041a02dc10940118016012405f803e80030d7400285c1002e00cc08c81fb000e013c000800b0042004404c80cd01a61bac009857d06120cac0598065007d004e0058007009e06f401680b7018a01bc01f400186ba00142e08017006604640fd8007075e03643f080d50002005401b80190172004c0af40198cf2001c345942b008201ac0378e44802b17040f781fb000e013c034848701060a4400a857d0716179c0ce85cb109a01cc78b82111f7900562e0800701720184009c2b30dd608da002c1fb000e00140348376800b001400b81fb02320064024800b0112005c019811903f6001c06c835d0fc203546d58001208e07bc0b486eb0b961422002c01703f6046400c80070026002c0448005014603641ae87e100ba079c13e85570b5a06740ad9411008201ac78b8fff0416413a002c1fb000e013c08c8069271e1f5c401822f05ce005c00c80130bce07ec002800b01120c5408c800701b20d743f080d504fa30a40ce8015020619e404a846b06c9004e18a803303f6248c1ae80af0025005e08c8007004a0d7401e803a800f04640034013818e012401f80bb00a9001e0038075018e036406680d300263bd479b8e8d004e011c45f872522f21c7c05690a10136442c6b98fa10616010c04c4013800e034c06c86790256004c00b802b020a0ce4036804508e20d2c0ad402b80ea001c06c86790256004c0f2831501a6031c6ef83650056014c12a402b800e004c03a86790256079406980d9018e0c2409d4017889619e2009c679002e112c00940178cf204ac00380d301b2)) (q (ReplayFast.packedGroup 3 0x29403f80ff0d621bac1f385f70bf200d405382470baa07ba003c001001601fc07f84f1121a06d42ea85cf07ce17e40534003800213c4052807f01fe000c4869219036a071c00f824b1bde008c06e400380021bec0018085000a043c0038009187201ec96480868013000400284f1018202a40064007800a30c4692808f00c631ca001c003001e01340288b7c8007000400286fb09e2029403f86b105ae00d40888163001223c423a847308e2362c1e5800704860784011800300be0242007c063000203fc27880070baa173c20b800f0222027c004802307963762007c0010df613c43758011001e004c02c808d1b4d) (q (ReplayFast.packedGroup 1 0x3ac001800b068201d41fe80d90fc2001c004819d026e0e4c00685c100ee001403f92d1007a0c62006c00109e2029415280e880130004003800b09e2) (ReplayFast.packedGroup 0 0x23200041ae84f1014a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33952 : (runProg 6 (evenMask 217) (s33952,get4 s33952 0) p33952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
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
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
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
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  intro h8 h16 h20 h22 h29 h64 h70 h78 h79 h80 h87 h90 h94 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u84 := (R u20 Z989 20)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s33952 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3828,Z7573,(R u1 Z4 1)⟩,⟨Z1159,(R (R Z4817 u8 8) u87 87),Z1159,Z1159⟩,⟨Z2051,(R (R Z5533 u29 29) u87 87),Z2051,Z2051⟩,⟨Z2844,(R (R Z6730 u64 64) u70 70),Z2844,Z2844⟩⟩,⟨⟨(R Z190 u84 84),(R Z4043 u8 8),(R Z7737 u94 94),(R Z190 u84 84)⟩,⟨Z1400,(R Z4928 u79 79),Z1400,Z1400⟩,⟨(R u43 Z2244 43),Z5699,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3077 u64 64),Z6865,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u90 Z499 90),Z4484,Z7834,(R u90 Z499 90)⟩,⟨(R u80 Z1659 80),(R Z5038 u120 120),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5786,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u127 Z3296 127),(R (R Z7036 u64 64) u70 70),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u90 Z926 90),(R Z4636 u120 120),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1880,(R (R Z5299 u79 79) u120 120),Z1880,Z1880⟩,⟨(R u20 Z2638 20),(R Z6366 u94 94),(R u20 Z2638 20),(R u20 Z2638 20)⟩,⟨Z3598,Z7449,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R Z7632 u64 64),(R u65 Z32 65)⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R Z4849 u8 8) u29 29),(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨Z2084,(R Z5552 u87 87),Z2084,Z2084⟩,⟨(R u113 Z2928 113),(R Z6792 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z4103,(R Z7758 u64 64),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨(R u20 Z1431 20),(R Z4967 u87 87),(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u107 Z2276 107),(R (R Z5721 u29 29) u120 120),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3100,(R Z6910 u70 70),Z3100,Z3100⟩⟩,⟨⟨Z565,(R Z4524 u29 29),Z565,Z565⟩,⟨Z1742,(R (R Z5214 u22 22) u79 79),Z1742,Z1742⟩,⟨(R u113 Z2510 113),(R Z5832 u120 120),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3372,(R Z7117 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u20 Z993 20),Z4700,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u109 Z1930 109),(R (R Z5443 u22 22) u29 29),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2682 49),(R Z6458 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3639,(R Z7478 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3984 u8 8) u79 79),(R (R Z7659 u64 64) u94 94),(R u65 Z70 65)⟩,⟨(R u90 Z1335 90),(R Z4866 u8 8),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5653 u29 29),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2975,(R Z6820 u94 94),Z2975,Z2975⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R (R Z4315 u22 22) u87 87),(R Z7779 u94 94),(R (R Z350 u79 79) u87 87)⟩,⟨(R Z1513 u94 94),Z4996,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2316 109),(R Z5744 u29 29),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3151 109),(R Z6977 u70 70),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u45 Z633 45),Z4554,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1782,(R Z5249 u79 79),Z1782,Z1782⟩,⟨(R u49 Z2528 49),Z5974,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3436,Z7203,Z3436,Z3436⟩⟩,⟨⟨(R u20 Z1009 20),(R Z4746 u8 8),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1970,(R Z5465 u22 22),Z1970,Z1970⟩,⟨Z2734,Z6554,Z2734,Z2734⟩,⟨Z3716,Z7507,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4019 u8 8),Z7679,(R u65 Z130 65)⟩,⟨Z1361,(R Z4887 u8 8),Z1361,Z1361⟩,⟨(R u43 Z2222 43),Z5673,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3015 43),Z6845,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4383 u87 87),Z7800,(R u1 Z420 1)⟩,⟨Z1599,Z5014,Z1599,Z1599⟩,⟨(R u109 Z2357 109),Z5765,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3209 u94 94),(R (R Z7006 u70 70) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z4579,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1856,(R Z5269 u79 79),Z1856,Z1856⟩,⟨(R u49 Z2576 49),(R Z6074 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3515,Z7408,Z3515,Z3515⟩⟩,⟨⟨Z1125,(R (R Z4782 u8 8) u79 79),Z1125,Z1125⟩,⟨Z2020,(R (R Z5495 u22 22) u120 120),Z2020,Z2020⟩,⟨(R Z2784 u120 120),Z6646,(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3769,(R (R Z7538 u64 64) u94 94),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3832,(R Z7599 u94 94),(R u65 Z19 65)⟩,⟨Z1163,(R (R (R Z4822 u8 8) u87 87) u120 120),Z1163,Z1163⟩,⟨Z2057,(R (R (R Z5538 u29 29) u87 87) u120 120),Z2057,Z2057⟩,⟨Z2852,Z6744,Z2852,Z2852⟩⟩,⟨⟨Z194,(R Z4062 u22 22),Z7743,Z194⟩,⟨Z1408,(R Z4932 u79 79),Z1408,Z1408⟩,⟨(R u43 Z2248 43),(R Z5708 u29 29),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3087,Z6871,Z3087,Z3087⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4495,(R Z7841 u64 64),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1669,(R Z5043 u120 120),Z1669,Z1669⟩,⟨(R Z2482 u111 111),Z5797,(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨Z3317,Z7085,Z3317,Z3317⟩⟩,⟨⟨(R u20 Z941 20),Z4653,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1885,(R Z5305 u79 79),Z1885,Z1885⟩,⟨(R u20 Z2646 20),Z6394,(R u20 Z2646 20),(R u20 Z2646 20)⟩,⟨Z3604,(R Z7455 u94 94),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3876,Z7645,(R u1 Z37 1)⟩,⟨Z1254,(R (R Z4853 u8 8) u29 29),Z1254,Z1254⟩,⟨Z2093,(R Z5560 u87 87),Z2093,Z2093⟩,⟨Z2946,Z6798,Z2946,Z2946⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z4206 u79 79),Z7764,(R (R Z272 u14 14) u22 22)⟩,⟨(R u90 Z1442 90),(R Z4971 u87 87),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u45 Z2297 45),(R Z5727 u29 29),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3104,(R Z6942 u70 70),Z3104,Z3104⟩⟩,⟨⟨(R Z588 u16 16),(R Z4533 u29 29),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1754,(R (R Z5220 u22 22) u79 79),Z1754,Z1754⟩,⟨(R u113 Z2514 113),(R Z5847 u120 120),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3378,(R Z7142 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u20 Z997 20),(R Z4716 u120 120),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1950,(R Z5449 u22 22),Z1950,Z1950⟩,⟨(R u49 Z2700 49),Z6474,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3660,Z7483,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3996 u8 8) u87 87),Z7667,(R u1 Z91 1)⟩,⟨(R u90 Z1342 90),(R (R Z4872 u8 8) u120 120),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2176,(R Z5658 u29 29),Z2176,Z2176⟩,⟨Z2983,Z6824,Z2983,Z2983⟩⟩,⟨⟨Z385,(R Z4330 u22 22),(R Z7784 u94 94),Z385⟩,⟨(R Z1517 u94 94),Z5000,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2324 109),(R Z5750 u29 29),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3179 u64 64),(R (R Z6981 u64 64) u70 70),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u109 Z663 109),Z4560,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u107 Z1815 107),(R (R Z5254 u79 79) u120 120),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2532 49),Z5990,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3462,(R Z7261 u94 94),Z3462,Z3462⟩⟩,⟨⟨(R (R Z1064 u22 22) u29 29),(R (R (R Z4769 u8 8) u22 22) u79 79),(R (R Z1064 u22 22) u29 29),(R (R Z1064 u22 22) u29 29)⟩,⟨Z1983,(R (R Z5469 u22 22) u120 120),Z1983,Z1983⟩,⟨(R Z2759 u22 22),(R Z6574 u94 94),(R Z2759 u22 22),(R Z2759 u22 22)⟩,⟨Z3733,Z7512,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z150,(R Z4026 u8 8),Z7683,Z150⟩,⟨Z1381,(R Z4892 u8 8),Z1381,Z1381⟩,⟨(R u107 Z2226 107),Z5682,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3035 107),(R Z6849 u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z455,(R Z4400 u87 87),(R Z7811 u64 64),Z455⟩,⟨(R (R Z1619 u79 79) u87 87),Z5018,(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R u109 Z2361 109),(R Z5770 u120 120),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u127 Z3242 127),(R Z7011 u70 70),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R u80 Z821 80),Z4584,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1861,(R Z5275 u79 79),Z1861,Z1861⟩,⟨(R u113 Z2602 113),(R Z6094 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3522,(R Z7425 u94 94),Z3522,Z3522⟩⟩,⟨⟨(R Z1143 u94 94),(R (R Z4803 u8 8) u22 22),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2026,(R (R Z5503 u22 22) u120 120),Z2026,Z2026⟩,⟨Z2790,Z6674,Z2790,Z2790⟩,⟨Z3805,Z7548,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,Z7605,(R u65 Z23 65)⟩,⟨Z1167,(R Z4839 u8 8),Z1167,Z1167⟩,⟨Z2066,(R Z5543 u87 87),Z2066,Z2066⟩,⟨(R Z2861 u64 64),Z6781,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4080 u29 29),Z7749,(R u1 Z201 1)⟩,⟨Z1413,(R Z4954 u22 22),Z1413,Z1413⟩,⟨(R u43 Z2252 43),(R Z5712 u29 29),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3092,Z6875,Z3092,Z3092⟩⟩,⟨⟨(R u43 Z522 43),Z4505,(R Z7847 u64 64),(R u43 Z522 43)⟩,⟨Z1678,Z5048,Z1678,Z1678⟩,⟨(R u49 Z2494 49),Z5809,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3322,Z7095,Z3322,Z3322⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),Z4668,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1889,(R (R Z5419 u22 22) u87 87),Z1889,Z1889⟩,⟨Z2668,(R Z6414 u94 94),Z2668,Z2668⟩,⟨Z3616,Z7463,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3895 u8 8),Z7649,(R u1 Z42 1)⟩,⟨(R (R Z1279 u26 26) u29 29),(R (R Z4857 u8 8) u29 29),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R Z2100 u120 120),(R Z5569 u87 87),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2958,(R Z6805 u64 64),Z2958,Z2958⟩⟩,⟨⟨Z315,(R Z4224 u79 79),(R Z7769 u94 94),Z315⟩,⟨(R u90 Z1451 90),(R (R Z4975 u87 87) u120 120),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u45 Z2306 45),(R Z5733 u29 29),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u127 (R u109 Z3134 109) 127),(R (R Z6962 u70 70) u94 94),(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩,⟨⟨(R u80 Z596 80),(R (R Z4537 u29 29) u120 120),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1769,(R (R Z5226 u79 79) u87 87),Z1769,Z1769⟩,⟨(R u113 Z2518 113),(R Z5857 u120 120),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3390,Z7158,Z3390,Z3390⟩⟩,⟨⟨(R u20 Z1001 20),(R (R Z4737 u8 8) u87 87),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1962,(R (R Z5455 u22 22) u29 29),Z1962,Z1962⟩,⟨(R u113 Z2713 113),Z6494,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3680,(R Z7492 u94 94),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4006 u8 8) u29 29),Z7671,(R u65 Z115 65)⟩,⟨(R u90 Z1349 90),(R Z4877 u8 8),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2201,Z5663,Z2201,Z2201⟩,⟨(R u90 Z2988 90),Z6833,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z389,(R (R Z4355 u22 22) u120 120),(R (R Z7790 u64 64) u94 94),Z389⟩,⟨(R (R (R Z1543 u14 14) u22 22) u29 29),(R Z5005 u29 29),(R (R (R Z1543 u14 14) u22 22) u29 29),(R (R (R Z1543 u14 14) u22 22) u29 29)⟩,⟨(R (R u109 Z2328 109) u111 111),Z5756,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R Z3184 u64 64),(R Z6995 u70 70),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z4568,(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨(R u107 Z1828 107),(R (R Z5259 u29 29) u79 79),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2552 113),Z6014,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3467,Z7399,Z3467,Z3467⟩⟩,⟨⟨Z1077,(R (R Z4774 u8 8) u79 79),Z1077,Z1077⟩,⟨(R Z1992 u70 70),(R Z5478 u22 22),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2770,(R (R Z6597 u64 64) u94 94),Z2770,Z2770⟩,⟨Z3758,Z7525,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4032 u8 8),(R Z7687 u64 64),(R Z163 u8 8)⟩,⟨Z1385,(R (R Z4898 u8 8) u120 120),Z1385,Z1385⟩,⟨(R u107 Z2232 107),Z5688,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u127 (R u107 Z3044 107) 127),(R (R Z6855 u64 64) u94 94),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z4408 u87 87) u120 120),(R Z7822 u64 64),(R (R Z480 u14 14) u26 26)⟩,⟨Z1636,Z5024,Z1636,Z1636⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z5775 u120 120),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u127 (R Z3258 u111 111) 127),(R Z7022 u70 70),(R u127 (R Z3258 u111 111) 127),(R u127 (R Z3258 u111 111) 127)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4601,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1869,(R (R Z5281 u79 79) u120 120),Z1869,Z1869⟩,⟨(R u113 Z2612 113),Z6186,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3553,Z7429,Z3553,Z3553⟩⟩,⟨⟨Z1149,(R (R Z4807 u8 8) u22 22),Z1149,Z1149⟩,⟨Z2038,(R Z5522 u87 87),Z2038,Z2038⟩,⟨(R Z2809 u63 63),Z6694,(R Z2809 u63 63),(R Z2809 u63 63)⟩,⟨Z3814,Z7557,Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,Z7613,(R u65 Z27 65)⟩,⟨(R u20 Z1208 20),(R Z4844 u8 8),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2077,(R (R Z5547 u87 87) u120 120),Z2077,Z2077⟩,⟨(R Z2865 u64 64),Z6787,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z4092,Z7754,(R u65 Z233 65)⟩,⟨(R u20 Z1421 20),(R Z4961 u22 22),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u107 Z2272 107),(R Z5717 u29 29),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3096,(R Z6883 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u107 Z548 107),(R Z4514 u29 29),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5210 u22 22) u79 79),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2506 113),Z5826,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3328,Z7112,Z3328,Z3328⟩⟩,⟨⟨(R Z988 u87 87),Z4688,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u45 Z1899 45),(R (R Z5425 u22 22) u87 87),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R Z2678 u84 84),Z6434,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3620,(R Z7473 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3975 u8 8),(R Z7654 u94 94),(R u65 Z63 65)⟩,⟨(R u90 Z1286 90),(R Z4862 u8 8),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z5578 u87 87),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R Z2970 u26 26),Z6811,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4236 u79 79),(R (R Z7775 u64 64) u94 94),(R Z323 u8 8)⟩,⟨Z1503,Z4992,Z1503,Z1503⟩,⟨(R u45 Z2311 45),(R (R Z5739 u29 29) u120 120),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u127 (R u109 Z3143 109) 127),(R (R Z6973 u70 70) u94 94),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨(R u80 Z609 80),(R Z4543 u29 29),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1778,(R (R (R Z5231 u79 79) u87 87) u120 120),Z1778,Z1778⟩,⟨(R u49 Z2524 49),Z5866,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3420,Z7163,Z3420,Z3420⟩⟩,⟨⟨(R u20 Z1005 20),(R Z4742 u8 8),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1966,(R (R (R Z5460 u22 22) u29 29) u120 120),Z1966,Z1966⟩,⟨(R u113 Z2720 113),(R Z6534 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3694,(R Z7503 u94 94),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4012 u8 8),Z7675,(R u65 Z125 65)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z4881 u8 8),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2206,Z5667,Z2206,Z2206⟩,⟨(R u90 Z2992 90),Z6841,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u80 Z399 80),(R (R Z4378 u29 29) u87 87),(R (R Z7795 u64 64) u94 94),(R u80 Z399 80)⟩,⟨Z1577,(R Z5009 u29 29),Z1577,Z1577⟩,⟨(R u45 Z2334 45),Z5761,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3205,(R (R Z7000 u64 64) u70 70),Z3205,Z3205⟩⟩,⟨⟨(R Z749 u16 16),(R Z4573 u120 120),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1847,(R (R (R Z5264 u29 29) u79 79) u120 120),Z1847,Z1847⟩,⟨(R u113 Z2556 113),(R Z6054 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3495,Z7403,Z3495,Z3495⟩⟩,⟨⟨(R Z1091 u87 87),(R (R Z4778 u8 8) u79 79),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1996,(R (R Z5484 u22 22) u120 120),Z1996,Z1996⟩,⟨Z2780,Z6610,Z2780,Z2780⟩,⟨Z3762,(R Z7530 u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z182,(R Z4037 u8 8),Z7723,Z182⟩,⟨Z1392,(R (R Z4923 u79 79) u87 87),Z1392,Z1392⟩,⟨(R u107 Z2239 107),(R Z5694 u120 120),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3067,Z6860,Z3067,Z3067⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4472 u29 29),(R Z7829 u64 64),(R u90 (R u78 Z491 78) 90)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5033,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2435,Z5780,Z2435,Z2435⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z7030 u64 64) u70 70),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4616,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1876,(R Z5289 u79 79),Z1876,Z1876⟩,⟨(R u113 Z2617 113),Z6350,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3572,Z7436,Z3572,Z3572⟩⟩,⟨⟨Z1154,(R (R Z4811 u8 8) u22 22),Z1154,Z1154⟩,⟨(R Z2047 u111 111),(R (R Z5528 u87 87) u120 120),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u127 Z2830 127),(R Z6721 u70 70),(R u127 Z2830 127),(R u127 Z2830 127)⟩,⟨Z3823,(R Z7563 u64 64),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,(R Z7577 u64 64),(R u1 Z5 1)⟩,⟨Z1160,(R (R Z4818 u8 8) u87 87),Z1160,Z1160⟩,⟨Z2052,(R (R Z5534 u29 29) u87 87),Z2052,Z2052⟩,⟨Z2846,Z6736,Z2846,Z2846⟩⟩,⟨⟨(R Z191 u84 84),(R Z4044 u8 8),(R Z7738 u94 94),(R Z191 u84 84)⟩,⟨Z1401,(R Z4929 u79 79),Z1401,Z1401⟩,⟨(R u43 Z2245 43),Z5700,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3078 u64 64),(R Z6868 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u90 Z501 90),Z4488,(R Z7836 u64 64),(R u90 Z501 90)⟩,⟨Z1660,Z5039,Z1660,Z1660⟩,⟨(R (R Z2460 u16 16) u64 64),Z5791,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u127 Z3297 127),Z7070,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u90 Z927 90),Z4640,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1881,(R Z5301 u79 79),Z1881,Z1881⟩,⟨Z2639,Z6374,Z2639,Z2639⟩,⟨Z3601,Z7450,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,Z7637,(R u65 Z34 65)⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R Z4850 u8 8) u29 29),(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨Z2086,(R Z5554 u87 87),Z2086,Z2086⟩,⟨(R u113 Z2930 113),Z6794,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4112,Z7759,(R (R Z269 u8 8) u14 14)⟩,⟨Z1432,(R (R Z4968 u29 29) u87 87),Z1432,Z1432⟩,⟨(R u107 Z2277 107),(R Z5722 u29 29),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3101,(R Z6934 u70 70),Z3101,Z3101⟩⟩,⟨⟨Z579,(R Z4528 u29 29),Z579,Z579⟩,⟨Z1746,(R (R Z5216 u22 22) u79 79),Z1746,Z1746⟩,⟨(R u113 Z2511 113),Z5838,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3373,(R Z7128 u94 94),Z3373,Z3373⟩⟩,⟨⟨(R u20 Z994 20),Z4701,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u109 Z1931 109),(R Z5444 u22 22),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2688 49),Z6462,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3641,Z7479,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3990 u8 8) u22 22),Z7660,(R u65 Z71 65)⟩,⟨(R u90 Z1336 90),(R Z4868 u8 8),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2155,(R Z5654 u29 29),Z2155,Z2155⟩,⟨(R u90 Z2976 90),Z6821,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),(R (R Z4326 u22 22) u29 29),(R (R Z7781 u64 64) u94 94),(R (R Z351 u79 79) u87 87)⟩,⟨(R Z1514 u94 94),Z4997,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2317 109),(R Z5745 u29 29),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3158,(R Z6978 u70 70),Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4556,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1784,(R Z5250 u79 79),Z1784,Z1784⟩,⟨(R u49 Z2529 49),Z5978,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3437,Z7215,Z3437,Z3437⟩⟩,⟨⟨(R u20 Z1014 20),(R (R Z4747 u8 8) u120 120),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1972,(R Z5466 u22 22),Z1972,Z1972⟩,⟨Z2745,Z6558,Z2745,Z2745⟩,⟨Z3719,Z7508,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z139,(R Z4020 u8 8),Z7680,Z139⟩,⟨Z1362,(R Z4889 u8 8),Z1362,Z1362⟩,⟨(R u43 Z2223 43),Z5675,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3028 107),Z6846,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4384 u87 87),Z7803,(R u1 Z423 1)⟩,⟨(R u127 Z1602 127),Z5015,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u109 Z2358 109),Z5766,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3210 u94 94),(R (R (R Z7008 u64 64) u70 70) u94 94),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),Z4580,(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨Z1858,(R Z5272 u79 79),Z1858,Z1858⟩,⟨(R u49 Z2587 49),(R Z6078 u70 70),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3517,(R Z7410 u64 64),Z3517,Z3517⟩⟩,⟨⟨Z1128,(R (R (R Z4799 u8 8) u22 22) u87 87),Z1128,Z1128⟩,⟨Z2021,(R (R Z5499 u22 22) u120 120),Z2021,Z2021⟩,⟨Z2785,(R Z6650 u64 64),Z2785,Z2785⟩,⟨Z3771,Z7541,Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3842,(R Z7601 u94 94),(R u65 Z20 65)⟩,⟨Z1164,(R (R Z4823 u8 8) u87 87),Z1164,Z1164⟩,⟨Z2060,(R (R Z5539 u29 29) u87 87),Z2060,Z2060⟩,⟨Z2853,(R Z6747 u64 64),Z2853,Z2853⟩⟩,⟨⟨(R u1 Z195 1),(R Z4064 u22 22),Z7744,(R u1 Z195 1)⟩,⟨Z1409,(R (R Z4933 u79 79) u120 120),Z1409,Z1409⟩,⟨(R u43 Z2249 43),(R Z5709 u29 29),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3089,Z6872,Z3089,Z3089⟩⟩,⟨⟨(R u90 Z505 90),Z4496,(R Z7842 u64 64),(R u90 Z505 90)⟩,⟨(R u80 Z1670 80),Z5044,(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u49 Z2490 49),(R Z5798 u120 120),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3318,Z7087,Z3318,Z3318⟩⟩,⟨⟨Z953,Z4655,Z953,Z953⟩,⟨Z1886,(R (R Z5307 u79 79) u120 120),Z1886,Z1886⟩,⟨(R u20 Z2647 20),Z6402,(R u20 Z2647 20),(R u20 Z2647 20)⟩,⟨Z3613,(R Z7456 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3878,Z7646,(R u1 Z39 1)⟩,⟨(R (R Z1275 u26 26) u29 29),(R (R Z4854 u8 8) u29 29),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨(R Z2096 u120 120),(R Z5561 u87 87),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2949,Z6800,Z2949,Z2949⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),(R Z4208 u79 79),(R Z7765 u64 64),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨(R u90 Z1443 90),(R Z4972 u87 87),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u45 Z2299 45),(R (R Z5728 u29 29) u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3105,(R (R Z6945 u64 64) u70 70),Z3105,Z3105⟩⟩,⟨⟨(R Z590 u16 16),(R Z4534 u29 29),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1755,(R (R Z5223 u79 79) u87 87),Z1755,Z1755⟩,⟨(R u113 Z2515 113),(R Z5853 u120 120),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3380,(R (R Z7144 u64 64) u94 94),Z3380,Z3380⟩⟩,⟨⟨(R u20 Z998 20),Z4724,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1955,(R Z5451 u22 22),Z1955,Z1955⟩,⟨Z2705,Z6478,Z2705,Z2705⟩,⟨Z3671,Z7484,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4003 u8 8),Z7668,(R u1 Z92 1)⟩,⟨(R u90 Z1343 90),(R Z4873 u8 8),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2177,(R (R Z5659 u29 29) u120 120),Z2177,Z2177⟩,⟨Z2984,Z6825,Z2984,Z2984⟩⟩,⟨⟨Z386,(R Z4331 u22 22),(R (R Z7786 u64 64) u94 94),Z386⟩,⟨(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R Z5002 u29 29),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29)⟩,⟨(R u109 Z2325 109),Z5753,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3180 u64 64),(R (R Z6992 u70 70) u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u109 Z664 109),Z4564,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u107 Z1818 107),(R Z5255 u79 79),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2549 113),(R Z5994 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3463,(R (R Z7264 u64 64) u94 94),Z3463,Z3463⟩⟩,⟨⟨(R Z1065 u22 22),(R (R (R Z4770 u8 8) u79 79) u87 87),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1986,(R Z5470 u22 22),Z1986,Z1986⟩,⟨(R Z2760 u22 22),(R Z6578 u94 94),(R Z2760 u22 22),(R Z2760 u22 22)⟩,⟨Z3735,Z7517,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4028 u8 8),(R Z7684 u64 64),(R u20 Z155 20)⟩,⟨Z1382,(R (R Z4894 u8 8) u120 120),Z1382,Z1382⟩,⟨(R u107 Z2228 107),(R Z5683 u120 120),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z6850 u94 94),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨Z459,(R Z4401 u87 87),(R Z7817 u64 64),Z459⟩,⟨Z1625,Z5019,Z1625,Z1625⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5771,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u127 Z3246 127),(R Z7016 u70 70),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u80 (R Z828 u79 79) 80),Z4592,(R u80 (R Z828 u79 79) 80),(R u80 (R Z828 u79 79) 80)⟩,⟨Z1862,(R Z5277 u79 79),Z1862,Z1862⟩,⟨(R u113 Z2603 113),(R (R Z6098 u64 64) u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3524,Z7426,Z3524,Z3524⟩⟩,⟨⟨(R (R Z1145 u70 70) u94 94),(R (R Z4804 u8 8) u22 22),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z2028,(R (R Z5504 u22 22) u120 120),Z2028,Z2028⟩,⟨Z2791,Z6682,Z2791,Z2791⟩,⟨Z3806,Z7552,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3858,Z7607,(R u65 Z24 65)⟩,⟨Z1172,(R Z4840 u8 8),Z1172,Z1172⟩,⟨(R Z2071 u8 8),(R Z5544 u87 87),(R Z2071 u8 8),(R Z2071 u8 8)⟩,⟨(R Z2862 u64 64),Z6783,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u1 Z206 1),Z4081,Z7750,(R u1 Z206 1)⟩,⟨(R u20 Z1418 20),(R (R Z4955 u22 22) u29 29),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u107 Z2269 107),(R (R Z5713 u29 29) u120 120),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3093,(R Z6877 u64 64),Z3093,Z3093⟩⟩,⟨⟨(R u43 Z531 43),Z4507,(R Z7848 u64 64),(R u43 Z531 43)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5049,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2499 49),Z5818,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3323,(R Z7098 u94 94),Z3323,Z3323⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R Z4679 u120 120),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1890,(R (R (R Z5420 u22 22) u29 29) u87 87),Z1890,Z1890⟩,⟨(R Z2675 u120 120),Z6418,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3617,Z7464,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3918 u87 87),Z7650,(R u1 Z43 1)⟩,⟨(R u90 Z1281 90),(R Z4859 u8 8),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R Z2101 u120 120),(R Z5572 u87 87),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z2960,Z6806,Z2960,Z2960⟩⟩,⟨⟨Z317,(R Z4228 u79 79),(R Z7770 u94 94),Z317⟩,⟨(R u90 Z1452 90),(R Z4976 u87 87),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u45 Z2308 45),(R (R Z5734 u29 29) u120 120),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u109 Z3137 109),(R Z6967 u70 70),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u80 Z602 80),(R (R Z4539 u29 29) u120 120),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1770,(R (R Z5227 u79 79) u87 87),Z1770,Z1770⟩,⟨(R u113 Z2521 113),Z5860,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3412,Z7159,Z3412,Z3412⟩⟩,⟨⟨(R u20 Z1002 20),(R Z4739 u8 8),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1963,(R (R Z5456 u22 22) u29 29),Z1963,Z1963⟩,⟨(R u113 Z2714 113),Z6506,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3684,Z7494,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4007 u8 8) u29 29),(R Z7672 u64 64),(R u65 Z116 65)⟩,⟨(R u90 Z1353 90),(R Z4878 u8 8),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2202,Z5664,Z2202,Z2202⟩,⟨Z2989,Z6834,Z2989,Z2989⟩⟩,⟨⟨(R u80 Z396 80),(R Z4357 u22 22),(R Z7791 u94 94),(R u80 Z396 80)⟩,⟨(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R Z5006 u29 29),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29)⟩,⟨(R u45 Z2330 45),(R Z5757 u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3186,(R Z6996 u70 70),Z3186,Z3186⟩⟩,⟨⟨(R Z746 u16 16),Z4569,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1830 107),(R (R Z5260 u29 29) u79 79),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2553 113),Z6022,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3488,Z7400,Z3488,Z3488⟩⟩,⟨⟨Z1078,(R (R Z4775 u8 8) u79 79),Z1078,Z1078⟩,⟨(R Z1993 u70 70),(R Z5481 u22 22),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2777,(R (R Z6598 u64 64) u94 94),Z2777,Z2777⟩,⟨Z3759,Z7526,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z174,(R (R Z4033 u8 8) u120 120),(R Z7701 u94 94),Z174⟩,⟨Z1387,(R (R Z4899 u8 8) u120 120),Z1387,Z1387⟩,⟨(R u107 Z2233 107),Z5690,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3045 107),Z6857,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4412 u87 87),Z7823,(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1647 u64 64),Z5026,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5776,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u127 (R Z3260 u111 111) 127),(R Z7023 u70 70),(R u127 (R Z3260 u111 111) 127),(R u127 (R Z3260 u111 111) 127)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4603,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1870,(R Z5282 u79 79),Z1870,Z1870⟩,⟨(R u113 Z2613 113),Z6298,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3557,Z7431,Z3557,Z3557⟩⟩,⟨⟨Z1150,(R (R Z4808 u8 8) u22 22),Z1150,Z1150⟩,⟨(R Z2043 u111 111),(R Z5524 u87 87),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2810,(R Z6698 u64 64),Z2810,Z2810⟩,⟨Z3816,Z7558,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3862,Z7618,(R u65 Z28 65)⟩,⟨Z1210,(R (R Z4845 u8 8) u120 120),Z1210,Z1210⟩,⟨Z2079,(R Z5548 u87 87),Z2079,Z2079⟩,⟨(R Z2866 u64 64),Z6788,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u65 Z237 65),Z4094,Z7755,(R u65 Z237 65)⟩,⟨(R u20 Z1422 20),(R (R Z4962 u22 22) u120 120),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u107 Z2273 107),(R Z5718 u29 29),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3097,(R Z6889 u70 70),Z3097,Z3097⟩⟩,⟨⟨(R u107 Z554 107),(R Z4515 u29 29),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5211 u22 22) u29 29) u79 79),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2507 113),(R Z5828 u120 120),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3337,Z7113,Z3337,Z3337⟩⟩,⟨⟨(R u20 Z990 20),(R Z4693 u120 120),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u109 Z1918 109),(R (R Z5426 u22 22) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R Z2679 u84 84) u120 120),Z6442,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩,⟨Z3632,Z7474,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3976 u8 8),(R Z7655 u94 94),(R u65 Z64 65)⟩,⟨(R u90 Z1287 90),(R Z4863 u8 8),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5579 u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2971 u26 26),Z6812,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z330,(R (R Z4240 u79 79) u120 120),(R Z7776 u94 94),Z330⟩,⟨Z1506,Z4993,Z1506,Z1506⟩,⟨(R u45 Z2312 45),(R Z5740 u29 29),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u127 (R u109 Z3145 109) 127),(R Z6974 u70 70),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨Z615,(R Z4544 u29 29),Z615,Z615⟩,⟨Z1779,(R (R Z5232 u79 79) u87 87),Z1779,Z1779⟩,⟨(R u49 Z2525 49),(R Z5869 u120 120),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3432,(R Z7166 u64 64),Z3432,Z3432⟩⟩,⟨⟨(R u20 Z1006 20),(R Z4743 u8 8),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1967,(R (R Z5461 u22 22) u29 29),Z1967,Z1967⟩,⟨(R u113 Z2725 113),Z6542,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3708,Z7504,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4015 u8 8),Z7676,(R u65 Z126 65)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z4883 u8 8),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2212 43),(R Z5668 u120 120),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2993,Z6842,Z2993,Z2993⟩⟩,⟨⟨(R Z402 u70 70),(R (R Z4379 u29 29) u87 87),(R (R Z7796 u64 64) u94 94),(R Z402 u70 70)⟩,⟨Z1578,(R Z5010 u29 29),Z1578,Z1578⟩,⟨(R u45 Z2335 45),Z5762,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3206 u94 94),(R (R Z7001 u70 70) u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z750,(R Z4575 u120 120),Z750,Z750⟩,⟨Z1849,(R (R Z5265 u29 29) u79 79),Z1849,Z1849⟩,⟨(R u113 Z2557 113),(R Z6058 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3496,Z7405,Z3496,Z3496⟩⟩,⟨⟨Z1093,(R (R Z4779 u8 8) u79 79),Z1093,Z1093⟩,⟨Z2006,(R Z5485 u22 22),Z2006,Z2006⟩,⟨(R Z2781 u120 120),Z6630,(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3763,(R Z7533 u94 94),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z185,(R Z4039 u8 8),(R Z7734 u94 94),Z185⟩,⟨Z1394,(R Z4925 u79 79),Z1394,Z1394⟩,⟨(R u107 Z2240 107),Z5695,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3073 u64 64),(R Z6862 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z492 78),Z4473,(R Z7831 u64 64),(R u78 Z492 78)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5034,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R Z2456 u64 64),Z5781,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u127 Z3291 127),(R Z7031 u70 70),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4624,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1877,(R Z5290 u79 79),Z1877,Z1877⟩,⟨Z2626,Z6354,Z2626,Z2626⟩,⟨Z3575,Z7440,Z3575,Z3575⟩⟩,⟨⟨Z1155,(R (R Z4814 u8 8) u87 87),Z1155,Z1155⟩,⟨(R Z2048 u111 111),(R Z5529 u87 87),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z6725 u70 70),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩,⟨Z3825,Z7568,Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3830,Z7583,(R u1 Z12 1)⟩,⟨Z1161,(R (R Z4820 u8 8) u87 87),Z1161,Z1161⟩,⟨Z2054,(R (R Z5536 u29 29) u87 87),Z2054,Z2054⟩,⟨Z2847,Z6738,Z2847,Z2847⟩⟩,⟨⟨(R Z192 u84 84),(R Z4054 u79 79),(R (R Z7740 u64 64) u94 94),(R Z192 u84 84)⟩,⟨Z1403,(R Z4930 u79 79),Z1403,Z1403⟩,⟨(R u43 Z2246 43),(R Z5703 u120 120),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3080,Z6869,Z3080,Z3080⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4492,Z7837,(R u90 (R u78 Z502 78) 90)⟩,⟨(R u80 Z1661 80),Z5040,(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u80 Z2480 80),(R Z5792 u120 120),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3302,Z7078,Z3302,Z3302⟩⟩,⟨⟨(R Z932 u84 84),Z4644,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1882,(R (R Z5303 u79 79) u120 120),Z1882,Z1882⟩,⟨(R u20 Z2641 20),Z6378,(R u20 Z2641 20),(R u20 Z2641 20)⟩,⟨Z3602,Z7451,Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z35,Z3874,(R Z7643 u94 94),Z35⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R Z4851 u8 8) u29 29),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2088,(R (R Z5555 u87 87) u120 120),Z2088,Z2088⟩,⟨(R u113 Z2937 113),Z6795,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R (R Z4194 u22 22) u79 79),Z7761,(R (R Z270 u8 8) u22 22)⟩,⟨(R u20 Z1433 20),(R Z4969 u87 87),(R u20 Z1433 20),(R u20 Z1433 20)⟩,⟨(R u107 Z2278 107),(R Z5723 u29 29),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3102,(R (R Z6937 u70 70) u94 94),Z3102,Z3102⟩⟩,⟨⟨(R Z586 u16 16),(R Z4530 u29 29),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1749,(R (R Z5217 u22 22) u79 79),Z1749,Z1749⟩,⟨(R u113 Z2512 113),Z5844,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3375,Z7130,Z3375,Z3375⟩⟩,⟨⟨(R u20 Z995 20),(R Z4710 u120 120),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1939,(R Z5446 u22 22),Z1939,Z1939⟩,⟨(R u49 Z2694 49),Z6466,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3654,Z7480,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3992 u8 8) u22 22),Z7662,Z88⟩,⟨(R u90 Z1337 90),(R Z4869 u8 8),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2172,(R Z5655 u29 29),Z2172,Z2172⟩,⟨(R u90 Z2979 90),Z6822,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R Z4328 u22 22) u29 29),(R Z7782 u94 94),(R (R Z352 u79 79) u87 87)⟩,⟨(R Z1515 u94 94),(R Z4998 u120 120),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2322 109),(R (R Z5747 u29 29) u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3165,(R Z6979 u70 70),Z3165,Z3165⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4557,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u43 Z1789 43),(R Z5252 u79 79),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2530 49),Z5982,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3439,Z7232,Z3439,Z3439⟩⟩,⟨⟨Z1042,(R Z4748 u8 8),Z1042,Z1042⟩,⟨Z1975,(R Z5467 u22 22),Z1975,Z1975⟩,⟨Z2748,Z6562,Z2748,Z2748⟩,⟨Z3722,Z7510,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z141,(R Z4023 u8 8),(R Z7681 u64 64),Z141⟩,⟨Z1365,(R (R Z4890 u8 8) u120 120),Z1365,Z1365⟩,⟨(R u43 Z2224 43),Z5678,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u127 (R u107 Z3031 107) 127),(R Z6847 u64 64),(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4388 u87 87),Z7804,(R u65 Z434 65)⟩,⟨(R u127 Z1605 127),Z5016,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5768,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u127 Z3239 127),(R Z7009 u70 70),(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),Z4581,(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨Z1859,(R (R Z5273 u79 79) u120 120),Z1859,Z1859⟩,⟨(R u49 Z2588 49),(R Z6082 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3519,Z7412,Z3519,Z3519⟩⟩,⟨⟨Z1134,(R (R Z4801 u8 8) u22 22),Z1134,Z1134⟩,⟨Z2022,(R Z5500 u22 22),Z2022,Z2022⟩,⟨(R Z2786 u120 120),Z6658,(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3773,Z7542,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3845,(R Z7602 u94 94),(R u65 Z21 65)⟩,⟨Z1165,(R (R Z4824 u8 8) u87 87),Z1165,Z1165⟩,⟨Z2061,(R (R Z5540 u29 29) u87 87),Z2061,Z2061⟩,⟨Z2856,Z6758,Z2856,Z2856⟩⟩,⟨⟨(R u1 Z199 1),(R Z4065 u87 87),(R Z7747 u64 64),(R u1 Z199 1)⟩,⟨Z1410,(R Z4934 u79 79),Z1410,Z1410⟩,⟨(R u43 Z2250 43),(R Z5710 u29 29),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3090,(R Z6873 u64 64),Z3090,Z3090⟩⟩,⟨⟨Z512,(R Z4500 u120 120),Z7843,Z512⟩,⟨(R u80 Z1671 80),Z5045,(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u49 Z2491 49),Z5802,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3320,Z7089,Z3320,Z3320⟩⟩,⟨⟨Z962,Z4656,Z962,Z962⟩,⟨Z1887,(R (R Z5308 u79 79) u120 120),Z1887,Z1887⟩,⟨(R u20 Z2648 20),Z6406,(R u20 Z2648 20),(R u20 Z2648 20)⟩,⟨Z3614,(R Z7457 u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3879,Z7647,(R u1 Z40 1)⟩,⟨(R (R Z1276 u26 26) u29 29),(R (R (R Z4855 u8 8) u29 29) u120 120),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨(R Z2098 u120 120),(R (R Z5562 u87 87) u120 120),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2952,Z6801,Z2952,Z2952⟩⟩,⟨⟨Z300,(R (R Z4212 u29 29) u79 79),(R Z7767 u64 64),Z300⟩,⟨Z1446,(R Z4973 u87 87),Z1446,Z1446⟩,⟨(R u45 Z2300 45),(R Z5729 u29 29),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 Z3111 45),(R Z6947 u70 70),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4535 u29 29),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1756,(R (R (R Z5224 u29 29) u79 79) u87 87),Z1756,Z1756⟩,⟨(R u113 Z2516 113),Z5854,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3382,Z7154,Z3382,Z3382⟩⟩,⟨⟨(R u20 Z999 20),(R (R Z4734 u8 8) u79 79),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1956,(R Z5452 u22 22),Z1956,Z1956⟩,⟨(R u113 Z2708 113),Z6486,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3672,(R Z7485 u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4004 u8 8),Z7669,(R u1 Z100 1)⟩,⟨(R u90 Z1347 90),(R Z4874 u8 8),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2178,(R Z5660 u29 29),Z2178,Z2178⟩,⟨(R u90 Z2985 90),Z6826,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u80 Z387 80),(R Z4332 u22 22),(R Z7787 u94 94),(R u80 Z387 80)⟩,⟨(R (R (R Z1541 u22 22) u26 26) u29 29),(R Z5003 u29 29),(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R (R Z1541 u22 22) u26 26) u29 29)⟩,⟨(R u109 Z2326 109),Z5754,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3181 u64 64),(R Z6993 u70 70),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z4565,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R u107 Z1819 107),(R Z5256 u79 79),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2550 113),Z6002,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3464,(R Z7289 u64 64),Z3464,Z3464⟩⟩,⟨⟨(R (R Z1067 u22 22) u29 29),(R (R Z4772 u8 8) u79 79),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z1990,(R Z5471 u22 22),Z1990,Z1990⟩,⟨Z2768,(R Z6582 u94 94),Z2768,Z2768⟩,⟨Z3737,(R Z7522 u94 94),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z156,(R Z4030 u8 8),Z7685,Z156⟩,⟨Z1383,(R Z4895 u8 8),Z1383,Z1383⟩,⟨(R u107 Z2229 107),Z5684,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3041 107),(R Z6851 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z463,(R Z4403 u87 87),Z7818,Z463⟩,⟨Z1626,Z5021,Z1626,Z1626⟩,⟨(R u109 Z2363 109),Z5772,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u127 Z3252 127),(R Z7017 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4596,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1863,(R Z5278 u79 79),Z1863,Z1863⟩,⟨(R u113 Z2604 113),Z6118,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3525,Z7427,Z3525,Z3525⟩⟩,⟨⟨(R (R Z1146 u70 70) u94 94),(R (R Z4805 u8 8) u22 22),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2032,(R Z5506 u22 22),Z2032,Z2032⟩,⟨Z2793,(R Z6685 u64 64),Z2793,Z2793⟩,⟨Z3810,Z7553,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3859,(R Z7611 u64 64),(R u65 Z25 65)⟩,⟨Z1201,(R Z4841 u8 8),Z1201,Z1201⟩,⟨(R Z2072 u8 8),(R Z5545 u87 87),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2863,(R Z6784 u94 94),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z231 65),Z4082,Z7751,(R u65 Z231 65)⟩,⟨Z1419,(R Z4956 u22 22),Z1419,Z1419⟩,⟨(R u107 Z2270 107),(R Z5714 u29 29),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3094,Z6878,Z3094,Z3094⟩⟩,⟨⟨(R u107 Z542 107),Z4508,(R Z7850 u64 64),(R u107 Z542 107)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5052 u120 120),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2500 49),Z5823,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3324,(R Z7109 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z4680 u120 120),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u45 Z1892 45),(R (R Z5421 u22 22) u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2676 u84 84) u120 120),Z6422,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,⟨Z3618,(R Z7467 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3973 u8 8),(R Z7651 u64 64),(R u1 Z44 1)⟩,⟨(R u90 Z1283 90),(R Z4860 u8 8),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2102,(R (R Z5573 u87 87) u120 120),Z2102,Z2102⟩,⟨Z2963,Z6808,Z2963,Z2963⟩⟩,⟨⟨Z318,(R Z4232 u79 79),(R Z7771 u94 94),Z318⟩,⟨(R u90 Z1455 90),(R Z4977 u87 87),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u45 Z2309 45),(R Z5735 u29 29),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3139 109),(R Z6969 u70 70),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z605,(R (R Z4540 u29 29) u120 120),Z605,Z605⟩,⟨Z1772,(R (R Z5229 u79 79) u87 87),Z1772,Z1772⟩,⟨Z2522,(R Z5863 u120 120),Z2522,Z2522⟩,⟨Z3415,Z7160,Z3415,Z3415⟩⟩,⟨⟨(R u20 Z1003 20),(R (R Z4740 u8 8) u29 29),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1964,(R (R Z5458 u22 22) u29 29),Z1964,Z1964⟩,⟨(R u113 Z2718 113),Z6514,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3686,Z7496,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4008 u8 8) u29 29),Z7673,(R u65 Z117 65)⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R Z4879 u8 8) u120 120),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2203,Z5665,Z2203,Z2203⟩,⟨(R u90 Z2990 90),(R Z6839 u94 94),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u80 Z397 80),(R Z4359 u22 22),(R Z7792 u94 94),(R u80 Z397 80)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z5007 u29 29),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2331 45),Z5758,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3195,(R Z6997 u70 70),Z3195,Z3195⟩⟩,⟨⟨(R Z747 u16 16),Z4571,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1837,(R (R Z5262 u29 29) u79 79),Z1837,Z1837⟩,⟨(R u113 Z2554 113),(R Z6046 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3491,Z7401,Z3491,Z3491⟩⟩,⟨⟨(R Z1089 u87 87),(R (R Z4776 u8 8) u79 79),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R Z1994 u70 70),(R Z5482 u22 22),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2778,(R (R Z6599 u64 64) u94 94),Z2778,Z2778⟩,⟨Z3760,Z7527,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z176,(R (R Z4035 u8 8) u120 120),(R (R Z7704 u64 64) u94 94),Z176⟩,⟨Z1388,(R Z4901 u8 8),Z1388,Z1388⟩,⟨(R u107 Z2234 107),Z5691,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3052,Z6858,Z3052,Z3052⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4416 u87 87),Z7825,(R (R Z485 u14 14) u26 26)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5030,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5777,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u127 (R Z3261 u111 111) 127),(R (R Z7026 u64 64) u70 70),(R u127 (R Z3261 u111 111) 127),(R u127 (R Z3261 u111 111) 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4608 u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1873,(R Z5286 u79 79),Z1873,Z1873⟩,⟨(R u113 Z2614 113),Z6302,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3559,Z7432,Z3559,Z3559⟩⟩,⟨⟨Z1151,(R (R (R Z4809 u8 8) u22 22) u120 120),Z1151,Z1151⟩,⟨(R Z2044 u111 111),(R Z5526 u87 87),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R Z2813 u63 63),(R Z6710 u64 64),(R Z2813 u63 63),(R Z2813 u63 63)⟩,⟨Z3817,(R Z7560 u64 64),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3863,(R Z7622 u64 64),(R u65 Z29 65)⟩,⟨(R u20 Z1219 20),(R Z4846 u8 8),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2080,(R Z5549 u87 87),Z2080,Z2080⟩,⟨Z2893,Z6789,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z239 65),Z4096,Z7756,(R u65 Z239 65)⟩,⟨Z1423,(R Z4963 u22 22),Z1423,Z1423⟩,⟨(R u107 Z2274 107),(R Z5719 u29 29),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3098,(R Z6891 u70 70),Z3098,Z3098⟩⟩,⟨⟨(R u107 Z558 107),(R Z4516 u29 29),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5212 u22 22) u79 79),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2508 113),Z5829,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3339,Z7114,Z3339,Z3339⟩⟩,⟨⟨(R u20 Z991 20),(R Z4695 u120 120),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u109 Z1924 109),(R (R Z5428 u22 22) u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2680 u84 84) u120 120),Z6450,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩,⟨Z3635,Z7475,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3982 u8 8) u79 79),(R Z7656 u94 94),(R u65 Z65 65)⟩,⟨Z1293,(R (R Z4864 u8 8) u120 120),Z1293,Z1293⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5581 u87 87) u120 120),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2972 u26 26),Z6813,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z333,(R Z4244 u79 79),(R Z7777 u94 94),Z333⟩,⟨Z1507,Z4994,Z1507,Z1507⟩,⟨(R u109 Z2314 109),(R Z5741 u29 29),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u127 (R u109 Z3147 109) 127),(R Z6975 u70 70),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨Z618,(R Z4545 u29 29),Z618,Z618⟩,⟨Z1780,(R (R Z5247 u29 29) u79 79),Z1780,Z1780⟩,⟨(R u49 Z2526 49),Z5915,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3433,Z7167,Z3433,Z3433⟩⟩,⟨⟨(R u20 Z1007 20),(R Z4744 u8 8),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1968,(R (R Z5462 u22 22) u29 29),Z1968,Z1968⟩,⟨(R u113 Z2726 113),Z6546,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3712,Z7505,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4016 u8 8),(R Z7677 u64 64),(R u65 Z127 65)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z4884 u8 8),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u43 Z2213 43),Z5669,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2999,Z6843,Z2999,Z2999⟩⟩,⟨⟨Z406,(R (R Z4380 u29 29) u87 87),Z7797,Z406⟩,⟨Z1580,Z5012,Z1580,Z1580⟩,⟨(R u45 Z2337 45),Z5763,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3207 u94 94),(R (R Z7003 u70 70) u94 94),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),(R Z4576 u120 120),(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨Z1850,(R (R Z5266 u29 29) u79 79),Z1850,Z1850⟩,⟨(R u113 Z2558 113),(R Z6062 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3500,Z7406,Z3500,Z3500⟩⟩,⟨⟨(R Z1094 u87 87),(R (R (R Z4780 u8 8) u79 79) u120 120),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2017,(R Z5489 u22 22),Z2017,Z2017⟩,⟨(R Z2782 u120 120),Z6634,(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3764,(R Z7534 u94 94),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4040 u8 8),(R Z7735 u94 94),(R Z188 u84 84)⟩,⟨Z1395,(R (R Z4926 u29 29) u79 79),Z1395,Z1395⟩,⟨(R (R u107 Z2241 107) u111 111),Z5696,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R Z3074 u64 64),Z6863,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4475,(R Z7832 u64 64),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1656,Z5036,Z1656,Z1656⟩,⟨(R Z2457 u16 16),(R Z5783 u120 120),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u127 Z3293 127),(R (R Z7033 u64 64) u70 70),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z883,Z4632,Z883,Z883⟩,⟨Z1878,(R Z5293 u79 79),Z1878,Z1878⟩,⟨Z2628,Z6358,Z2628,Z2628⟩,⟨Z3577,Z7447,Z3577,Z3577⟩⟩,⟨⟨Z1156,(R (R (R Z4815 u8 8) u29 29) u87 87),Z1156,Z1156⟩,⟨Z2049,(R Z5530 u87 87),Z2049,Z2049⟩,⟨Z2841,(R Z6726 u70 70),Z2841,Z2841⟩,⟨Z3826,(R Z7569 u94 94),Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3831,Z7590,(R u1 Z18 1)⟩,⟨Z1162,(R (R Z4821 u8 8) u87 87),Z1162,Z1162⟩,⟨Z2055,(R (R Z5537 u29 29) u87 87),Z2055,Z2055⟩,⟨Z2850,Z6742,Z2850,Z2850⟩⟩,⟨⟨(R Z193 u84 84),(R Z4056 u79 79),Z7741,(R Z193 u84 84)⟩,⟨Z1407,(R Z4931 u79 79),Z1407,Z1407⟩,⟨(R u43 Z2247 43),Z5705,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3083,Z6870,Z3083,Z3083⟩⟩,⟨⟨(R u78 Z503 78),Z4493,(R Z7839 u64 64),(R u78 Z503 78)⟩,⟨(R u80 Z1668 80),Z5042,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u80 Z2481 80),Z5793,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R Z3316 u120 120),Z7083,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z936,Z4652,Z936,Z936⟩,⟨Z1884,(R Z5304 u79 79),Z1884,Z1884⟩,⟨Z2645,Z6386,Z2645,Z2645⟩,⟨Z3603,(R Z7452 u64 64),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,Z7644,(R u1 Z36 1)⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R Z4852 u8 8) u29 29),(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨Z2090,(R Z5559 u87 87),Z2090,Z2090⟩,⟨Z2942,Z6796,Z2942,Z2942⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),(R (R Z4200 u79 79) u87 87),(R Z7762 u64 64),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨(R u90 Z1440 90),(R Z4970 u87 87),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2294,(R Z5726 u29 29),Z2294,Z2294⟩,⟨Z3103,(R Z6940 u70 70),Z3103,Z3103⟩⟩,⟨⟨(R Z587 u16 16),(R Z4532 u29 29),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1753,(R (R (R Z5218 u22 22) u79 79) u120 120),Z1753,Z1753⟩,⟨(R u113 Z2513 113),Z5845,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3376,(R Z7141 u94 94),Z3376,Z3376⟩⟩,⟨⟨(R u20 Z996 20),(R Z4712 u120 120),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1943,(R Z5448 u22 22),Z1943,Z1943⟩,⟨(R u49 Z2699 49),Z6470,(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3656,(R Z7482 u64 64),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3995 u8 8) u87 87),Z7663,(R u1 Z89 1)⟩,⟨(R u90 Z1341 90),(R Z4871 u8 8),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2175,(R Z5657 u29 29),Z2175,Z2175⟩,⟨(R u90 Z2982 90),Z6823,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u80 Z384 80),(R Z4329 u22 22),(R Z7783 u94 94),(R u80 Z384 80)⟩,⟨(R Z1516 u94 94),Z4999,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2323 109),(R (R Z5748 u29 29) u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3176,(R Z6980 u70 70),Z3176,Z3176⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4559,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u43 Z1793 43),(R Z5253 u79 79),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2531 49),Z5986,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3460,(R Z7256 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R (R Z1063 u22 22) u29 29),(R Z4749 u8 8),(R (R Z1063 u22 22) u29 29),(R (R Z1063 u22 22) u29 29)⟩,⟨Z1981,(R Z5468 u22 22),Z1981,Z1981⟩,⟨(R Z2757 u22 22),(R Z6566 u64 64),(R Z2757 u22 22),(R Z2757 u22 22)⟩,⟨Z3724,(R Z7511 u64 64),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),(R Z4024 u8 8),Z7682,(R u20 Z149 20)⟩,⟨Z1371,(R Z4891 u8 8),Z1371,Z1371⟩,⟨(R u43 Z2225 43),Z5681,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3033 107),(R Z6848 u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4392 u87 87),Z7809,(R u65 Z440 65)⟩,⟨(R u127 Z1611 127),(R Z5017 u120 120),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u109 Z2360 109),Z5769,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u127 Z3241 127),(R Z7010 u70 70),(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4583,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1860,(R Z5274 u79 79),Z1860,Z1860⟩,⟨(R u49 Z2591 49),(R Z6086 u70 70),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3521,Z7424,Z3521,Z3521⟩⟩,⟨⟨(R (R Z1142 u70 70) u94 94),(R (R (R Z4802 u8 8) u22 22) u29 29),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z2025,(R Z5501 u22 22),Z2025,Z2025⟩,⟨Z2787,Z6666,Z2787,Z2787⟩,⟨Z3774,Z7547,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3847,(R (R Z7604 u64 64) u94 94),(R u65 Z22 65)⟩,⟨Z1166,(R (R Z4838 u8 8) u29 29),Z1166,Z1166⟩,⟨Z2063,(R Z5542 u87 87),Z2063,Z2063⟩,⟨Z2859,Z6779,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z200 1),(R Z4068 u87 87),Z7748,(R u1 Z200 1)⟩,⟨Z1411,(R Z4935 u79 79),Z1411,Z1411⟩,⟨(R u43 Z2251 43),(R Z5711 u29 29),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3091,Z6874,Z3091,Z3091⟩⟩,⟨⟨(R u43 Z519 43),Z4504,(R Z7845 u64 64),(R u43 Z519 43)⟩,⟨(R Z1673 u94 94),(R Z5047 u120 120),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u49 Z2492 49),Z5808,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3321,Z7091,Z3321,Z3321⟩⟩,⟨⟨Z982,Z4664,Z982,Z982⟩,⟨Z1888,(R Z5310 u79 79),Z1888,Z1888⟩,⟨Z2662,Z6410,Z2662,Z2662⟩,⟨Z3615,(R (R Z7460 u64 64) u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,Z7648,(R u1 Z41 1)⟩,⟨(R Z1278 u26 26),(R (R Z4856 u8 8) u29 29),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R Z2099 u120 120),(R Z5567 u87 87),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z2957,Z6803,Z2957,Z2957⟩⟩,⟨⟨Z314,(R Z4220 u79 79),(R Z7768 u64 64),Z314⟩,⟨Z1449,(R Z4974 u87 87),Z1449,Z1449⟩,⟨(R u45 Z2301 45),(R Z5730 u29 29),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 Z3113 45),(R Z6959 u70 70),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z593,(R Z4536 u29 29),Z593,Z593⟩,⟨Z1768,(R (R Z5225 u79 79) u87 87),Z1768,Z1768⟩,⟨(R u113 Z2517 113),Z5855,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3384,(R Z7157 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u20 Z1000 20),(R (R Z4736 u8 8) u22 22),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1959,(R (R Z5454 u22 22) u29 29),Z1959,Z1959⟩,⟨(R u113 Z2712 113),(R Z6490 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3675,(R Z7488 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4005 u8 8) u29 29),Z7670,(R u1 Z101 1)⟩,⟨(R u90 Z1348 90),(R Z4876 u8 8),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2195,(R Z5661 u29 29),Z2195,Z2195⟩,⟨(R u90 Z2987 90),(R Z6828 u64 64),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u80 Z388 80),(R Z4338 u22 22),(R Z7788 u94 94),(R u80 Z388 80)⟩,⟨(R (R (R Z1542 u14 14) u26 26) u29 29),(R Z5004 u29 29),(R (R (R Z1542 u14 14) u26 26) u29 29),(R (R (R Z1542 u14 14) u26 26) u29 29)⟩,⟨(R u109 Z2327 109),Z5755,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3182 u64 64),(R Z6994 u70 70),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4566,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u107 Z1827 107),(R (R Z5258 u29 29) u79 79),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2551 113),Z6006,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3465,Z7398,Z3465,Z3465⟩⟩,⟨⟨Z1076,(R (R (R Z4773 u8 8) u29 29) u79 79),Z1076,Z1076⟩,⟨(R Z1991 u70 70),(R Z5476 u22 22),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2769,(R Z6586 u94 94),Z2769,Z2769⟩,⟨Z3756,Z7524,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4031 u8 8),(R Z7686 u64 64),(R u20 Z161 20)⟩,⟨Z1384,(R Z4896 u8 8),Z1384,Z1384⟩,⟨(R u107 Z2230 107),Z5685,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z6852 u94 94),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨Z474,(R Z4404 u87 87),Z7819,Z474⟩,⟨Z1627,Z5022,Z1627,Z1627⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5774,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u127 Z3255 127),(R (R Z7021 u64 64) u70 70),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4600,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1866,(R Z5280 u79 79),Z1866,Z1866⟩,⟨(R u113 Z2605 113),(R Z6166 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3543,Z7428,Z3543,Z3543⟩⟩,⟨⟨(R (R Z1147 u70 70) u94 94),(R (R Z4806 u8 8) u22 22),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z2035,(R (R Z5521 u29 29) u87 87),Z2035,Z2035⟩,⟨Z2797,(R Z6686 u64 64),Z2797,Z2797⟩,⟨Z3813,(R Z7556 u64 64),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3860,Z7612,(R u65 Z26 65)⟩,⟨(R u20 Z1206 20),(R Z4843 u8 8),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2076,(R Z5546 u87 87),Z2076,Z2076⟩,⟨(R Z2864 u64 64),Z6785,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z4083,(R Z7753 u64 64),(R u65 Z232 65)⟩,⟨Z1420,(R Z4960 u22 22),Z1420,Z1420⟩,⟨(R u107 Z2271 107),(R Z5715 u29 29),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3095,(R Z6880 u64 64),Z3095,Z3095⟩⟩,⟨⟨(R u107 Z547 107),(R Z4513 u29 29),(R Z7851 u64 64),(R u107 Z547 107)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R (R Z5208 u22 22) u79 79) u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2505 49),(R Z5824 u120 120),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3325,Z7111,Z3325,Z3325⟩⟩,⟨⟨(R Z986 u84 84),Z4684,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u45 Z1898 45),(R (R Z5423 u22 22) u87 87),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6430,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z3619,Z7470,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3974 u8 8),(R Z7653 u94 94),(R u1 Z45 1)⟩,⟨(R u90 Z1284 90),(R Z4861 u8 8),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5577 u87 87) u120 120),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2968 u26 26),Z6810,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z320,(R Z4234 u79 79),(R Z7772 u94 94),Z320⟩,⟨(R Z1464 u84 84),(R Z4991 u29 29),(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u45 Z2310 45),(R Z5738 u29 29),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3141 109),(R Z6972 u70 70),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u80 Z608 80),(R Z4542 u29 29),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1775,(R (R Z5230 u79 79) u87 87),Z1775,Z1775⟩,⟨(R u49 Z2523 49),(R Z5864 u120 120),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3417,(R Z7162 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u20 Z1004 20),(R Z4741 u8 8),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1965,(R (R Z5459 u22 22) u29 29),Z1965,Z1965⟩,⟨(R u113 Z2719 113),Z6518,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3688,Z7502,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4011 u8 8),Z7674,(R u65 Z118 65)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z4880 u8 8),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2204,Z5666,Z2204,Z2204⟩,⟨(R u90 Z2991 90),Z6840,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z398,(R Z4376 u87 87),(R (R Z7793 u64 64) u94 94),Z398⟩,⟨Z1572,(R (R Z5008 u29 29) u120 120),Z1572,Z1572⟩,⟨(R u45 Z2332 45),Z5759,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3198,(R Z6998 u70 70),Z3198,Z3198⟩⟩,⟨⟨(R Z748 u16 16),Z4572,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1841,(R (R Z5263 u29 29) u79 79),Z1841,Z1841⟩,⟨(R u113 Z2555 113),(R Z6050 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3493,(R Z7402 u94 94),Z3493,Z3493⟩⟩,⟨⟨(R Z1090 u87 87),(R (R Z4777 u8 8) u79 79),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R Z1995 u70 70),(R Z5483 u22 22),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2779,Z6606,Z2779,Z2779⟩,⟨Z3761,Z7528,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z180,(R (R Z4036 u8 8) u120 120),Z7707,Z180⟩,⟨Z1391,(R (R Z4922 u22 22) u79 79),Z1391,Z1391⟩,⟨(R u107 Z2238 107),Z5693,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3056,Z6859,Z3056,Z3056⟩⟩,⟨⟨(R u90 Z488 90),(R Z4470 u29 29),(R Z7826 u64 64),(R u90 Z488 90)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5031,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5779 u120 120),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u127 (R Z3262 u111 111) 127),(R Z7027 u70 70),(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4612,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1875,(R Z5287 u79 79),Z1875,Z1875⟩,⟨(R u113 Z2616 113),Z6326,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3560,(R Z7433 u64 64),Z3560,Z3560⟩⟩,⟨⟨Z1152,(R (R Z4810 u8 8) u22 22),Z1152,Z1152⟩,⟨(R Z2046 u111 111),(R Z5527 u87 87),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u127 Z2827 127),(R Z6719 u70 70),(R u127 Z2827 127),(R u127 Z2827 127)⟩,⟨Z3818,Z7561,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3864,(R Z7626 u64 64),(R u65 Z30 65)⟩,⟨Z1241,(R Z4847 u8 8),Z1241,Z1241⟩,⟨Z2082,(R Z5551 u87 87),Z2082,Z2082⟩,⟨(R u49 Z2902 49),Z6790,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z244 u70 70),Z4101,Z7757,(R Z244 u70 70)⟩,⟨(R u20 Z1430 20),(R Z4964 u22 22),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u107 Z2275 107),(R Z5720 u29 29),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3099,(R Z6905 u70 70),Z3099,Z3099⟩⟩,⟨⟨(R Z559 u79 79),(R Z4520 u29 29),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1731,(R (R Z5213 u22 22) u79 79),Z1731,Z1731⟩,⟨(R u113 Z2509 113),Z5830,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3353,Z7116,Z3353,Z3353⟩⟩,⟨⟨(R u20 Z992 20),(R Z4696 u120 120),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u109 Z1925 109),(R (R Z5429 u22 22) u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2681,Z6454,Z2681,Z2681⟩,⟨Z3637,Z7476,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3983 u8 8) u79 79),(R Z7657 u94 94),(R u65 Z69 65)⟩,⟨Z1306,(R Z4865 u8 8),Z1306,Z1306⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5582 u87 87) u120 120),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2973,Z6819,Z2973,Z2973⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R Z4248 u79 79),(R Z7778 u94 94),(R (R Z347 u79 79) u87 87)⟩,⟨Z1509,Z4995,Z1509,Z1509⟩,⟨(R u109 Z2315 109),(R (R Z5743 u29 29) u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3150 109),(R Z6976 u70 70),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4547 u29 29),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1781,(R Z5248 u79 79),Z1781,Z1781⟩,⟨(R u49 Z2527 49),(R Z5954 u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3434,Z7190,Z3434,Z3434⟩⟩,⟨⟨(R u20 Z1008 20),(R Z4745 u8 8),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1969,(R Z5464 u22 22),Z1969,Z1969⟩,⟨Z2731,Z6550,Z2731,Z2731⟩,⟨Z3713,Z7506,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4018 u8 8),Z7678,(R u65 Z128 65)⟩,⟨Z1360,(R (R Z4885 u8 8) u120 120),Z1360,Z1360⟩,⟨(R u43 Z2214 43),Z5670,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3009 43),Z6844,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4381 u87 87),Z7798,(R u1 Z414 1)⟩,⟨Z1589,Z5013,Z1589,Z1589⟩,⟨(R u109 Z2356 109),(R Z5764 u120 120),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3208 u94 94),(R (R Z7005 u70 70) u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z4577,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1853,(R Z5268 u79 79),Z1853,Z1853⟩,⟨Z2575,(R (R Z6066 u70 70) u94 94),Z2575,Z2575⟩,⟨Z3512,Z7407,Z3512,Z3512⟩⟩,⟨⟨Z1122,(R (R Z4781 u8 8) u79 79),Z1122,Z1122⟩,⟨Z2018,(R Z5494 u22 22),Z2018,Z2018⟩,⟨(R Z2783 u120 120),Z6638,(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3765,(R Z7535 u94 94),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z189,(R Z4042 u8 8),(R Z7736 u94 94),Z189⟩,⟨Z1397,(R Z4927 u79 79),Z1397,Z1397⟩,⟨(R u43 Z2243 43),(R Z5698 u120 120),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3075 u64 64),Z6864,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z498 78),Z4476,Z7833,(R u78 Z498 78)⟩,⟨(R u80 Z1657 80),Z5037,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5784 u120 120),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u127 Z3294 127),(R (R Z7035 u64 64) u70 70),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z4635 u120 120),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1879,(R Z5298 u79 79),Z1879,Z1879⟩,⟨Z2633,Z6362,Z2633,Z2633⟩,⟨Z3578,Z7448,Z3578,Z3578⟩⟩,⟨⟨Z1158,(R (R Z4816 u8 8) u87 87),Z1158,Z1158⟩,⟨Z2050,(R (R Z5532 u29 29) u87 87),Z2050,Z2050⟩,⟨Z2843,(R Z6727 u70 70),Z2843,Z2843⟩,⟨Z3827,Z7571,Z3827,Z3827⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33952 ok33952)
