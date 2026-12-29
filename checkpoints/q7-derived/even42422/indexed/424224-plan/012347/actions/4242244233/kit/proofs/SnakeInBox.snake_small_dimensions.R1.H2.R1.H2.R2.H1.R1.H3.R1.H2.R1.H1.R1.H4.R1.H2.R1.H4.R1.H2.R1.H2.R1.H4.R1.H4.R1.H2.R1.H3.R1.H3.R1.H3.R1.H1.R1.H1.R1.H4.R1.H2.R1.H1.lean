import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s30149 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 204075) (lf 3589) (lf 3589)) (node (lf 10767881) (lf 42791008) (lf 10767881) (lf 10767881)) (node (lf 5911824443228325896) (lf 16515254509608) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 119401) (lf 15352410447934) (lf 119401) (lf 119401))) (node (node (lf 22722978441) (lf 204131) (lf 22722978441) (lf 22722978441)) (node (lf 12342799) (lf 8458287431325712) (lf 12342799) (lf 12342799)) (node (lf 10892384841) (lf 17341768319030) (lf 10892384841) (lf 10892384841)) (node (lf 34019318445) (lf 11704333781004) (lf 34019318445) (lf 34019318445))) (node (node (lf 28089589385) (lf 12528862129176) (lf 28089589385) (lf 28089589385)) (node (lf 16654588003474) (lf 7471614250740760) (lf 16654588003474) (lf 16654588003474)) (node (lf 114393) (lf 17344721109068) (lf 114393) (lf 114393)) (node (lf 125557) (lf 11704338502692) (lf 125557) (lf 125557))) (node (node (lf 15281266961550) (lf 23396663342) (lf 15281266961550) (lf 15281266961550)) (node (lf 8470158879) (lf 11978420542494) (lf 8470158879) (lf 8470158879)) (node (lf 49759) (lf 34418269198) (lf 49759) (lf 49759)) (node (lf 17626207213788) (lf 8390126299830352) (lf 17626207213788) (lf 17626207213788)))) (node (node (node (lf 75403) (lf 220471) (lf 75403) (lf 75403)) (node (lf 61166217) (lf 6765864145661968) (lf 61166217) (lf 61166217)) (node (lf 28088907) (lf 13217250181164) (lf 28088907) (lf 28088907)) (node (lf 32407669417) (lf 34422242926) (lf 32407669417) (lf 32407669417))) (node (node (lf 53302923) (lf 199029) (lf 53302923) (lf 53302923)) (node (lf 25681548967) (lf 7258858749180952) (lf 25681548967) (lf 25681548967)) (node (lf 15192072777) (lf 33855422522) (lf 15192072777) (lf 15192072777)) (node (lf 34288819947) (lf 16240641856524) (lf 34288819947) (lf 34288819947))) (node (node (lf 55913107) (lf 20426294808) (lf 55913107) (lf 55913107)) (node (lf 50163367) (lf 7050088977301528) (lf 50163367) (lf 50163367)) (node (lf 23374409) (lf 17488603052128) (lf 23374409) (lf 23374409)) (node (lf 33354359) (lf 15965226039334) (lf 33354359) (lf 33354359))) (node (node (lf 25440785) (lf 42778682) (lf 25440785) (lf 25440785)) (node (lf 17480567057582) (lf 13215371132958) (lf 17480567057582) (lf 17480567057582)) (node (lf 124645) (lf 29973575716) (lf 124645) (lf 124645)) (lf 34290392767))) (node (node (node (lf 51712645) (lf 218441) (lf 51712645) (lf 51712645)) (node (lf 16103487915146) (lf 8877338803584016) (lf 16103487915146) (lf 16103487915146)) (node (lf 5984585725245949964) (lf 17478134035502) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 62248651) (lf 8174062599686152) (lf 62248651) (lf 62248651))) (node (node (lf 27821153931) (lf 221565) (lf 27821153931) (lf 27821153931)) (node (lf 17063469) (lf 11565298372632) (lf 17063469) (lf 17063469)) (node (lf 16520780028104) (lf 8950875086690368) (lf 16520780028104) (lf 16520780028104)) (node (lf 8953355324476590) (lf 16248963387404) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 41758355) (lf 14044987168798) (lf 41758355) (lf 41758355)) (node (lf 8202774059) (lf 8458288505067544) (lf 8202774059) (lf 8202774059)) (node (lf 63059) (lf 34415120392) (lf 63059) (lf 63059)) (node (lf 128635) (lf 8175853869497386) (lf 128635) (lf 128635))) (node (node (lf 10280714512909316) (lf 25795003968) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 100933) (lf 11842323765288) (lf 100933) (lf 100933)) (node (lf 27576869) (lf 28364535850) (lf 27576869) (lf 27576869)) (lf 203659))) (node (node (node (lf 70153) (lf 214359) (lf 70153) (lf 70153)) (node (lf 16013837) (lf 17474107503632) (lf 16013837) (lf 16013837)) (node (lf 10892383759) (lf 17341768299574) (lf 10892383759) (lf 10892383759)) (node (lf 6561611630827837484) (lf 8317823746088968) (lf 6561611630827837484) (lf 6561611630827837484))) (node (node (lf 74257) (lf 13426105548816) (lf 74257) (lf 74257)) (node (lf 29643281) (lf 8878301950007320) (lf 29643281) (lf 29643281)) (node (lf 7755433910044820) (lf 8882980243169344) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 34557255405) (lf 17620140597262) (lf 34557255405) (lf 34557255405))) (node (node (lf 41760395) (lf 26216558632) (lf 41760395) (lf 41760395)) (node (lf 8740697655) (lf 16513107025944) (lf 8740697655) (lf 8740697655)) (node (lf 128667) (lf 31197024268) (lf 128667) (lf 128667)) (node (lf 13378667733375036) (lf 34411153468) (lf 13378667733375036) (lf 13378667733375036))) (node (node (lf 5299825683971458054) (lf 26894725192) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 101959) (lf 7472303592996904) (lf 101959) (lf 101959)) (node (lf 60132005) (lf 29980392508) (lf 60132005) (lf 60132005)) (lf 210207)))) (node (node (node (node (lf 9735) (lf 201009) (lf 9735) (lf 9735)) (node (lf 27546149) (lf 34142485600) (lf 27546149) (lf 27546149)) (node (lf 28104297097) (lf 6767379732257836) (lf 28104297097) (lf 28104297097)) (node (lf 16270021221) (lf 16797532743742) (lf 16270021221) (lf 16270021221))) (node (node (lf 5921439234722948) (lf 207209) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 29122087) (lf 19358859280) (lf 29122087) (lf 29122087)) (node (lf 13040393801) (lf 14044563013690) (lf 13040393801) (lf 13040393801)) (node (lf 8882986311850156) (lf 16239836547084) (lf 8882986311850156) (lf 8882986311850156))) (node (node (lf 54600334) (lf 26212332568) (lf 54600334) (lf 54600334)) (node (lf 84629) (lf 8878989144779800) (lf 84629) (lf 84629)) (node (lf 108231) (lf 17344989544526) (lf 108231) (lf 108231)) (node (lf 16808995413) (lf 13078728570916) (lf 16808995413) (lf 16808995413))) (node (node (lf 33311) (lf 26220196918) (lf 33311) (lf 33311)) (node (lf 5730834862954798110) (lf 6767927609027614) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 114383) (lf 28358768660) (lf 114383) (lf 114383)) (node (lf 13449173917023294) (lf 17624190737512) (lf 13449173917023294) (lf 13449173917023294)))) (node (node (node (lf 6836920372497540) (lf 220475) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 7930664459) (lf 7469551592681488) (lf 7930664459) (lf 7930664459)) (node (lf 61709003) (lf 8950047768608812) (lf 61709003) (lf 61709003)) (node (lf 16524007557288) (lf 18269345800) (lf 16524007557288) (lf 16524007557288))) (node (node (lf 20208141) (lf 213369) (lf 20208141) (lf 20208141)) (node (lf 32128196267) (lf 10878109891608) (lf 32128196267) (lf 32128196267)) (node (lf 6056785156821782544) (lf 7261750335934528) (lf 6056785156821782544) (lf 6056785156821782544)) (node (lf 32409243343) (lf 25517651980) (lf 32409243343) (lf 32409243343))) (node (node (lf 55913093) (lf 21917397016) (lf 55913093) (lf 55913093)) (node (lf 93865) (lf 13214565826584) (lf 93865) (lf 93865)) (node (lf 31769177) (lf 29966211080) (lf 31769177) (lf 31769177)) (node (lf 64874167) (lf 17617730960422) (lf 64874167) (lf 64874167))) (node (node (lf 20003) (lf 33874049082) (lf 20003) (lf 20003)) (node (lf 17480430476446) (lf 8950045889560606) (lf 17480430476446) (lf 17480430476446)) (node (lf 124647) (lf 16385209064484) (lf 124647) (lf 124647)) (lf 9024755801373886))) (node (node (node (lf 13491068014725) (lf 210255) (lf 13491068014725) (lf 13491068014725)) (node (lf 16013867) (lf 8455813530144784) (lf 16013867) (lf 16013867)) (node (lf 29717011141) (lf 13217524908078) (lf 29717011141) (lf 29717011141)) (node (lf 61707947) (lf 11700580406280) (lf 61707947) (lf 61707947))) (node (node (lf 23529857679) (lf 215423) (lf 23529857679) (lf 23529857679)) (node (lf 12341777) (lf 8948395816800280) (lf 12341777) (lf 12341777)) (node (lf 43603) (lf 14182013508672) (lf 43603) (lf 43603)) (node (lf 8953285932850350) (lf 34422184972) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 78361) (lf 26213937182) (lf 78361) (lf 78361)) (node (lf 5660817894048289818) (lf 8458425944022040) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 113363) (lf 28362950668) (lf 113363) (lf 113363)) (node (lf 33355323) (lf 13080607619122) (lf 33355323) (lf 33355323))) (node (node (lf 44386949) (lf 25801293859) (lf 44386949) (lf 44386949)) (node (lf 5840189336398889988) (lf 11979762719784) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 30722629) (lf 14526160865322) (lf 30722629) (lf 30722629)) (lf 198921))) (node (node (node (lf 4757210232804084740) (lf 215387) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 14641547789) (lf 7472300371771408) (lf 14641547789) (lf 14641547789)) (node (lf 6020121941324106766) (lf 7472305472045110) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 34019333837) (lf 17624970881032) (lf 34019333837) (lf 34019333837))) (node (node (lf 4464137) (lf 19352552976) (lf 4464137) (lf 4464137)) (node (lf 10703751881969680) (lf 6767377047903256) (lf 10703751881969680) (lf 10703751881969680)) (node (lf 45651) (lf 7262026287585352) (lf 45651) (lf 45651)) (node (lf 34557255377) (lf 6696458010512404) (lf 34557255377) (lf 34557255377))) (node (node (lf 31253) (lf 13426112888876) (lf 31253) (lf 31253)) (node (lf 8740695599) (lf 17475181277208) (lf 8740695599) (lf 8740695599)) (node (lf 32817757) (lf 32804497420) (lf 32817757) (lf 32817757)) (node (lf 34560407285) (lf 34420609084) (lf 34560407285) (lf 34560407285))) (node (node (lf 24607805063) (lf 27431583820) (lf 24607805063) (lf 24607805063)) (node (lf 54366919) (lf 8879678487035944) (lf 54366919) (lf 54366919)) (node (lf 27577895) (lf 27939086396) (lf 27577895) (lf 27577895)) (lf 199973)))) (node (node (node (node (lf 71301) (lf 197939) (lf 71301) (lf 71301)) (node (lf 22726658697) (lf 33874049144) (lf 22726658697) (lf 22726658697)) (node (lf 8177645701663940) (lf 13217241789484) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 15194165801) (lf 16795923703876) (lf 15194165801) (lf 15194165801))) (node (node (lf 7048439728771718) (lf 200045) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 8468059687) (lf 5921852599843864) (lf 8468059687) (lf 8468059687)) (node (lf 13040393745) (lf 16518473613370) (lf 13040393745) (lf 13040393745)) (node (lf 17075330639) (lf 15965226028044) (lf 17075330639) (lf 17075330639))) (node (node (lf 13380115) (lf 13426107645976) (lf 13380115) (lf 13380115)) (node (lf 32795871380) (lf 14039194301464) (lf 32795871380) (lf 32795871380)) (node (lf 126687) (lf 17345794850900) (lf 126687) (lf 126687)) (node (lf 66448115) (lf 8177090014781476) (lf 66448115) (lf 66448115))) (node (node (lf 25443865) (lf 14594749278262) (lf 25443865) (lf 25443865)) (node (lf 25954180767) (lf 13215362741278) (lf 25954180767) (lf 25954180767)) (node (lf 52837) (lf 16246155302932) (lf 52837) (lf 52837)) (lf 34560931575))) (node (node (node (lf 18092549) (lf 222127) (lf 18092549) (lf 18092549)) (node (lf 5370334616419582986) (lf 8876926486720528) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 8247326714725514) (lf 17340426141740) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 16524007018664) (lf 34395396104) (lf 16524007018664) (lf 16524007018664))) (node (node (lf 10615528971) (lf 219513) (lf 10615528971) (lf 10615528971)) (node (lf 32123997839) (lf 6133646028722200) (lf 32123997839) (lf 32123997839)) (node (lf 28105874065) (lf 13769696645184) (lf 28105874065) (lf 28105874065)) (node (lf 32409231023) (lf 31703726092) (lf 32409231023) (lf 32409231023))) (node (node (lf 14430743) (lf 17480959458328) (lf 14430743) (lf 14430743)) (node (lf 48059033) (lf 8950045084254232) (lf 48059033) (lf 48059033)) (node (lf 31765017) (lf 15346759126024) (lf 31765017) (lf 31765017)) (node (lf 17487962426550) (lf 13079533877290) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 85667) (lf 14044585826368) (lf 85667) (lf 85667)) (node (lf 33341) (lf 14177443814430) (lf 33341) (lf 33341)) (node (lf 120515) (lf 15347303863334) (lf 120515) (lf 120515)) (lf 34560926401))) (node (node (node (lf 18632199) (lf 221519) (lf 18632199) (lf 18632199)) (node (lf 6051088909) (lf 11839102539792) (lf 6051088909) (lf 6051088909)) (node (lf 8318658068976836) (lf 14179591298094) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 16805844557) (lf 13487288907784) (lf 16805844557) (lf 16805844557))) (node (node (lf 27824823947) (lf 11221713563664) (lf 27824823947) (lf 27824823947)) (node (lf 29646353) (lf 6767239608948760) (lf 29646353) (lf 29646353)) (node (lf 108179) (lf 14594330372160) (lf 108179) (lf 108179)) (node (lf 29679209) (lf 6696457205206030) (lf 29679209) (lf 29679209))) (node (node (lf 40184457) (lf 13216730873896) (lf 40184457) (lf 40184457)) (node (lf 16021037) (lf 8458838260885528) (lf 16021037) (lf 16021037)) (node (lf 114379) (lf 28364526604) (lf 114379) (lf 114379)) (node (lf 66451187) (lf 13494536666172) (lf 66451187) (lf 66451187))) (node (node (lf 8033879178167428) (lf 17343120734272) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 30791799493) (lf 6767928951204904) (lf 30791799493) (lf 30791799493)) (node (lf 64344805) (lf 16383600024618) (lf 64344805) (lf 64344805)) (lf 199949))) (node (node (node (lf 20573393543) (lf 211297) (lf 20573393543) (lf 20573393543)) (node (lf 31720821924) (lf 8879675265810448) (lf 31720821924) (lf 31720821924)) (node (lf 32132931275) (lf 8879680366084150) (lf 32132931275) (lf 32132931275)) (node (lf 32408718029) (lf 34396969996) (lf 32408718029) (lf 32408718029))) (node (node (lf 4463113) (lf 11222520970264) (lf 4463113) (lf 4463113)) (node (lf 91699) (lf 8456226920750104) (lf 91699) (lf 91699)) (node (lf 42567) (lf 14595397822536) (lf 42567) (lf 42567)) (node (lf 34557252305) (lf 16237689075732) (lf 34557252305) (lf 34557252305))) (node (node (lf 81439) (lf 26217607212) (lf 81439) (lf 81439)) (node (lf 17062723119) (lf 11566103679006) (lf 17062723119) (lf 17062723119)) (node (lf 47701) (lf 15346760698894) (lf 47701) (lf 47701)) (node (lf 34560404189) (lf 34423760956) (lf 34560404189) (lf 34560404189))) (node (node (lf 8104935923207842) (lf 27700019278) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 54365831) (lf 8458290652551208) (lf 54365831) (lf 54365831)) (node (lf 64869095) (lf 31733897276) (lf 64869095) (lf 64869095)) (lf 197927)))) (node (node (node (node (lf 71303) (lf 210231) (lf 71303) (lf 71303)) (node (lf 31317118601) (lf 6062176698642448) (lf 31317118601) (lf 31317118601)) (node (lf 8177645701663880) (lf 7050091661656108) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 6489413298764681256) (lf 16386939738207) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 11279883) (lf 205711) (lf 11279883) (lf 11279883)) (node (lf 14914706987) (lf 10878093638680) (lf 14914706987) (lf 14914706987)) (node (lf 10891858449) (lf 27674057786) (lf 10891858449) (lf 10891858449)) (node (lf 14926257711) (lf 22832763916) (lf 14926257711) (lf 14926257711))) (node (node (lf 22295061) (lf 14590446446616) (lf 22295061) (lf 22295061)) (node (lf 10915272581735462) (lf 16513104901144) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 126615) (lf 17349552955488) (lf 126615) (lf 126615)) (node (lf 66448085) (lf 6697285060158502) (lf 66448085) (lf 66448085))) (node (node (lf 49689) (lf 25812566074) (lf 49689) (lf 49689)) (node (lf 34275684015) (lf 7050089782607902) (lf 34275684015) (lf 34275684015)) (node (lf 58987) (lf 15346766466084) (lf 58987) (lf 58987)) (lf 34560929471))) (node (node (node (lf 18098693) (lf 211273) (lf 18098693) (lf 18098693)) (node (lf 31587130027) (lf 6766276462525456) (lf 31587130027) (lf 31587130027)) (node (lf 14651005509) (lf 12530323844142) (lf 14651005509) (lf 14651005509)) (node (lf 28087851) (lf 17612085929992) (lf 28087851) (lf 28087851))) (node (node (lf 4866635143709728266) (lf 212349) (lf 4866635143709728266) (lf 4866635143709728266)) (node (lf 16378768215182) (lf 7048439709847576) (lf 16378768215182) (lf 16378768215182)) (node (lf 32401365705) (lf 7473131447949376) (lf 32401365705) (lf 32401365705)) (node (lf 34288291503) (lf 16244131530764) (lf 34288291503) (lf 34288291503))) (node (node (lf 40185491) (lf 13216058474526) (lf 40185491) (lf 40185491)) (node (lf 50680473) (lf 8458013627158552) (lf 50680473) (lf 50680473)) (node (lf 29180924056) (lf 29966235656) (lf 29180924056) (lf 29180924056)) (node (lf 25854794590296) (lf 16240641865770) (lf 25854794590296) (lf 25854794590296))) (node (node (lf 13566757381) (lf 14594341644352) (lf 13566757381) (lf 13566757381)) (node (lf 38467) (lf 17338547093534) (lf 38467) (lf 38467)) (node (lf 117349) (lf 15972892725286) (lf 117349) (lf 117349)) (lf 34560669888))) (node (node (node (lf 43851399) (lf 218453) (lf 43851399) (lf 43851399)) (node (lf 14641550861) (lf 6767925729979408) (lf 14641550861) (lf 14641550861)) (node (lf 16247378252996) (lf 17340694577198) (lf 16247378252996) (lf 16247378252996)) (node (lf 15195216429) (lf 7331424369671176) (lf 15195216429) (lf 15195216429))) (node (node (lf 7259957204161670) (lf 26210235408) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 29655597) (lf 7470927055968280) (lf 29655597) (lf 29655597)) (node (lf 6128138514200037396) (lf 25801310272) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 29678161) (lf 14312731080718) (lf 29678161) (lf 29678161))) (node (node (lf 15899) (lf 22591356968) (lf 15899) (lf 15899)) (node (lf 32801341) (lf 16513104920600) (lf 32801341) (lf 32801341)) (node (lf 128723) (lf 58488844) (lf 128723) (lf 128723)) (node (lf 17488635880682) (lf 34409577532) (lf 17488635880682) (lf 17488635880682))) (node (node (lf 13838864935) (lf 14045667956808) (lf 13838864935) (lf 13838864935)) (node (lf 7473132551373956) (lf 22573773864) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 62245573) (lf 15349991373874) (lf 62245573) (lf 62245573)) (lf 214297))) (node (node (node (lf 20573393541) (lf 218465) (lf 20573393541) (lf 20573393541)) (node (lf 61954724) (lf 13763247902736) (lf 61954724) (lf 61954724)) (node (lf 8389164252632206) (lf 14180665039926) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 32408705709) (lf 19879962636) (lf 32408705709) (lf 32408705709))) (node (node (lf 21242381) (lf 11841667356696) (lf 21242381) (lf 21242381)) (node (lf 10774259678340642) (lf 12527361092632) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 36375) (lf 8458432923343948) (lf 36375) (lf 36375)) (node (lf 17624595026128) (lf 17624168717332) (lf 17624595026128) (lf 17624595026128))) (node (node (lf 25677344399) (lf 13217536180270) (lf 25677344399) (lf 25677344399)) (node (lf 17062196791) (lf 6415534129699870) (lf 17062196791) (lf 17062196791)) (node (lf 58043085) (lf 29967808526) (lf 58043085) (lf 58043085)) (node (lf 17626208790764) (lf 17623375990852) (lf 17626208790764) (lf 17626208790764))) (node (node (lf 86569) (lf 28505337940) (lf 86569) (lf 86569)) (node (lf 10890807817) (lf 16515252404264) (lf 10890807817) (lf 10890807817)) (node (lf 62770855) (lf 67216956) (lf 62770855) (lf 62770855)) (lf 208167))))) (node (node (node (node (node (lf 5637) (lf 207147) (lf 5637) (lf 5637)) (node (lf 27546151) (lf 51179616) (lf 27546151) (lf 27546151)) (node (lf 5912387943877872648) (lf 8953345766645800) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 16270021223) (lf 15972899016766) (lf 16270021223) (lf 16270021223))) (node (node (lf 27017945737) (lf 207203) (lf 27017945737) (lf 27017945737)) (node (lf 29122091) (lf 8458424870280208) (lf 29122091) (lf 29122091)) (node (lf 13040393805) (lf 17479207796790) (lf 13040393805) (lf 13040393805)) (node (lf 8882986311862476) (lf 22027454476) (lf 8882986311862476) (lf 8882986311862476))) (node (node (lf 38083720) (lf 13424765463576) (lf 38083720) (lf 38083720)) (node (lf 91813) (lf 12527371054104) (lf 91813) (lf 91813)) (node (lf 111303) (lf 17482160586828) (lf 111303) (lf 111303)) (node (lf 16808995443) (lf 6696735035905060) (lf 16808995443) (lf 16808995443))) (node (node (lf 7824008685366414) (lf 26218119214) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 17062194735) (lf 8878440194268190) (lf 17062194735) (lf 17062194735)) (node (lf 48719) (lf 15346493835284) (lf 48719) (lf 48719)) (node (lf 130687) (lf 17624184446032) (lf 130687) (lf 130687)))) (node (node (node (lf 83595) (lf 210235) (lf 83595) (lf 83595)) (node (lf 15965644998792) (lf 7047339124469776) (lf 15965644998792) (lf 15965644998792)) (node (lf 20223499) (lf 8457466555695148) (lf 20223499) (lf 20223499)) (node (lf 31332864681) (lf 34423815796) (lf 31332864681) (lf 31332864681))) (node (node (lf 13904191757451) (lf 205173) (lf 13904191757451) (lf 13904191757451)) (node (lf 23533014671) (lf 7469964983286808) (lf 23533014671) (lf 23533014671)) (node (lf 13040390673) (lf 34124382266) (lf 13040390673) (lf 13040390673)) (node (lf 32409245391) (lf 16378081334284) (lf 32409245391) (lf 32409245391))) (node (node (lf 40184453) (lf 26212352024) (lf 40184453) (lf 40184453)) (node (lf 25683650215) (lf 7190826466705432) (lf 25683650215) (lf 25683650215)) (node (lf 31765077) (lf 17488603052152) (lf 31765077) (lf 31765077)) (node (lf 31780407) (lf 16377544472614) (lf 31780407) (lf 31780407))) (node (node (lf 25461273) (lf 51167290) (lf 25461273) (lf 25461273)) (node (lf 17480567057566) (lf 8457464676646942) (lf 17480567057566) (lf 17480567057566)) (node (lf 117443) (lf 15349987703844) (lf 117443) (lf 117443)) (lf 9024756340350174))) (node (node (node (lf 43330181) (lf 206155) (lf 43330181) (lf 43330181)) (node (lf 16103756350602) (lf 6133644954980368) (lf 16103756350602) (lf 16103756350602)) (node (lf 5984586550283110412) (lf 7472304398303278) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 62248619) (lf 11425702497288) (lf 62248619) (lf 62248619))) (node (node (lf 21378702983) (lf 210303) (lf 21378702983) (lf 21378702983)) (node (lf 12343825) (lf 8455814603886616) (lf 12343825) (lf 12343825)) (node (lf 16520780026000) (lf 7473268886903872) (lf 16520780026000) (lf 16520780026000)) (node (lf 8460704723606702) (lf 34420609036) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 41758343) (lf 21918957598) (lf 41758343) (lf 41758343)) (node (lf 16524801587) (lf 8950869717981208) (lf 16524801587) (lf 16524801587)) (node (lf 63051) (lf 34418266120) (lf 63051) (lf 63051)) (node (lf 33356411) (lf 17617732009002) (lf 33356411) (lf 33356411))) (node (node (lf 45437605) (lf 26222837824) (lf 45437605) (lf 45437605)) (node (lf 11428729413) (lf 6415535471877160) (lf 11428729413) (lf 11428729413)) (node (lf 30726757) (lf 29975148586) (lf 30726757) (lf 30726757)) (lf 205711))) (node (node (node (lf 9804456457) (lf 218455) (lf 9804456457) (lf 9804456457)) (node (lf 28604973) (lf 7050087903559696) (lf 28604973) (lf 28604973)) (node (lf 14919441935) (lf 17479207777334) (lf 14919441935) (lf 14919441935)) (node (lf 34020383467) (lf 8388192490790920) (lf 34020383467) (lf 34020383467))) (node (node (lf 2285640201) (lf 13770105589776) (lf 2285640201) (lf 2285640201)) (node (lf 29655569) (lf 8948670694709272) (lf 29655569) (lf 29655569)) (node (lf 8600134121530516) (lf 8953348987871296) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 32409246417) (lf 8390117441460238) (lf 32409246417) (lf 32409246417))) (node (node (lf 21247108234) (lf 11980317154348) (lf 21247108234) (lf 21247108234)) (node (lf 8740697647) (lf 8882974874460184) (lf 8740697647) (lf 8740697647)) (node (lf 8811378329097370) (lf 31730751500) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 13378667733366844) (lf 15970863194172) (lf 13378667733366844) (lf 13378667733366844))) (node (node (lf 24607806119) (lf 17481641819208) (lf 24607806119) (lf 24607806119)) (node (lf 20746823) (lf 13216713310248) (lf 20746823) (lf 20746823)) (node (lf 29151847) (lf 26328467516) (lf 29151847) (lf 29151847)) (lf 215327)))) (node (node (node (node (lf 9739) (lf 203057) (lf 9739) (lf 9739)) (node (lf 14103628297) (lf 32263434352) (lf 14103628297) (lf 14103628297)) (node (lf 31325522569) (lf 11980299590700) (lf 31325522569) (lf 31325522569)) (node (lf 16267921961) (lf 34415148094) (lf 16267921961) (lf 16267921961))) (node (node (lf 7047339141565572) (lf 209257) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 16539151) (lf 17336668045328) (lf 16539151) (lf 16539151)) (node (lf 15187877449) (lf 14182002491450) (lf 15187877449) (lf 15187877449)) (node (lf 8882779749193900) (lf 34402748428) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 27955371144) (lf 13214557423128) (lf 27955371144) (lf 27955371144)) (node (lf 125605) (lf 8949357889481752) (lf 125605) (lf 125605)) (node (lf 126675) (lf 17482429022286) (lf 126675) (lf 126675)) (node (lf 16271067733) (lf 15964957603876) (lf 16271067733) (lf 16271067733))) (node (node (lf 49695) (lf 13218609922102) (lf 49695) (lf 49695)) (node (lf 25954184879) (lf 12528176360478) (lf 25954184879) (lf 25954184879)) (node (lf 130783) (lf 29969381396) (lf 130783) (lf 130783)) (lf 13449173914926142))) (node (node (node (lf 68101) (lf 203069) (lf 68101) (lf 68101)) (node (lf 14376786475) (lf 10464712994832) (lf 14376786475) (lf 14376786475)) (node (lf 53843595) (lf 14041883908140) (lf 53843595) (lf 53843595)) (node (lf 8460291869348008) (lf 14311925749768) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 4830535838627795972) (lf 214393) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 32123999887) (lf 8877339877325848) (lf 32123999887) (lf 32123999887)) (node (lf 6056785156821258256) (lf 7472856570040384) (lf 6056785156821258256) (lf 6056785156821258256)) (node (lf 32409243311) (lf 26324531212) (lf 32409243311) (lf 32409243311))) (node (node (lf 14588969297028) (lf 26212364312) (lf 14588969297028) (lf 14588969297028)) (node (lf 93849) (lf 8457463871340568) (lf 93849) (lf 93849)) (node (lf 25473561) (lf 15343537888264) (lf 25473561) (lf 25473561)) (node (lf 66973415) (lf 8176265649489958) (lf 66973415) (lf 66973415))) (node (node (lf 22051) (lf 34142485562) (lf 22051) (lf 22051)) (node (lf 98881) (lf 13765126950942) (lf 98881) (lf 98881)) (node (lf 118467) (lf 16797525927972) (lf 118467) (lf 118467)) (lf 8989227831901374))) (node (node (node (lf 3936775) (lf 213327) (lf 3936775) (lf 3936775)) (node (lf 11818509) (lf 11564230922256) (lf 11818509) (lf 11818509)) (node (lf 31864494789) (lf 8950048037044270) (lf 31864494789) (lf 31864494789)) (node (lf 8812479994762410) (lf 7330049980126216) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 27824824975) (lf 217471) (lf 27824824975) (lf 27824824975)) (node (lf 29646377) (lf 6133920906631192) (lf 29646377) (lf 29646377)) (node (lf 109267) (lf 8880643780942912) (lf 109267) (lf 109267)) (node (lf 123505) (lf 34423760908) (lf 123505) (lf 123505))) (node (node (lf 3361483273) (lf 17339227109406) (lf 3361483273) (lf 3361483273)) (node (lf 8740173357) (lf 8880638412233752) (lf 8740173357) (lf 8740173357)) (node (lf 113355) (lf 29973563404) (lf 113355) (lf 113355)) (node (lf 32302651) (lf 15966836652082) (lf 32302651) (lf 32302651))) (node (node (lf 60117669) (lf 25812594752) (lf 60117669) (lf 60117669)) (node (lf 28642218693) (lf 8878441536445480) (lf 28642218693) (lf 28642218693)) (node (lf 30722597) (lf 14527771484202) (lf 30722597) (lf 30722597)) (lf 200969))) (node (node (node (lf 4758337232222555140) (lf 218459) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 14645746189) (lf 13213492084752) (lf 14645746189) (lf 14645746189)) (node (lf 6020685853485732878) (lf 13218592358454) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 34019333805) (lf 11426502024204) (lf 34019333805) (lf 34019333805))) (node (node (lf 4464137) (lf 26210254864) (lf 4464137) (lf 4464137)) (node (lf 10703754298415120) (lf 7189589516114968) (lf 10703754298415120) (lf 10703754298415120)) (node (lf 45639) (lf 14045642004552) (lf 45639) (lf 45639)) (node (lf 34557254377) (lf 11702191019028) (lf 34557254377) (lf 34557254377))) (node (node (lf 31245) (lf 23128227884) (lf 31245) (lf 31245)) (node (lf 8740695583) (lf 8954168252889112) (lf 8740695583) (lf 8740695583)) (node (lf 49757) (lf 32807643148) (lf 49757) (lf 49757)) (node (lf 34560407277) (lf 16799258171452) (lf 34560407277) (lf 34560407277))) (node (node (lf 31052357287) (lf 16520106008652) (lf 31052357287) (lf 31052357287)) (node (lf 60658375) (lf 8950047231737896) (lf 60658375) (lf 60658375)) (node (lf 29150759) (lf 31197024316) (lf 29150759) (lf 29150759)) (lf 202021)))) (node (node (node (node (lf 75397) (lf 202035) (lf 75397) (lf 75397)) (node (lf 31317118629) (lf 34142485624) (lf 31317118629) (lf 31317118629)) (node (lf 7614145052117128) (lf 23110644780) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 16267907625) (lf 15972903735376) (lf 16267907625) (lf 16267907625))) (node (node (lf 7048439728771716) (lf 203117) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 6319525391) (lf 6062590089247768) (lf 6319525391) (lf 6319525391)) (node (lf 15187877393) (lf 25801293882) (lf 15187877393) (lf 15187877393)) (node (lf 17075330607) (lf 16240104983564) (lf 17075330607) (lf 17075330607))) (node (node (lf 7400970914441363) (lf 13770107686936) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 93751) (lf 14176633779224) (lf 93751) (lf 93751)) (node (lf 114327) (lf 17483234328660) (lf 114327) (lf 114327)) (node (lf 64349909) (lf 11704606938150) (lf 64349909) (lf 64349909))) (node (node (lf 25443857) (lf 24470405174) (lf 25443857) (lf 25443857)) (node (lf 34276212399) (lf 21231596574) (lf 34276212399) (lf 34276212399)) (node (lf 54885) (lf 16247765915668) (lf 54885) (lf 54885)) (lf 34560931567))) (node (node (node (lf 9705989) (lf 198981) (lf 9705989) (lf 9705989)) (node (lf 5372024291182269986) (lf 8947295231422480) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 105037) (lf 17477865619500) (lf 105037) (lf 105037)) (node (lf 29153899) (lf 9776435043336) (lf 29153899) (lf 29153899))) (node (node (lf 10615528967) (lf 199555) (lf 10615528967) (lf 10615528967)) (node (lf 32128196239) (lf 6415121007530008) (lf 32128196239) (lf 32128196239)) (node (lf 32401366729) (lf 8880231464079424) (lf 32401366729) (lf 32401366729)) (node (lf 34288293583) (lf 31972685836) (lf 34288293583) (lf 34288293583))) (node (node (lf 14429715) (lf 13423693290526) (lf 14429715) (lf 14429715)) (node (lf 98985) (lf 7191376222523416) (lf 98985) (lf 98985)) (node (lf 56994505) (lf 14522662278152) (lf 56994505) (lf 56994505)) (node (lf 16271600233) (lf 13491852310570) (lf 16271600233) (lf 16271600233))) (node (node (lf 87715) (lf 14044996081728) (lf 87715) (lf 87715)) (node (lf 67470015) (lf 14589760677918) (lf 67470015) (lf 67470015)) (node (lf 124611) (lf 15348377609254) (lf 124611) (lf 124611)) (lf 34560402113))) (node (node (node (lf 37556871) (lf 206161) (lf 37556871) (lf 37556871)) (node (lf 14641550885) (lf 6767375974161424) (lf 14641550885) (lf 14641550885)) (node (lf 15146256012484) (lf 14591908161582) (lf 15146256012484) (lf 15146256012484)) (node (lf 15195228749) (lf 14311925774344) (lf 15195228749) (lf 15195228749))) (node (node (lf 23529856647) (lf 13420736819216) (lf 23529856647) (lf 23529856647)) (node (lf 17062441) (lf 7048714587756568) (lf 17062441) (lf 17062441)) (node (lf 109141) (lf 8881056097806400) (lf 109141) (lf 109141)) (node (lf 29679185) (lf 8314938333350926) (lf 29679185) (lf 29679185))) (node (node (lf 56963721) (lf 13426111840296) (lf 56963721) (lf 56963721)) (node (lf 16793237037) (lf 14588961663000) (lf 16793237037) (lf 16793237037)) (node (lf 128735) (lf 29975139340) (lf 128735) (lf 128735)) (node (lf 66451179) (lf 14319173532732) (lf 66451179) (lf 66451179))) (node (node (lf 85543) (lf 17343530989632) (lf 85543) (lf 85543)) (node (lf 28641168005) (lf 12529518537768) (lf 28641168005) (lf 28641168005)) (node (lf 61196997) (lf 16385210637354) (lf 61196997) (lf 61196997)) (lf 206093))) (node (node (node (lf 22720877191) (lf 213345) (lf 22720877191) (lf 22720877191)) (node (lf 31720821924) (lf 8950044010512400) (lf 31720821924) (lf 31720821924)) (node (lf 32132931215) (lf 8950049110786102) (lf 32132931215) (lf 32132931215)) (node (lf 32408717997) (lf 11289867855884) (lf 32408717997) (lf 32408717997))) (node (node (lf 4463113) (lf 13421544225816) (lf 4463113) (lf 4463113)) (node (lf 7933290003) (lf 11977621527576) (lf 7933290003) (lf 7933290003)) (node (lf 61011) (lf 17344184238152) (lf 61011) (lf 61011)) (node (lf 17624595028200) (lf 16375128553492) (lf 17624595028200) (lf 17624595028200))) (node (node (lf 16530959) (lf 17343525746732) (lf 16530959) (lf 16530959)) (node (lf 17062723103) (lf 8948396622106654) (lf 17062723103) (lf 17062723103)) (node (lf 32815693) (lf 14522663851022) (lf 32815693) (lf 32815693)) (node (lf 34560400093) (lf 8177093504442430) (lf 34560400093) (lf 34560400093))) (node (node (lf 8104385361822854) (lf 28496937044) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 102985) (lf 14178785991720) (lf 102985) (lf 102985)) (node (lf 61198023) (lf 32804497468) (lf 61198023) (lf 61198023)) (lf 200999)))) (node (node (node (node (lf 75399) (lf 213303) (lf 75399) (lf 75399)) (node (lf 44386953) (lf 6132545443344400) (lf 44386953) (lf 44386953)) (node (lf 8177645701662856) (lf 7190829151060012) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 32407670473) (lf 16799283079276) (lf 32407670473) (lf 32407670473))) (node (node (lf 19682827) (lf 209263) (lf 19682827) (lf 19682827)) (node (lf 14910510607) (lf 6766277536267288) (lf 14910510607) (lf 14910510607)) (node (lf 15192072781) (lf 28479367226) (lf 15192072781) (lf 15192072781)) (node (lf 17074802255) (lf 13079533868044) (lf 17074802255) (lf 17074802255))) (node (node (lf 22292997) (lf 14594741413912) (lf 22292997) (lf 22292997)) (node (lf 10915272581735446) (lf 20432581656) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 8670640303869078) (lf 17486992433248) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 64342741) (lf 17616120341542) (lf 64342741) (lf 64342741))) (node (node (lf 33297) (lf 26222821434) (lf 33297) (lf 33297)) (node (lf 34275683999) (lf 7190827272011806) (lf 34275683999) (lf 34275683999)) (node (lf 6381115388755739682) (lf 14522669618212) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 34560925375))) (node (node (node (lf 18106885) (lf 213321) (lf 18106885) (lf 18106885)) (node (lf 11980319310986) (lf 10877029858320) (lf 11980319310986) (lf 11980319310986)) (node (lf 14651005453) (lf 8949360842271790) (lf 14651005453) (lf 14651005453)) (node (lf 6525512327493358634) (lf 5851894024521736) (lf 6525512327493358634) (lf 6525512327493358634))) (node (node (lf 4866635143709728262) (lf 213919) (lf 4866635143709728262) (lf 4866635143709728262)) (node (lf 16380782793870) (lf 7189177199251480) (lf 16380782793870) (lf 16380782793870)) (node (lf 28105347729) (lf 14044568262720) (lf 28105347729) (lf 28105347729)) (node (lf 32138698415) (lf 34411153420) (lf 32138698415) (lf 32138698415))) (node (node (lf 41759383) (lf 13215363530782) (lf 41759383) (lf 41759383)) (node (lf 25817600152) (lf 7262019845134360) (lf 25817600152) (lf 25817600152)) (node (lf 47691) (lf 15349980363784) (lf 47691) (lf 47691)) (node (lf 13237654830239832) (lf 16378081343530) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 10276865685341188) (lf 14594751899712) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 101059) (lf 17475986571294) (lf 101059) (lf 101059)) (node (lf 28627557) (lf 16385209588774) (lf 28627557) (lf 28627557)) (lf 17695063007424))) (node (node (node (lf 43855495) (lf 221525) (lf 43855495) (lf 43855495)) (node (lf 16013861) (lf 12526297312272) (lf 16013861) (lf 16013861)) (node (lf 16247379040964) (lf 17478134054958) (lf 16247379040964) (lf 16247379040964)) (node (lf 16805829165) (lf 7331836686534664) (lf 16805829165) (lf 16805829165))) (node (node (lf 7259959083474570) (lf 13213483681296) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 29645329) (lf 11840176281624) (lf 29645329) (lf 29645329)) (node (lf 6128983214411523092) (lf 17343110496320) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 29676113) (lf 15962004813838) (lf 29676113) (lf 29676113))) (node (node (lf 30235) (lf 22573778472) (lf 30235) (lf 30235)) (node (lf 32799277) (lf 20432601112) (lf 32799277) (lf 32799277)) (node (lf 108187) (lf 28369779724) (lf 108187) (lf 108187)) (node (lf 129661) (lf 14319978842172) (lf 129661) (lf 129661))) (node (node (lf 5298136284355380230) (lf 14595423774792) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 8036082504795268) (lf 17477328729128) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 62245541) (lf 25523158076) (lf 62245541) (lf 62245541)) (lf 218393))) (node (node (node (lf 22720877189) (lf 220075) (lf 22720877189) (lf 22720877189)) (node (lf 89647) (lf 8458012553416720) (lf 89647) (lf 89647)) (node (lf 8389164252630158) (lf 14592981903414) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 34019330765) (lf 15962810099724) (lf 34019330765) (lf 34019330765))) (node (node (lf 8713) (lf 13423423281176) (lf 8713) (lf 8713)) (node (lf 10774259677545490) (lf 6767926803721240) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 60951) (lf 14595934693452) (lf 60951) (lf 60951)) (node (lf 17624594501840) (lf 11429460593700) (lf 17624594501840) (lf 17624594501840))) (node (node (lf 15277104901262) (lf 13426113413166) (lf 15277104901262) (lf 15277104901262)) (node (lf 8471207455) (lf 11978410581022) (lf 8471207455) (lf 8471207455)) (node (lf 66435797) (lf 15349981936654) (lf 66435797) (lf 66435797)) (node (lf 17626208790748) (lf 8319482677219408) (lf 17626208790748) (lf 17626208790748))) (node (node (lf 10767909) (lf 17483252431956) (lf 10767909) (lf 10767909)) (node (lf 14112033289) (lf 22580084776) (lf 14112033289) (lf 14112033289)) (node (lf 64868007) (lf 67157564) (lf 64868007) (lf 64868007)) (lf 197931))))) (node (node (node (node (node (lf 9733) (lf 208171) (lf 9733) (lf 9733)) (node (lf 14103629321) (lf 33874049120) (lf 14103629321) (lf 14103629321)) (node (lf 5912387943877871624) (lf 8954170400372776) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 16267923017) (lf 16247776925758) (lf 16267923017) (lf 16267923017))) (node (node (lf 27022140041) (lf 209251) (lf 27022140041) (lf 27022140041)) (node (lf 16539175) (lf 14587881629712) (lf 16539175) (lf 16539175)) (node (lf 15187877453) (lf 8954172279420982) (lf 15187877453) (lf 15187877453)) (node (lf 8882986311862444) (lf 13078728558604) (lf 8882986311862444) (lf 8882986311862444))) (node (node (lf 27955371144) (lf 20416316952) (lf 27955371144) (lf 27955371144)) (node (lf 91797) (lf 8456776676568088) (lf 91797) (lf 91797)) (node (lf 126681) (lf 14596203128910) (lf 126681) (lf 126681)) (node (lf 16271074901) (lf 8315216164049956) (lf 16271074901) (lf 16271074901))) (node (node (lf 15897) (lf 16518892544046) (lf 15897) (lf 15897)) (node (lf 17062194719) (lf 8948808938970142) (lf 17062194719) (lf 17062194719)) (node (lf 65119) (lf 15346762271764) (lf 65119) (lf 65119)) (node (lf 17076903487) (lf 8390129521055848) (lf 17076903487) (lf 17076903487)))) (node (node (node (lf 99979) (lf 212283) (lf 99979) (lf 99979)) (node (lf 87595) (lf 7188076613873680) (lf 87595) (lf 87595)) (node (lf 5948486421909898250) (lf 13217256472620) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 32407655081) (lf 9776422983688) (lf 32407655081) (lf 32407655081))) (node (node (lf 11805197) (lf 203659) (lf 11805197) (lf 11805197)) (node (lf 32123999911) (lf 10878103600152) (lf 32123999911) (lf 32123999911)) (node (lf 15187874321) (lf 17488603052090) (lf 15187874321) (lf 15187874321)) (node (lf 32409245359) (lf 16790399767564) (lf 32409245359) (lf 32409245359))) (node (node (lf 28628560517) (lf 16514591809560) (lf 28628560517) (lf 28628560517)) (node (lf 8668436843023510) (lf 7261195211407384) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 23374361) (lf 28364553770) (lf 23374361) (lf 23374361)) (node (lf 33353271) (lf 34403285030) (lf 33353271) (lf 33353271))) (node (node (lf 25461265) (lf 32263430202) (lf 25461265) (lf 25461265)) (node (lf 17480567053470) (lf 13215377424414) (lf 17480567053470) (lf 17480567053470)) (node (lf 117411) (lf 15972892200996) (lf 117411) (lf 117411)) (lf 9024756340341950))) (node (node (node (lf 51718789) (lf 211277) (lf 51718789) (lf 51718789)) (node (lf 88621) (lf 6766963657297936) (lf 88621) (lf 88621)) (node (lf 28105348805) (lf 13217518616622) (lf 28105348805) (lf 28105348805)) (node (lf 62772907) (lf 7329775102217224) (lf 62772907) (lf 62772907))) (node (node (lf 23526186631) (lf 211867) (lf 23526186631) (lf 23526186631)) (node (lf 29646381) (lf 11565304664088) (lf 29646381) (lf 29646381)) (node (lf 16520779501712) (lf 14182007217216) (lf 16520779501712) (lf 16520779501712)) (node (lf 8953355324464302) (lf 16799258171404) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 48053911) (lf 26213924894) (lf 48053911) (lf 48053911)) (node (lf 8471209515) (lf 7473263518194712) (lf 8471209515) (lf 8471209515)) (node (lf 6237280849675981850) (lf 28358748172) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 32831035) (lf 17620147937322) (lf 32831035) (lf 32831035))) (node (node (lf 23264053893) (lf 16518487007296) (lf 23264053893) (lf 23264053893)) (node (lf 13578312261) (lf 11979752758312) (lf 13578312261) (lf 13578312261)) (node (lf 28625477) (lf 14525355555882) (lf 28625477) (lf 28625477)) (lf 206083))) (node (node (node (lf 9808650761) (lf 210267) (lf 9808650761) (lf 9808650761)) (node (lf 28596749) (lf 7190825392963600) (lf 28596749) (lf 28596749)) (node (lf 14918915599) (lf 7050093003833398) (lf 14918915599) (lf 14918915599)) (node (lf 32408721101) (lf 8599298724896776) (lf 32408721101) (lf 32408721101))) (node (node (lf 4464141) (lf 19352536592) (lf 4464141) (lf 4464141)) (node (lf 10700453347086352) (lf 6415533324393496) (lf 10700453347086352) (lf 10700453347086352)) (node (lf 8599858840176788) (lf 17343110508608) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 34557255401) (lf 11289874155540) (lf 34557255401) (lf 34557255401))) (node (node (lf 31259) (lf 23128208428) (lf 31259) (lf 31259)) (node (lf 8740697631) (lf 8953343619162136) (lf 8740697631) (lf 8740697631)) (node (lf 25475669) (lf 31733897228) (lf 25475669) (lf 25475669)) (node (lf 13378667731269692) (lf 34414305340) (lf 13378667731269692) (lf 13378667731269692))) (node (node (lf 23532490375) (lf 14595952257100) (lf 23532490375) (lf 23532490375)) (node (lf 27038279) (lf 8457466018824232) (lf 27038279) (lf 27038279)) (node (lf 31248999) (lf 28371355708) (lf 31248999) (lf 31248999)) (lf 218399)))) (node (node (node (node (lf 4650039322884967428) (lf 207153) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 27546121) (lf 17349571573872) (lf 27546121) (lf 27546121)) (node (lf 31327621769) (lf 6767929488075820) (lf 31327621769) (lf 31327621769)) (node (lf 16270021193) (lf 34418293822) (lf 16270021193) (lf 16270021193))) (node (node (lf 7048438653193348) (lf 212331) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 29130287) (lf 17474107523088) (lf 29130287) (lf 29130287)) (node (lf 10892382737) (lf 14594320924730) (lf 10892382737) (lf 10892382737)) (node (lf 8882986310277292) (lf 22295890956) (lf 8882986310277292) (lf 8882986310277292))) (node (node (lf 54600328) (lf 13216056901656) (lf 54600328) (lf 54600328)) (node (lf 125589) (lf 13214557434904) (lf 125589) (lf 125589)) (node (lf 108183) (lf 16521157984340) (lf 108183) (lf 108183)) (node (lf 13097123365570644) (lf 16239836559396) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 8139281) (lf 13426115510326) (lf 8139281) (lf 8139281)) (node (lf 25954184863) (lf 8878989950086174) (lf 25954184863) (lf 25954184863)) (node (lf 114335) (lf 15349983509524) (lf 114335) (lf 114335)) (lf 13449173378055230))) (node (node (node (lf 3412485) (lf 197951) (lf 3412485) (lf 3412485)) (node (lf 7931188747) (lf 8454714018508816) (lf 7931188747) (lf 7931188747)) (node (lf 61710027) (lf 14591639726124) (lf 61710027) (lf 61710027)) (node (lf 16042568028328) (lf 15961199482888) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 73231) (lf 215971) (lf 73231) (lf 73231)) (node (lf 25681546895) (lf 8947708622027800) (lf 25681546895) (lf 25681546895)) (node (lf 28105874121) (lf 13769690353728) (lf 28105874121) (lf 28105874121)) (node (lf 34288819919) (lf 27938289676) (lf 34288819919) (lf 34288819919))) (node (node (lf 77335) (lf 17339225536536) (lf 77335) (lf 77335)) (node (lf 50687657) (lf 13214572118040) (lf 50687657) (lf 50687657)) (node (lf 31765065) (lf 15344343197704) (lf 31765065) (lf 31765065)) (node (lf 66973367) (lf 8177090283216934) (lf 66973367) (lf 66973367))) (node (node (lf 26147) (lf 13769707917376) (lf 26147) (lf 26147)) (node (lf 17071677) (lf 14040004859934) (lf 17071677) (lf 17071677)) (node (lf 118435) (lf 34418280484) (lf 118435) (lf 118435)) (lf 34560932593))) (node (node (node (lf 10228231) (lf 215375) (lf 10228231) (lf 10228231)) (node (lf 28596779) (lf 8878025998356496) (lf 28596779) (lf 28596779)) (node (lf 31867642573) (lf 13767274434606) (lf 31867642573) (lf 31867642573)) (node (lf 121453) (lf 7330599735944200) (lf 121453) (lf 121453))) (node (node (lf 27829019279) (lf 219519) (lf 27829019279) (lf 27829019279)) (node (lf 17063441) (lf 6415395885439000) (lf 17063441) (lf 17063441)) (node (lf 108227) (lf 14594324080704) (lf 108227) (lf 108227)) (node (lf 15195757161) (lf 11289068849166) (lf 15195757161) (lf 15195757161))) (node (node (lf 9857674860046344) (lf 17343522076702) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 17070651) (lf 8951007156935704) (lf 17070651) (lf 17070651)) (node (lf 128733) (lf 28363475980) (lf 128733) (lf 128733)) (node (lf 32298555) (lf 17620150034482) (lf 32298555) (lf 32298555))) (node (node (lf 45435525) (lf 25801295424) (lf 45435525) (lf 45435525)) (node (lf 30789702341) (lf 8948810281147432) (lf 30789702341) (lf 30789702341)) (node (lf 26511909) (lf 15971283161130) (lf 26511909) (lf 26511909)) (lf 201993))) (node (node (node (lf 4758337233298133510) (lf 221531) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 31855040165) (lf 8457462797598736) (lf 31855040165) (lf 31855040165)) (node (lf 6020685853485730830) (lf 8457467897872438) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 31871310509) (lf 19074653196) (lf 31871310509) (lf 31871310509))) (node (node (lf 8719) (lf 16518884679696) (lf 8719) (lf 8719)) (node (lf 10703754298413072) (lf 7471064494922776) (lf 10703754298413072) (lf 10703754298413072)) (node (lf 61017) (lf 8458294947518536) (lf 61017) (lf 61017)) (node (lf 32408720081) (lf 8596688995374100) (lf 32408720081) (lf 32408720081))) (node (node (lf 16001549) (lf 26217594924) (lf 16001549) (lf 16001549)) (node (lf 17062723127) (lf 11566093717534) (lf 17062723127) (lf 17062723127)) (node (lf 24422989) (lf 67216908) (lf 24422989) (lf 24422989)) (node (lf 34023009005) (lf 34421659708) (lf 34023009005) (lf 34023009005))) (node (node (lf 31050256007) (lf 27431596108) (lf 31050256007) (lf 31050256007)) (node (lf 52792967) (lf 13766469128232) (lf 52792967) (lf 52792967)) (node (lf 27037223) (lf 31703737916) (lf 27037223) (lf 27037223)) (lf 207141)))) (node (node (node (node (lf 83589) (lf 205107) (lf 83589) (lf 83589)) (node (lf 44387977) (lf 5569595485728784) (lf 44387977) (lf 44387977)) (node (lf 8177095005538440) (lf 16515789255724) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 6489131342348980264) (lf 34420663912) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 3938827) (lf 207213) (lf 3938827) (lf 3938827)) (node (lf 14910510631) (lf 6132958833949720) (lf 14910510631) (lf 14910510631)) (node (lf 13040392777) (lf 17343110479930) (lf 13040392777) (lf 13040392777)) (node (lf 15195741743) (lf 16377544461324) (lf 15195741743) (lf 15195741743))) (node (node (lf 76309) (lf 14044985595928) (lf 76309) (lf 76309)) (node (lf 8470160935) (lf 14588952212504) (lf 8470160935) (lf 8470160935)) (node (lf 126663) (lf 8954176305952852) (lf 126663) (lf 126663)) (node (lf 34021427925) (lf 6696735304340518) (lf 34021427925) (lf 34021427925))) (node (node (lf 12817) (lf 26220216374) (lf 12817) (lf 12817)) (node (lf 34276212383) (lf 17338547074078) (lf 34276212383) (lf 34276212383)) (node (lf 58981) (lf 16795911120916) (lf 58981) (lf 58981)) (lf 34560931519))) (node (node (node (lf 18094597) (lf 200005) (lf 18094597) (lf 18094597)) (node (lf 5372023466279846922) (lf 6414432739015696) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 10891859525) (lf 12530313882670) (lf 10891859525) (lf 10891859525)) (node (lf 28628523) (lf 7328125834763272) (lf 28628523) (lf 28628523))) (node (node (lf 4865508142411944966) (lf 201607) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 13080233331854) (lf 11565288411160) (lf 13080233331854) (lf 13080233331854)) (node (lf 28105872017) (lf 8950600208781376) (lf 28105872017) (lf 28105872017)) (node (lf 34288293551) (lf 32779565068) (lf 34288293551) (lf 34288293551))) (node (node (lf 14433815) (lf 26213905438) (lf 14433815) (lf 14433815)) (node (lf 98969) (lf 7472851201331224) (lf 98969) (lf 98969)) (node (lf 56994457) (lf 15348369744904) (lf 56994457) (lf 56994457)) (node (lf 13237654830239832) (lf 14316489177130) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 91811) (lf 14182024780864) (lf 91811) (lf 91811)) (node (lf 67207870) (lf 16513910226974) (lf 67207870) (lf 67207870)) (node (lf 100003) (lf 29974100006) (lf 100003) (lf 100003)) (lf 34560669936))) (node (node (node (lf 39654023) (lf 212309) (lf 39654023) (lf 39654023)) (node (lf 8199099917) (lf 11976541494288) (lf 8199099917) (lf 8199099917)) (node (lf 16245767640260) (lf 16516057710638) (lf 16245767640260) (lf 16245767640260)) (node (lf 16806894157) (lf 15961199507464) (lf 16806894157) (lf 16806894157))) (node (node (lf 27824823943) (lf 13421542128656) (lf 27824823943) (lf 27824823943)) (node (lf 11817489) (lf 7189452077160472) (lf 11817489) (lf 11817489)) (node (lf 15725791765) (lf 8951424842508352) (lf 15725791765) (lf 15725791765)) (node (lf 15195230801) (lf 11701385712654) (lf 15195230801) (lf 15195230801))) (node (node (lf 14863981684872) (lf 14044989790248) (lf 14863981684872) (lf 14863981684872)) (node (lf 32799291) (lf 8881050729097240) (lf 32799291) (lf 32799291)) (node (lf 114331) (lf 28366627852) (lf 114331) (lf 114331)) (node (lf 66975475) (lf 15968447265852) (lf 66975475) (lf 66975475))) (node (node (lf 7394316839) (lf 17480559688768) (lf 7394316839) (lf 7394316839)) (node (lf 28642216581) (lf 8949360036965416) (lf 28642216581) (lf 28642216581)) (node (lf 61196965) (lf 34415137834) (lf 61196965) (lf 61196965)) (lf 197903))) (node (node (node (lf 27015844487) (lf 215393) (lf 27015844487) (lf 27015844487)) (node (lf 61954730) (lf 7191375148781584) (lf 61954730) (lf 61954730)) (node (lf 8389164252632262) (lf 13768348176438) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 34020383437) (lf 11427307333644) (lf 34020383437) (lf 34020383437))) (node (node (lf 10876099081) (lf 11566789447704) (lf 10876099081) (lf 10876099081)) (node (lf 15450533427) (lf 8878439388961816) (lf 15450533427) (lf 15450533427)) (node (lf 42519) (lf 17481623715912) (lf 42519) (lf 42519)) (node (lf 16593399697616) (lf 34398566420) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 5155429569463331854) (lf 17477875334188) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8471211567) (lf 6767240414255134) (lf 8471211567) (lf 8471211567)) (node (lf 47693) (lf 15347297571854) (lf 47693) (lf 47693)) (node (lf 34021432029) (lf 8177094309748804) (lf 34021432029) (lf 34021432029))) (node (node (lf 8104935117636742) (lf 28505325652) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 14112034313) (lf 14591102855208) (lf 14112034313) (lf 14112034313)) (node (lf 61197991) (lf 32807643196) (lf 61197991) (lf 61197991)) (lf 202023)))) (node (node (node (node (lf 83591) (lf 214327) (lf 83591) (lf 83591)) (node (lf 61166245) (lf 6414020422152208) (lf 61166245) (lf 61166245)) (node (lf 104011) (lf 7261197895761964) (lf 104011) (lf 104011)) (node (lf 32407670441) (lf 34421712492) (lf 32407670441) (lf 32407670441))) (node (node (lf 44899979) (lf 216433) (lf 44899979) (lf 44899979)) (node (lf 8468057615) (lf 7047752515075096) (lf 8468057615) (lf 8468057615)) (node (lf 13040392721) (lf 32241664058) (lf 13040392721) (lf 13040392721)) (node (lf 17074789935) (lf 13491852301324) (lf 17074789935) (lf 17074789935))) (node (node (lf 40184467) (lf 20426278424) (lf 40184467) (lf 40184467)) (node (lf 10915272581729302) (lf 17337741767704) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 111193) (lf 33855434848) (lf 111193) (lf 111193)) (node (lf 17350255036628) (lf 13078997006374) (lf 17350255036628) (lf 17350255036628))) (node (node (lf 49681) (lf 26894700602) (lf 49681) (lf 49681)) (node (lf 34275679903) (lf 7261196016713758) (lf 34275679903) (lf 34275679903)) (node (lf 118501) (lf 15348377084964) (lf 118501) (lf 118501)) (lf 34291445439))) (node (node (node (lf 39129733) (lf 214345) (lf 39129733) (lf 39129733)) (node (lf 16103756617378) (lf 8455126335372304) (lf 16103756617378) (lf 16103756617378)) (node (lf 14649952781) (lf 13217510224942) (lf 14649952781) (lf 14649952781)) (node (lf 62773995) (lf 11288263542792) (lf 62773995) (lf 62773995))) (node (node (lf 21378702987) (lf 215421) (lf 21378702987) (lf 21378702987)) (node (lf 16380782791822) (lf 7259545943953432) (lf 16380782791822) (lf 16380782791822)) (node (lf 32401365649) (lf 14044574554176) (lf 32401365649) (lf 32401365649)) (node (lf 34288279215) (lf 16245742149644) (lf 34288279215) (lf 34288279215))) (node (node (lf 40185479) (lf 13426109218846) (lf 40185479) (lf 40185479)) (node (lf 8471737907) (lf 7473126079240216) (lf 8471737907) (lf 8471737907)) (node (lf 63069) (lf 15352396292104) (lf 63069) (lf 63069)) (node (lf 25854794584152) (lf 16790399776810) (lf 25854794584152) (lf 25854794584152))) (node (node (lf 10280714513697314) (lf 25795002403) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 102083) (lf 8954169058195486) (lf 102083) (lf 102083)) (node (lf 30724709) (lf 34418281510) (lf 30724709) (lf 30724709)) (lf 34560663744))) (node (node (node (lf 52252295) (lf 210263) (lf 52252295) (lf 52252295)) (node (lf 11815437) (lf 13213483693072) (lf 11815437) (lf 11815437)) (node (lf 106063) (lf 13218583966774) (lf 106063) (lf 106063)) (node (lf 6561189211801688108) (lf 17618528405512) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 7259959083474566) (lf 13216054804496) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 17060369) (lf 8456089481795608) (lf 17060369) (lf 17060369)) (node (lf 32939281045) (lf 17480549974080) (lf 32939281045) (lf 32939281045)) (node (lf 12955629021876304) (lf 16374323247118) (lf 12955629021876304) (lf 12955629021876304))) (node (node (lf 15482395) (lf 26216546344) (lf 15482395) (lf 15482395)) (node (lf 11126791401141292) (lf 17337741787160) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 128715) (lf 29980392460) (lf 128715) (lf 128715)) (node (lf 16807942717) (lf 15969252575292) (lf 16807942717) (lf 16807942717))) (node (node (lf 5299825684777029154) (lf 26894712904) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8036632260609156) (lf 7050091124785192) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 64342725) (lf 28369779772) (lf 64342725) (lf 64342725)) (lf 212253))) (node (node (node (lf 27015844485) (lf 197987) (lf 27015844485) (lf 27015844485)) (node (lf 12342823) (lf 7262018771392528) (lf 12342823) (lf 12342823)) (node (lf 8389164117101710) (lf 16517131452470) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 34019330733) (lf 16237689055244) (lf 34019330733) (lf 34019330733))) (node (node (lf 21242377) (lf 11979106311192) (lf 21242377) (lf 21242377)) (node (lf 63794867) (lf 7190139271932952) (lf 63794867) (lf 63794867)) (node (lf 6165082517612825622) (lf 16520084242508) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 30729779) (lf 7329778860313636) (lf 30729779) (lf 30729779))) (node (node (lf 15281266963606) (lf 14044991363118) (lf 15281266963606) (lf 15281266963606)) (node (lf 17062196783) (lf 6767377853209630) (lf 17062196783) (lf 17062196783)) (node (lf 66435789) (lf 15972886433806) (lf 66435789) (lf 66435789)) (node (lf 17626208786652) (lf 8389851421921360) (lf 17626208786652) (lf 17626208786652))) (node (node (lf 5513169417) (lf 32255041632) (lf 5513169417) (lf 5513169417)) (node (lf 14114132489) (lf 17339889270824) (lf 14114132489) (lf 14114132489)) (node (lf 60657319) (lf 67223100) (lf 60657319) (lf 60657319)) (lf 199979))))) (node (node (node (node (node (lf 5639) (lf 198961) (lf 5639) (lf 5639)) (node (lf 10766857) (lf 34134096992) (lf 10766857) (lf 10766857)) (node (lf 31327621829) (lf 11980289629228) (lf 31327621829) (lf 31327621829)) (node (lf 16267922985) (lf 16385215880254) (lf 16267922985) (lf 16267922985))) (node (node (lf 27022144137) (lf 202089) (lf 27022144137) (lf 27022144137)) (node (lf 12340751) (lf 16512031178768) (lf 12340751) (lf 12340751)) (node (lf 10892384785) (lf 13769684058170) (lf 10892384785) (lf 10892384785)) (node (lf 8460567284127916) (lf 15964957591564) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 27955371144) (lf 20418688024) (lf 27955371144) (lf 27955371144)) (node (lf 125619) (lf 12527377345560) (lf 125619) (lf 125619)) (node (lf 111255) (lf 27680358478) (lf 111255) (lf 111255)) (node (lf 16808995429) (lf 17615046071332) (lf 16808995429) (lf 16808995429))) (node (node (lf 15889) (lf 26218131502) (lf 15889) (lf 15889)) (node (lf 17062190623) (lf 12528166399006) (lf 17062190623) (lf 17062190623)) (node (lf 48671) (lf 14522665423892) (lf 48671) (lf 48671)) (node (lf 13449173917031518) (lf 17623922301032) (lf 13449173917031518) (lf 13449173917031518)))) (node (node (node (lf 99987) (lf 219451) (lf 99987) (lf 99987)) (node (lf 7931189803) (lf 7258445358575632) (lf 7931189803) (lf 7931189803)) (node (lf 54368971) (lf 8879679023906860) (lf 54368971) (lf 54368971)) (node (lf 16524007557320) (lf 11425696716808) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 20193805) (lf 211321) (lf 20193805) (lf 20193805)) (node (lf 25681548943) (lf 8455127409114136) (lf 25681548943) (lf 25681548943)) (node (lf 15192072721) (lf 7191381591232576) (lf 15192072721) (lf 15192072721)) (node (lf 34288819943) (lf 34404324364) (lf 34288819943) (lf 34288819943))) (node (node (lf 55915157) (lf 16518886776856) (lf 55915157) (lf 55915157)) (node (lf 98999) (lf 7472301445513240) (lf 98999) (lf 98999)) (node (lf 25473609) (lf 28355598344) (lf 25473609) (lf 25473609)) (node (lf 66973427) (lf 8386959566732326) (lf 66973427) (lf 66973427))) (node (node (lf 18979) (lf 51179578) (lf 18979) (lf 18979)) (node (lf 8950050333482142) (lf 8879677144858654) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 120551) (lf 16247770109988) (lf 120551) (lf 120551)) (lf 9024756338244798))) (node (node (node (lf 51726981) (lf 212301) (lf 51726981) (lf 51726981)) (node (lf 11818533) (lf 11564224630800) (lf 11818533) (lf 11818533)) (node (lf 31863445189) (lf 8457466824130606) (lf 31863445189) (lf 31863445189)) (node (lf 65918635) (lf 8174200038640648) (lf 65918635) (lf 65918635))) (node (node (lf 27821153927) (lf 213375) (lf 27821153927) (lf 27821153927)) (node (lf 17063465) (lf 8878027072098328) (lf 17063465) (lf 17063465)) (node (lf 108115) (lf 8458431312731200) (lf 108115) (lf 108115)) (node (lf 8953355323415726) (lf 34421659660) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 48049799) (lf 16518888349726) (lf 48049799) (lf 48049799)) (node (lf 5660817894048293914) (lf 14176638508056) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 114397) (lf 29969360908) (lf 114397) (lf 114397)) (node (lf 33355371) (lf 17623369175082) (lf 33355371) (lf 33355371))) (node (node (lf 30781297317) (lf 16518897262656) (lf 30781297317) (lf 30781297317)) (node (lf 5840188786643076100) (lf 6767379195386920) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 28625445) (lf 15349989276714) (lf 28625445) (lf 28625445)) (lf 209815))) (node (node (node (lf 9808654857) (lf 212315) (lf 9808654857) (lf 9808654857)) (node (lf 8199096845) (lf 7261194137665552) (lf 8199096845) (lf 8199096845)) (node (lf 6020685853485732934) (lf 7190830493237302) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 32408721069) (lf 17620139024392) (lf 32408721069) (lf 32408721069))) (node (node (lf 4464141) (lf 21915287568) (lf 4464141) (lf 4464141)) (node (lf 10703754298415144) (lf 11977605274648) (lf 10703754298415144) (lf 10703754298415144)) (node (lf 8600133718083732) (lf 17480549986368) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 32409244369) (lf 11427313110036) (lf 32409244369) (lf 32409244369))) (node (node (lf 10765) (lf 13217267744812) (lf 10765) (lf 10765)) (node (lf 17062723131) (lf 17337741799448) (lf 17062723131) (lf 17062723131)) (node (lf 25475661) (lf 31999187980) (lf 25475661) (lf 25475661)) (node (lf 13378666925963324) (lf 16386402865212) (lf 13378666925963324) (lf 13378666925963324))) (node (node (lf 31050257063) (lf 14595960645708) (lf 31050257063) (lf 31050257063)) (node (lf 19172871) (lf 13216719601704) (lf 19172871) (lf 19172871)) (node (lf 27577927) (lf 29981968444) (lf 27577927) (lf 27577927)) (lf 198949)))) (node (node (node (node (lf 69253) (lf 208177) (lf 69253) (lf 69253)) (node (lf 44388005) (lf 17487010528368) (lf 44388005) (lf 44388005)) (node (lf 31329718921) (lf 12530055408684) (lf 31329718921) (lf 31329718921)) (node (lf 16270021161) (lf 16246167885892) (lf 16270021161) (lf 16270021161))) (node (node (lf 7048439726935172) (lf 199021) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 29122063) (lf 8882973800718352) (lf 29122063) (lf 29122063)) (node (lf 15192072783) (lf 25795002426) (lf 15192072783) (lf 15192072783)) (node (lf 122479) (lf 13078996995084) (lf 122479) (lf 122479))) (node (node (lf 75283) (lf 13214558224408) (lf 75283) (lf 75283)) (node (lf 64309909) (lf 13764315345944) (lf 64309909) (lf 64309909)) (node (lf 114375) (lf 28485664852) (lf 114375) (lf 114375)) (node (lf 34021435093) (lf 34402760740) (lf 34021435093) (lf 34021435093))) (node (node (lf 17055257) (lf 14044993460278) (lf 17055257) (lf 17055257)) (node (lf 34276212407) (lf 8949358694788126) (lf 34276212407) (lf 34276212407)) (node (lf 12391577405141072) (lf 15972888006676) (lf 12391577405141072) (lf 12391577405141072)) (lf 6885977045520137278))) (node (node (node (lf 9703941) (lf 209815) (lf 9703941) (lf 9703941)) (node (lf 14376787499) (lf 10464719286288) (lf 14376787499) (lf 14376787499)) (node (lf 54367883) (lf 16515789275180) (lf 54367883) (lf 54367883)) (node (lf 16524007542952) (lf 16236078438408) (lf 16524007542952) (lf 16524007542952))) (node (node (lf 10615529999) (lf 217465) (lf 10615529999) (lf 10615529999)) (node (lf 32128196263) (lf 6063277284020248) (lf 32128196263) (lf 32128196263)) (node (lf 32401366733) (lf 8458018995867712) (lf 32401366733) (lf 32401366733)) (node (lf 34288819887) (lf 31165806604) (lf 34288819887) (lf 34288819887))) (node (node (lf 6565383) (lf 17343520503832) (lf 6565383) (lf 6565383)) (node (lf 50687641) (lf 8879676339552280) (lf 50687641) (lf 50687641)) (node (lf 23368217) (lf 15346490689544) (lf 23368217) (lf 23368217)) (node (lf 64868023) (lf 8390120662685734) (lf 64868023) (lf 64868023))) (node (node (lf 84643) (lf 13770118172736) (lf 84643) (lf 84643)) (node (lf 33343) (lf 8950870523287582) (lf 33343) (lf 33343)) (node (lf 124651) (lf 14522670142502) (lf 124651) (lf 124651)) (lf 34560932545))) (node (node (node (lf 10231303) (lf 216399) (lf 10231303) (lf 10231303)) (node (lf 8199099941) (lf 6767238535206928) (lf 8199099941) (lf 8199099941)) (node (lf 31867640517) (lf 14042152343598) (lf 31867640517) (lf 31867640517)) (node (lf 15195231821) (lf 13074970474504) (lf 15195231821) (lf 15195231821))) (node (node (lf 23529856651) (lf 221567) (lf 23529856651) (lf 23529856651)) (node (lf 29655599) (lf 11840166320152) (lf 29655599) (lf 29655599)) (node (lf 124627) (lf 8458843629594688) (lf 124627) (lf 124627)) (node (lf 29679213) (lf 11426507803662) (lf 29679213) (lf 29679213))) (node (node (lf 40185481) (lf 17480961031198) (lf 40185481) (lf 40185481)) (node (lf 16794286651) (lf 14588955371544) (lf 16794286651) (lf 16794286651)) (node (lf 113307) (lf 29974088716) (lf 113307) (lf 113307)) (node (lf 66976507) (lf 8390122273298482) (lf 66976507) (lf 66976507))) (node (node (lf 60119717) (lf 26222850112) (lf 60119717) (lf 60119717)) (node (lf 27567426181) (lf 12529508576296) (lf 27567426181) (lf 27567426181)) (node (lf 62247653) (lf 16246161070122) (lf 62247653) (lf 62247653)) (lf 206089))) (node (node (node (lf 4758337233298133508) (lf 207763) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 45438116) (lf 13213498376208) (lf 45438116) (lf 45438116)) (node (lf 6020685853350202382) (lf 13218598649910) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 34020383461) (lf 16374323223564) (lf 34020383461) (lf 34020383461))) (node (node (lf 21242383) (lf 26210267152) (lf 21242383) (lf 21242383)) (node (lf 10703754297888784) (lf 11977615236120) (lf 10703754297888784) (lf 10703754297888784)) (node (lf 45591) (lf 8458432386473032) (lf 45591) (lf 45591)) (node (lf 34557254353) (lf 15962810120212) (lf 34557254353) (lf 34557254353))) (node (node (lf 9998691924977676) (lf 23128240172) (lf 9998691924977676) (lf 9998691924977676)) (node (lf 8740691487) (lf 6766965536346142) (lf 8740691487) (lf 8740691487)) (node (lf 32815701) (lf 15346492262414) (lf 32815701) (lf 32815701)) (node (lf 34560404205) (lf 34422185020) (lf 34560404205) (lf 34560404205))) (node (node (lf 6415535501558918) (lf 17482178690124) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 60661447) (lf 14041347037224) (lf 60661447) (lf 60661447)) (node (lf 62771943) (lf 31730751548) (lf 62771943) (lf 62771943)) (lf 208165)))) (node (node (node (node (lf 99973) (lf 208179) (lf 99973) (lf 99973)) (node (lf 61166247) (lf 5921439209238544) (lf 61166247) (lf 61166247)) (node (lf 8177644761352328) (lf 17477865600044) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 6489413298765205544) (lf 34420670056) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 11278859) (lf 197999) (lf 11278859) (lf 11278859)) (node (lf 8468059663) (lf 6414433812757528) (lf 8468059663) (lf 8468059663)) (node (lf 15187876425) (lf 17480549957690) (lf 15187876425) (lf 15187876425)) (node (lf 17074804303) (lf 34403273740) (lf 17074804303) (lf 17074804303))) (node (node (lf 22293011) (lf 14182424550424) (lf 22293011) (lf 22293011)) (node (lf 10911423350197270) (lf 20426290200) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 102039) (lf 32243769440) (lf 102039) (lf 102039)) (node (lf 66448101) (lf 17615046595622) (lf 66448101) (lf 66448101))) (node (node (lf 33305) (lf 26220228662) (lf 33305) (lf 33305)) (node (lf 25683648159) (lf 17475986551838) (lf 25683648159) (lf 25683648159)) (node (lf 54887) (lf 16797521733652) (lf 54887) (lf 54887)) (lf 34560929519))) (node (node (node (lf 9710085) (lf 202053) (lf 9710085) (lf 9710085)) (node (lf 23533541003) (lf 10877019896848) (lf 23533541003) (lf 23533541003)) (node (lf 14651005515) (lf 6767929756511278) (lf 14651005515) (lf 14651005515)) (node (lf 29152811) (lf 7328538151626760) (lf 29152811) (lf 29152811))) (node (node (lf 4866635141830415366) (lf 211325) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 16380782793894) (lf 6766964731039768) (lf 16380782793894) (lf 16380782793894)) (node (lf 32401366673) (lf 7262025213843520) (lf 32401366673) (lf 32401366673)) (node (lf 34288291535) (lf 67139596) (lf 34288291535) (lf 34288291535))) (node (node (lf 14429703) (lf 13215362729502) (lf 14429703) (lf 14429703)) (node (lf 86681) (lf 13764321644568) (lf 86681) (lf 86681)) (node (lf 56988313) (lf 18275399688) (lf 56988313) (lf 56988313)) (node (lf 25854794590312) (lf 15965762910250) (lf 25854794590312) (lf 25854794590312))) (node (node (lf 84517) (lf 14182435036224) (lf 84517) (lf 84517)) (node (lf 35395) (lf 21237907486) (lf 35395) (lf 35395)) (node (lf 8530729332999330) (lf 15349988228134) (lf 8530729332999330) (lf 8530729332999330)) (lf 17695063007424))) (node (node (node (lf 43848327) (lf 214357) (lf 43848327) (lf 43848327)) (node (lf 14645746219) (lf 8948807059921936) (lf 14645746219) (lf 14645746219)) (node (lf 16247379040970) (lf 23385391150) (lf 16247379040970) (lf 16247379040970)) (node (lf 16806894125) (lf 34395420680) (lf 16806894125) (lf 16806894125))) (node (node (lf 27829026447) (lf 13423689620496) (lf 27829026447) (lf 27829026447)) (node (lf 29645353) (lf 7259820821862424) (lf 29645353) (lf 29645353)) (node (lf 6128983214411523140) (lf 16518473629760) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 29678185) (lf 13075775780878) (lf 29678185) (lf 29678185))) (node (node (lf 79387) (lf 22573764643) (lf 79387) (lf 79387)) (node (lf 17070637) (lf 8951419473799192) (lf 17070637) (lf 17070637)) (node (lf 108235) (lf 55343116) (lf 108235) (lf 108235)) (node (lf 66975467) (lf 16380765699132) (lf 66975467) (lf 66975467))) (node (node (lf 7392742919) (lf 17480969944128) (lf 7392742919) (lf 7392742919)) (node (lf 8036632798268098) (lf 13216704918568) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 64346853) (lf 34418283562) (lf 64346853) (lf 64346853)) (lf 206095))) (node (node (node (lf 27017941639) (lf 217441) (lf 27017941639) (lf 27017941639)) (node (lf 31720821924) (lf 7261743893483536) (lf 31720821924) (lf 31720821924)) (node (lf 7825252091006094) (lf 14043226085430) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 34020383405) (lf 11702186289164) (lf 34020383405) (lf 34020383405))) (node (node (lf 8717) (lf 13422886408216) (lf 8717) (lf 8717)) (node (lf 10770410849977362) (lf 8948808133663768) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 60999) (lf 8954174695340104) (lf 60999) (lf 60999)) (node (lf 17624595028176) (lf 17623363407892) (lf 17624595028176) (lf 17624595028176))) (node (node (lf 25677346447) (lf 26218099758) (lf 25677346447) (lf 25677346447)) (node (lf 8471211551) (lf 11840981587998) (lf 8471211551) (lf 8471211551)) (node (lf 64093) (lf 19080706062) (lf 64093) (lf 64093)) (node (lf 9024618900871388) (lf 17620154753092) (lf 9024618900871388) (lf 9024618900871388))) (node (node (lf 8104935922943110) (lf 16521179750484) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 14114132549) (lf 8458840408369192) (lf 14114132549) (lf 14114132549)) (node (lf 62770887) (lf 67151420) (lf 62770887) (lf 62770887)) (lf 207143)))) (node (node (node (node (lf 99975) (lf 219447) (lf 99975) (lf 99975)) (node (lf 31317117577) (lf 10464703033360) (lf 31317117577) (lf 31317117577)) (node (lf 20748875) (lf 7472304129867820) (lf 20748875) (lf 20748875)) (node (lf 31333388969) (lf 34421718636) (lf 31333388969) (lf 31333388969))) (node (node (lf 44906123) (lf 218023) (lf 44906123) (lf 44906123)) (node (lf 14910508559) (lf 7188490004479000) (lf 14910508559) (lf 14910508559)) (node (lf 15187876369) (lf 31506490) (lf 15187876369) (lf 15187876369)) (node (lf 6597218146260130862) (lf 15965762901004) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 28628560531) (lf 21917384728) (lf 28628560531) (lf 28628560531)) (node (lf 48064167) (lf 17475181245464) (lf 48064167) (lf 48064167)) (node (lf 25473621) (lf 34124394592) (lf 25473621) (lf 25473621)) (node (lf 126583) (lf 14315952306214) (lf 126583) (lf 126583))) (node (node (lf 49729) (lf 28505319482) (lf 49729) (lf 49729)) (node (lf 13219822918814) (lf 7472302250819614) (lf 13219822918814) (lf 13219822918814)) (node (lf 120549) (lf 28362962980) (lf 120549) (lf 120549)) (lf 34291441343))) (node (node (node (lf 43324037) (lf 216393) (lf 43324037) (lf 43324037)) (node (lf 8245123388097674) (lf 10877036149776) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 5984022775292528652) (lf 23379080238) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 65919723) (lf 7329637663262728) (lf 65919723) (lf 65919723))) (node (node (lf 23526186635) (lf 219517) (lf 23526186635) (lf 23526186635)) (node (lf 12343849) (lf 7470652178059288) (lf 12343849) (lf 12343849)) (node (lf 32401363601) (lf 8880506341988416) (lf 32401363601) (lf 32401363601)) (node (lf 8953355324476622) (lf 34414305292) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 48050839) (lf 13770109259806) (lf 48050839) (lf 48050839)) (node (lf 8471737899) (lf 14039199553560) (lf 8471737899) (lf 8471737899)) (node (lf 42571) (lf 15972884860936) (lf 42571) (lf 42571)) (node (lf 25854794059864) (lf 34404333610) (lf 25854794059864) (lf 25854794059864))) (node (node (lf 5263725831013024772) (lf 25812582464) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 104131) (lf 6767241756432424) (lf 104131) (lf 104131)) (node (lf 27576901) (lf 22838802474) (lf 27576901) (lf 27576901)) (lf 34560139456))) (node (node (node (lf 6977933276680327) (lf 213335) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 28596773) (lf 19352548368) (lf 28596773) (lf 28596773)) (node (lf 14919441995) (lf 24452822070) (lf 14919441995) (lf 14919441995)) (node (lf 6561611630829410348) (lf 8177086256685064) (lf 6561611630829410348) (lf 6561611630829410348))) (node (node (lf 7259959083209862) (lf 13213484482576) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 29655593) (lf 11840182573080) (lf 29655593) (lf 29655593)) (node (lf 8600134121530564) (lf 16518475735104) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 32409246441) (lf 34396993550) (lf 32409246441) (lf 32409246441))) (node (node (lf 41760403) (lf 16518890971176) (lf 41760403) (lf 41760403)) (node (lf 97855) (lf 17475181264920) (lf 97855) (lf 97855)) (node (lf 104091) (lf 28371355660) (lf 104091) (lf 104091)) (node (lf 13378667733375068) (lf 16244131530812) (lf 13378667733375068) (lf 13378667733375068))) (node (node (lf 5299825134215644166) (lf 16519569137736) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8036632797480068) (lf 7190828614189096) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 64342693) (lf 25526303804) (lf 64342693) (lf 64342693)) (lf 220445))) (node (node (node (lf 27017941637) (lf 202083) (lf 27017941637) (lf 27017941637)) (node (lf 16539179) (lf 14038125811728) (lf 16539179) (lf 16539179)) (node (lf 107089) (lf 24459132982) (lf 107089) (lf 107089)) (node (lf 31869737645) (lf 34398545932) (lf 31869737645) (lf 31869737645))) (node (node (lf 41489) (lf 13423691717656) (lf 41489) (lf 41489)) (node (lf 63792787) (lf 7260508016634904) (lf 63792787) (lf 63792787)) (node (lf 111315) (lf 27411923020) (lf 111315) (lf 111315)) (node (lf 8813030826419378) (lf 8174203796737060) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 15281266963598) (lf 14594747181102) (lf 15281266963598) (lf 15281266963598)) (node (lf 17062196767) (lf 7471065300229150) (lf 17062196767) (lf 17062196767)) (node (lf 33880910028) (lf 16385203297294) (lf 33880910028) (lf 33880910028)) (node (lf 17419646130396) (lf 17623379136592) (lf 17419646130396) (lf 17419646130396))) (node (node (lf 14103629349) (lf 32263430240) (lf 14103629349) (lf 14103629349)) (node (lf 5912387943877872708) (lf 17477328748584) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 8671741968485542) (lf 15350799829054) (lf 8671741968485542) (lf 8671741968485542)) (lf 203051))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43d8fc917cd1763ee452b43c90f645843bb3a18ec50dfc2c20be43732bc879627040772fe8bf628d406f3228d81005ce5a3d240130d88bfa7fc400b3c09c7e80185f213d9f8e7268f0271f834e0df8012722800a72f84128028fce4598ff6408806e17d8016800862901bcf0271f800a72f84128028fce4598ff62cc8529002cf0271f834e0dc800a2dc8ba60e0807672d400b0dc85f201b9c6e0ee9f8e7268f0271f834e2e685f600283822e586b92e6df8e7268dfa1aec61a73243bb0dc8f0271f834e40a9132400852a2c983b914ac012722837e17c84f63c09c7e0d3846618a406f0dc8012722842e2fa8f0271f834e01b9cc23148dd6733437b11c8b6d0dcdcce72985f20dc9cb21d68fd645290561ae852a3f391663fd8012722842e2fa837e13d9f8e7268f0271f8c523759cc20de862b72585467ef452b2e78ba27f89cc1118d0f63ed437f0dc9cb21d7837d004cf0271f83f67e39c9a0dc9cb218a85f213d834e8028fce4598fe240883b600485ed0dfc5f20dc9cb213d9f8e7268f0271f834e1189c6a0df9c8a15885467319c9631b84663fe916a40485ca17583f21048d962e6437f18a83f61729016452852a0df4b9b72f9f1e1c4cbea7fe44633c09c7e1189016403914a4598fd6416a00a0fc83f61049c8a72f8bea0d8815a17c837272c84f669e82160b9871218983ea02d830251b446317c84f63c09c7e17285d60fc83f61048d967229cbe2fa8c522dc8b9e2e99f1e72d854a01d84627254b2b2e78d0d17cc37272c9f8e726867a729452b2ca834e40985f10dec34e1a284a67e643733c09c7e0de9c9612383710dec37a3c09c7e15083f672243730de8f0271f834e0dc914a3ff83f6722855e156a0310dcc3723f58f0271f834e0eee00e0e043734099f8e7268f0271f834e2ca837271b82227fa85f50dccf0271f8b967328b9a72d837a0dc8b2613d834e0229f662199c5604b846a40190de3e981560de8f0271f83f60739fba722437b3c09c7e0d3837a7228542157855a7259cc671a848e8088ffe4528fd6802437f0d38fd63fa837e00083b50dee03e0ee9c963c09c7e802837a3f39c6a459856614a9cc580fc3ba7258f021239c7d0eedf8e7268f0271f85527318bd60ee8fe24598fce801a00b3c09c7e0d3a00a0dd603b1729fab7ea8fd180dc13e2b160130daa01122dcbf232288b60fb452b31b852980cdcc671aa02331b853604c84690dec09e149834e80c83be2c88b2e0dea0227f960330d38fe23f9916645a8fce3fe837a2c99fe580bc33a560602b0cc948d7f9c132149846914ac52a2f59fe5809d6ea0c59841808d5063f3601f1f588310ffc3fe722601b1f680511e4c76e26a8791118c34e12381321188ffe4528fd60e0601710b9fb500dc36a2d38b5e0fb80361805f1b31b9f19804c03201083ee2d48601803cf0271fa00b0199c557e3c60a7e3600712e9c55800c34e12384617ffca6628d5ffb2e78c517fdcdbe3155ff302e83e9443d14a4435fef31e8d097fac6827295fe70d58fe23fd83be00384693e8d16a3e85fe33ae9cc97f7cafa3bd5fdb462914d7f5c71e3605fd307385c97f3cfe24599fcb40385c97f1cbb634243bb0d484f60ee83be18a809e72c854e71a5fc37e485d97efc1da71a489f227888e2b15f8f71b9f8e7294f0372986127e39c6d3bccef22a68f017eec55a71a5fb72fa8c511efc7761ef514744c91457ecdfaa4484d1b31a835604b887a3465faf02c83e57ead16a4045fa70f783e200c8b4e1214d1b34684697e8d1663f85f9f2f78c513e0cf823fa510b4028f8f2cd8f8e4425f9b31a846531fcc7e3208ac57e5c5ce7e4cfe2459900d7e3c2da71559f345a8ff93e1cf8640a59df1dd808e2f087b5676cf363de59d31dd808e2f087b9541d1663fd55032bc88a122dc03211f48ab22d8a9622a54fb44a94f74378fa541bd14a41b54ef0d7808e2f083a153ad126447d14a3f5406f2e3806e0e050ff32481421204fc33e090fe2cd4d1b32e8ff6459911d344cd122cf8d1924fc35602785260ef41bb4628fc106dc1b600c81b9249c92653e94ea24b8902541492724994ea53d890a53b492724999da24399dd249c93e24999d153ec94a24c891a67c54eb53e950224594e97e2c09a2f483bd7e1c13a32184857e0cbf231e8d917dfd15e41fd13e41f4c633788c5f3188b3a3175c8310183f67205f4b2c49f497dec54a6aecc8a3615ab76ad9aba28d5f77323847d7dccb161d39b457dbdf3a0c19f6b0b0805120dc7d61f683ed20ac83628188297d9c77626e8bba1ef5f634398c3345d90a930bcc322c88c2d7d7c2c20515f5b45d90e57d5c83e21f5f5321788f93cecb1628d8f3a2b15f4f2c487d2213895a23b5f4b1f488f57d1c84e2284d8f3228485362cd8e2d38d897d0c13e1205f3f2f18c6e34f5f3b0a082be0c15f3715883ed7cccba23135f2f3348cf62db5f2b1a686ae6095f273358cfa2db5f232988e717c7dcc63679cc17c6c35614c867e1195f170d3837d) (ReplayFast.packedGroup 6 0xaa8a2e20c49c75578eee613984a61490b260f8b162bb92ce4b4833a0c5949e5ba9c6e60886aa2718b0229482766088e8a3b1917245d90e62c788fe4548b164b392d28378e46606873639f82fa0c0837e3008c260af818660ca052014a0e20228829271d81209d89964b3955e380824e19589c60aaa0e272c981a2a780e260c98360ea82f60f7892a0809e3d837ca5283760f33918e7142cce122648a522bb833a0c5949e5ba98221aa8e8a3b1917245f917643d915242c89b608aa0e260c8c2639f585343c985261060df8248ec55dfd15239a50ab3908e862918e1239c915245d90aa45c977d614ceee3dc984e61498220c596ea1aa92ce4b4833a527a0de71b9eb219587417f6c91283550937f690913a9cea63a88b6d82aca9e2b08efd41ed15a41e4fbf4188fbd3bbceee82aa0a1839c97e83060e309d81060aa60a70c4a0a544fce9e1ce913d82ad55e3bb833e0c483365bb94a24b592da71b858e6054feb3d68e9e3fa606f3908e921b3a02739e914e461d18a2c291863c450274529025412ce922c286f23928f112e5cb964125c6f09d8b1a06482f60af82c2611e05208155a309d8b1a06482160bd80e203c82be7da4eef3bb90f3568984141ccdba2338c9a71b4eef3bba0253e2cb163568f463d38a2a396873e0669f993bbd84283898523a7984a2b58eee3d6a0aa55798463078a522c082762c690722af8f8a60c9cb660e891e2c790e243c918a43d90924589f5a39e981a38f89ee1cd8f560c08d1e05688d972dcb1a1f4896a72d4f8b3078a522c08b1a7ef90f243d91627d6981a1cd83020648f897d6ce4639e50736118b1a55782fa1ce8f8b16598113bbd84a2948ad62c0a0e26148e9e55780166068e463bb8c1e39e915645690ea2c7833a3e2891e527819660e4eef8389852611a0aa3a782767d68eee29b81060aa861a3bd4eef3a7a0ee60e9f5a61280165578a522c082762c692ce4b49832309a0e61f18eee25e983620f9072462909223488ce0568d1e0c082f63d1873a0af82c22828a2a39583e281482aa02fa06d41cd0721ff878660f9ff329a9ff13bbce9e83b983a83c8eed005cb1a1cd80153bbce9e83b983a60c87c6612955e3098eee34788ce424918a41c8806030821983cc83a20f983633a88ad3bbd84a55798323098e9e2c692ce3d18f4e3968e561ce981a60483e20ea9e5a3168cde38b8eed83bcb1a35681963d18a2a7e65f5b09d8b1a61292ce4b4955e2a78afa2bd82f660d983e0568186065817a60ea0ee60c8a6e04182aa0919f5983bc83e2418a522c08c261e187c61ff88d283ae0b641c60e723f892a244983660e8cea21388ad26cc99226c60e3610984a608955e3908e922c2a0e246291863c4a0de82a60e32948ad63908b0a45390e239e8b1e0ce88fe838949d837c27683760e3309a0c260c60df2c686be1be83020649811836c7867bc60d71f18805834c7861ff4f8b24d8942247983660c9f4e60e401b00690de3e25ff338c9ff1833c106832c97e08560c71f49ccd830c10608660bf28b82a982ed0f642c60b74629091400c36640060b31c1a09944fcb1644f60af27789da18e5c972659c950dcc9960dc60a30cfa0a144fcf5a3578f4d44ed13e44e60ab0ce949d26fc7a226f60a70cf96ed828c32e56d5ff32658af67fc609f2be8ef9826c3aa18e55a30cc95a1825c9967fc609339ca06b81a9171823ca622bb899208c8e1226da08b8158e71818c99208ca061821c2520908051820cc1a201607f2bd8efd81ec84e2b160773578f7d81cc50a767606f0918051816cade816606b45d9151816ce8639089922918e128165f8f7e38e69819c992818ce1226d605f29a9cb1410ca9e2a39041816c9b642a90b245d90f6454918e45f8e6a3c38d9a3af605730c9151814c0f20388051813ce422fd604b18da0471a39036810d176412603f264878626b4fcb3a18fc940cd18a40c4d6b35aa00d80ccff645350bb46290ba27e600f3938e562db600b465909f44f909d801ccea800c97a22b5ff738c8af63bd5783291977f2bb89923848ec60b489b5557d77e5e0833219a955d5dfd77e0cf97817fcc24e2715feb2969fe33068e797efca4e2508b1d7eec1967d35f9b25b88f57e3c9ee2015f670669f4d7d6c23a0145f1f2b08ef540ed15a40e4fb34568fb1733cd5a23a5ccb2c5872a3d28ac20be5cc73ab8eaa2db5cc32678eaa37f5cb706588ed72cc9962bc89c5726c9962715c971e589bd722cb9e3425c6f20e88b171ac99626f5c5743d90f12cacc7a36f8b29049cb161ce8d5e3d44123048801e0495a7b2f78b9e7fd513335a8d722db50af3a2869e3b1505b3508d4e2db50572c6871a410c28a0be502b0b0817a0bd50234189041401cb9642a5003321847d3fed0e23fdd18a4614feb2be8cea3be4fe31ac83b93f5cb0a39286da3c44fcb2c28e4a1c28f113eed17645c4fb742a8fa745d90752fed15a42b4bf72c28e860ee8f122e6d1722e5d1764634b332f78f451aedf5a45c462b)) (q (ReplayFast.packedGroup 6 0x2f8cbe62f88a3588bcaca26d4a575a98a5668761db2e8a1d986fe1be0a651874618b1d0c6d72658b831a52f622b2c68b161d45c472b2a08970fdc3e3ae9c45889c78626c583b3a1983a3c462237158b1d887ce72886c52a2c762173908e46585519f3908e466415023408919d884ca0e0be620f7c8a20b80c9049881cff641259f367c9011880c7d2259883187fce2e3bc61fb3578f517d1ccea7d161f73a186fe60c8b9a3c45f9b3569f9987ccd5e3d3518746190e187bcafa33a88a187ace1239c61e70088115878cd263c661df04e8051876cb9e3bc61d706b88f97f1cc867f161d33a486fa3c461cf43e9f21872cd62871c95e23c61c31df8ac586fc0c220a5f8b82d9f8986ecd5a23a61331bea13186dce4239c4c4730f8c462db61b331e8b6d86bc56236161ab35b8d662db61a72ec87b5868d2d226b619f39a90bf42f9161866c14e32a9d8d460d05246061971108de5864c7d223a5abb1559ab9608ccde608618f20f90c5862ca0a28c82a9861ccea25e8df5860cabe22b617f1f1916582ccaca28f892a1e1a0b185ec7ba2ec88ad85dc19e069805117bc0b217b61733099f5985bc196085616b8508efd7d1c95e7d15f8f0328c267e361673929fbd83dd07a43ea0f5858cbc21ef50ef42790ed43cc90645949c743c866e271615f3008e69856c8261e089b1855cc7a34361531cd82f9822e08a26d614f2c2826239290be4668f0d852c8ce8028f0d851ca320be61432ae88b184fc082045613b39687363d561373a1a12b390a12984ccd263c5612f3a18f0d84acd223c361272148b6d848df2e21488a117ece5217e8dfd847ca863c3611b1e98825845d18e3ee9831844ce86843ce423c35087264883220a87c21e0908630c89ad3edcfb626b610b3a4a1073908f11840c7d223b60ff21588a583ec7c623460f73848c1a7e360ef04282197d8df6226b60e30bf8a322b08f55837e00a23360c7236a00a3c560b326c8c32818d0e62c7549f2b6878652789b1815c7c682060230a080517f9ce427efce863c45faf2af88f97eacbba1ed5fa781589ad7e6c84e23a5f8b1f188d97dccd2a2365f6f7c59faa1775f3720f88d1720c28208950d32fc83ed006c01a43458332bb8e8a1aa8ec5462cc8a12051773a78f4545ad8323d1516720f88cd456dc6a02287b5455c84e23b514b34987063c6513701e808227050732c1907144bcad28374f8b83b8f89448cb1a7db50b329b90b1446ce4a82c4d1b12c8d19445cb1a7dc5107259a0c543dcb127e64fe32bb8fe1418c3667e948b70d49fe51e3c36622d476f1009c8117dc40a7e243b70d483b517bc3627cd435b0d685f511ac35a17b43bf0d483bd0d5c35611a44670d584650e0c76e1e3434f0d38381234cb0623449b726489b526bc99226b4b1f2c08b1d3c4cb0a3c442eb2c382e93c5cb0a3c54f0f2c28f0d3c7cb0a3c748df2c188dd236cb0623648cf2c188cd235cb0623543770d38375414d06241450cb43d90c942fd0f642f508343d90813e6d14a3e6506b45a90693f4d16a3f4510345a912127ed15a27e50fb456915531dd17631d50c345d90c1423d17642350c746290c5411d18a411505f4179135437d05e445484b4378849429d0de4294faf4378fad3e7d0de3e750d745990d5436d16644b4fab4598fa931dd11a31d4b374408b35435d0fa2cd50d34418b352a2d0da2a250cf4348a89432d0d62a250c74328a89430d0ce2a249fb43089f942fd0c627e508742f89f9212d08621243c32f483520f05f872c09fbd725ca662bc9c957dec2760be4f1b2c28f197c8ce467c849bf2bd89bd2cccb162cc5f7729ba0e10dfcb1a0df5f530d5a0217d0c3627eb5f3b0d99f8520dc36220d5ccf2fc9f79730c3667dd5c7f2c49f51363c36636347af1dd87ad1eec7761ee4dff2678dfd71bc3667d0422726882250e8c35e0e843eb0d883e90fbc3620fb44770d984750f9c3620f943e30d883e10f7c3620f749cf26589cd270c99627049cb26589c9218c77e21847b31dd87b11edc7761ed48ef2c488ed121c366121447b0d98479120c366120447f0d9847d23ccb1223c48eb2c488e923dcb1223d48fb2c488f93d5cb163d54f472c58f453d3cb163d358533c09c7d180c36a18043032c683010bdcb1a0bd42fb2c682f93d2cb163d24f532c58f51613ce4e73050ff0d990fd612cb1a7ce584309c82a90c1cb1a0c1583f1f58a350bfcb1a0bf583b80c8e71410c7364105837030829938ac26218e49bf2658e2a26f4b333958b3160cce2a3879059608ccc6803502b2c69029606e0ba45f4fa71f19f562008fa642358132ea8c555bac3aa792549f3ed87fd4b4e05639d49c727190f145cc17a061805128eca622bba061271d8526128eee613955e2718a0628e8a6a29b984260f983230991723df8c5e60886aa7b451736138e1226498222c08b162bb82b61aa8e8a3b1917245b917646290e64328b1e2a288fe244883a73398394b3c82a2098ba22f98c51271c9c661050b325f8106) (ReplayFast.packedGroup 6 0x2939955905e41692a83160c2a4af19b965192acb1a5d0833219b9535929c312925c33e0cd94755b6d6da90fa4955b9cb1a0c496e55b6e4a25b6865292664a31d89bc1926cb1a926a49f1b986da1b3970d926cb162c6a49a63186ca5c7649b2c58b1a1b086d65cb64972c58b1a1d157d700f8b6d5b9c33e5b856db2c58b1a5b68b162c696e65b786fe5f556e72c58b1a1b286ce5b964931c286f25c858972c58b1a61e96fa1bf989518cc54618c6453026a451923c6ee64b648b13d851e1449af618c9b6d921c6f61be9751920c33a5d0647f2c58b1a1b886de1b1972d91ecb122c6a47702981bd91ccc6e0d5646f3688bc630a646b2c58f6914fc09e14fa451919cb162c68749918cb162c6874a917c64e88a645b1bb98815b6d7ae5b686e65ed64572f78b122c58c7a36f8d7d914cbd60ef644f5d4a44b0c599b9895cb162c6a25567ccc6e141813267c6423199a421911ccda2db642319aa421910ccee3de643f1948656908643b2f483bd90dcb122c58c8a2fc8d9190ccb122c58c8a2f78d9190bd7d21aa97ad90acf9a40564274378ff1908e4226cbc30a6cb64232c6a41f5b883325485b2f0c595816c9db2e3ae9b25906c13214099f367c85c9905cb1a5f1a4130c596dd6e9cbf27d046332c48b1a18c49f713d8b122c684fe1459ba66bf863304e80b206f462f18c89f618b640f04e854611f640b123a4070179f1502ec0ba02c88ed8bdcbc68bd63ff04ba3fd8bdcb828bd806586bcc7a2fc8dc6239a1ad019c0667c5640320499dd8ffcc6e14185d267cd9f20d563fb0278bd27e4c50e1749f920ef63f72c88b2e32e63f304b84fa0d5628f1c8a28d8fbcd3a3c553cf1f1891223453cb4f393ca01455c30cc95c123acd521f788e98fac8162e980821ee63e729389122c763e32938ad22c763df25b8de98f6d642725964584cce9284c63d702ca3418f4c28a1c683018f3c91e34889d63c389da27b8b1e43b88cd275d196466909e71588ce2758b1d8f2ca6a03c824a0aa63c7293894246163c313c84791edc0822e988161ed63bf3218bb61368d0d5f6cc1e30697d98eec33255663b70cc954d8b7e3b28b7976d8ecc3160cc95518ebd2560cc94058eacaf62be87bd8e9cbb22ee8ef1818c92a8185c7710484061069c75743dd0e78584ba7575d0f13084b67434cf72be8cf63be63a3607833256644d301e811d12ce3a212c9d321299d0512cc4b213463a37589e1a1289e71782e3a212a84ce78263a3750849e744639f2ed8ef18e6c02201082558e5c3325675e8329489368875e0336f9ff951bd40630693b91a2c68a51b93be24d93b151bc94224a93d51a2d3fe4ee89164f843270c9868a19e9e6d0c9deaa1a09e810c6c31a0c983420c8946d134c4d278063933d787698e3c54a8e162bb8ae96058e2dc6e2b1621b8868e798e1cc8a11e63830c5833a51b637f0cc95c98ded8160cc95958ddd4aa0ca95dd8dccaea05482dd17bcbf217b62473c1a216891636f8db893a25396818dbd45a24d94498dacdf632686aa3b2636703d82198d8cc4a880635f2b38b1d8d6c72a45c63572b389362c763532b3892a2c7634f02189cd884ca9e88489c98d2c08602389c18d1cb3e36163430fb8e562fc8f558cfc796899516b3be916a3bd633b33a8df58cdca7e23363330c08abe28b88f98cbd0fa7fa632b25f8c4a20c63270f38bfd39cce8639ca0323c3632301d83ed1f8d84a8c883064488abe1f888ed8c8ca2e0a188ee21780518c7cabe0c1437329983718c6cf621ca8769837cd3a1f1883e8378f1d45ce2e245c516b3a7982245a63172e784458c4c3ca15a517345c9f6b8b883020bf82867da630f8038f518c2c17e0628051039c0f603980518c1ce8a3b163037318d6b3d28d6a3d362ff04282158bec10a85b62f730a90de3f760631e18aca7d5908e81850771f1949e1ff907642382ce7d562f33a491858bbcaba22862eb04e8d8d063c7e206388ed8b9c15a0c0432754c832650f6267042a265711ce4271162e30af82820be5c830af9c818b7c30a5ad62db0649f398b5c32a54462d32bea2cf3408ef98b2cc2a03591133e791118b1c2be2b162c3241a2bf20f88d58aec32a0cc94b58adc33258062b30ca833254262af33b8ef9808c286808628f06482fd77be28e77b62ab1c8a2a706483018a8ca0a2839cc942fd0be39e629f1da8726361629b2a78a9a1caa1468a5c72a3d262933578de54b4ca464b489b58a3c2d27b4628b3a28caa3b2628706b82fd8a0cbce006627f2d78d0d89ed0ca45f5e871ba844e7a162773ab8f5589cc55611d626f32d8ec989ac83e4326267312897e20a626333b84f1896e25a12384ba12d9d31896e25a74084c2780625f12384be12d9e71896c4961249d05895e256896870e1be970d896d6f21bf9869895e2521bc870a5bd62531c086ea1c1972d88cca5288c624f33b84e1892c19a0856247392960d890e03239e623f40ea23b464904988dcf1a3fecffa2c762332918a625a74be72b689b5))) (q (q (ReplayFast.packedGroup 6 0x1049b7a27d9c2d5cac2da6b0571b136a45615b51173759ff91edcaa22a388161ed81228008c5d402cb162c6900a630994a1c29729402cb162c6900a64286ee5de500b1bf86f25c64f772a38aa222c9b166ac9bea6f88f766f3474b6c9874a0b69ad51d2ceba0b69ac91d1c31649e43d70f596da1d286121868b166ba8f722c58b1a7069b5a1d18642402474b0f58b162c6874a6ba8f7270687461959116697474b18583d65b683f21d2867669787629288642937474b2c58b1a19587461d25a5f69798970c2831659443db2d583da014570b2fa83e9445c7626fe43d71d791161af970a62582e62888a266ba86161838e2e388864a0d883d62db9f2611c84e16bacaa62c58a8e6b8cef69108efd625cb162c698965d397221aa8f726fe58976258b162c6a44d697cb1a695d7420cc9535625c6fe620c316647570b2c58b1a4cd93ae1bf92795c1d73e1e19731445cb162c6a49a445a4925bfe48e5d451179268b162c69712639905f1bf98b9402c3f66de4d1b2e28d193ddc9aa21e93c927dcbea14cc0ae0fa44ff62283165be446b2c699b60c8c3165d342e75b683f211a83220b983e20f785322fa80ae88a9bb10b9c4fe1848616181832211a82e65b68aa62c58b1a2a389f61d387663bd8f760ea9a866da4f772c699020c5971927dc9f66db840614484fa7019c0e90c9b8d27dcb162c6850a894a2566da9b6619e98c514cc51a0c789f50c8c46a13f82e65b685322c68a8e28086161849c9a0c8900a6db9c126c684021019a76701a3ea6ff89aa5bf831662943232c58b1a0c845330fc8b162c683e20f78bea02b861614c83231d38aa62a3866a1d98ef60c845334029bb111ac64e11a43232c698b25c1832257a446b14c84fe184864211a874b6f082d26c6453313f8a222898606919864913fd6da92e84fe937853219386561d283f690887622c6a4e51d2d6da14c864e13f8b162c6874a11a9b6d14cd6da13fa4ba2c58b1a3dd83f66dd85321d3905d14cd6da13f8f760fda4ba6dd8532417db6e14690093ddd6da13fa4de92ea4226cc8f7614c900a6d14f776c0911514cc76693344ff0fc84fe0f883de2fa80ae14c9b4a19fc41a69745330fc8412103a4d113fc3f2193864211a9b46104840e701a4c269d446b2c58b1a11a988292198950c7cbf20f842e70b9a45e13f42e70c7867e0b98eb691a9c190b9d6da0b9831e13f905e2c48b1619f8d8a69584fe193900913fcb122c5831e19f8d8a3ad8f766baa4667109c1a6eb85321d698950c7c2e66bc9ae29199bc25c284fe0c75ae30b99af2193a45e5c25a6302c83dd5c2dbc240284ff14284fe6da86326e1467f0b996da19f905e5c29ae2193a45e6bd850a402570b5b682e619f905e5c29afa193a45e6ec900a1429a621069b716bed6da92d839e0e68b1a2c481b60fca47a029820204e84ea33c8a1e2a38a0219a8616184811e72687be208570b2c6867e2c5970a91e813a13a8dd693187695c2cb1a2c4970a06d5a57142851a6dd570b5b682e619f905e61d86125c29a566a1db0a0b69a9d695c4026a1570b3788219417c3f2417970a6be8bea19383e15c2c3f21069a56193a4c9417c3f202c864e0f7467f5b683f2417970a9199aea6bf9b6219f9f422fa8bf237c82026ec875a625851a27d5bb369d841a7015b637069b031d6850a6255aff3ad8b163dc467f6d8867e6db5aeb5c28eb65b68b1618c813a91e98763dca4bd19fc67e620d88211ae47e11a58832c58b1a62597221c3992d61dd8760fd84026975877698840e6cc570b0b9a4665c2505f0b98b1a2c481b63ad8b16417570b6bd875a5c298961429afe90d9ae15c2daf66ba84fe625505f3dc9b01319cc6632e446b2c58b1a11a98821b996f511acb162c686ca1b397090b9e4620b9a4da11a900a0c7ceb62c5864e3dc831d402cb162c6a2565c2a45a61d446b9188eb65b69bc211a9b6e0fd84066d19c061859c123ae9c1a7028dd691a446b91882e66e39bc29368eb65b6848a7e09c0e7d48ffe4029026417846a7048eba7069c0a91a8d963758dde7019c022319f3d11ac3f21859b46186860e104840e6c69bb293482221a0862611a5f836f096da2c48b1692e9f827028eba1859c11936c5161409b8d0b9e46205682e66bfa43614385166db42e79388eb62c582e61938f710b9e4622c58b1a9369bc289582e65c264db93a8b1a1aaa4d993ac6aa61f64e3918815a5b6a4be92e9afe933831f19386560c78b1a938a4e75be988a0c895d1938c69e6fe431f2c6987a5bd831e57364df6d083f66da64db0c596f5935c0ae0f964d30f883de2fa80ae69f64cf0fc9b5a0fd840e6de9a86932c0ae0f764c7193875192fc4da92f64c302b8bea0f95c3f70f9bf992fdbfa1859c3d92ee4ba138a43290da4b592ecb122c5a4567e0a4b792d9b321049b7192dc4060fd9b49908db321449b515b6e4225b664b30cc9591929c1c602580d1922c86626064172c6a4a56bfdafe146a4896bfdafe1459c0d5b6d6da90564ab) (ReplayFast.packedGroup 6 0x5c74fb720c88262e987bd3e1ce9e3578f5a3d14e7f7a29e9a1a09ec9385c9922b690c1037ca5a2b987863848fb61ff40db3858e0a0d68f862cd400303680020374e6f39b89da39f5b4b3c6a00a8af529b7e98e7d4a5d2964a680516d1c27a03b82a96d0c19a6cec96a8405b333908e92348a1496c9c28a1cb830123dc19a35e88f56c7c97e8bf5b1b2b6a2255c7c6c21b3971d6c5c4068fe4e733908e716c2ca527115b072b9a2896c0ca4e7f8549f290949d625c3126255aff1b6a4916bec4968fc514b39291490a0c2820bd4dfb103a409295e232295484b2989f591dcc7722124bbb2b28df926ecbba26e4fd73a18fd56bdcbde7805af30a2a151441cb16441478f152878d6b7cb0a81649bf29989bd6b5ce921b3a1056b2ce563939cc64168f4d6b0c9967ff5a9f24487c623343bb390a0920ee5a973a4a3cd69fc7761de8b562d18a6669f5a8f2d58b46316994a3145a87888917d3afd18e3ee8ebd69fc822209810a31456e725d96e569dc77669cca6a09389c169adef63679ef9697d6e64ef5a5b36088f9694cac23be546f51b93fd652c97e5b94f7719a8f751dbdc761db9dfe1039c8d642c7761de8a6e20b58770c5830e4754f770c58f755f5c30a4a257a30ca91d55c6c97a5c6577b8f084e15cac95e5c6c7761dfa1ed5b9c7761de810629b88255b6c96e4fdc77e1dea1b94f7ccee3bc53c70c59291445c332488500b0cb92453ddc30a4914ecf4d987864dd4ec34f793c61e193f5060c18221788ed37eca3e2c74d4b3008de526ec9ba1ee4a7b3b08a7a3b34a2304ea27119eca628829f5911ac46a54983325bb446b0c5830a56d400b002867a271846a19f4a033558d4a2db49f722599dd11aca22002867a2718b161858a020e88bb627d846a3dc9c3d280c61219e807e2804a275e88c266324a032898a020aa9a5d2a8c3165d141bf007802206f4a2319b8a21249c47611e80222494a2319e9a5d17dc09e7e443530d485f527dcaa62a38efe18589f613184b66d34a1f0d984822d8805127ddbe212f9b41249cb3e0e847b70cb833e552467b1ed892619ea4161d58b162c687621d785a61259bc290f96e66e1874e10d854e08149271d89ab11edc00a2c6a0a51d2c6422fa83e119fc67a6ac84b66a5467b12e84c26d043db4ae92b281443d7296a0610c6cbaa10f82e701f83a1089c43227d421f125a3fd002d6da0fc83d6193866a087800a185860e61d867e2fa8ba20fa8c5202c82260c6867e1da82e637882150c6da721039b410b9cb1a0c6840e6d182e66ce431b2c69a6a69d82e719e8319089d6da002861608798760b98542137400b08783d60b996da0fc800a13784f261d867e150874a1da400b08783d619382e65b683f22aa8aa62888a262a38a020d7839a0e786061848dfe0899c9a1ed9a72100841a6da9bd60f68bea00284e91edcaaa2a386122809c9a28986060898a222a98dfe0e7839a0d7836e08783d619382e65b683f22a883da13a800a2fa972a10682d6694400b0fc8b122878a020fa803e02c8b6e3338cda7fe87be20b82062608926002841a70943db11c846e0f687b52a8da861009a520b69a591edd7d60fa467f19f9a7e1039b4919fc41219f474b2fa9115087c3d619396da087977a184874a6c582ce6ac474b0b582d26a3421f2a88eb65b683f20f5864e08789f6642866a0b98aaa2898a8e280876691a9aca3758dca0e6860618487b615b857a726822611b80a61d28f752a8d6da0fc83d6193821e27d994a6428aa60b98a8e37e87662a88efe5c69b420b59a9537ed90a2a38aa63bd8aa30f5866a402421f5b683f264283d608787666a7864e02b83ea0b9855a37e977a18483620b98aaa2a88a260e6860608981460f65a9f5b69c2e1019b79402cb1a4029772409c332555500b0c283165ae4dfb2a38aa60f587663bd866a0b996da2878a222c6836611c8542154a4b62ff839e18184da37f9c3e2db925e0c29299087d94a0f5866a19382e65b683f22aa8a265ca8406402821e6d18dfa6db500b0f5866a19382e65b683f22aa8a266d09b6a37ec35e0e6860618480ae08983ea6a7846e0f646332fc83e9087d6da642994a5ca84060f5864e1d582e613d83f21229ac20d9846e402a4b66a580ae18c854a0fa9ade6d48b560738da21759016409821e18282da6b5421f6d586226ce807a37e867a014821e0d6500b64283d61938aa62a386121368efe1d290096b0c3d619a864e0b996da0fc8aaa28984de0d7839a18186120899a866a7c0ae0fa81122fc83da05f85755cadb4a6f586125ca9b1d652c3d619396da6a7836e104994a0b59ac16bad7720c296b96a7d6da0f5864e0db83f6104994a0fc89f60b59a9d652c3f293789f66f5590b185994a6425ad70fc9b060fd84126c289f66c7594b1868a262aa860e08986160f5864e0b996da0fc8a8e280994a3d99aca92d836202b83ea1378b3a2d48b5611b8e3a44d80516b2cdd613c594b185a46a3b784f1642c3d619396da5dec3f26d683f6)) (q (ReplayFast.packedGroup 6 0x868cbb21ef49bb1e193d1022c08a26e619f3919fe91b7c6d61b75fab2709faa7266027390a02581fcafa340a479819ca6e092a3497e6c36a0d886497dfc206086815a23f88d15cbc6e65cb5e8b3d68d5e33a897a37b5bc308d801923dc97608443d3100a4510a3c7d223d40eb03a828e0f4588338ca07d421c19a35890f53f2c7fe1f6df7e7fa427f0c4827e0c599b509fc3122c39bc293c89923848a46625827e0c599ae2fe98d609a8e461f6896225d998a65687c6306a19d1f6ca463848ade1f6995a306a1a11f6ca463848ade0418a6e1f6427f6f0a4f22918e12264831225e827e94183162fe98d63918fca453a0f13f2c26a2c38ff642e8fca1f087c67e699b92fec656625427f6f0897a625a4f22918e122b783122c3810629b827e0c598d609a8e461f6d0863008e6a1f6915208a9e8909fd89629b810693c8a463848ade0c4827e0aa822a8198bfa45e983262061a339aa1a2454878230c8fba939a0660b48a7993cc312625a4f20c5999993cdbc293ca50e3df831219b824e317831666b97da77b5f9b7e6998993cc3126f08656943a5022968af229a866e0939c9a38083165f198d693da4f1943c24e0dc650b33c84f1941c312940c31665647db6a387da20964ff19b97c193ec7c6240880193dd1523ee98326475bc30c4a4f6625831619b865665d99ae5f198d6647826a30793824de8aee0ac8b0e1aa8e8a1bb9bc26c1a1727d6916e45f995a27481ba43282ea20e883e0569b3a66264f70c498960c5866e19599765f198d693d991d826c26a1c0a09993dd3824de9bc285ca0e66565bc33a2826a1aa82b239186ee81285ea2bb914e45481ba40c90463ee82ea18e869260c9bc23b283aa0ec8c6a04c8356383910993ce1727d6995a30090b193bcbb22eb9c6993ac0c283564e732688a9938ca6239190bd937cf4a3d18d5e1cf627328a8a0a312a271936c3721869c95455c96245564d306688ed933c97e20c64c73068c265f264c30cc961992fcb4e34264bb24a995592dce4688750077f990067e464a332b9ed5889dc568f95f731f19f71704c6a63b2549f25d87962294e8f03d82051bfc92e52740db2b68a46264826a3918b0e3099c1285c86fe42f914e45487ca40c8ff630c8636841a2263a380d9927c212086817e029805185cca5a85c649b25e8219924ca46384a0f185ee17a229579716785be5e550af38490ad61ac97a22a54fb05594fa32e4733396873281d46df1b79869923ce2637f648725e821191fd0ca413647b213896222b47db1e087d987aca4687a634b1e991368d2809185fc90285f5f932b79f9191aca5a30687c626490bd887ca52887646725f8df58d8c86e3b257bb2419f35417c70a41742233078c1a5ee40db08880d960fc10e8d84e5f397983d1ebcbb21eb4f8b3d68f89918ce9e3d68f861cf8f49917c7d225a8fb5916ce2e3888b6d2cccb3231361a3291a1a1915cd6223c4e6f3078e6d913cc9221864432439f5590fc38619d601b1dea019527cada306a2265278c3227b91527fa643739687323d56433396873287e642327890c1905cc4a37a640b1239e1d8ffcb9e31363fb20f8e156ffcae66ff63f33bf85fa7c963cf8f398aa16f97918f3c58e16797f18e9ce123b162ff5e4858255762af3958f556ebce9e3d69bae3e1628b38b8e2244c60773d2a0763d55bd73a28ae66f55f4b25a9f4989fce9e3d6a2ad89cc10a20c625720fa0b6431a243278916588ac4e63778219888c3ee1f78bf223e407701d83e9882cb462d58c5187bcb562d98e6261061cf2d18b563135a5b2d5877a2d8877e696608b291a08986fc8fa37488ed858c6be8426153023a161836cc1a83661038e987ad1bfce423a486fe80960bf2068c5d829c96a89260931539f39394ce5e3949f25818ce428418c1e890605b0f783e202d8075800cf6a1da5fff05084857fecb4289f4a773218481221c35e0d984dd220c88229d88857f8dfe21bf86ee6415fe3651870a62f5c433d79c417e9c38613c5f93291a0657e0c0a60445f633a28e865ed5f532918a5a6785f3f20f890634e89d63c65ef732184797a6c9068d75e8b30ca065783c07a23f8219780c0ea08550cf2fe90cd77fe1ce45e5c8f25b88f1711de7e12d9e0d710ce9e3be5c3f358819a23c5c2f2c487d26b05c273d88769704cc262b687861f65c0f04e8579702c78226aa1bd6f5dbfe1a9844e6f55c074118691700c6fa4615bff3a29bc16fac39a13c5be33338b6d6f5d1821a45bcf1bfa1096f0c6a689b5bb33568e9e3d19baf6088ef96e3c9066635b7b3a19185060c7d20605b7724a87867d88b1d6dcc8f223e87d22625b6f1c9a3916dac44e1a45b6744d82a9526c5be1719499631e06a39b572f1b586ca631571f927971e5cb5b6334aa2bd30ecc3a3109cc56d6ce4639098e5610c77a2668a354a6ca6a08f98411f6ca464a643d306283d21f65b572cf8b4e3165b5325ba2496d3c7863099ef16a3ca0682f47db1f680bd642c1066a399095c7c6ca) (ReplayFast.packedGroup 6 0x4058f8214f5e0b1a6a51d773c5462fa9f41772cba61ee5d071228d0d53accf222a40b700483ea02d8a350d3d4ea0d35d03205a5c573ac33e5db547351c83120c383165355473925a48251c5ce77399d020b382d20fd9d19739dcea73982d67725ceb73a82d60fd9dcd73ac3f673a5d030b382d274144b300c802204444af12c9e0a13584ae74042a73678c65048c2a62078121957c28a957a5cb2b08305971cba631662871c8a285970d7f6970833256265c35fd866a0cf97cd96fc72a8e44217065896e08565bb4388ff684c65b7080a5b30af82f596bc1ae6c9427b09e81860bd60670418a6e2bc87960dc8976819882608fa0fe80665ab96a94560cd965196ac33a0cf9441969dcae1fd9ec1968c85a23e659f0939f75966cc02886ca52886659704e8485428d05242862ff8bf858e1699815964c91e887658f2948c1a7e1852a39a658b1aa8e8a44b6587391912d960d83295fd17a43ea1e995ec13a11d65773698da27bf5b6729a824a6d942eb8148219085c27640a82f608582be81442bb0ae826a1bb82e995cce9e3d680158f5c09601681c60354dab2dd8bd21fe8daa30a5e1b2df83520e0906a3f95d137869d11703c47a70384818d0e3428f582860c1609729aa0958d2ca668d2656f3238481019c412019653f027850e0ef5e1b12f84b612e9d61744dd12131a53d744dd121309e1995ace4a18e65673238479863cb062b3a18d958c756036609b391a099957ce5a3d548d723688d627ba11d956ca2e0bd65572e78c59954cf62954627309d8301324c642156841e0f7447f324847d6d8cad2704572f2429b615c7d72e5c761f31c9a1f188bca3e88b601325fa2717d4ca527d45b1b2909b196d1ca6e6d142830af82817ffcc927ff4037191854280480361215f8f2969f8d83dca4283d43db04083d9837c9028374fa72408fa5954c72687c8d5e87e8eae37b8ce2803654f37c8896379654b2148c95951ccf225c88ad1f5c7d62086543244964194fc4ca741653b1df877622c624b3a18ec97cfcd7a89243fb7cf83fa6575f3f2509f3d87ccf6287c653732b8ec994ce30a083652f2de80198fcce9e90da28a35ca3f10a3c96a0a3418325a818194ac6f662e470f1c39fe5051c85605161c3266a1c1949cd5a83665234478065945d4c62489951941e506531894e6574dbb3068db9944c94624494cd941c94625094d9934ccea25c88a1918d4e27fc94d1892c19a872c96221388f1871cd023bf5c133a28cae70461bb213895e22b612325c8de9836c84e871607b2c4a0791eac7aa2704807213a1c9032c0ca2016007213895a8645e5b213895e86e5e23213910572fc96e86e598f1f790f53f1c7d24214bfb2bea0050fec942663427f72f9e220fe9e59036cfc62969896036831209f8b0e7fc8bfa83681020c598d666697c609a8e462648c267d690be45387c21f19032662a09a258884e9349889836cbfa09f98967fc83120c598d6666899283699ae848a515856c6a264761233f18c1a391826a29680da0c48b0e94690be45387c640c998a82689628929889836c31209f98960c59ff266689922fe98d69188fc56e3e4524634fc7036a50625d989629b81066e38fc60c48b0e195831663599ae666826a2918ae2848822a9458a462648e46307a0d9848c31262580da0418a6e19598d6391937e94089765b9866e6d19a8e5f18826946879e453805240ca09a082817e62260db94690be45487c230ca1597cfc91e6545b8f625a0e69414fc709f9ff262547b32b39f3d1bfc9366e341bb6139059036d8960c4827e7fc81ba1bf83164de938265d999a66e87b294481025f18bfa635870a03647b306e83120c59976625827e7fc999a1bf99ae19b8c1a3de87e6317a0da1ec824677b480b3a4a0251bfc1ba296989609f9ff20c4831665d999a1e18fc694899ae306892e1bf80c2040880a5f1907e457a1711bfc312625827e7fc831666681ba65da52266b8fc63a7a51624b8c1a391826a1e189922968b0e85c914e45786fe42f903241f822a1f1a09a202a18a662988a1008d7a8488639948c27e0c4989606e83163f18e4609a9ff266689922968b0e94481025f18c2642f87c63e29989944c27e0c4989606e83163f19ff26668992918e516391826a29683122c38c2685c914e42f90321f1a09a6629b526224fc719598d506ed89609f9ff20c482b23f1a5061959b5a0c5999a66e98d6291870a09aa0e666ba52606e8ff60ba8f1a0568d1e3489f4a6624fc7941989691886560ac827e7fc83120c5999a66b991e6358a461bb826a94482ea3f190fa9486527453a523946a515947c6a2271651b3079f59944c15a944651719b97c5944d8960418205940c27208e82a9918d896041865609f9ff20b8897e9188a6e28aa18a0918fb593dc23226d64f33409fa53e2ce9e3e261231af8f55311cafa25d810a7258796387882a30fa1223115acb72689ce29999dd3d2daca3d264e71ea89cd91ec94224d994d914e0421a4598f244998d)))) (q (q (q (ReplayFast.packedGroup 6 0x1c6d2ca1c8872a62d92ca1c8987e3a4959e4b2871a1c886be61c98ae098904a2989192809903a95a86661019791567d2ca19a872257752cb19a8722609872256a866a4b2833257a52cb6198a524b28e461c8872a199876619a86be2b49fe63a1918e80991863ee8c0223f8332567a36a57358671c8872a19a986556ad2ca19a87221ca86be1d98666609959e0cc8ad62948e463ad95ce57b8e92809918630088fe37da18633b95d656a81521a89d6d567ca520cc959e5585cf7185a39e0e858670cc95ed609c332579559f57395ee5788e9281852cb19a871a1c8a37d4b1c48613a51f771e840277d51f340ea569462c66a47c918a1c8a379462d1f219a86268de80b72c681928a3a2aa4628ab60b08a0e28c80b62d38bf21208575462c1928a3856a15e82c246251f347c866a557862613d92c687091f6609959e16592ca3d8833261752cb0eaa2e213d92ca61982fe76882c2140847678a58670ea84f6189819695e9e2a992850678c9e4e1808b529a1582f391982b3079cf5567c6ea56791f5609d1f655792c618991f213da1c20ea9e521ba959f0cc982547dd55e19a92c618991f213da1c20ea91f65679e5147dc66a47d959f1ba959d47dd1f24b1866a47d9172557862613da1c20ea9e3a16595ba3d895be56d95c656aa62256c82d20949dd14bac19672d8abe0bf52c7557866a1af872a4b192c94b7c07e04752cb567982e098911a40e9192452a16656a98294b1c72a19a92c6571833261952c71af955e0ea866a392904a464903a18e826256f84f655783aa39286be412919240e863a096902a11d862e19a8262178a0ae43e872a1898b1a85ca51a56995ba56d95aa98895b22658a66816876678b51f319a955e47c82624b78e4678d92c60eaa3961af872a18e92ea88f92c98e5de364b1955e0d983620da92ca9929e3178dc3660d881921c8856978bc3aa78d9e2e1a09e497fee04297a5cf7247a219603c2d60b49cf556ae68e7fea68a8e595aa603833256b819625b82118e5d5c28cecf6653455ab57095aa603d82660595b64128262464903a199a67956ad80e3d9a3962b58e4a3a4904a4669c560cca3e656595be56987b2294a02625f95aa300a3399a3c66a7fed5c23bb9ffa9a3866e56d668f0cb89c59a2d5c26198332571a68a19c9ff99a2c332571866a3bb66872d78d919a0c7061ec667f0bd8abe72d667b446955d99dd196427a17d201c1ae20145fb38885f999acae208ca089618cabe22847331cd828a0be8ac21cc55c3618a66a570667309389c999ae66a99bc66a271666b0cf9861999c73a89cc19289c66633489b32843627b89e9b05908c2760be82f606487416ccdb32908918d997ce4a3c65adf08c9add996ce4a1c1a0dd8b1c9a28b15ffb0cf89c57d1cafa7d15c071129c051c5c7169355fdf0989119603c7061bc980d3a8cea27f79ff9995cd42325665325d88ad993cac20be4fa71e18fa5992c3aa1ba9e2a1a09e3978cc3aa78c6647157831d049c72a87c81262b0a145811e04618b43e30f8831e39591758a5c3020bf8a322b0a295870c3e269883de2d5801e7da5e331ba9e310b1c04a01382c68704967259a1918d3c33256f516b2bd8e9e45a47932e78dbe342429f29a9c6901cc0721e441132bca34d02ac0aa0a78111990c082869663f2d78d1598ee1764485b6b0cf9a051a5c6966da634f023a34d98ddaf22b0a13998cc1926c94a378088a35236c7c624688d9831cd3a831662f3a48f1598ace42847662740ea0ad988ca5260ece1239098391b5c6d61bb992117ecea217e626f2bb86b689b611f8f98d3a438a0b63fda11e6a758fb08c89b1636c6fa97b560b63698fa582661f064917244d820563ec33263e64f72b8a4f58d2c2528d264432ba814e91066132bd8ac5636e61219a98d9986c6fa985d18e810a5ed984c33e63e65b709d902a96da051979cace241a5e51e7cabe2a789761e788a5983c6fa34e8e923c7616b2be8d0285a660b521833a5e4493f7e8950624f8b2e22d5dfb9829dfa102827d982c36e105827d92fce423c662af0f8831e8ab638b2bc879622848fb1ce81ae3d58aba2b088fa28b83055c3cade384a04d5bde25a13789c55bcc0b215183dd011d0fe321a38900ec03a01181b11b7c2760bd46d31b786d25c386c65bc46d31b086d25bd46df1b286dd61bcb3a92f56fb61e96fa1bb986d981e5668e18f457e4c1968f4581b38498326069f91980c2c20bd65ff5c0830a57761ff337a1fd5c2c42e5c265fb82d8ff6459a5f727b8f0d963ce4296365372bb86b694d65d72e69b05542c3aa78e54535149509534c7221da4b971be86a62e5a1d1514e5d6534866a51446bb1aea35d514c33251465f3309891288665ef0ad86a26da5c17705a05a79446a73a286a66da65eb3a286aa0ad868d979cd3a20f89d68fb65e3005a5df2b09af1976d0c242789e223765d70cf9509974e00e45d65cf0549d6d947cce22db64970a282f9202c6fa202618f241a35e86390e1920c5ce) (ReplayFast.packedGroup 6 0x2d888d24ff80de48b877600b804e2d592462988b9a3b38a3a35f94123a48e42348a12a463919230c8fbe4aa82564fa823293d8e0277986a285a92d93efd0fa298946e39e4ecf48b80de2348b9a491940a3a286aa8df93ea2bc97a250287761df88a62bb88fe25d946e4ee8a621dd877e22c8c9a3b2917e45e908243ea0d621280ce4ca865a4ae4b9b49182b62d893fe2d193d220f890a2ba8b9a5048a3a5028d061aa8caa6f69fd92e6cb063a4a66128ee5be5f548d3037922e2c18ec223492460ad830a0ca928a4758b9a4f4883e28e8f6696f94123a48e424718ece4fa8e16463a60e534930528ecaea20f82b64918b065028e8a3ef93ea26490ce28e4fbf50286aa3a28aea20f92460ca91d60c2928a0ad8b061dd92fa48994127f9918e8108fba43086923b289e26ed9bc61c6850221ca0c52e6c2b61dd877e2d8804a5c6897a53a940a12092da4b98e8a2bb8fbe2bc92fa48988a25048c9a7f98b9a3b24fbf5028aee491802e2d9804e2d182564fa8e3a3848a3a08c90b67768fbe12582dd489c77648952fb1dd91c650492273d8a29a8a89c6a18689c1471c6f21be932a98c93053b3d1c64aa8a0e4eea2aa8379305234cec2037922e4be88d25c68ad629483160cc91e648aa5be24192623a48e424618ece1bc91fe98c9205234c2b629483324978e8a1aa8316479922648a883e2419e9a86390e2278a0b63fd88d2056a3d24819bee4128f6249852274978ad6294897a4bf9152439a3e6489a4da48d8e1283c864e48152ff1dd877e30c8fba3b29782326950248d52e71aa86a24b952fb3b0833a0cc91a54afe5be8de52ab29991c72bd877638c9c6942bce423b3505709da2a9402ce921bc91853b3ca523a49c013b0c66a0374e67012803e3d88e6529cca721ca9f79399c72a04981b28a54a734159e5526ecf7603748034fb8e12506469f248891e476468b95f90ad037cece0cf80dd171c66264240df3b380de171832e491866e64245c789e936d0a5c33651440df87b80de7fc8ece0cf9009037c0de7c4868a2608ece4eb9f52873922e2c1877617193be4ff93ee4f587c62648bba2b2a0b21e19b7643890ea7ba8e6641e8c2642e88024af829619b924d171c0de7c4868a2608ece87b93ae7d4a1ce48b8ec23a785c63478d2a1a787763069eea26e8a728d5878643a92fe43ea4361b2932129cc02e013804a00f93ca4be8bba90d90ea4c790fa1b2ce466c045c7471868a2609f52873922e1dd85c63069eea7be8f363cb9ee61b286c226e93b24a0931e7938a7219885be4aa53b38d590ee85f49bb26e93e9171c68a260922e4ee93b64ec8bba438a0b617151c71a28982873922e7bf946e30693b64ec8bba438a0b695d85c78af815a17182124714ec31a2898248b87762d88b5635f8f7a7c19eee3488ec17c4e1ee2be8ece037a1ce0cf946e4ff9f122c58e9e0b183360cb91d6491827616793061cea2a57c4cb622d593fe48b941235f8f7a3489f1187bcece0378f7e87b627b0cf8ecd87be1ce1a6833e51b9ed181bc2629385fdb3a28b0620fa279795c27687b5b4f06486dd037cece037869f0cf93b9037cece0cf80dd1a5de7e1269ed9037cece1dd940603793d24db971a25e940a3a2869e0ad94ea4b69e5645b90466d393061b186956d3c97a5c6940a1a79e562d8804a1dd94ea1209b4d795caee3a287761df98323b28e1232695024fa5b4f45b8ff66b594120c48d5e4a285771ce819215d54eb25e94e94dbd36e3b358772bc9a75037d22e3b394062968b562d1987631692ba30983124a29b4e85f8d1e037a06e50440df50192ba309890229687c6037a6364fa932a85c915e41fa0d603080ce4918a6a09d824e0aa5b4f5018c262408a5a1f1909a42790fa41e91967d6a0d61ff9ad64ca80ce1e19412410924669d93e9037cc261dd9b4e0378f5a50258770cb866e49153af0cf94054c6c97233ca3893b3cece7f691c14a9ce129604ecf4e198764e7922e3b3931a8e58ad64a9531b2449e554a9d39e4eb8e423a48a5246186f21bea39d3b3d39e29498764a9922e3b3938e247a4fa2b58b1e43a90fa946931a2d88b5698c8d8698d64fb8e5939d3b3c7463b39e574d7990a4454ecf4a9939e2448c263b393a68f890ea43e907a85c9e324c680ce19592213b3cb462d587e631692a64e78c261dd803e5c6a57244f931a0fa92f60ea9e563b39ff219d639f4c6a6324bd587761d866e488639703692798dfc232606637b3a782c55dfc7369574ec73b18fba5df636b0a28301897c736005828a972611728f9b7583acf764a258770cc938546ad8764a2833a46a44af89784ad7f6c33a4e153e31aa9b054dbc336475522f4f8922e0cf936d48bd3e20cc866a48b5e5329aa671793cb1a0a2984178cca4e7f65e2b03e821977dcc869035a532a79a51774d8b61b19945768cabe0be5be32bd9c69619cce66f858270ce945156ac7c61e1883e93ea0ea234471b19a8719567dfe6384a1151c6c71a1c8a3760cc92cb0ce9435)) (q (ReplayFast.packedGroup 6 0xdb83b66b99aa213981e6035809a6d789566e68b9e376a0152b2db9a23f9a66017840e0dd8fce7e88ab22659ba20f49b5e6ea842e2fa80b25c283e637897ee190a4365fc98066008aca6e28f0a8864957089848a0db9aa2139a1ae6e88da28bd47af089836e1eb84e5254c05e10383763f490123f39fa2089848a0f49b5e10b8bea2379b9e36785d213d851e7d09ae5237cb9e3768c550f4c5120f4425f07e840e0178b8236d87fa0ed8c2a30b895203580022558bc62f38bca298883e09789fa42688dd1ebc9961f987f66e488961eb4377089848a0dd47632f7936d1d6c7f64d242270899b9a1049b8212d955e199876227142276e084b66ea82266d783f655784421999a66271805e1d69b8a4ec9ba214483d23f98fd20dd53b337299d9089db8212d842e557840e69982261909b8a1d693af19389c54dbc99e2668b9e86c535731e8d850edc09607580d5027c09e14e83b54d4caf222b53071249d614bdc6b22fd5267290a03d29eca7a3b28e122b999f507ac05a07a80d546bd1ae594832a53551af0cba5a93fecad22948ffa84449234c189220cf92f5248c92249983164c1492346b930603781961c6830209d892146bd3060ce91ad4d3c6d25be52fb4bea5514d2c062786533f016a4a5119c49211948232bb88214cec97678a532f3aba655049cf6204953231caa2954c7ca4a63e5313396a605019c4ba0194acf2b3a1154c3c4da7f1479331e87912e4ca4a93d4123110812101ccb9201c474b10b87494c2da5a03752ff050a44d11fc14211f52fb4fd80dd4bbd6da03752e75ca80dd4b8c5467d08b4e90352c72929c094b0cb0689552bf3d69bb14aacafa9345293042a32949acaf2527505f1b9905d1c5cf0e80288d910ccbea10c871608952632d383ed48bc2768f29171158c5626e952270ca9225415d056543832a5ac5057415833a51650570d0905548ad6c60cc9a31489c33254547ab2bc87a9484c19295e51ff0d9a2e24778a1e11d803e0699f69477c366008804a04e9f69476e57a11d82c20bf50ef0ce9431433cb8e90150570cc950d3f8ca6e03f82a93ddcf760caa02d3dde02a50b4ec33b09e5e1479da53b0c5121439dc539cc4ca39c85121439cdd39cdd2a1479cd5399c5568ba4c6f06485791edd8961ed9a55119c50631b868211948fb35e88f9398cd7a09d873a06b88fa0c18a2a7eb4b9b03683124704a733808e1279494511a7cb9a50240df1a780de3dd83164e1469f0c480dd171c0da51c40df03785c64d1465f3848e71171cfe22c680de2d98b5643390ee09d865e415933a29b98421a78e621718ec11a7c0de43b869e2c6865e415933a29b8a722b58a9e48ba5be4d49a764cf8e12399a5924d24e676528e65197c69e0378e461979311415c0de43b90564bb869e48b891209d8a522b58b1e84790e2439935682d8c323ee872a96f9f7a0c093522a7815a69d93ce4cf91c72a19781415d0ee03790563b050ef03790ed42ece4609890b946cdc6a18789c143bc33248450cf037833e4cd50b734e86e23c64fe3037926926ec9ba4a24fbf3848e4295f8fe1276c9062b389da27b8b1e43b9165275cace20f89d697e8f0e43889da2c74ecf3718dc20739d7d3b0c33a46c4a8f308a0d528ec33247949bb0cf9279248c33247f48231aca2491a7d34e037c69e5018a8e4778a3a1a789225059406037882226e929296f94263a4922e415930e2b5a1321bea5e646693da71596e68f993c12a3c69e0ce9405248c0de3dd80de1a7929219a869e0379256248864e4cb49231a7922e037882296f94263d98e4a09894d24c3a60e464903a44686664b048231a780de48b882250594060cc92562488a6a69d8a8e2a7831629c9291248d4220cc925624886aa2bb82b63a287761df93f22648a3e2eea18e43890e64f690463ee8eca32683160ce9292477905625e94ea4c388a24b886a62a786be7de49232488912477994a4f04a3b0cc9255208c69e50886aa2bb82b648b882228e987650193da6c19fda45f89d2715a35528ec69e8eb48231a780de48b940650886aa2bb93f23a28b620128a3e2478b1e4398fba0cc9c123b292564b88c9a0c5833a4a491de41592c51a7d22e0378a3a2948ad61a7891e2c790e23fd88023b088220cc926296f831647948233b08a3a2b5922e294869e2478b1e4398fba2088ece60c8e120cc9235208d22e28e869e3b08ad6294891e2c790e63ee88223b386aa6c1833248a482324788223b3c33249748232bc8ad62948b1e4398fba3a286aa3b28c9a94e410f29b87761de8822209810e88248d32c592bd200ce9284a469f28e8ad648b80de2348a522008ece3ef919a7158b1e8f988fe697869d3efc3164a3827696f941e390a60e4c2a2aa0ce91d93b3c8d23b38a39200c8d248b8a3a5068fbe20093d53efce8a0ad8a521dd9e9a86390e62648fba4fb98320cc8e02794924d200c8d228e88023b3c3324934803234941a1aa8e8a0378a3a197987658288029614b9b38493e928ecec2) (ReplayFast.packedGroup 6 0x66946c71b186fa66a53234c89dca0cc9c435769c425a8518370491821a95c43199859655f5ab32be8d0271053234c89dc9696c19694958071baa5ed56cc33e63453236dc967a6099a5a3d898068ad8f620cc9ba24c895da56c872a4849e85696e2b60cc8b120ad95da5aa96ae1be8e8a1aa9e7a4128cf24639a5a13a580725e8cf253a9fa613a98066ac5e7b0ad833239295da5aa8b9656c5e7398c982579bc97a5685b734ef866a6dc5e5f25e917203c8219795ccca9475e4f33f84e578ccc2278c5e1b25ca415779c9768305ddb34ea111336ccda11c84e94ced33a45c5dcb0cc9da70cf964d753c3325aa5b730cf991967dc1ae8c79b7165cccc6609567b67d967a0cf997159ed9f619a833259e4a8f8899199033c9161f680cd29fe14a29fa14d033ca5e0338a8d6ccc80220f9b31663e25a137955d354cd526635d4b0a282f5750c31e00490f574ac07e1395d233569d17065896e23c90f62afa559732ce468864cc719a8b137328cc68938f6633b86163bc42c70379c0a2c481960b142271439fc20895ceb0268bd28b25cdf2818a0a2ff5cd779d851e76a5ccb1999cc9702c77e7025ccb19396da3d98cc671a5c7f12584c279b5c6b71a9e7e1309d4d71ac4961249d6d711ca0215b5b9705b8fae4064d3f2c98d3d6c3dc46124a4095b6d6da11a4cc73319c5a3d9a1fe1998ef23889b966c39c6a37b8de625f9b5671f5c8f7f897165c986f25dd5c7f1208032008876a0848206154897e865811d331dc5a331848204e821225f86661208032008813a047820571ac366280a385716cf66713ccee3bc861689852672b6926570dc30a5d95c1f37b8bde37d5c0b1de9b920375c0370084b61309d15700dd6e12e9e1d280cd620378a016f7cb068fe5bdb6f69d6a1259e796f6c4c21249d496e1db8610184027165b87713841a7485ab30838e6637b5aa76ac9b861309aa56acc4961249ab14c1dbda6f784964c15bdf6f69e721309d416f6c4c6132849a74c5bc7560830a5b85bb3265a6116ead7666e9c30a5a75ba30cc9b9f0c595456e6c3168ee5b0f04e8e6629d9b0e1205b9711da57a084820600c802225f811d6e4c96e23b5b8f50597256e2c30a5af5b8372595396dde1767da5b5f98c80b66cdc1923a35b2324b87862205b0f37b8de625f9b556c0c1967235ae70ad9a656a8c47695e9a7704f82f5699ce9211386fa6e3a1d1697caf62735a5b112a451695c6f256757b72ea8c515eae63615883015e7cac22a7a2cd5e6c1a271f578b2bea1c55e1d79e5e1978a1bc97995e7d79e1be86ea5ea579f5e787065ed5a4b0a28e5a73259d725d8d0222a590b057a0c563ed04a1aaa5d5610d8425b8833e5b7833219a9521610c3160c497c60c2866a560535333c94ea25ea50a13a99d27ff9351601cf6237b8df63539d01082cabe2a7896206588a602082094d3ce122b347033d693dd1b4c6d24d398061ba87025c8580794a9711600c32e5ad57ef96a833246b4d9b15580a6239820206c4c673668c655f5cb8a01a838106cc13a06c44172e084167c557330c597315e8c33e675574b2be88ad5cacafa2294a570378d868c08d7d292ca5688c8a3e29296b55c6d76a0c296b15c2ceaa3ab91328c356fb1ba97015b9c3320c297695b6d18a8e856c70d8836615b505b3aa8eae416a30d555d5560c283160c39455555d5560cc832a51d555750a833a55255031ba83aa811549f33c88ad520d8c660c46bb24d86ba6c154273179ed1508ccaa66b541f0c59749506c32a52f54170c2962d4fdcf628a44ba393b8ba12e9c33a5204ba33798ba62e89c694fcc31655553ef0ce94614f6c31273a53d781482a94f2c3267a553c30cf97254efc33258a53bb17b9e4914dc5361a453b72eda3154ecc28a06483050d3cb8e0d38cb9498c032498536f19b87b54d2c54e95e50a73a282b691f86913f9c5467ce4bcb2f29bdd3f7c2da6f94fd318986753c2c1ce17d4c571329bdd30bdb2270d89aa7074bcf0e8802229d4bcb0b69b212b2c81a318499b2ab89962a4a152674880e22b498f0d9899e2668c862ed8b6d255c406089495300c8d8d156c6421569a610ddc2d60dd48df2fc855e0fb47af108a4d50ddc2ce6c44257141a471000c0026cd8612095436f0f485121009fcd097c7e667442272f4a53d000c00208982576c382ce6a8422726589a20a8807a0954003699805e089848a10383763f38fde3f49fa243790121eb9b9607e80026e88da60f485d26d784f61469b8a1d29b9a2e087fa91b400369987ae6e581fa017840e0dd8fd24048fde4378fda4298f9e089848a692898e0db9b9a36d87fa09785de0d180010dbda661eb9b9607e805e10383763f68f9e2658bde0db936e0d8802a6d7809a03587e61fc9dca6e4436f089836e13947af69989561f987ae6e688de37382260db84e26e68bde8ff48df69989561eb9b9a1f9805e10383763f39fa26e883d22549b5e075842e2fa9ae62378aca3679b9d255da66017840e0dd8fda3e78226))) (q (q (ReplayFast.packedGroup 6 0x4c8ce9e3df52e71b192e666a999a0df8a528d590e23fd9322621a13264653231b1999a0df92e666a8a528d590e23fd93e6576982689ca16264652e74ec93e61b1999a4c8982609d837e294a35643a90fa438a0b63a786c658092e663456031cda13a0c08d1e05681968b09985576c6c64c899994fac90a4f88d2a4fa53b31b199a6666837e294a3564398fba4f899191e7c6c64c840eb0a293b206480ea1e7912155fce922c29b31551c1ae7d353f72c18e4630689167fa87c6453a06e82da3354fad2c245b53e71b19dca1b1999a0cb969d031ca62031a0554efc41a7d6537729b8106917533b307a2194beccb257052337fe918d416c96e70f50533079cc91b1c66a1b14b9773881de75f4b134639196430909e8904a8b2c2883e34ea3ee463a5da4654a7b392a68128acdde13c48bf2a58aba3bd46c71b193be28a86c622f9d4e2c4982528ac6c622f8a4a28a967a29e96a65a896aa8d590e23fd8a8a5ab83163a4904a842a13284aa10e55196021af95da5a28d1e0a2a63267d4a8b6db9c4129ec3321b1c8be64d9a2229e9a1a2c486c529ed69e4149a261938a8922fc8be4ef8b9622f8a2a59e8ae6292833a3a2945229e8f621939ba20cc96a658096ae885933a1bc95da461a5e623f968a065821129eca4a29e4b9722f8a4a2e58a2a59e864e41693be0ce8e8a1aa833251496026e886666fb876a534957e863871a5a283aa0659d427924b9728a8b9659e505b0ad93bd2e5d3be29ec6aa1ae83325a848bf28a967a4f993ea5a7993668782b63a286aa41688be3d89a266ea864e63d8b9641286f2616918e464a0423ee903a0ca869229e94521128c9a138839a0e191725fa9fde1c648bf1aa9a1e5a78a2a59e8a4a6869b0645b917a82d90fa0ca94526e988bd416d69e0c2976619398f619997ea1da872a1c69a2688f9fdd2e5dbfe45b8ff6416904a68948bf5d98b9622f98f52e5e6327e4a3d26299a0a056972d28aca2a219837e64d4a2b19a88660df969e0ad92fa6898a2a6869a1e6ea8e4248c8f66688a2b225e93762e5985a33c93f548cce9253498a687486fa463a04297b92314dddeea62952fb19a88660df969e28a9a1a3d8905a48cd85a48ca2b1416d05a1ca9c35416c48a3d8830a5d9812662991da7a19a4a63d4f4b4168f49414e5be70d4717348871528ad052219837e19a8a29460c2b62bb918128ad85a5a7864e63d9c3628a9a262929a1e96f9a223a2a53645e90fa22fe51a22f4a2b5a78a2a6875237986a131414c66a19390526ac88660df93e64fa969e6878a4a63d9a220ad8e8a1aa8aee19997ea946914e45490463ee8eca326832a51484f213a839a112a35a1a486ee5d95053219837e689864e219837e2a2d69e68798f628ac67a30788bf19997e91b1d4520ca969d0dfdb7259e8a2a4be966a22f99720cf82762b593724dd999e2a2837e27186c61cd8e9e668a13a0ce8a52347945241491726bc83022c7879e082815a43899567e299851b1d99e66a833a3a4945298c98861b1a61684c4a8b2a28ffb6bc8ac23df80152a2d9a666799aa609905298c98863498ffa668437f2a2873676993764dc82763a7a13a1cd8d022be833a6bc837e5148abe363917222c879e48d4a8b66799aa2a290e23fda132621872e769e2726094a8b2b59f860ce99562a2945165cc8be28a966a4be9b7259e99720cf9e0a4dc93762719e5a76987367979825769d9a63a282b666a9da662186c61a9a0424638f168fb833a34799867459451796c2b695c99aa76998866998e426685b7f11ca5496a5e2e285d830156cc39a89848bf22f92fa59a8a2a59e833e667982656c8ad66688a524148b1e43a90fa4b9e51a93f5053250891e6559fba6614a8b340a07e25d974a661883a6a548bf6dc92fa59a8a2a59e99720cf82b656c92e679e82762b58b0266989c63a29da662186ea1a9844e68a904e41499aa71599a2294833a2c794526a89e7e7989b7e3cd8a8a7459e7622f9985769d3764dc9da565cd67a65c8a296e7ccf225e93f753a93f613a597333c833a514897a53a93f683992354b9c33e4b995b20ad937265c9e0a6e79da779b98256e7c9c66219a2a3fa99a968ace4a69959734dc92e633a833a65c94523d6897a79b974a1d08abe7de59730ce9e96514566b4be93214fdc21a084a3ea3998de94c8c33e0c5973d48cd23292652fb19a8a2948dd9d2139523325e8cf253aa3ea37d4a2b0cc9da64c89b7259e8a2a0cc98265a8923648c93f62b59f3e5a2891e29296a66e88b1e06492fa43a966a41e8206306a4e94fdc3320c5954679c933b5ab8e926e752fb1c8933928ad3222b5967a65c83323d887263578f5228a9e5a0378e5638fa1f23aa92325a992fa79588fe96693f565cd32265c83320c59e7255159736dc932265c9a2a0cc9b9d7bac97a7ba5b9f2928ad658096ae8919b9e1bc833a46194527bbc8fe7bac1920845a2b3a48e8a68a53234c883321939da57b9c5e297a5e9725e94ea861a3ea0865e7b1aa869a) (ReplayFast.packedGroup 6 0x58b869a0ad80f61b38e921989ad6463a0421a4844a6e98756090a43e89342431d587b60cf91ae03d86626e9962e1a69ad6090819213d86ce3a482b6463a0421a3960617a869246490fa3ee8336390848a5ae8aee4bda24a3838c6a19d923a49083f26c785d259b90162968fc23028e79090d60658b8e92491923e3c1875657787427979e5a8d9917103dc7560909baa0cf91ae1ed923e1e98192667820603d85be56047a70cf82421acc59e57742430cf82425af96b217fcf5a71342431d5833e46b87b66e9923e49196be090a5e298c87360a2a63645c98263748dc274a8219090d62e5ae923e1ac86625818e461a293e6090873a66781920c082fe0818a0e2a79135090c66258b9606391868a4f986c20ad8aee491923e7bf8386090917209480f6024821a081a49a1e9896e056967e59b968e4f59f12425424358b95de2bb82b63a29efe491923e0908aba3ca8f3e30e9b023798df25a38c9a33c88fe25f8eca59f966e45b883e82d92c2147a0f9090d62e0ad8e8a19896061b09efe391868a4f9924648f82422828e563938f323d0a0126198de659b8c023108a5a5208e7a2db8e024539c06325424358b82b63a2866258186c27bf8386391868a4f982423478f36356968e17f8a0e28b82f24a4821259b897a37184e659f844a85f90a21a445ff356968e2c1838658b8e8a0ad8aee491923e609902a7c190963bda48e17f85e2039a5ea812a49a7d04ef7356968e3538d1e491923e70698667938ef65a2967d7c1ce8a2bb8fba7c18ec9090c66258186c25778aee0ad9efe0e18e463d19d165a3824209682f27c48212425903623f897a18e967e14385128af4243745968e19896061b09efe0e18e461a293e67cd82422c18aee0ad8e8a19896061b09efe0e18e4672085e297aa04a9429f4341389ea89a967d7cdd02a745968e0ad8aee491923e0399f12425a49a59f883e2c18aee7dfa22a278844a4295f133a2a0423ee86923b2844a7c1cc9a1395eff1d58675232c8ca5a35efb0948af29395eeb2b88aea59e4c136b5919243e8a463908e7a167a1b616c8c123018e0a4428355711c9aa2204fbf0f39c450a5cfbe0a55ee73a99e71275c906275468b2b78689568ca025684c672dd8c653efcfbe19840b71c880b560eca4660e4dab1028da93e2ccc63e24a031de8a01105c05e10557d721e97d54c7cae24c74c9302c8c91019cb820195da729a9da5706cd4e3508d5a0378b6d705dc1a7055dd3143a48142eca6242e40b798c80b534dcd367745e970d8a1c13a8cea23bc5dfb0309df9777ddde0b39d5d687cdae7b45803393a4dd5c2c73a35a56af13c84de3338485580c19215aa61d23ece5a23e5403326a1b9198c33e0cd86614f6cd3a5804cff7209129198d802544970a33f98ae198858e5fd4cff4f6980233f9a1e7fc980233f9a1e500940663f993e62b869a0ad9a3a3a28a6a093866e44aa5c25ab9c81772ca6a093a09644a860e720570b5448cfe68798025c293da29a940250182765689e6e6d3897e8f28a9e0939fa94f5c83e772512b09d902a4f54a032d18b662804cbb44a8cb915dcd5e15d5e877318f5545acf5a45a5e7b195874248b570b600833e68b85be19ba5c135ad70a35a5e737c99881797c58e5605e5b25e897e25b967e59ba65a5a35b830659f496acc69a2bb9ab1456ce026e04c97325a54a2a5915a726549f25e949d772c90283e5da709287a9753c7a62725ce334ea6768fb5c433479b0170fc08e20a5ae358298aa0ea97f1688d89e63b83aa5f748ef23b80dd1e8c7a2272456b0d8836615a5a0f31f8d0956aca4224095a967fc0de8c259f72a78ac26b84cff33f833e0cd95124f6980268898fe500940664f82b63a4904a463866e97085be68b99f60859e6e6839bde67f5a23688833e68f583f29b983d1b9c92a83446db1b686e65c546e31b886da61c5c371b686ce62f4a03280877e87580dd16ec5ba1669791704d9065ff83aa62d4d371b886ce61f4d2f34b8d363e35bab0cf96bd6e9c32e0cf96b16e8c2067d780f6039a02296c5b732a7a1760bd4cf733d88aa22b879a8495b330cd833e5455ab31b382b63a1833e0cb8fd6463a0423ee86922089c1216f844a326a0a256083861395a771cba495692c7c6240a0b67cd4ef7312a46533fc6566004cf733fa445334cafa3a78cf63be8ef6334a28a9745a234f698020cf8336544a66667d5a1b0f89e4967dd8ae163866e5fd460b0a28736396860a192599f1ce99728b880de6dd59731ce88fa06b8a320c0532339687363d4cf524c88f5564dd176335a00d63dcf523d38a3297258030cf9801609cd8e3999a755abc5e25404b5f2d48b5d44ccd7a03791315aacab60bd56a74119ee55a7c7565fb568b85f966d2d7cb5e361566b065a1c9455c19645546b31a686b258e52e74b986c6667833e6864b1320f890a2ba8d262c282b684c8e922c4560305788d94b9c6c64b999a20cf9a1d576c3aa82ba5194ecc18602f52e74b993e60cf85be19b97e9)) (q (ReplayFast.packedGroup 6 0x2cdcc8e3ac4a7f4778a75297d7065cd49fb5938e1259648cf41286f248c48cb64699263849929208cb0a4309096463a5f6233475777a82ce75b46e332c9d611b6ccae32d99f91b0c15275846af2d0a63d1a6c30e545468f5d099b2171c2e2171468b3099481198c90a55f460f3999edd16cc9162978e4a16c45bf1be9ce116ccd221f18a7d167cd3a243815e6d2459b3098809160c7228a181ae8cc432f2bba04d006c32e006433726f8a663979ee50c4c0de8fc42730e1844503ddede4ee9dbd006c33e0c4801a19b801a19580f65b882721b6971619880f609c801a1609ff25d98a460cd85be51d976a5c98e928098c268399755160c66203d827200687565dc8fd651c919243ea17216f975683997690f6da6275042af390a1e280ca51909cc31209c80f61a6972509cc312006866e03d801a09c9ff25d98ae219897760cd9476160928a4a196e216f976a3578f863d69e8a3e298225d6976237b897e16e975509cc59e0c4859a0cd80f600694765dc97165c983da03d8662391868a5d9928a4a1801a16985be5bb976a16c860e09c82ae5d69b5283982065d89756056a17242493d5183c01a03d8662391868a5d9824e29a82a916cc01a03d8662391868a5d9824e29a86c23a282b62bb81065d5a172309914e45494824118fba38086923b29cb2794844a32699de139459f1958019166c312160c0f6006970216383db19b96e10d5c10693342af25e9da694c413726a92e503dc33e03d801a0f6865604d866e0ab85a65e942af0d59b4e0ab8a9e89c86be06481361988b0a1669ff21608e926b5919a16c85a65fc92ba4ac97ea79b82162648ae25f7a26a5f9459b1ab859e160c5a65ec435704d8336169858104dc27604d902a6d381920af859a1a68355166c1361669b4e2a7a2721af86621d592d64b6866e7728eee616970e570459b6d382be064827640a859a4ca9326611459b6d38a9e89c86be06486623c187561669ad646490fa19b859e7fc99f6380a1b62919f5283392e5167c6626b5919243e859e5fe85be85c9a3283399e5167c6623908aee42a8bf6380a0964b997ea833a172678459b6d382be064827640a83574d19342611429743ea17104dc1361a6859904ddc3613d86622c2833647291d647491ce52d94be0ad8e926b5918e464a04243e868e1a485e217a82966cc9ff251489922918ae2430a02686d8c7204d8b7a30483563ff95063f0900e30385d10a5c6626b5918e3ee82760a5983229a824e3808a720aa9c8282580826dc43db006860e0f6459b0cd94bd0f6c0f600686560f64577037819670293090f6c3361988f0609d87561b887420f68922605930261f94aa48b8e9240a98a60c0a2e245ca052291866e0e6a0265e49a6271d43db0cd859a19b87563c1874219886e209d830206580de7de82ae8b8902a1678576463858e4ac97b20f697e65fc922e3a4a49a5fa9bde5f7459b163858115dce426b5a4be42d993a3479d1664c40f70cf80f600685760cda666166a66639880de1ce951619594b620894bd15dc276198940e5048336546902a6d381922a78abe0afa0527729a262b8866e5ff85be68d9e6e416a0ca6da8576685459b44f859a54348231988e4647382761a294526a587a77de8a9e6d946cf6dfa4591acccf284840f70cf80f6006860f19b848a8bf459b16f858319b948d03dc01a19580f515dc5ba67a44577dd823e80640f70cf845619b833e8f3833e03d987216397a503dc0f64bb833e19885760ad869a1d58e4616092d66058eee570955e3a2868a540985a1788a6a0938cfd160c6623919d224bb833e1609b9e7ba859a5e498a662798a21a285ba62c989a3d693de179c61a7dd45bb2918c261e1890241d459b391858e5fa868a17f97f9160c33e160824e7dd9ff229a86c2198858e4c098b2626912a85c9c825a9914d160ca6a09d824e0aa9f768f2902a4ac83da7729c822bc860e1819e5286984f103dc66e0cf80f515dc66e0cf987e16397b1115c7566518d361d0869a19b9c12114de9678e42df0ea862d090ce9a117869103dc5ba52a859a163948d006c7561ed833e5a7857698c962e09086ae0ad80f61b38e921989ad6463a0421a48456114868e46490fa3ee85f248e92425a785760648e422c2960616c85e617a9ba6169849612695822089b1e59b8a5a86d8e7a2de8c0a2cd914638689922b882de08d801a09b87ce27e457719880f639082421ab833e5779ae658b40f709085b209080f60cf87565af96b295c873216040f709085b20cf82421ab969e03d96be5ac960658b86c216081921ce913e35785765ae9eae11290fe2bb9bbe6ed9dae41688ca429458316095dd090e0a203dc33e19887a603da56255240f71e9824203da6321ac40f71e980f63c187560908d963de86623908b0a581962e1a682b63a49ad66ac85be167918e46496ba56095de43ea4f27fa9bee59f966e2ba810a430a0a620f968d1e9c75646b42430cf875646b87b6090a632577858e1949581090c33e) (ReplayFast.packedGroup 6 0x8641cf07385251a5cb820179f6d175c49675645cf006937d150c77a1df88ed149c52673642a72e782a5149c1de756451b00ca1e5138c4da2f341cf07c81ce76c44bb6cf84ba6ab44bf12f81f25039ca512fd40e71444a373c9d5626a9d6910cd95a24099890a9e00e20741377849e621289d51034c32a5af406b33e9935001c0d201a841e034800631680d2001806a0a9813676f864e5bc413701a80060349eda0a99ede04d8d9e147843215098aa19a84a70cc95e110cc0d2001806a1da82a7316801a7b69ede36781360a98432623851a1479eb23249dbd10cdd6e122801a7b69ede36781365f284f61519dbe07385d640491024bd9ed21068c6672b88663e28f850a9c01a7b6970627141377b69ede367801a3798dee773970676f851e75b81ce17590164048f82440813672b82a621990a504dc81a2f8406b01a866604d441300683c615185425829eb264886d61bc85265d141377879eda12f8006034970e01a9e1e104874a7b4406b7879eda12f801a13c89c5001deda0348006365806a36b92fa7b4406b0018d9679f9eda0349e1e12984e236c8dae7b29ed210b955e103a0be72b4007034806a107806a0fc8e627b69e7e00680d278784a62e3800604d9edd001c5061739016403911e541800504dc42a0fc9cae04d865a17b9dbd04bd0164478df901adeda79f84321a584ea31a94ee5579ec22e29d6e04b8d1a21e806a16494f910cce627b69e7e0349e1e12984e2557840e1049cae7b484321da4e63006869613a89c5366c33a5374cc31508e6132fda620c7928501bcbf2152806d316c54a0f9474b1d287692f8c426316460f1be99b9034c60e19980d1183c01a7929eda03483f22f89ed236b9d6e13289c613c84ea10d85d276f801a72b928a18341370069eda79f869631a81352f8c01a7b69d6e13280d2271843a13c498b32f8b26330493f7f083d121cc93e7f2481f30e8f45205cac604f8d8d1fac33251041c704a81c68f581561f98866262475b3a7a2d1149d8f667143f70ce91ad0f0c01a52940d379280d27b49d6e55f8406149411b14385121839dbd034de4a034811904dc1d6906411b7b6811a317813672ba0be2059eca7b08db221c88aa5f8413731787e67b69706046955e00681365089ede367928904dc09a7b69e1e138805e4338fce3f69fa23e783d203583b67b781fa76f8bde3cc9ec9046c3f61009e1e72b86161849dea7b88c5e205881e7b089ca04d40d33659eda0469ed237d8de62f484060349d6e132955e13a8d9a3c29dbd034c11a7b484067b68b7637d8d9672b852603481c2919897a6779ec296996ed034cd960469ed237d840672b809a23f9eda2dd9bee6fd801a75b81e601684ca525948e73a85de2b58a521fa90162c78f823e690e20f090ba03445f71d69ec1149deda78784be5c3411b7b6801a2f8970655785f672b811a2f78dce7409eca7b088721349dbe5c38fc214994ea04197de0cc9575149deda5c1970e01f9f8219a85255c3c4f2557411b7b697065578d960068dee7b7881a7749dbe046807e13c45f75c18d96026928a7b78dce7b281fa177901644790ce7878fc217d9d6d5c1c4ca75b4be30fd812378786121d540ab04880aa2f856ef0189ce95a9c33a536569f0ce94e15a2ca9e618557f18482ce77a41cb0729cda0749c5152bc14a52b55172a6a14132dca9e860495332d86c114ec01a66b452f0069889149c01a5f1833a52243e72fc89520f940bb21380b9148c5267ae87fa72841e314881e1149c7ee1fc9ca9148c526767852276a452714e852e78941e376b9e3a1499e61072c1ca0789c654bfc55235a411f00c80220474c0b4bf8c093c0d40e3c054271228479508cbaa7e74a372c68a354c4e0220c1478f4c4878d503c1fa0799d593f0cbde3f051d34749ca60779c654eec08e22c530b0dd9aad3c0dc5207c8f014bec43a4bdcbaa7ed4c5b2ea8c594b6c40672152d76f99bca26a9b114a2c3d21449f954a1dcd6141850276e523348c9c7a1069e1548cc4121039ca947dd1f610383f6721474b1508749474c1fa0759db117dc7e641b8f9a5f581ea7b0880e7b245d30739b15046c0a604644d336c81de14385f61749fb28fd42a30a884d1472c43a31751471578a550a9c2a60f48c662e29e4a7b49ec22fa8426203a5c5444c13a29d50b710b9e49429c87a7b0880e677425736d8225001c2560019f15428c4fa792420372b9ec29698201424cdc685542030188b7e0ed911291b411b0808119316cbea31650772f7843e6044fff12284153f5cc225094fc32ea8c593e1deda13c887a3e14f8b21d887a7b288127b04f876779ec12f6d8d662283aa5f140a32f680a20ef4f332399ab93bde3ce5f199ae16598893bbd97666687866564eb31ce8d5e63d4e6325488dd397e5a67b44cff03d8691325c50e7924c4365199061ba98b503dc4fa140850603d4c133219ffe302e0361214b432d099b52fdce1263146db1b69a324be9a012d0d42265d46db1b6985e32a9855))))) (q (q (ReplayFast.packedGroup 6 0x79f406f01680060198fe60198426048801a5bd406701683f272b8006792809a0199ed21118bd201b813a8ef84da400886622584f617d406f0069e7e13e9c6a0ef406772b9e4a026800601683f2048801a0179ede2f585120ef848a444843a6c3405f31e8bde2398d863cc856620796f5016c12272b801a76f81d60179ed20169eca36d820e536405b0179ed272b9dbe07580960fc812200680060169ede368851e08099ae1768bb22259016403911e3ea871e79f81320c58169016c1560179ed272b9dbe07580960fc801a6fc800607a854a01b9cce1e388ba2389d6e12284da0168f9678785160199eb23f6864220594f63e788de22681c68f5801e25aa1a696941eb2fc800631e81d602583f279f812e1408bb63e188ba35f8b8236141570179ed272b9dbe07580960fc801a0019e4a4ed850e08982562f48da27b283be7b7848a2f8a155017ddbe0fc812272b801a07a9ede147816e109812e0179eca3698412623405f787805e07580960069d6e700812a7f48f96405901222e8f9a3e88bce922815505bddbe7b7851e0018b9e72b81d602581220069bfa6fc9e4a14f8bd63fb9fa20ef8f9e3eb900e12285da21c8c867228d0e2be9d6e04a933e05b83320118d223a799b907ac1ea42d412f78781d60069e7e6c3850290685ca2c9812d07acbde0018c7a2e79cae76f81d602583f214381fa15083b60d981ea2db87922ca8ea27cc847a7d3890235f43b72f7800631e801a79f83b61229b0e1e4835e20643b714383be2cba41907ecbde0018b9e72b8dfa31341eb006800612284da0ef85ca75b9e1e2c8a522405412372b81ea103812107ac3b607e81ea1569dbd07ac3b61298d9607e9cae006800607581ea7b7851e19685da405900e4478f9a3ea85067b482021579e1e3988415157c4da53b450702580063769eca231816e04a9d6d07ac1d60258d9600680063718dbe7b29ed21fe81ea3e7901a17685de140848a8e39e7d0eddcae3e285067b781fa0ed83f21298d9672b801a0018c667b4855e2e845070ed85ee07e43b70fc84a636581fa72b801a76f81d610b9ed20ed9ede14785da405911e1079e1e0199d6d0edddbe075842e7b483f2365801a0018dc67b287fa0ed9e7e75ba3d63e7901a177848a8e343b776f81d610b9ed20018dc67b287fa0fc8d96006850217690163e683b6017841e78744a707e84a615684a672b8c527b4841a07e801a0019dbe07585067b78da2080851e52485da2ec9016447865a1c78896083471f3f08005196de7e157c21e75b45070758096106801a0018c7a2fc8c5a157871e79f8132330801a0018bb62079d6e37f88ba3e444a707e8b7272b8c527b481f600185ee7b78da2106801a19684a61418ba379f867377d8ba2122869678744a762a8672129465b106801a13d85461769016107911e7879b0e10545ef19685ed2dcdcae3149ed210681fa0069dbe0758f0a7b78bc6368820214785da405900e44390da2dc9eca1fe88c634fa46d2dcc1d6106801a1478da2176901644780062ec88962dc8fc3321a3be3438ffe7874b731078b713c2dcae76f8c5207e800631e8f0a1c7cbf213d85161408d821c79eb13c2cbf20018c7a07580967b4841a0068f0a3618d8222e8f861e39d6e1228f9704a8f936e59fd13e1c01a79f813205b8faa4039c6a1724f0b7b4841a006854a1078cc36c39e1e80e8415314c0062e781fa2fa8c52319c42e07e4b730069e7e6c399f11c7de7e1c78cc107ecb723659e4a72b801a10081fa7b785120f49fa240381f617641fb7929cae2dc8c667b48402365809a00680063719eca07e87fa0899dbe3468f95319c402006800636f8dda7b7893e7b24b731999e4a72b801a00184023199ede1448bd60f48ff24378f0a7b48da24a28dfe2dc8bb2969a46d3c2c402026801a0018b9e3e48dff3e18005319de4a1998dfe72b8c667b48bd23468f093e5c5de90a81e93c2c402026801a3c28f930ef8f8b0799d6d3c2cf0a00143bf7f383bd319c402026801a0018c6669e9eca1f981fa34681ea3e7901a1728f0b13d8d7937fdcae100801a0019dbe075850e3c29ed22e78dfe7b783d27e8900e1728f8771a84e27004f0b1439cae075840200689563fb9fa23e7900e1728e631229cae75b9c028f594ee9694dff6bd800537ec7e614381d6100801a001880e2f39ec23e48f963e780627e8906a406a53e1728b2212283822198b2907ac1ea75b493f07e851224f4d7b13e9f3a79f4d1b1228a2271a4c9375b81e600684f6155835271a9fcd319cc7a2398bde8a78d7d2f8c86622585f524fcda624f4bcf1f9880e0ed80627b04873143801a79f9c6a21c455b15687691d2c5221d24ba31369df52e2cb3a2e24b8f2828ba12e2cb4e345455f2fca6461579fd510cc43224a89066544b832fc836235e9145206cbb62068b6d295c01a522490335e80de0d992fd23bc07e08648172c58f3e205481f31e835e2ed8a55206e45a3a8474b7b19ca61fd9eb51b5cea637f9f25149c436) (ReplayFast.packedGroup 3 0x76f809601981327b4841a5f28da27b78c7a3168bf279f812e1408bb65e38b8275b9c6a35f88ba3e54133019805a01bc712001406772b9dbe025805a0069e4a100850e0199ed22558bd23fb83be3e78e61019dcae792840201680066bd816d016dcae07d805a0fc9cae00680060199eca04c9ed236d806e19c806e0199eca04c9ed236d83f272b801a1079e1e6c3869504cc42e01bc0667b2805a0fc9cae0069e4a24f9ede346806e3999e7d01bc09a00684fa17283be4038b2e5419afa75b406701683f2048801a001806686b9ede01b9ed236899ae5369d6e0c5821e5d1a2da)) (q (ReplayFast.packedGroup 2 0x72b801a019800679285627b7805e7b4841a36897c9017c05a001806e7924007019805a0489cae006800610097ca0179ed23689ede3248d7a5e3405f048801a0169cae1008066001805e7b2893e6bd9edd017c006006948a5f1805e7b7831614496de064978d019c05a0489cae0068006) (ReplayFast.packedGroup 1 0x25c192081406f2b68fa5019cade8e9405f2b78e1229183b9016c936532400772b81f60168122))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(1,34422722620),(2,114368),(4,26757124263),(5,17626477194911),(6,65),(13,25682597543),(14,14179608895631),(17,4511953608862423211),(22,1885031734360116854800),(23,8744182524476),(25,13378667734673980),(26,2365785831087974996642),(27,1588263179654535176),(28,22280832846357),(29,2051487103507484191878),(34,32935873173),(37,23529857672),(39,10348541979414031),(40,20213067698215),(42,2153214836027133334148),(45,6802632851144337),(46,14321488055943),(49,3027449751650240311825),(50,3027142627265470812689),(51,2183901751477031449),(52,17475181264913),(54,25807876639),(55,105667),(57,3500750621911618697),(58,969942528258625810022033),(61,17616629423659),(67,16520644495001),(68,16796194523781),(70,17615153028647),(71,13766483842697),(72,34410401852),(73,17555863723679),(77,6696735035914285),(81,14110350187659),(96,27835835019),(99,14321487258247),(108,7259960828305030),(109,14179607584911),(110,2356363878522562372770),(111,14179607584389),(114,19094599697),(115,27954542609),(120,6696735325321263),(130,7297273896444549),(133,4348766559171064465),(136,3609646662479565376),(144,5660290128466959898),(151,28505885257),(156,15966182657160),(158,10947106513543),(159,2143575159334322085929),(160,41756302),(163,17551302418065),(165,28947159215657),(167,16797136160921),(168,13766483055238),(169,620176450224264432103019170),(171,1173551972789899779625),(174,19661703626254),(177,17212273428113),(183,10911423350201897),(185,15691170269833),(186,3753831811286377098),(189,21381065870),(190,25543128214),(191,25543128206),(192,25543126158),(193,13078081645710),(196,2356525266963546331810),(198,31317904009),(199,16448428265639),(200,8879677144875584),(201,8175853869495859),(203,4477021460659260),(205,313785000369622240083307742358),(211,2021455024096299524),(212,20217631100425),(213,4349647685546488465),(214,21043475932690),(219,3909869264183305),(220,28642218644),(221,55388173),(222,2236207379967984883362),(223,28479629388),(224,11406618723912196),(232,15691170269828),(240,13217531190288),(244,39489129993),(245,2183160955518882316),(246,4348765736150322833),(247,12530342776454),(248,4620675443810980007),(249,16447353737383),(250,15829951401606),(251,15829952974470),(253,25809723409),(254,4330717392616596032),(255,1921456566119264700936),(268,7261750336723520),(276,1755725441178105575462),(277,1007721549206760875955332),(280,219929),(281,20493318252075),(282,23126945836),(285,23399061130),(286,31452649643),(287,27291900075),(288,31452124810),(289,31452649098),(296,8598475693651980),(299,31720032301),(300,11565311006345),(302,28362962989),(303,27952969745),(308,1966424600269049359),(312,16317162541221),(319,13217534869550),(326,13764334261897),(328,8176261616931388),(329,27961674385),(330,193377),(331,25815466030),(332,15829951401609),(333,1483950328793361601541135),(334,32262643808),(336,54625934),(344,32122162831),(346,25547327118),(349,17480965242513),(352,16383069216415),(358,2292091976854298153),(359,2291985805800398353),(364,2292128880022285849),(366,2182985033658438185),(367,2292126543291643439),(369,50393631),(371,50415200),(372,3947871134817805),(373,14304404331051),(377,16863291323025),(380,213789),(382,66447031),(383,34291966637),(384,32528492178),(386,17548072009365),(387,4582419226525726255),(394,219935),(395,21311373730854),(396,16448426692230),(407,4477021459099733),(408,1173551973067065161242),(414,4476744286105113),(415,58542125),(418,4406377156212265),(419,25811271744),(422,17336668045343),(423,8881056499690080),(425,5660923447027194394),(427,17349985278124),(428,8495820101227181),(430,2255782325351905339),(432,16232312240173),(433,55673428),(434,13237654154154551),(435,313804452028218876538740628130),(436,13218612853823),(437,612880421660085834142538402),(438,8882981866363488),(439,21381067406),(440,8311287464352268),(441,3027142944476187890246),(447,4330716830105901632),(448,17557487739565),(451,13449174320438815),(453,1173570164830543028750),(454,25954172462),(460,8989358008655519),(465,13426109235776),(466,8177094318133820),(469,67184700),(470,17626477992621),(472,16455825729186),(475,15965241806889),(476,14256965449455114),(487,28495626836),(488,8600752596816532),(489,7507349336304773),(490,14872049166469),(491,15828877396617),(492,2291987043023354927),(493,50412696),(494,15696547383940),(495,15696548432516),(501,8178677569393348),(502,22624979182153),(504,1922197203003926977668),(506,6765864154333200),(512,13449173781487163),(513,16589230792351),(514,4476744293709359),(520,600867779539385255236634),(522,15970888681608),(525,13839371951271),(530,25854790888985),(536,16108059989642),(544,11688643994617868),(545,88739),(551,4511953607518947994),(554,31730014916),(557,10492233063878159),(559,34426185931),(562,8881056095961146),(563,8744166256178),(564,17557481424577),(565,6893260553058295310),(566,11759150042456590),(570,16592452820682),(571,27960615557),(572,16383207117966),(573,27567399566),(574,17551297699487),(584,51207214),(585,11980319314085),(596,16234593941549),(597,39487557135),(601,16593392080073),(610,12815647716448300),(611,16317441463973),(614,16249124653733),(619,11970670340647492),(620,11969020535539732),(621,11970670340647444),(622,26222869534),(623,34017225417),(624,15147331848340),(625,25814925356),(626,16796599290004),(627,16797136160916),(629,4476813820862029),(630,8192407150157),(637,16314620021413),(638,3825818345619619864),(640,16587612308639),(647,6063482661833860),(648,32123213455),(649,1848139587001635864630),(650,17693306870436),(653,1163698193149439382459524),(654,13421544260126),(658,55652441),(661,13216725880848),(663,1959036859198928617502),(668,3536215229201705488),(669,31854777994),(670,4475091667938863),(671,16312062531231),(674,600867454822469225690126),(675,26332602867273),(680,8457464676663872),(690,17692233126025),(691,7984500742729),(708,4476191179568687),(711,24202299093072),(716,4620675245452675272),(717,17488635880619),(720,4548086718262460480),(727,16731107859630),(738,17349178398892),(739,4620393151731185877),(740,45664479769),(741,17620140565004),(742,13426099502608),(745,8877338803618334),(750,47270111824),(754,16246155302925),(758,3465180049303437351),(761,11970669802986004),(765,26198929625173),(766,17418427929745),(770,1182753896725525078039723),(772,4511953608862424235),(779,4403831274281687125),(780,213845),(782,4602519490029769378),(784,8949360842293311),(785,2337357418841753601169),(789,16246132201997),(791,32273436840),(792,17692233142440),(795,8386960789421713),(797,7516304245514867754),(799,8354875116201114),(805,17614481939983),(813,31730014875),(814,7281765152180967468),(815,3284754314372610095),(817,34020360849),(820,4620675446903234210),(822,31594995373),(829,1144938034923066742102690),(831,1485187541779794216377882),(836,17349582624940),(843,3756204266270320526370),(845,17478126174783),(850,17624595028073),(852,16592452526734),(858,4620673727438872226),(866,17487022103726),(867,32123737738),(870,13213498393152),(874,12673878489058825),(878,6633563740605292617),(901,7516303142908367898),(906,10915272581729305),(916,4566349675407170210),(919,9023168515707452),(921,62740111),(923,25854794064425),(924,8385307077795373),(927,9021516841263163),(931,22720879749),(937,8918925657080994),(940,9024755113737870),(943,13484220849641564),(944,8390120671074351),(945,591423245649162930270268),(947,8495889458930191),(955,3826243865606654528),(956,34426185964),(957,16518489919584),(960,14315832768529),(963,26267917806702),(964,26267917806654),(965,26267917802558),(966,26267916753982),(967,13449173917031486),(974,1206236493492571726492822),(977,17626477227246),(978,4620674625356528802),(979,17626477223102),(980,8988952148672702),(981,17557085609150),(989,22588497960),(992,203559),(995,7335878509758284834),(999,207625),(1002,199439),(1004,215833),(1005,1996074744839839223940),(1006,213885),(1007,1145039690876508902609570),(1009,16589229743761),(1010,572496741619840273648708),(1012,25813921847),(1013,2365513745511573911593),(1015,16795902683661),(1016,13833189533829),(1018,34291966669),(1021,211839),(1022,8989364453469855),(1024,16309915047562),(1025,4477021452532756),(1026,1173497366922792039991),(1032,196407),(1033,8877339877360158),(1034,21380014731),(1036,211767),(1038,215863),(1040,34283548319),(1041,211771),(1042,51304494647),(1044,2183724731851632169),(1045,32252174448),(1046,16589230005905),(1047,13218600484383),(1048,12530343563431),(1051,203589),(1052,456370537719474817843784097350),(1053,8460704581503625),(1054,215881),(1055,217929),(1056,219977),(1057,16589228957329),(1059,213837),(1060,8425382101751980),(1063,217935),(1064,17614481940011),(1066,17078481493),(1067,2292092597885236783),(1068,8495403609958545),(1071,1118157381129707490326),(1072,7516303143849202714),(1073,7444245549811274778),(1074,7732475925962986522),(1076,16448428265094),(1077,7011619336587609122),(1079,208745),(1083,6062176712546328),(1084,11759152459979334),(1085,8495816743920270),(1086,215929),(1087,53303467),(1089,17555867407561),(1090,5390323470734230562),(1093,13426107662912),(1094,10915890115400214),(1096,1792762621681473227908),(1098,1995748864086720455825),(1099,2256100638004920892),(1100,8988677133917858),(1101,15147331818117),(1102,217969),(1103,17557486919327),(1106,26267915415087),(1109,14252498304657),(1110,1968276765136383917080),(1113,11759150178277958),(1114,8989433312674978),(1116,6838846670840452),(1117,17626478013678),(1120,4405820148964909),(1121,1173570163732780195902),(1122,3482842190580051500),(1127,17479206497888),(1130,51199120),(1132,15147331848357),(1137,13393442824825419),(1138,32273436837),(1140,14312745760785),(1142,13080099640991),(1143,25546276491),(1148,14821356358880278),(1149,11429480527913),(1151,13079830937220),(1156,11842742985359),(1161,33860679705),(1162,17349560301680),(1163,3843905729190507153),(1164,15964965992489),(1165,4476814213537325),(1176,16173550358155),(1177,23380213668425),(1178,14664816235153),(1188,8494304110138001),(1189,2327141174671534258206),(1190,28628559496),(1193,8606205913659),(1194,8918235100058308),(1199,4602589857032537250),(1200,3811454284453059009050),(1201,1324406191591051335315990),(1202,6132545456725016),(1203,2264057218816747327624),(1204,2183901960995908116),(1205,8599512944781884),(1206,5849965724193288),(1207,7048441475699334),(1208,11842745355919),(1209,63023188),(1210,14251959336593),(1211,34288797329),(1217,61953069),(1218,55388220),(1219,17349582608037),(1220,1792762621682010100868),(1222,8494098489643693),(1223,45656344601),(1224,8988539551313567),(1227,8988608013636778),(1230,2183901753897951273),(1234,25680762511),(1235,4406374609230409),(1236,8493548055386769),(1237,8460705126259886),(1243,50418334),(1245,3826349694823768708),(1259,24606965804),(1260,3572702457211719815),(1262,8318657665518213),(1263,13237650787684873),(1264,21223470110),(1265,26213937249),(1266,4186037739807864891),(1267,11758256689549838),(1269,22962928652814),(1270,11760318273576465),(1271,17626207216301),(1272,26130208037435),(1273,55652436),(1274,591423100616634926915098),(1275,8876926486757912),(1276,8877339877360152),(1277,2183725623458164249),(1280,16590976162413),(1285,20426290207),(1286,19352548377),(1287,13215377441344),(1289,31452649005),(1300,28491950096),(1307,16519569134176),(1308,50412688),(1312,8606205399099),(1318,8878025998393921),(1319,8494579525966481),(1323,4581789214680046093),(1332,34410421919),(1338,16588959996561),(1339,26486067365),(1344,1126334332071099257370),(1345,199467),(1346,3428580591243386409),(1349,33750620868),(1361,14252499099295),(1365,41496720),(1383,4477021452532795),(1384,4348800437873095313),(1386,2996110820121608),(1388,34020350597),(1392,33868019756),(1398,3473576614477994679849),(1408,2033040465814479519377),(1410,32260022326),(1434,16383072353937),(1438,28507678796),(1442,16245767637147),(1447,8879675265827392),(1449,8457462797615680),(1450,28361698446),(1451,16584793213066),(1457,31993716387),(1462,3483194310388687404),(1465,32253730841),(1466,9018614755384873),(1469,25814452288),(1470,3140071076980878878),(1471,4582423495455047223),(1474,4620673727434933407),(1478,16513920720992),(1479,17479216169535),(1482,17413998744772),(1483,11759356201950734),(1484,7050089789165632),(1490,17417757629130),(1502,16249249159844),(1503,17555458440846),(1504,13393442825106005),(1505,8949360853286440),(1506,17419646114477),(1509,8878441536479809),(1510,16383070518923),(1511,17626196957851),(1512,14045636759617),(1514,4600369248871464598),(1517,16524007526565),(1518,11758256690334734),(1526,7048435559879264),(1531,50409616),(1536,2365785725878992465054),(1537,11056284545343021),(1539,31177363517),(1542,8606197249556),(1545,16447353732758),(1546,2183901753897950761),(1547,2183724731851370025),(1548,51035564091),(1549,9861050570910740),(1550,8744182524478),(1551,16589229740697),(1552,44121128),(1554,25543124622),(1555,34289608370),(1556,14311925762056),(1561,4367980190405057186),(1562,16593123117201),(1563,17349582638764),(1565,28642215577),(1568,34022742229),(1573,50409503),(1590,11056636599492141),(1598,4477020376692279),(1602,1173568825486730616337),(1618,16588422853265),(1628,34279874207),(1635,22861137960),(1639,17546997218948),(1652,28506688165),(1653,8915760660437649),(1654,17693180526783),(1655,27432946341),(1661,8954249337723547),(1663,3717134510257938052),(1667,1192254240421764630403226),(1670,2365785827231221708838),(1671,17623354235452),(1672,3681352831417227303),(1674,2289943734872988186),(1682,28391767314958),(1684,34426181787),(1685,4477021452531255),(1686,8988604113436305),(1687,17418832677012),(1688,12530342776463),(1689,2291984497710488090),(1690,4295746327935242320),(1692,29583837337),(1693,24607800986),(1695,8458914519942801),(1697,26195163918416),(1699,26749511816),(1703,11759152459977801),(1704,11980319309462),(1705,58545197),(1709,4439155489700871180),(1712,8670639898856598),(1714,8600133716494996),(1719,4477021459884569),(1720,4329871177762783271),(1721,4476532222090797),(1722,17338554447968),(1724,34273574554),(1727,13215379258935),(1728,8495816744976017),(1729,13378666515167291),(1730,4476745906694676),(1734,23376050819604),(1735,16588416033422),(1736,5984763572326273548),(1737,24607800974),(1739,22588444703),(1741,12048632980101),(1742,14252096430734),(1744,14252096446097),(1745,27017947271),(1747,12047289496209),(1749,31602348200),(1750,8950049109503552),(1751,3483475992062534277),(1752,13378666520409645),(1755,34291942063),(1757,3501490389229839492),(1758,1173624206928308641854),(1760,16383071305361),(1761,15965234418188),(1762,17475181264927),(1763,21246296122),(1764,8493685769052814),(1766,17475993402465),(1767,16589901879953),(1768,1866621937734135915150),(1771,4602589857029119650),(1772,8918855859934362),(1776,141381939357543657493976585222),(1777,11566118387752),(1779,26267917514271),(1781,2254513278874835482),(1782,32793749549),(1784,17418833472196),(1786,61954693),(1791,26130198591021),(1792,67192877),(1795,8389986461243046),(1796,4582072756899201063),(1797,2365081049073910316070),(1798,8988677405264034),(1799,17624594501328),(1801,34288796350),(1803,16933634019990),(1807,8177094996856965),(1808,8493685758829167),(1809,3064271006625493690892),(1813,220001),(1814,34020360877),(1818,67195949),(1819,31452124827),(1823,15965762902541),(1824,23932512403),(1826,8882986311865004),(1827,17479216185407),(1829,32805067465),(1830,16797136956052),(1836,16796599294612),(1837,14252096437905),(1839,8988604112669841),(1840,17271987721866),(1841,8989294401258658),(1842,4264468891607095),(1843,16524806543015),(1847,16386434642598),(1849,22323210281),(1850,529875304121149771747844),(1853,9024608411929220),(1857,8460567284127789),(1859,31181557805),(1860,61949997),(1861,16593392058001),(1864,17555867385489),(1874,24603604110),(1875,8599858837792901),(1896,27296087702),(1897,28642194053),(1906,3970675296704475793),(1910,13449174320455215),(1911,31177363516),(1913,27567403665),(1915,34420631656),(1918,4186670233060135433),(1919,26198391418393),(1920,14320667008135),(1922,25814923835),(1923,20036520529),(1926,8495820638098089),(1928,17555867409097),(1930,27970052741),(1931,2364395797128131927593),(1932,5912705221567730184),(1933,13286389923473),(1940,32805062809),(1941,4367980190407951522),(1947,2226532450392323469969),(1948,2338025255403793242786),(1950,1201449166453429206069905),(1952,2183901962205182029),(1953,2356399801147989785762),(1957,6697561039654559),(1958,24202298039885),(1979,23529857617),(1981,31855302827),(1982,32805067397),(1990,10492579216119851),(1991,17626207205531),(1992,25854794034713),(1993,4566173758381447842),(1994,23110648381),(1995,4566173758384342178),(1998,31855302287),(1999,17551303466641),(2001,17418428455620),(2002,16383071298190),(2003,27836912270),(2005,5984022775561750540),(2006,25854790905911),(2007,13904193068171),(2008,17477328500264),(2009,14252499099281),(2010,6838846670838916),(2012,6020790444393520654),(2013,13833995626641),(2014,25543128217),(2017,24204447889481),(2019,3473900873859744420369),(2022,16930540701334),(2024,199463),(2025,61954729),(2026,3970782161138690180),(2030,14252499091089),(2031,26267918593086),(2038,591339711614090814191130),(2039,10915890115400217),(2040,17479199915551),(2041,26267918594622),(2042,25854794588745),(2043,8882986581084332),(2044,66431641),(2045,34426189013),(2047,53304491),(2048,17488632971966),(2049,31998188233),(2051,8989020060222626),(2054,7085755747341444),(2055,8178677569393288),(2056,6836922120737924),(2057,4476815299096638),(2058,11564209943056),(2059,11565283684369),(2061,4511425704497862283),(2064,213819),(2068,3500503712831706249),(2070,4006810749039628455),(2071,16796194517652),(2072,2292129434345438249),(2073,7508385767961233),(2074,195449),(2076,5850372403912206),(2077,4602555294621465775),(2078,8811239547181722),(2079,17413864512145),(2080,3027449752200130366472),(2081,7507624615810182),(2082,4265433514420756),(2083,8606205913625),(2084,31859758735),(2085,32806906521),(2086,10915477798539807),(2087,17626208786637),(2090,34021169307),(2092,6677217972756),(2093,211791),(2094,219989),(2098,16588409740424),(2102,16593392081550),(2104,8988395661241998),(2105,32399241873),(2106,26223131744),(2107,27970065041),(2108,25854794051639),(2109,3885295692415298998792),(2111,15146256009355),(2112,9024613790093509),(2113,26267917808190),(2114,26267917515835),(2116,26267918594670),(2118,3898618669983928453),(2119,2291987044768715311),(2123,26267918593134),(2124,26267915417135),(2125,13449174320472655),(2126,17557083483807),(2127,7050432593597062),(2129,33201667738),(2131,1173569881637981285913),(2132,28507736741),(2134,13207041243693),(2135,13245351814817880),(2137,26267918564407),(2138,17418830579885),(2139,14321475986056),(2140,25854782762537),(2141,3500961729889246852),(2142,3970641080187719812),(2143,22967089928777),(2146,33191962760),(2147,2201175560589974042),(2148,16383207118025),(2150,9023433858128401),(2151,25854793257527),(2152,16315023723140),(2153,16313948932740),(2154,4602202692574348450),(2157,25855600683096),(2159,9058972856847502),(2164,26267916727855),(2166,34426180325),(2167,3500820990655270020),(2170,25855332248661),(2172,17557084275375),(2173,4477021058004511),(2174,9024755802143919),(2175,34426184421),(2176,8495405637407368),(2177,55465244215),(2179,4476745896717849),(2180,4403303646150344340),(2181,8949357888204312),(2182,4265431905122384),(2183,4265433515735120),(2184,3736100264967216262),(2187,23380216818196),(2189,1173497824663765557310),(2190,56404768311),(2193,12527379213848),(2194,13378805572876348),(2196,17475970035247),(2198,44648493),(2199,17626459618958),(2201,16588423123601),(2203,26130210396717),(2204,13080230441617),(2205,17556546639550),(2207,17557486942381),(2208,141381953524390904523374726148),(2210,4602590134457163426),(2211,13286388872337),(2212,9024755129766063),(2218,13286388870289),(2219,4602480794114019495),(2222,12527383658550),(2223,11759150178277902),(2224,11759152459979278),(2225,8811378326978195),(2228,17626208770733),(2229,19358859289),(2231,41496696),(2232,49888915),(2233,25543126031),(2235,8847524773337796),(2236,1173497366922792041531),(2238,7332601348308625),(2241,13378666921752635),(2244,6697079466695815),(2246,34288796319),(2248,2051487103508289498246),(2249,4439931887864602281),(2251,28947171041865),(2254,17418424770207),(2255,8494098489365137),(2256,2356470166586377715354),(2257,8460704186473646),(2258,29583839877),(2259,11840182600236),(2260,24202298038857),(2261,24204447887437),(2262,4600510672747176580),(2263,24202298040397),(2264,3507137472644978611772),(2266,25549422222),(2267,4330643718895084056),(2268,9997661137810452),(2269,11977627844654),(2271,8606197249561),(2272,21244199482),(2273,32123738283),(2274,8318177032639689),(2276,34291942078),(2278,28494080651),(2282,17416687291012),(2284,21246308449),(2285,8455127409148446),(2286,8947708622062110),(2287,16524537583269),(2288,16249249158820),(2289,1173570164832963957310),(2290,14657823253125),(2294,2254346609730105933848),(2295,8495820645179025),(2296,24206058496073),(2297,24202299088457),(2298,31328406153),(2299,13449173906783279),(2303,16524545215688),(2304,14389802781321),(2308,6766965545009192),(2311,11566118359070),(2312,4582425149175313041),(2313,185127),(2315,8879678471305768),(2316,17626474835631),(2318,10351427123695110),(2319,13218612595352),(2320,22825489696785),(2322,17480549957663),(2325,8493755160682126),(2326,8918513877615778),(2328,3464157635019833360),(2329,9023792384938641),(2330,1118157697788652851734),(2331,12674015933009960),(2333,7259959083209865),(2334,3681987379683697216),(2337,32400286350),(2340,25855332231735),(2341,25549422234),(2342,32400286344),(2343,3753832705847534212),(2344,4403825353660069933),(2346,3826102565609973824),(2347,13216847527960),(2348,8948395816829480),(2349,4265293525327927),(2350,1958964513591634729536),(2352,13214566088762),(2353,4330222602856731200),(2354,12530342776457),(2358,55941833),(2363,16317309628629),(2364,34010913449),(2368,29031212680),(2369,4330505730185798208),(2370,32400300708),(2371,28642218649),(2372,3717731401039385152),(2373,1903624284602066309184),(2374,13237654151786025),(2379,145115121224402668822580431876),(2382,31733160643),(2384,1848138526586014826520),(2385,8494579525980845),(2387,9023792653376197),(2389,16317849112744),(2393,33734351019),(2394,10915891057019926),(2395,33733826186),(2396,17557486923423),(2398,23399061135),(2402,4406377435939387),(2403,2292093906378340425),(2405,31452649103),(2406,8206289616549968),(2407,14664268067473),(2408,16386830994574),(2411,27831131807),(2413,3771846210603000457),(2414,24275050591791),(2415,34291942047),(2416,44101672),(2417,16042560686760),(2418,17274131786894),(2419,34379954221),(2423,34291412639),(2424,34426678943),(2426,21594709194290),(2427,11056284949044781),(2428,2183900653711823401),(2431,11978435248174),(2432,21380013195),(2434,11979775302696),(2435,13449173369910831),(2441,28942861364774),(2442,2292092597884981807),(2443,26267914632251),(2444,24607800977),(2445,34288004767),(2446,917894696594267584400516),(2448,16313948932745),(2450,1755508979416630582825),(2451,33738538646),(2452,8318657665536657),(2455,26267914632247),(2457,17546996429457),(2458,8330924829209),(2459,23125590060),(2463,7296999017226894)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s30149,get4 s30149 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s30149 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x56240b72b581e2193866602d8cfe5178e4650e41e312981e219995ce1c5c59655a41e319386661ca91da8e49e961e381e255995621c5958d1e3d6da43b41e31a887e2294878e07894391e3ca52946914e45490323ee9b6257a86ea99282dd078d5ca58481e21e3819657f47e357996ce1c5960d129c33212945cb2bb85c9150c5421f843af3a498d909bc26e0eb43f707083f50d5ca6e0d54b6b1cd8fc10efc6c60ef4a032da8a01406c7226d740eb1cb80e9404c40a73a40c725280c53ffca0279b4a7b06b80de85d44a729e96ca1298ad65b08a523909056064a632084960a58c88fe4024a7b0ce8a793f9e25a29d9d1129ec64e1298a7a2b58fe63ff96d2519a21619990124064fff1998ffe517943a50f942e07aca5207a4fff8918722064a28e8aa8a9e2838ffe294821223fa21a2c78c1e438956a88195653ffc192891925658396363ff96023a486f229291853f9cfe617d94653f9cad6891866633fc0b650b945e307a21a24789428db944e551944529ec4a61c8a001129c33233f84a641596325b296c23908fe6193960a5788ad62c082b63a4904a463919243e903a199958685c911a59c89ea430883a72d969229e96822be8d029944fe757896ca56e96323f6c2b61a89a6533fc33233f433726585fa0cd4cff1298cfe3f6864e3f98d7a5b48a525858ad64048b1e43a90fa9468666564501324789365a6a07e5a14fe73f9833a5178a5219990113f9cad61658fe68918e921bea1328f1919a715906a29490ae8d588fe247905d41ac666562505f417a4f259da2fa599505f55da07e55e4fff23f82113f6ccfe16295c63f6864e3ff501b4ce9591404c33a517943a50b82af1c182ad3ffe24633f8ad63f981563a486fa56f959a8f190ae46295a623f891e042a16e56b4fe78918d2658d95f2294870688d891e24d894258996227ee961d3f3d1fa248871a2b5864e19991725589e960e68c1e7399e0e8864cff57995ee2948666558864e572a51a4538ff641295cd129c4a648a84a63da8332193960a5b295e23f38e86859918e8108cfe58c44a71298f6a1da86661c685960cc958d129cf6a193876a19986be1c685967d88fe6129a4b13f9d18e810833255a8cff0ad86aa33f4fdb50c85a256544a734984a53f3d6ca1c195e13f0c28a5ea447b2be90fe7bd8479082c84e258818e81e82c20af820a014447b11e847604f88b22cf80226ec87b93ebcfae250990d3ebc91e24d99167ee9911358cd627454fa762e866e85c97ad3e8c8fe244936a5684be389c86be98c99624d6990e65a9b5a5688e922f84f9b2a382552b9e3562b949e72b58b021138e921be82b66b984262798e42413a0426589c56432918e8f9883a3c59c426644cc35dc830a3304f1f1be8e923c7a60e3479d166844f9719a8bdd3e4c33258e961257a8d1a3a48e4a601a042463a60e3c79696347833a74594613e2ccf225e8cb5160cd621604f878b596b53ccc01a4e14f0b00698d53a8c97e35da49d398d41a58b4e3f00697510d0c3425304e2b244999137fc33a0cc943d139c39a1394dfb8f9892a5929646065a48535fc33243b4d7b0cc833a5194d7725f9e2934fc48a34f85f60cea2466b9871a50e91a6468945e1bc904a05b832e46387123ee9bfe5124d3f8919ae61c68d1a47e892257992ca0cb9fbe45c918e1c48fba6ff95d5346c6f21be95c9330c66a5ae4c930069741319cff66f3a2dd316d7160c29605314c01a6474bf748993ed2f8c8fe4614bdf0cc96d52f5c01a5954bcf64988ca963990d2e9df6654f4ba319a8b8f0c5a3b52b9d6462b996412e0cc1e19e4b7316285ae5e34b2f28fa4a92cac36687791212c9e4ba0df4b232a78a0e5804ae70ce8b1e510891e7ee9649290c3322904adb0cc93f1290c31654c493f486833a1ed999e6cd9441240c33a51048e329988e1239c2b63a28aee4fa48e30429292312883609c48df2508c1a88648c70b3a0b1226d96685c97d121cc51e5ee481f1959711205ce46205481b0ce83b9205c53e51447eb0fd87e90bfc73a0bf83022b08a3281d47a377f98311e4c33a52c43af39183ae18e478f2b49b622479a851c7c3162e947171ba91811c4ce023849efa1b14697094865b2999d4d17bcf621c9a1fa17b865919ccae67f6465b38f853e1b145f719980b517bcd5e1c996c6177cf62357a1f21c9a1fa35a8a9a2e341d329987a101bc786290814e01ba4420749a4a42245cb3a282b643145bf0dd9a4d159c01a672455f00699c1156c01a5d3453f3848ade87aa06a8c141335c78131141d9a6659999656a997d129cf163c68e863a48e4a63044273a48691105ce4a1c5441335da325103d4b294694890efc01a5cf43bb00694b90edc01a53142b3296a081095d61a41295f5089c2b25c8421f2fd8065080ce9216f41ef07d81da07b9c4907ed61a1bc95f504cc1325bf98e504cd05e04c41eb3a486f281841d72c1a469071c65652c416f8b89b7505acd1e16041573a4923504cdafe5c4412f3918e29) (ReplayFast.packedGroup 6 0x20833212ccad6006965a59896565748a5296e8121114c332114448f53a87964d444530468082006965a597961a2948e8a1aa82b6114873269d8f725988abe6fb848e1268f8a41696468639649126c01a1fa448f006965a2948ad659581224388ff684da5ae5924453020801a597961a0eb921a0f78ffa12384523898e36706a635123c082006965a294961a488921a591833a510848e7a69d22592448f04686aa3a28ad64398fba3b28c9a1cd828a40aa63645c8d8e139445304680820069c964d487e90f7c01a02095d2597961a0eb82b61aa8e8a5968a520468ad62c08f725989bee42b8e4223fa1d21fa918e4668fba4309c563b2883a21b812232696462f5a38a4d443af020801a5968a520468ad62c089fa593983226487ea45b917e1729c5682e81222c789ae2f5886a1e094ea591434300695f65868e8a2b58e4a07e98fa8f1964623d9641048df862b9411b0cc8122046801a02089c658686a20d08f5a3faa5ce59143430068082271961a048811a597833a510834257d83ae57482ff06482fd0ebc01a0ad833a5108e8a2b598061ba904e4119bd6715916e60c8e0227e9d228f6a3e65924343020801a596961a271965e0ce94421a881220468732574844e0d0964e97889c658695d21138736488921a98d904247691727488dd28d2964a9509e690d0c7361a8981a0b391da74c42df15d91c1095e0b263241230cc8122046801a0208ad6586965a5988a523a48e420b787ea0958d6298c899259281fa3e6964e4618e32241a3d9095c082006961a3a489c61a882b60468ad62c087ea358a632064964a09581fa3e6a18e4639186590964681090c223f9b1e2be8cea1a4883a23088a212394ee76642df020801a5988122597801a02089c658686a23a482b62b587ea98c825607e918e8108fba1a4849a89241230cc811a006808227195d258696620eb8e921bea0424638f168fb8d1e5929d161fa411b046812202082de0cc801a2408192006921a3a3999d0b7c3320b7431f2a79f1d0b7c0823de811a048801a2718ad6595961a59696621a889023a48e42001810a98c964207ea3c50b2d0460eb4123048808219d41230468332020801a98c8901046c0820cc801a271965616295d1020c666020812271683320208122046831e049de3628087220b294d1046c082046812696f8cc635e41270468082048812609683325b5925a497872a3d88f49096cb3e0e78ce65de411b0cc812202082de3d993de38c8a4a1b18e02193825a3c1833a37f945e0ad8e926c282d2046431f04993ed0b7c25a0498bf5096c3320b7871a1af864e0208cc60498ad658e96125638e4a0ea87665b38a5284290ae202919223f8c0240e8df218b863a0c785e2096982678b42df193808233181260cc9e9658e961257a958e34683aa78e82d67474123020812217d81268ce8bf5048c12602083de048812602084b23d9a5be33184520d082dd12ce31a2f74123049808204883df5708cc635f412302084b23318f660cc83de579812258d44b319381263e48081114c6a204894ae75b42df0b784523d9a5be58f812257b445358e95ea5b58f6204843df43b8e420ce8dfe3f69435048c6a2113812279f84b211d42df570a5be57142673838e0634b412702082660498332020826628082de58f963637f835a42a93e50b7c266199864e1aa8e8a0208722280833a0b7a21644b853e38086c60d68d7a50e91a234f88ce05b878e178839a09486210d6c7228aa8b228a342df1c880821da833a1938a020f7925251782cb05b81920e68a2a0844267020a31a0cc864e1998ad62c0845258f920e48295ce55a963657c8e8642a8a521c1a1660ea962a809918e464919a3058c263038fba43e903a587a0f295a82de3808e0627a82660d69c9640b96223e3884232890ca0b2a249114c64e19982b61aa8e8a1148a52046c7161d9871a048a4ca03d9e4a0469e7d1c5e2167a5863257b961633f959118ccd1a3c4a02678e918e101a04255884fa10944533a286aa0ad8ad65b4960e0f795e61be904a463a0423ee84263b2844a32684e90f7c6aa5b48d3e8d341e34188cbd020c4a61caa392020922a0ce8082129864e58281e20cc9632492945a49396c21aaa2aa8a3a35a39180962838a9e14f91365a841e3020864e19984a61ca8332582963256195e21aa83aa1ba8451020c33a02040b70f3854a7a140830cc866612980b61938ad665c8082517943a50b982e513408365c80de1caa392064a2aa8a39e36025a35a0848a0e28c82862a78ac2030807e01e808203e88fe2708f564f986322ee9ce643a958a563a0f655c40b719984a602d864e078943e58d95f239187163f341e3199872a07883de698a2ae0a1a5c9078c72a8e481e2518943650e942e1aa8cff1ba9509078c72a8e481e22948cfe55991ea47b958e391a35a1aa8e8a1ae912e1c4957533fc72a8e48cfe16595e933fcc1e29486aa1ae948233f8e461658fcd33fd20248195fa1f8c7128d641e35798596)) (q (ReplayFast.packedGroup 6 0x11585e64a486420eb412b020812a016897e6528336006939656881ab0419f7629b827640a866e091823a19583ae179412b020805a0cd812a29a82b609d801a19b86567fc824e5f393964e798de0bf85660aa912a3a2a5b672095a2178950262441674d6a0b24d8412b0cd801a04a81aa65899a282c997904ac5ca0cd801a2cb808201682b62b593924e6996266898de264823608b81aa65e892a8d78ace1e190e243990ea82d8ff6423907a41299ce9999d2262499921f1a17e86393d67d587fe2f18d323a5812a059a52d06ac33600699624e5808201682763ff897a6e798922719e0a6a889e611399ce79a9d2238a41a33df8005058cac2082405b0cd801a09596a6020866e020816208e824612c82560718a520cd8ad6006833a01685ca2c7852a103405b46e891e01681a253381aa7d3416312c8082058825607183362b5801a19b85ca0ce8a6e294827646e948a52c840e3078e46453a21a3fd891e0168fe26d1862e5338afa06887d221389a20af8f3a8b841a323f894e247805a04394ce01481a27d34163020866e09584b20cd8082006816208a824e08892e5058c25607184b229483362b5801a172871a4b983720168b1e43a90fa058a51a1e4416300697d205886ba5ef405b25380591c6c33600689a60ce82d753894b21aa8815095c0820718a6e12c833609d8ad6006902a7dd8106139866e08a824e091823a195861a03792e660682560b5938a01485e609e83ae0c7a6663de42d709d84e6037810640a8a6e0b58c0230792a2806805220c882e09e8976868a0a90b5c27613980de7dd822a041902a29b878e99983ae17992f216592a1095cad6006855e5f4999660b98e1071c08219b81c5088d81a5a741c712c8ad6294801a0cd82229418b1e43a90fa0714223020866e020827640a84b21c6822a09392e608e82460cd8ad60068c5e08882d6172878e095960a4e2938e39180524b4a21a09e8e021e2831d095c0820068ad60cd84b21c6822a09392e60888c5e0b585ca1e3a6661fa8256380a22e4b48c3239190e67e198c9095c2221e38e9e5e2a47a8868e4609547eb0068b72271478f3dea4226d6831e38092d10b5cf7e7b482d676141c70cd8082006833a0ed948a85c81c51c6c08219b87191e2c8fe0fe81960c082f63cd8abe23c471b12c8336006822231787176039ddd088c222931995d12cc33600684b236646cf3958e4e7c98e9e8b4978a3cb86cd1bec3361a4c01a366462f539904a52c44b3006833612c99be020a666624866e16597cd179c05280693b112cc4b20cd80822b5801a3de99be6738e9217298de9088e4a1bca3c665885e60c745cb1958081139c19699f44b3020833600682fe3df8006040810666f99623f5a5c1126c72205b445343890ea3fd90fa4129a46602a17267b43df0b59d910ebcb1a69896aa81643430b482d673f433719a8081095c25663343132be9156284a0790bfc6aa15941fb00699a61aa9919058c01a90b411b00698ba1aa98e1020c082006811a930412390f8621046c332020801a1fa82fe020801a488921a07e811a0488bd633b916a3fa913e3d693e6591825a4f78e023888ace706964225f8ded048c1fa0bf8e9e020801a5968a5205895f62b5812243a90fa946956e0c4964e2bd9882265811a0e180820068b1a24f8c121374313020801a04682fe05895f65968a522b5812243a90fa946956e93c964643981fa0468386020801a24f84f2046838630c908e020801a3268312590810a1379f3a08143136c682ce6c842ff020801a1fa8082006965e0eb8e8a05895f607e82b60468ad60c4965a2949d2259282fe574848e5919e9a241a18e43892c2278a0b621c4313020801a59786aa3a2965a294811a2b5965604890e643a8fba43e8eca9468c9a7e9956d07ec3320c481620208ad6006965a598a2162948e9207e87ea7bb91850c4c33202081620c4811a00695f612c8cee7e98fd10c4c3320c480823dc82b60588ad62c0801a596965e57d96628858a523a286aa41281fa1269bee463918606490c223f834276f883a2f588c291596490c4c3320f741630208162006a4c1058c4520a2811a0cd87363969f9a0589a7623e8a9e0c441630cc808200687ea00680825968a522b584520cda5725958122438a0b648887360a28e5a7e68e9e0058f5617e811a1398e0238b8ede3b8a1aa592816238c964d058c01a020965a2948ad604890ea43e90e630c90e282d95d248792163d58d1e0ad899226d89ae08d822e1e085ca591878a5cb89da86390f2058816639a8e963a6a281172dda222c44e71cd8e5a3a78f56347828a5e296460c0815a065a2c25924337114811a020801a13983361cb8a020cc921a56c816d0cdc45213983320ad828a04680822c68ad62c0801a486922259696625748a5242b8e423a4a1d2463919a1fa9c5637e96420cd964e26490c220e9cb65929e9a2fe9645139c45204680822b5801a3de84e669d831e5e78e020cc964659696625958e427a044e7) (ReplayFast.packedGroup 6 0x6a991664388c60f54077046833600693aa01d416700a8336206802a0cd801a232811a64b992605880822b59d22645a6664cd933206a865664398ba244a4b5058c12a00a833600699222068ad600a833600699262948fae2c790ea43e808299993364cc81aa1958fa6643412b0cd811a006802a64b40f34cc992203c94b9046c33a00a833600693323c180760209ff201d802a0cd808209d8ad600693360ee991a40a812a643811a06582f62a78ab62af8ac20af820a81499122b3a0b2380822a0c79a8e86f8f7904ac1aa7dd81066d38192186a0ca3de831d046d916649990e046a3e698c866e43a98ba0a597ad01dc33a01d812a00a8336020801a4cd83ba6d38a9e772412b00683360b7807600a808279e83b901dc33600a801a04a992e00a83360208076006992a0ee9926646a2727dd86be08a900501dc02a0cd801a01d933605840770cd801a00a80822b588ca0ee9926646990e01da6323ff866e2b383ad04ac33600a801a0b7992e04a802a0cd808206a83b904ac12a058c02a0cd808209d801a23283ba646990e0658ace0bd99122a78ab6058412b0068ad60cd802a046d87a649990e98a991501dcbce648405b24aa3e100ac33a04a811a020824e0dc866e7fc89a601d8a5200a805a0ad83362b5801a53894ca52286aa3a285ca05994b23808a72391a0962a581c644194ce86389067a69bd243a881243e93be69b41c752c94e23a28b023dc94e618b9bee1bc918e8bc8fba8d890c104ac33a172812a046802a01682b60cd8ad6006945207194ca01d802a0cd801a52c8e4601680822b5866e522822e44f8f5a52983aa6869e0a0b48702380a08908bc01a52c8e4626491b646f8a520ad8ad62c094e618b8e921bc918e46490c28bca02630c90fa40e8842211886a3058c0e83c826e26c8e0a088c22e6f041c72648b0225c8afa33a8fea539862e3a4918e430883a22b412b0ce8076020802a1958129046c33a0468082195833600a86922948ad600683b652c94ca24a8b1e43a866e43ea172522411b020811a195833600a8a6a09386922699cb2380833a059c336020801a52ca462391a589046c02a01683360468076059833a00683b651494ca07187862b38f5a380a1021c09e0a7b041c700683b651494ca4d394e1059c07604683360068b2e00a85ca6d6833a2b5801a0ed94e652c94ca24a9009046c02a0168076172811a3fa833a04ac33600682d5046c0760cd801a2cb802a0168082046880619b833a00683b653994a61669489046c01a0cd85ca2b58b2e00a811a2c790e23fd833a18b411b944a51501dc6fa00ac08200aa59e01d40f37dd823e041897e65282768f28a6a40a81c501dc08209d802a8f28a6a265812a294902a01683362c68ad6006866e1959ff209382aa038807603c9faa2a7a4227de92ee74886be0eb84322c790e2411811a720a0520d783665bd411b00685e2181a5ea73997d103cc24e7fc866e29a801a2bc987672c9dca380935a4a8868a4e8402b020802a09d84e60419f7629b805a25f812a40a83362b5801a195a50209180f23eda01a2d2936a4c593621ef8e46241a59a20a40f3020802a7dd861a195822a04a805a0cd801a219837e60680f24e88cea3faa0aa90840f36528ffe06a402b04a805a0cd808200685ca03c836a2d2802a0d793164dc935a1ee8e46088811a059936208a8ace3808621046cfea046422300693724a993a1046c97a006931690893aa2a78abe1bc959e2288cea4e840f304a8a52020827640a805a0ad83362b5801a09582c699992ee74880f208a824608e917201486be061827a04682222c9837e661988607e99a62c78e8a438a18e4b0904614d9aed088c01a6068221046ca9e3d6a27e0c789c61879c0103cc05a02082c67488256172812a29483362b5801a19b83ae10ca35e43890ea41190fa03c811a634995685c97c103cdd224bb827640a801a03080f2814a5b645c82be72086be0bd85e2056a5ea1418f5a0d09ec9046c08219b805a0b19d229998256172812a29481c20cd8ad6006a18a0eb84328d790ea43e82ea1aa9e0a17f801a22681190bac01a2b583ae10c8d960ba8f5a77aa10245d9cae7b29ec268682363739dee2df878640443af65398ce5ef82fe65b42c709585ca04a8a52020827640a805a0cd8ad6006a4226d68a9e2af8ac20af82c681483ae08a824645c86be1d0905a2f88fa2103a2f282c99a90ebc0820cd85ca9088abe006812a6d68a520168ad619b9a8e0eb840e10ca35e4388ff611498d241299a9114c01a6d68ad610ca21e3808a528d792a61159e0a67d845204644570068432294a35e439908e17c9b5a2b5a21e38082b60ba99f682a89c6326a3720549c45103d94e633996e660891240243af0659b91095c5ca020805a0cd88666e7837e0959d223fa8336782812a020866e0bacad600682ea63899665f499960bfce4697c42eb0068e8a4a9821e3918a25095cffe09d897a40aa42215d82be0ba422365fa0b265941c748b95a2))) (q (q (ReplayFast.packedGroup 6 0x62c8e4a2e09fde68c903a4648f1d055c11a33040d301e811a015848a2bb815619a864e049857607a86aa0a381e2034932663f98724678a62874880a4638c023078c263ee960a63aa24a0588c9a45c876691940d30a580d262b41e362d8c4270481e209a428f5af96065778d1a07883aa09ac2ea1d99e3907ad93e651962e62f82c661f4157046866a1939b8e316a2de055830a0349775055c6aa0ad919e2bb923a490954a5af9fe209aa1f63199bce3838e0645b918e464919a892a04240e862a109a56a0ae8c6a0ec910a22d407b046805601e92b25ec97fa4ae984209ea35a008866a0e6958266384f28df815501ec11a01581ea8c6807a0a398b21659a310a3c05607a807a8c6811a0a398ae1659a2d01ec72a65c9e368a3a2aa037a35a2b08a32025839a3d5807a137854a739428f0a3805607a872a193866a0469e960b796064c9932a8dfa35a0b586c50b7c6aa1caa31a0b78a621e8834e62a9ae21ba9e390d3e51a4548fba6c1859624893021f8989d0b7d5de16596b10a3c05607a864e19a811a4d0934662f962e8d68e46823801e008839a1b1a086137835a4189ce507ac66a0469aea19aa2de015811a19a864e07a87260b7876a193866a3d88c5a1aa866a391853e1b1828e552976a298a51a4548fba4f8975a9369f3e5d580ce5d8428f1aa82b61c986ee6ed830a5ac8c1e5209eaa3808c5e725828e59f86725a342df19a9b8d07adb8e1aa81ea97f82de078876679283aa31642df7ac8f620b741eb07a97161bd98710b7e5fe165971907ac6ee5be41271c88125058c0220e696ad055c6c6321835a1214127049a001015c66605580560caa029055c056199866a80b942d015c056716864e19a80560d383ae07a82de0ca8156544950e2e094b5055c1620c581550b7c32a0b784a652f41eb193866a07a83b63a4833a58196b2491923e5ad86f24128c1e80991922928a5a43e903a38c966e576830e1a595de12695490edcdfe58b41eb50f943a517945a07a94550ebc0560d3866a0eb832a35e95190ebcd7a5af434f19aa5be55542df8e094bd034c6f241282620348679055d46a50a947e2e09479034d19210191f1015c64e055811a0eb866a0b7866a3e1866a46783ba4a986c60ed83d619a83ba5558a02365919e4a986c60ed85821c88e8a1aa82b62bb848a8ae80d20ca904a2c286f248f968e4639bb6126a0423ee90c2015839a109a24a31c883e0d39e110edd51a51591d652d91ce0c287a219e94763808c260ed94f10eec66a39843af19a811a05583ae0b783ba0f5c66a17090550eec66a52f945654394b6473951229887a294691523ee830a4f8947653f871266743b71a584990ebc7267094157193811a055876619aa3760fc95568ae872a0ea82ea0b786aa651962e0b1993d0bac1e2792415704682ea19a9c268dda2ba05583aa0eb83f27a582de78e85921aa94bd0ebc70631042eb04682e90b6dd920b69df10e7c0fa081821a25a81bd0dfc6126b242eb0ba94aa17098a90deca46197431f390a08d0bfdcd272e89aa71c42eb164859654342df48996b90b5c39a0949ce50a5dfde1c19022859415719381565dd976e55297025c5977246787067f790227ef41576e2830a5ad815657782965ae42c77f7870640e91927f942971c39022826427b00a97f509bdb2e907422f2e39719071c3325b8859697f41570c59605046c66a00a8ada071831608b83320ce8156193866a00a953e50a802a1aa8a521ae954e03c8666610811a47991e254b85de3d8952a07896e9046c66600a86aa29486ba553952e3918e8a0ad8ad6556811a1bc953a46189065508fc60f6875218c425700a833254f422f0ce822d08ec97a9428cf253a838637d9c1e1e5a5c508bc66a00a8a420cc802a2b6831608b815600a942a193802a54b8e4603c823a54e91e61aa8a522bc82566e685ee54a848e199952615f9841095ce8a1aa8ad641286f246391863ee89123b2940201d411b412919243ea172046423b0dc879672594ea187952649a90fe896422f00a8a420c5802a2b681563a286aa03c802a2b583322e3864e54b811a3918a523078ec62379159082c17e084416713c84ea0e7837903cc33a03c415719a8155046c66654840f3071831603c816619a8cc604641671b1866a08b40f319a8166082866a0c580f200a823a6db86660cc952a165952108ec6c608bc02a193902600a8332554952e39192a5082c02a2e840f303c81c719a8165055c02a8ec40f319a831600a9b9a00a81c603c86c628f864e3a4802a2b583322e38156891952e1bca2f28f1891e24d953a2e98075055c02a2b583322e3a2de54a815642b846a247893601da07e54f41c71b1802a1938ada00a83325549a5654b416700a8a41046c02a03cc33250a407700a83320c5954100ac02a006833604680827fc80760588ad6649833a36580f252e990e1959d2219b98ba64582fe5eb411b0ce8162059801a020833600a811a649992e3fa913e4cc933664694ba6449d22) (ReplayFast.packedGroup 6 0x12cc02e44844af00b9f2d129c02e7c9435b00b8b6d014c02e01442bb7f9902204b41e301585f5072c1ca3e59a41072c1ca19386665ff866a5af919e82386c600b866a5af80560f5830a5dd857e0d698b5072c66a0cc81e26e64117072811668141cb12b84a612b84b2072802e193831e1b1835a19982b912cc33212bc66a59f802a0c5953d129c332680446b3fda166316445f2e2a555115c05670083d50fec4f2115436300697350d2c6da015801a2d0433f0fe995a662891666b429f006a41109add9675d89aa73f42570069959072c30a5d6411700a83165d7410f33b83d503cce5a0d8836a1cd828a19240df5e783d5013c3660d7888689683d5012cb3a8d1403f2a6a2ed00bc02e0c580f20138af61dd803e0a78e0200b8ad600a84b2234804a095929e4a38e42963a21e49f88fe043403f00b831600b802a28e402f12ca0ea09580f20138af612c88d25048e4201280560f580de00b803e13b93464758fda1a884fa248850606b9ff204581c9012c04e095804a33185c61de80de1df804a72f908615d804e33189b9012c26a0128a0246a404b2d8804a121426b013826a11a80f27fc83f509ac04e01583d63d99c69013c04e3cc84ae006826a1de80de1df9cbe4218576070804e0958b9a49e426b0cf804e0958b622d58b46341834a09a8c4e006935e4e993664e38c1a32a8f7e7c3426b03c826a037434b013846a3cc834a0138f7e11a833e2d18b6234193a64d9a19a4e3433f0138f3203c98760cf404f117804e01583d62d88b46345940a4f486b6254445f015845d013c02e013804a00f84a600a83164a5445f03c80de1dd877e2d88b4611744a701580f203787761df8b622d184a6117caf211744a700a80560f586b62d88b4634583162549281095d40600a93c503cc25603c801a12944af0ce8469095cf3203cc25601583d612b80f250286b6501869e2d98b4638e8b627b88f624ff8d0a928425701583d612b80f250286b650186c6017825512bc01a12b940603c939d12bc01a13a84ae13a84e5141c0de2d88b56801954636044eb03787761df8b562d184ea01583d613b802a475814a13e9f465ca934625686a251b8c4e75744fb01583d6052802a2d88b464f493461a89d6e3d993fe34386e113bc056037802e2d8804e1de804a2d1803e4558cc63438a1e11444eb00a8f31139c0f283a44b3006939e3cc802a12bc5c649e44a700a87450cfc33e445448f293a35111ac01a470445f94e88a62578d09115dd120f544534c184ea0f5443313b84ae0f5440f2148c7e22843db0a382050f5c3d610c981e10395b600689c6114832a0f694a1114c40e11a4433103802a11a440f006a66d0ffc70a60e43db19991890f5c01a4eb43bb2b49b790cdc3360d343b714e8cb20ecc01a65d43af21597490d3da6a3698db27c243373688db67c0427f77e827e0ff98510bac49273b89aa74e42df04e847e7308ac50b5d4ee46c42c72bca4ed0aed8ee62782965f742af34888210a3c19a67f426b25a9a7d095c0f250441e30cd96bd049c71e04941c7151854a5df416b0ea914a1c182ae9899191049c69a5dc40972fb9ac101ed1323d54057199805501dcae216e405701d8126015807a331816a4ac97b25ff92ba5fc97f619a95820c2864e5b897a619e97da071849a03e8095071c07605a97b2015807a33181265ff866a560864e5e997f639086f2098904a464903a18d85ea18e8fb24638c325fc867a30197da300a20e2de8e924ad92ae3ad979234981c61b18e1a936914268890d61178c9e2108c75071ce025e982620ad8ae24c787824b1a16a25a9a2219897e505ac076049805605a9a3e64f866a19398fe8b7a23a5ad82625018fb240e9fde62b835a1b18a4a078416b01d8126015807a33181c619a826a193919e095816a5ac960a09886f219e904a464903a101863905ace92307828e2988b8239e880a45398723fd88023c3816a63c428f3a4924658186f2412a02646489de292903a446835a577425701d8126467805601e8cc650496be68d99062988262946914e458903211882566418c42704863909ac05601e812601d81c619a8cc64d1994664e962e3908c1e2988e7a45391623fd846219398be098914a61f82570d686c6078c23260d8095071c076049805601e8cc619a9b8e19381c65dd976a5c58b8255241c70158cc66e3864e7f88b0e0ad9b8a3a49bce319830a464919a45396065ac903a94695da39ba1722748a4a5778e0259b9c9659f8aea19890ca5a3883a6d040770cd8076058c66a09b40770cd866a8b7805601e812619a8cc60cd8b8e2b58c1e0c5a3ba390982a886807624da07e095412701ea5be04980f2058866a6f1416304980f201e9b6e96f8056331866a5c681620c281c5058c596577412701e8f5e034ce9e7fd407b015811a01e80d25ec97fa5ff82b61aa984219a864e04995825e997f65e19792412918e464a04240e842613e812d034c07a04680560349942690815619a864e04996ba6409a3a)) (q (ReplayFast.packedGroup 6 0x6991e1aa99b504ac52e006877a04a991d0c4c84e258818e0208afa3a78312051c2c223c412b1aa8c9676f4083009834e020869e238812a0f78146258884e72d801a64786aa0019eca41d8db67b441470f7801a020834e009812a66e88e21a7835e6628d8a064991e1aa800601f8922051852a15496520a084f9154c1921aa9dbe6fb82b600689023a18b0a2bb86be1cb85523c58f0a46385b223390c265685e2230897639f414706480320b0814615484b1248c1920a285ba3c282c205186f21549eb10f7c0820d380261a7801a04a99ba24083de7b749033478d2259a9989122cbb612248e3020877a006802a020834e009991e2388ef22ed857e1a8800623bc4360b948e300a80820d3991e0098bbe1878e324b988ee238882123bc6a20019dea0b9823292b48e32ae8afa3b68e3222ca65267442e36fc84c26b640830208117199801d020c66a0b88082045434f0d388e2009801e3da48e3199834d221c12a666434f0098f790cdc33636b834d149c2c2051402725e821225e8526009440f2ff8359009c0261b58bb625e82e6086402710380262bc897a61a870283b99d11dec01a00a99b5103c17a061835e1de808e2384027064890223b8026249840e22188529658451103c90223b802624982be2688196064897a0d78b1a1c083a21038b3a2ea8dea37d892214d49272ed83a21b548ef25e835e061817a23b8051248cf36364490305e81860d7839223848fb754849679848f73dc9c6923ccb1a8b1835e014808e22948e301488df184860672048d314f8de5232c3160d848c70d883160ec432366d802a0c8469f231853a04a869d231c01a14e812a2a848b71cb816d122c48a7fb46af12286ad117c48a11742df12282dd0f5c48a3f942d712282d500bc02e0f548af95183d5226dbea0f5488752783d508ec23a0f5467319c83d5015c0560f5412304883d5096c25a0f5447b122847921cc8e20f5486b122986d190c6420f542e712282e51d6c75a0f548631229091215c48a29f427309c83d520ad9f60f546b31ac83d5188c6220f548238b483d5206c48a683406b01a83d5205c48a400480b33683d5201d5b20f5480381f83d51fad3520f547e367583d5011c48a01147bf1229c891e4c48a4d2478f12292e11e2c48a48447871228a75179c5e60f5477f4c683d51ded4ea0f54777122a56d1dac48a95947531229c0d1d1c48a95e447f122847d1c7e50a0f5471b1229ef5151c5460f547134f783d50c6c48a0c6470f122a3851c2c48a288470312294ed1bec48a43f44a712983d51bdccd60f5438b0e283d50e6c39a0f546ef1229c6d136c4da0f5447311c83d51b8c48a7ca446f11b83d50e1c3860f543a312283a111dc48a11d46db33383d51b5ccf20f546cf1228d111b0c48a3454483122848113cc4f20f546bb33e83d50e3c38e0f544df13783d5193c48a342459b5e283d515fcd020f5416705983d514ec57e582864e14e457f0789a3214e80560f586b615f99fa34486da1b0457f14e81e268c857e08b90565ac830a4fe8116166993a68b87121e84117219805e045469f19a822d078c57e64e96b25b9853a96f9a360ad853a01583d61a8905619381e25829a2a62a469b76f8f3676b46932b18c7e218468b01583d6272831d16bc01a16b866a5d145af00a857f19a8539128c90e16789ee642446b98080510ffc4c676043eb8b78c1e08b431f1b181cb07284c21319d7276289aa73e401f185831e01583d60ff866a0079cf647f8f6611a401f0ff805619a892618494ee69786c619383d6007802201f8a761208ef22d38f665ed83ea07284c26e181624068f7511ac16216b822d0ffc05618494ee69786c60ba83d50c7c05618494ee0f5876673d86160089a5e3bc86c629d82eb6f6831e13082e90c7c4a212582ce775427b37f8e6107ac02a52341cb12884ca7789ebe26a9ed5045da3e5db9a3a078866a19398fe5ad98ae199829609e405f045811a193857e01781ca19a81ea552831e1b183fe93697550ffc1ca15f805e07a866a55286665b88a623a18c26723a02507ac57e01781ca19a866601583d61ad830a58195821c283fe11a832e1b1914e380a172725966d017c66601583d615f86b6072864e0788e4219a805e1b1a4da07a8fda577979261c989a309867907ac1ea5ec457f01583d633081e219998b215f97f900bc02e33d416700b8165126c02e12641ab00b81a919cc02e1b3466300b8ea1197c02e2ca40b700b80b505bc02e05b464300b86d50a9c02e0a9463300b8a3518bc02e4c4462b00b9709188c02e79c461b00ba63917fc02e6e845f700b8cd101ac02e01a40eb00b80e906ec02e06e45f300b9e5517bc02e3d245eb00b8d69179c02e619421700b8215039c02e03945df00b9169172c02e91645bb00ba021166c02e8d6458300ba28915dc02e311456700b9bad152c02e4af454700b8e5114fc02e30e453700b917114ac02e7da450700b8ea513ec02e81444ef00ba08513ac02e80344e700b9cc5) (ReplayFast.packedGroup 6 0xd4c01a0d444670a284f90a7c4ae061829d117c45e13284c27b6445f76384c675b43370cd869d0f4c54e1558f510ddc4de30483f904dc45e04d436f0d7836610c42e310885310a3c7c242f427b01f9c3d067c2c206782f5070c4e64cb84ea3d1418700a97c501cc27a13084b900bc8c23228c7a10c400301c861200b870210780020f4402f01c89968548aae2a488ae1858645000c0023ad8a1228586ae1b0930e2638bfe37082e1000c6162658072854818610e87020238bc225386121818ab216680721c084da000880e265a3ea023a1520d78aae26789a22a4899a22b802e16f87621578bea11981c2083828e0dd97966a6836e6b344674c2837652686026aa418701c808e2f0894e265a152119870219b8185119c0720238bc22538996854835e2ac859a119881210d860619189261ac8df606e8f71191c072265a1522ac859a184808e2f0894e1a5446701c89968548aae2a488ae01c808e2f0894e265a15228489fe20c89762258f7e70a9c3a6a09ada36b81e654743d30f484664c244db1368999180c68264a40731848071133c01a65f44930f49aae119c4c66b143d31308c5501cc61601c41fb376a3bd01cc4ce1f9835e26789a22848a1628689fe07e882e20988a616f930a1b383766a29abe1c880721d88dda8ef90666b380027e895060f484661249a9a6aa9f1a18086466ad47232658a921b18ab23bf9ac621e801a66941fb1c8930a133812626586ce21581fa1c886ce215807e2ed89964f992e619b83a204347231338ab22658a923bf8722015801a1b388ca21e8856669487b265887a3ae92d659e48cb2f29ac521ec8ca21e9c223ae9bc9232daae3ae9ad1229c6ce215c37621547232ac8a923bf89961b388a61b1872259e48a74b58c2e13588576a289aa6af4723265801a05499a61ad9aad1b3db2a3f79ad1133c4ce2ab8a122a489fe22c8bb61b088ee20b46c32ed8492000898e30f83a200887851abc002124c4961249aad133caae2a488b215f8056133897218486973df83766b645d71849b45133caae2a488a5061cab62ac8aae2868a925fb87b625d902a0bd818623c44ab1b1801a593445f12a9e06133845d09ec27a12e45230f3875112dc50601144ab04d84aa117449f74f8492757449b12684927578da2759449b7518da274f43eb0fa88f9117c13674d849e74244571c6878604e8eb109ec4b66a44127015827a32184561b08bb611786ce3d88dde1ab85222bf805619f83661c68b361e18046008813a12e849a0848125148c05611586ce09e8c861b08bb21178dde2eb8366794871a1e1802204e849a0849555117c27a321805611586c22ed9c01115c05609e8c861159d062e7a3be743866611784bf21587221c6445f19a826d115c27a32188ca0088cde2538f66115427b24e86ba2ed894e185866a09e8696238427b015893e09e8dde71a427b1ae80561998bb60b9821a04680561ae8666117866a2ed82e61c0827a17584be14894f1175c5d679a412701586b6049427b1a88279253c05619983a124fc0561b3893b04586b9248c5ba51c43eb130849274d405f017955509bc3ea09b491f1da8f55245e212273490f007930d02fca0628380bd240cbb602183a1238c6ba01593e685486120ba48cf11f876a80d847521ac86a8ff481704e8815214c79672592aa26f8e1e2148359039d02a0a080e51b9ca4e1b944ff00684fd232c48201548c38f084311bfcb5a1bf482b2459f711aee25a13746431ae864102ac44202a45e70158829059c5e605948ab20e8e151bfcb522ce8fbd0d3c34e1c744f30e284f11b8c786136464b1319d7918bc57e22a435366c858250740d70d48ff24378fee3e78bd20268b7e1fd8c2a16d80d5017c05e8b7462b35d853517ac02a63545bb00a94d516cc70a084458300a99b1154c02a2a8452b59e945224e890e6824527370a13a3dc42a736f8dd60a940b302ca3210fbc92e65640bb02e83ed13ece5a19244b300a88c90e3cd96006838d12bc01a5f1438f1bf891e65b433f006833d08fc23e014431304083d90c1c976047412b00a8129063c0e60b9412b020802604a853a0c1818e0e3848a3df83110e3c18e02080260d7838e3df8629063c0821ce81920d78afa12b857e0e2845211b818e18b44af0208e9e2be8d720d784ae1608efd12bc35e12b899e0208e9e2be873a064984a0d78b1a0e48046149a3120144307020812a999830619d418f2af818d0c4c73a0d785ea2ea83de6879ed9063c0821ce81920d7818d0c1e63204a418f4ee852904ac082009812a0638f3614e852e16280823a78afa0d7857e0c1831214983020d7839a16e43132c68d8e7ff803200882c22b18a1a12c43073998451063c08204a80261d6853a162852d051c6e2856412b0518026063852e04a930e31e8d860f78bf24289e7d04ac306009818e051812a73384510c1c17a3638451063c0263df41470208962065884e455818e28b831213e8f263cd83062a7814513ec196897a22204a43df)))) (q (q (q (ReplayFast.packedGroup 6 0x785de65c818600685ba09581ea1608152031866e13e41870078256006997207a87c6177833e1ce858203c85ea39181523a7a66606484fa8b8856a09893f614c81d634787824f98f5631b8af62828a320f289c2094861903cc01e00685de05480f215586520614557007a63217085b903cc01e177801a0548e9e17485a216e80f20e2c5960a740f31cd80f21558536162838a1ae447b3a79ff6007868200685de1a28e9e19a8b16095815230686b201385f6827857e174847a1139e8d1acc01e8409ef21a5c02a3bb468b3a7a1da2cc45df00785de1a0c01a16040d33d680d1177c02a0078256296a57219a8fea3d685ce3c283b21778e46840801a6668eee7b086a287f810e1c48e0238892667068c324548d4a39d41eb00781e919cc01e13e466b007802a3144667164829d029cdc2029465f10d92dd196c1962179f5d149c65e00885bd095c01a09542e319b829d095c01e09582e25cc42570078255005c01e005a13a3df852602940cb308894a032429f006801e0a7464f99981a9192c7f675745d3007802a62245c700781a1166c01e1de42e300782e1115c01e0fe86ba19f8072163860e11580463b98f71115c456370871a1cea1463d5458f00786ba0fe8c8601c867e0138a9a23384820089c023b5999e3dc43f700783f5158c01e5fb427f241827d140c3fa1408451142c01e00a83b1140c21a0c68601135c01e91e893625097a1051c01e0ed81460bf433f007833d0c7c01e0c744d36c984bf007867512ec01e17141331859c021ae83fa3b78131122c01e51c44770078e323df9c6a4c3845d106c3661ae44130078145101c01e1ed44031c0861218581c90f9c4c213282fd015c0560f984ca75643e71358649015c2fe1309d79007c01e0f9845e01543e700780560f9878670080222ed894d0f9c01e71a80550f0c58230682e300a995907ac01a00a9989077c7de104407b3a7859a3888e2e19c8079076c02a173417705d8ac5073ceaa60041b314184e63dc40f7006802a17a852e1ba8c51029cd5e35084529658d960fe80a603d8f623728dd23cd82fe07381b276c9ec675684ca174841e78f41b30fe82fe0b881b27469cda757895610d8ff271490de36a41b335783f20bf84ca21d83c206ca0721a641b3134851678e40f702983fa1178385029c0a60158f6211740a73568d5e03d81b215880a6076841a4b641db07684027928dca79041db72b8dca72a41b303d8d4e35783fa06c8dca3748f3607781da0f0858e24841db10191d207687ae76741df76d9ec67aa81de145875e52941b303d8d4e35783fa76f81ea06c9ed23739eca07783c106cc41a1019cae1eb9e4903dcd5e06c80f676f847607acd5e143850279283e679f40f73568d5e15881b60299e4a72b81ea1cd8e6679f81f603d948507acd5e7ac850a98241b33568d5e0fe8dd212280a606d8f0207a40a702981b2114448b0738a5511dc1da521440f0db8f2a234431f19b97ed0c1c01e3db42ff0fe9d6218482ce77842e310783f909bc01a12e426b67783f908bc07e0b884222ce83a1079c81608441d30078f7d05dca1610341731ad8779058d99a661890659e41570bf81e609a415300a853904dc71a04d41332eb8117321864d044c132006802a17a99ba1bc8c51007c6660078116044866a0fe80560b98bbe2cf8702184822e074811e120400f05c800e05d405f39c8ec1007c1120fe801e199876604480561c08616184891608b401f1d98116044805605586660078702185861208b868a2738a0a29a81625558a9a081821a1c28c621e38f566e18152017415704486660158702185861205581d208bc31e0154157015870218586120e881ca19686c5049c4c2717411b11d92625094117114811301581121b1866604586ba184870218582e9045c126199876619a83060154113044866a0158116321811a05587be74384be199826d055c056046867e04981162bc89963b58045046c12604581122bc899619a80561a0930e5558ed62c68045045c6ba2ed866a1a59556045821a01f894d045c1261ae866a1a595560448af2265889625d91b228281168b7822e1ae8bb60159aa60498866206848a017886a2b08f561278726306815604697551a5c6ba04586ba2ed80566a981120498af2265881a1228ac23da872a3d58a0a18487aa253411319a81263d88f6633886961ae894e18581111a5c126219805e12f8055127dc7e127449b126849636884c279d4157055811a1af805697f9182505464704f80222b18646000898683f46831a0866624346832ed8dde08686660b9464722388962279bb2000a1790c1c78604e91de55582120c18205183ca9e011460316c8de916fc486363a275157c21a91d8211103ca12267840d155c28a84ea63260943ef24d83ed035cd36622860e647406301880d5154c97229988521e58c361f545333068a5a3f244fb00a9651092c02a2f642270ad822508fc24a08f44db00a879d12ec55214e44671cd846512bcc9224d8361) (ReplayFast.packedGroup 6 0x94804e3708cea3328bb2082822289681b23dc871a0f38f2a1d44253076825209f80030078002002889d09fc222094dc0200781da33a8bb2225820a0d7825209fa54e10f853e23d820e04e877509fc01e0d7827e16c88f509adcde80741db007820a0fe8002002826a25c88922228ac6076845d0a1ce323bc427f3cf85ed076d9d22f08de23748452007835e06c827e076876a0f39cde1849c9909fcc8e1038f22148891d09ac502094c31e082c70208288960fe420b1c0820a088c67e0fe8072227420b0828702007858e51c420b08287021ae8aa62ac8a9a0b78211082c20a1c083d5087cbc20fe41db0078ed23dc4003265800267441d7007869501dca8e8fb405b00781d9004c01e3248ad651c87b606e805a1959712073829e01d801225f8c0202981d6732801e08741d700787b651c810629b86565c4a5023248ad649c824e6d19a8e0469cca0148906060973901dc01e01681ce0a781d61ed947204181ba09b800612b80765cf824e0d0407700787b651c8252324405b00787b60b8801e1ed80767fc805a04d4077007825602981ba324892a51c87b60ef80765ce822282c826e0b382d225b9d59094c0a600786565c48a3e2ee90ea43ea51a7d6826e3008011075c01e0758c922b58252029422300783be2ee90ea41e90e64238ad649d926e0958a5e82c8ace0b3866e21f88820a788422118ca630886e61f387ca0888e0a029425300787b651c8c9206e9ff21959712094826e12b9051094c01e19597120048c02732821f2418d764dd9739004c01e25f8a6e04186560fc90b20d5a202184801209f9739075c01e51c87b604d81d2073829e839805b00780a632487b606e825601690ea43ea17220741cf007936d071c01e91241c3007802a66e41bb00784b265d4187007868d059c10609541370078321047ca962ae8ef9046ca6603ea11902fcfe209540b3007810e357a43245d913e159a2920738e562a5a1da0d6847207040af8648255029c01e0d44027006801e009829e02b80ca02f825616685ea0298ad20618c267328946244892a16e81ea6968509029c18600780ae0098676007866a02f83de1668aee3a2825629680ae17a80260a78c267d691523ee8eca326821e6668e463b18e028259e522bc8269009c0be031801e009873a1af80ae19b813602982860bc97ee046811e02c8f364348c9502cc11a02c850e791411f1a69db9046c0b2147851276740b310a8205029c0261ce80ae0328256029841e10a842e0fe80b21ae811a32186d6121802286940b33978dde1d240a719a80261ce813603280a6017c35e0e18396181861611381ba017871a79d8512789405f114879201740a70fe841a03280261ce866e02986da0a984461ae848640a8519029c71a1ae40270328b160298026357a2e20be96c62ad8ac23d58e4e39580b215e856e29e8392059860e0fe40b335782fa2b08f563958e4e3d396c6107811d009c01e02b80ca2c580f67ac9bba0099eae9938f562828136147851276b80b278e413700685d1029c01e02b80ca19a8a2e28c828607180f67ac866e0098f560758eae0da835e0d9836e7a481363758325009c2563508dd23708dca0299ea62309eaa00987ee6779ea1075c66e3d58eae14f9eaa04d83961078bfe139413709588c23779ea61fb87fa7a89c9e990a13e04d87e9071ca3228b80ca35796c687e8f563aa853e8c984e60e5811f115816502bc652007829e02f80c6396873607580ae47d86561cc811e068c5be1ae40af07580ae6d58bea955843207188c102bc01e075829e068866a02f80c639687360a2923202b82a218f9c821cc85264f241d72da860611941a3095818630986520a74187007868103ccd5a98d40cb006801e03c85ea09580ca174997207a87c60cf80be16681521608e467fa915e458907e71582b28f880c20f781a103cc0ca17480be0078731032c0ca05480be0e2801e0548f7e0f085c6033c4427b440cb02f80c716686aa19a40bf007801a16080f217a8e46177825605487da00785de006815203180be17485a216e40bf007801a03185d216080f217a8e460958a5a177815230680be0cf81ea1f187fe1e080ca056882a8cb9099032c01e095815216085ea34a93f613e87c630686de2a780ca453915e82d913a85f907214240cb0078256054858286785e902fc01e006858203c85ea391825617781527fa801e00685de05480c6061850a06580ca17480f203d847a16085ea3918e9e2c58256453916240c9c5603384fa098812e18d83a617880be12387c2173858a0e181d65e6a5a212184dd075cf2e3598d6e00b85ca1904187007966a200812a1c386b902fc01e06582562968c1a14283ee12387fe0ac85ce3bb878203089962bd988238c8c126979be219680be13b40cf19b80cb00680c617485de0e28151031c01e006858203c85ea391825629685de0548c1a65c81ea1f180c60a79f5a033915e13e907e99980ca16e40c7007801a16080f217a8e4609585de05487da)) (q (ReplayFast.packedGroup 6 0x26c07219f83fa1ae80560118ed670040870328081018c3e60ff9d5d015cafa015813a01881562a5845223f8602084809a09b406304e8af62be81e285480560c68086095800201887f21318125018c3e6018408707881562bd8afa85480562a58086899826e02982fa72d8475021c1e20c68baa055813a2bd8afa854805623f829e0e8845e114820e0218ee210e81ca1698161055c13a01588fe05c844504ecaf62be81e20158a963b98eea04e844607e8256111a15223f9c6a8ef81f237c89660c68c4a240815614a41f371a870a07c41fb25189320ec413b0788ee601581fa10d9c6a23f820e04e86e107ec1e23b98bb61389c69078c3fa3b99c0102bc256135892e0ec409b0be870a06580ae13b405701583e63b9809a036dc022ed88ed026c0561308001015c09a2be8af600683fa8548062015826e03682fe10481d700a842d036ccb206e406375c84c675540570298af6018809a015897e0068afa07580da103409b0188af62be8ee675f9c6a70081fa854a3be2ed9d8675d897e09587f623b9c61018caf62be84460189d7e1179c6a70085aa1618eea07ea1528ef829e7659d8675d8dc62de9d9210d841e7189d2e1fd809a90ea42691b40631118ee6015856201885b616b831607840632bd8afa3b983fa8548de21279d7276085aa161829e10d841e7178062749449f0fe85aa131829e10d8001126c01a136831d10bc01a10b41370068135071c1c610f449729b825511fc01a10042b300682b111dc26e03684ad11ac1b2700442f0c58011100c1fe02943b71ad842d0e3c46a09542fb0e383b224281f70068321052c67209a413314183b5000c1f60bf84fa0008402095852211781321328de21929d5504cc1f600082fe09b8cae052951604c83b611d801a0be447707d82fe32b859a0c5842d0edcafa3bf414b07d82fe052826e32c852210089820ed81ee065849510ec70a864819a11f4403052821a052897e09b81f60bf8cb205289760fe845211d967a07b870a13f843a10044970c58361100c1f610083f911dc1f60bf8cb232b814a25f897600083fa29984766f884cd000c1f60bf84520528002148897e203826e13f870a07b400307d83fa67799d22bc800205281328258406009808107dc1f61ae852212689f6126825607d84e6127851e1fd8495126c1f6148814a25f86ba2ed897621884e6127849a09b44e714881f61ae814a37685261398b4e10e97b5149c52237681f647286b9148c21a05244977148496724451f7558496799451b0028045139cb9e376897674141f713981ed052c44607d814a714451325c8255140ce9e3bf44ff3678dae7b344fb1329c51139c13a1e144bf19f8ac50dfc6160df42070fea0921ae41ef08181ee111446b30980a5119c01a00442830a08469113c1220e1822a60d81d9111c48a00684e502bc8fe24b80ad0e4c01a0c941ff07f802a0b0c65610141ff09b805e07f8fea12e801107fc136017840609b80da0ac801207f80d243a8256088d0fa85c82e1017c05e00941ff0368ad209b840603482568f983263569f3e83684860e487ea1d182a2088844e1a89e61034c106926405f19a826e00681fe00a82c20428c4a1ce85d212c805a1af864e0bc80a6034903604b83a609c8446104805d034c05a193a2661e082b6174a04230c931e4f980d221c86a616642c3016864e12f41ff09b802a1198629068c4ba02940eb39687360f380ea04a9af20b081a107ccb9607c8ece770417307f8055007c01e05c40f700780f509bc01e09b416300781610f0c01e0f0411300781110fbc01e0fb44af00784ad035c01e03542270078225092c01e09244ef00788c5133c01e13343d300783d1139c01e16e44b300785e9123c01e221448700784fd11ec01e3144363007836111cc01e324412b00781290e3c01e0e343df00783dd119c01e17343b300783b10edc01e0ed41230078121115c01e14b44430078f0910fc01e38f442f007855910ac01e3bd441b0078bd9103c01e29743eb0078f510f3c01e4c843cb00799d90e4c01e1b440db00780d9002c01e002436b00798950d9c01e4e0435f00793790d5c01e49c4353007937d0cfc01e65d432700797390c8c01e662431f00799990bec01e66d42f300796510b7c01e3de42d300787410b3c01e5d042b300797110a9c01e5cf42a3007972109fc01e5d4426b0079535094c01e1d34223007873d087c01e66e420b00798d5076c76e111829d02dce423848ade3a18ebe84b400300781da33a80b60008ac22aa8ab618388f5076c01e02d80022b08cb60fe89722f0808e1ee98823dc845d06cc01e3dc40b701380b61c083fa01380b61c0800233286ee1ae40b702d8cca3509e1a00981cd02dc0b6338821d02dc0021bb9c6a00086ee11486ba0a98dc222580022a7861223b841e181861661385f2737826a72699d1000c01e08281da2ec8cca33a8252370804e088800206c8f723ca80b60fa86fe19480f61b440b73ca8f221c680b61d4422300781da) (ReplayFast.packedGroup 6 0x1869e01181360ee801212288fe21387ea23a80560ed80ba0409e3a0ea829d013c1f607a83160e440470118406001801a070805e158404710180060068b0a3c1869e01184b219c805a07a826239287060fd8446065804e04d800a04380a629880624648f1a3c48d1e2a0a3de43d8c020a340630018f061a7800a043896e06584f640e9fde0a784f20b48541013c40600683f61118f0612c870639286720988e86859829646391920a78fba43e8fb240e801e02982ba2989f2221286360e98e0230085e2113401f2bb8eb6007a26e3b2850a32680820fe4047101801a19c840600a844234e80063c1869e1018e4a1c18f1a464919643e903a4279fde0a7804e04d800a04380a60ca9f22212812e1118e0230083a63bc834e142a17e095a2660428046076404f10180063c1869e3ad870634e8e4a3c69196427804e095a17e4f6850a111808211a871d013c4060018f061a7804e3a1870634e8e4a3c6919240e9fde0a7918e3ee84f6018850a167a26e21c8445018e33e158404f34e80a60de93e5001c04e36584f6018805a00a80a60218026001806a01f81aa026407f0068e0201f9c960c7409b00a801a0bc82620298a6200989760169f22454916230c84622e4831e29983721e59c9608a829a030847a4b387a215d8135001c06202180260018d1e34a81ea6e08069001c00601ac5a21114007001915230c8062021802600a801a01684f601a8e0202a82f22e4809a0c781961f4818225a92ea2658a660469f4a3d0863101ac00601880860138d9613d806a026c2fa001914e82d8062142802a07d916627ca2be40c804e0298e4613d850e03d863901ad14e40c8026029802a00681966ce9f4a2af80364ba86be0f2812e01a810a092406b22f83de17140370068041001c062029802a006804e0268c1e0a78036001806a3bc8e027c8866e19c406b365834a0f782fd001c0a60268c1e0a78c020188086009802a006805a0138d9613d85a21628446042800602a82f27c88e0209c83de01a88be2fc9cb64d540ab009805a06a4037029809a307829e30080620218026016804e36584f600d85a211181aa00981d2002801a3b98ede3a780a600a8b1a0bc9f2202a831e2658a666f880460dd40ab009810a074800a1bd8ee63a7850a2ba82320e182720e9883609880a629880263918b1a03d863a40d903e30c846226c87824b1882e25a89fe30284dd00dc08636581d23a7800a029809a307829e300801a018850a009804e391802a01684f60e198820c78dae0bf85a210c8446042864e09c82f20e982627c88e023bfa0aa2a5a34272d86be0f2803607d863a11e9c327a7883e40d82b61a18e15026c062029802a006804e36584f6212867219b8429021c04e0298e46018802a365801a07082de4528d26464919643e913a021809a09580ae0f08a5a36e8e6a326834a3808ef1026c01a018804e070914a464903a43e80a605a829e1c1866e36582de029802a00682f204b884a0e98c02365856204280060588271021c04e018801a070914a46490fa4638c32029816a0a7802a021866e0bc9f223809c961239ade4c78136158878200287e1021c04e018801a070914a46490fa0298e467fa8255018c1a2018407f3808e1204d80730028afa15f8501018c40611c80a629484662b5804e01888fe2c790ea43e848a25d86ca09540630e2848a0408219015c00a0ed8001013c01a11084b20c582b100cc00a1418031011e1520238bc28ea837d00cc4a63bf402337a8335002c07e00283fa23b800a0fe8032111839616a829d002c07e0368086321848204f80221c686fa011804e01f80320158ed601c8bb60e8851a0028062285898e33a81de191407301c84bd018c13e00883a2108800a01840871ae8bb623b807d011c07e0c686ba19f80722e7804e00c80560f5804600880aa141407f000816200c8489018cbb6321a3be0508dc205d40431b7867100cc07e114849202680560188b1a00c8efe2ef80421be8ac5010c04e04f82be1e2818e07b4033018807e1178452026804e0158ac23a7876a1dd8ed26d380821e28032010902a08481ee283a40246ca39a07284aa021866219740870518346123406301f8452026804e015840602186163bf877600880420f683120c681060a7838e0184087015876a1858efd01fc09a032807e0398cea25d89620218bb6101812607b81be04e40e7032809a2ed80e6055817204282e505cc002058c02a10441572ed839e101813b19b83a1039c07e032813a0398dde09b858a121413b0268bb601380e63779d068ef8982320819617f82e607b40e71c69c6901fc0ca0268bb601380560868212079807e0b9810a0499aa671a86ae1018ed6065817a14d80260bb80821a440cb032809a2ed80e671a84063b79ff2049821a37781ce24087020ba92e5049c1020b940e70268bb60138786008804223b83d9032c09a2ed804e0158b1a064a63208481ee08b831a01f82e666780e60208a1a28b8a322188bfe12d8571))) (q (q (ReplayFast.packedGroup 6 0x6bc4027001802e00681c2007800a016801600a81f600184f611e85fa00c80360548d2684c918e465913a00940370658d526c0825a216835900cc006007802a00581f606585fa002805a13d80321a78d52351825a0d6403300a84f6001801607d80d611e801a0708d1e98b919644e918e007802702981963658c3200681c200a847a3a482b600288020cf8b0a016828a0b78026326854600c9c2e72d88aa0c7403309583ee36e402700a801a6948ef20a180363808b920c7401f006802a00184f604d8aee007815202981d200981c2349a112463a0423ee8032111847a0f780d60ad93e27b78426892850a04a844a326843100cc01e1688151007c01600a81f6001801e25b802f1958561007c01600a81f600180f206c80a604d801a0708e862c28d962bb84f6007918e8108fba11e80d60f782b697b983289284260909eca6fb90c22e1845a21b877232e401f3a180f2035a105005c4f600688ba00784460578032005803e01186be00b81b600e802a0708d3a11e8e9298b84a24639192465850a8108fba43e909e97b88da1b5825601281360f780a6158a50e019831d012c01a2be8efe15480a6380831e291a1b500bc0461af803e0058032365801e111815e006804a00a805a0708d3a11e8e9298b84a24639192465850a8108c3243e909e97b88da1b58256013802e76e9dc60f786aa2be8efe154898a0298e020c791263908a4639a8ae241b89b626b8b7608d8381013c8220f79dbd00bc032006804a01186be00581c2007844600a800611e8e92128850a0578d3a98b919642788da0958972463a04297b86d630c828a13d8dca00b827a25c86d6006805a00a82f60a08abe5a2877e1e0831e175931e0bc4047007848a011a36a0014047005801a13d801e22e81b60708d3a00a800600c8446057a4962af847a0358e9298b84a24639196142a04230c909e97b88da1b5825625c877e015968900fcac22ae8e820058032007844605788ba00184f600680461af804e06d802a0708d3a8fb84a211e918e465850a8108c32427a5ee23686d609589721df803e015c31e1e0931e19582f1013c006752804b0078489011c01e001a4961224017007848a00c800695c802a00783de977801500cc03214e801e01a4033007804d009c1d2978401f007802a01f401f007826e34a88ba13d801a0118136002847a0098d8a08782de7b78b120cf857e2be88220478ef2545a65202282d9009c8ba00784f6001805e0f38b5e009828a01181363a78e5a2c5800a006835200c92e6025862100cc05e00187360a2a2e6006805e0118136001865619c82320298a6222e801e13d83ce2d7804a0d480560cf8736009800a09b972e4258c322f9931e3808782410853600c80fa0e680922fc8609017c0a6006805d011c47a3ad80a60068352007826e34a88ba00184f61aa88e6011833e015805f12e82cd015c0ea009404736283067b7401f006801e01181860068352001873618a8025011c01e365847d007c0560078ad601182568f990e23fda0b62448d3a2359a9e2a1851601d401f0068186006821e017833e25e806202081361c78e86007916e0b28479017c01a0878046095820211e4047001805e0118136029805612e84720a2801a25f80620cf8aea002810e0db84f635d847a03582b63a48a8a0569e020a04063002810e22e84f61c783ae020855d017c01a00a83320c5826a779842d011c01a0118e8601f80a6776918e3ee801e3ad805e126806206c801a08e833e20f83de3a18aee3ad8b0602981b27769bee46390c20ad847901fc2c200140633a18d3a006802a0c589d60d580628198405017c05e01540631428361017cd3a3ad80a606c8a463848e4277680b64648c9a43ea15e9194057006804707081c5001c006006805e011807d013c02a122404702981fe068809a391805e2b5802a015804e011a25210f87b284783620348255017c1a2026804e01184f6006835211c805e0878706021919243e80620a7859211180a685c81aa095405f011866e0688472001805e111801a011805602680c6142814e13d841a02e8f5a0f89d2d02ec1a211c8006017844613d801a1068046015809a031850a053802629b80a62c6813602e831e265a05a0f79d1902ece4602e40c700680a639180263faa50e04d831e02ed2a611e408734ea65d015c00609b404f001826e0158256021804e068804660f829e29b84f6006809a0ea80ba094a25270581b2002848a200801102ec04660f829e01682161648445021c046015825629b800613d8b160219e22441983e2a58aae0a7a05a068809a0ea8466017805a1428446152814e0319d19026c01a12c82b1021c00607d81ea02a405701587e6021801a026818502bc102111409b015809a1f9808600180ab0068402122409b1f9808600681c5021c01a00981c1015c04e01180063c1869e015805a085807f1118666018c66e01140571f981a211c8a4e015842e002880212240570ac870639284720068f0613d8252) (ReplayFast.packedGroup 5 0x2b889a6264801a2c0802a0c5833a10b827e0128afa00582260fe8e9200f826e00e9f8643890c620e88b24ee803500ec0c600e403f01283fa01a80ba2f0808e034803e0314033002805a001801a00c826e02984ba011802a0ce842e0d5804a01c804e11483fa2028bbe13a83d207b80ca02b80c62b2861e3068715011c0a612e80060168002006835211c82761ce997205b80da01e8322091833e01b80bd00cc0460db803101ac0ba018405b003801a0164003003801a000805b0da8149000c01a000831e0d480067fc824e02984ba11c806a06c805901ac2761ce87a66674003006802a0008a6a0c582a5000c02a0c583be7fc801600a842e2bc801a0c583560ce800604d86aa021800202b82d60f5808a03286ba0fe80ba0b18069021dda60018086024809608fa05e01681d2185871d025caf211b808a11480ca2259a71021d29a02581ee0228051016c3421d54007001801a174805900dcbc200f400f0cc800d00ccf5a021400f00d83de03880a600d832a035800e09b85c600c8c1a033400f038801a037832a0359bee0c284720269dbe0fc80a6298803604d835e0d980063658eb217681c2405900e4078e863e08faa003809e8419eb20cb91921cb826640e84b285380a204b409f00183f20068d9617690163e0809a76f80e618983c60279e49039c09a3ac8111035c0de0c2847200d80d5038c32a0c28472037829202684d1035c1d206c8d5e0354037029801a0c2847203782920fd809a6c984b20058036070904a464903a3ec8e4a04482620028a6219e812e038863630083a6178812208a829a030840a09c829d00dc01a0c2847203782920fd809a6c984b20d4913e65c80d666780a609b832234793f600d81ed038c01a3808e3299a831d00ec03a03440df0018455035c09a035873a838401711e80de00a8015037c31611e40db09d80d5025c09607b40d71ce809a0c040d30868445032c212111403b00e844500dc036111403300c8445031c16611140bb25e844502dc96211140b30668445026c19211140970628445024c0e2111408b05f8445021c00a02c407b0028079020c04a04c407f002880501dc00a179406b0028115018c00a18b405b0018485015c00a037404f0028759012c00a15f4047002810d00fc7e61ee403b25d825500dc0fa0954033042825500bc79a095402703b8255007c0fe09540174f082a1001c07e00a800600581f6016801e00980f239687360fa8d6e359800a17e85ca129a0aa)) (q (ReplayFast.packedGroup 4 0x4398c323ee9782029401f0ce801a00781ba02e80c9008c33a0c5802a006801e06e80aa016802a0008ae20069f8643a907a07b80ca03080ae02d829e78c8325007c866075805e00281360168002001801a003c2760c080161af873a087959e029400b0008006003801a00c8036087800a0cf801e068847200580226c98042082904a4638c324998e0201d402300d81a211c801e006800a0cf800200181ae026806e0c8401f00d805e016801a00d83520018276125801e94082aa0918a7a07b401f09d819e007802605b828201488de081400b00d805a00f803a0c38472005805a012801a00d835200c800a001827606780220119f7a1b781a6153889a01488de1ae402300f801a00d835200180320878e920ad8afa0128b0a0008ae2264807e14480a605b88b6291919e1af820a3c4918e464a02643090fa300883a83c80222288e02355802e020403f006803200d821e0d4805a001803e0c384720058e92013807e029816e22d919e1af820a3c48222464404f087826e01186de69d815a06b820a1058321011c2de015403f012801a00c8036087805a0008ae2269899200f80160fe826e0ad8e920978afa012806222c88fe02d883a0ab832100dc0320168002) (ReplayFast.packedGroup 2 0x8ae200684ba11c83268f990e2439a0b630c8fba47193cd007c00e000800a04d805a001801a0ce830e11c81ae00583de0c88e8a24680a6384806645f917a42090fa7e382e1003c00200281360168006006801e003805e007c01a00281360008ae200a8316008827e3a1801e09b9f86))))) (q (ReplayFast.packedGroup 1 0x80a6384805a12e800600a801660c917a19590fa9248441001c006016801a11c80120ce8039001c0a6001800e00780b2026815a0028136) (ReplayFast.packedGroup 0 0x28136)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z316:=zu 6 0 [4,22,38] (by decide)
  have Z319:=zu 6 0 [2,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z622:=zu 12 0 [13,14,44] (by decide)
  have Z628:=zu 12 0 [13,28,44] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z674:=zu 13 0 [12,15,29] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z793:=zu 15 0 [13,31,47] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z899:=zu 17 0 [19,1,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z944:=zu 18 0 [19,26,2] (by decide)
  have Z945:=zu 18 0 [19,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1050:=zu 20 0 [21,28,4] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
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
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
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
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1946:=zu 37 0 [36,39,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1999:=zu 38 0 [39,36,54] (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2333:=zu 45 0 [44,47,13] (by decide)
  have Z2336:=zu 45 0 [44,41,13] (by decide)
  have Z2338:=zu 45 0 [44,37,13] (by decide)
  have Z2339:=zu 45 0 [44,61,13] (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2637:=zu 51 0 [50,59,19] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2643:=zu 51 0 [49,59,19] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2705:=zl 52 0 [53,54,60,36,20] (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2737:=zu 53 0 [52,55,37] (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2746:=zu 53 0 [55,49,37] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2803:=zu 54 0 [52,38,22] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2957:=zu 57 0 [59,61,49] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3054:=zu 59 0 [58,57,51] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3185:=zu 61 1 [60,63,57] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3196:=zu 61 1 [63,57,45] (by decide)
  have Z3198:=zu 61 1 [63,53,45] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3229:=zu 62 0 [58,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  intro h14 h16 h24 h64 h70 h78 h88 h90 h92 h93 h94 h112 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s30149 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 20 3 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u24 Z995 24),(R (R (zp true [47,59] [16] 1 0 (by decide)) u112 112) u124 124),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1859,(R (zp true [19,55,59] [] 0 0 (by decide)) u124 124),Z1859,Z1859⟩,⟨Z2628,(zp false [30,39] [46] 0 1 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z184,(zb 48 3 (by decide)),Z184,Z184⟩,⟨(R u24 Z1151 24),(zp true [7,37,55] [] 0 0 (by decide)),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2050,(R (zp true [26,47,61] [] 0 0 (by decide)) u112 112),Z2050,Z2050⟩,⟨Z2780,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),Z2780,Z2780⟩⟩,⟨⟨Z386,(zp true [11,26] [16] 1 0 (by decide)),Z386,Z386⟩,⟨(R Z1306 u93 93),(zp true [11,26,41] [] 0 0 (by decide)),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨bk107.1.2.2.2.2.2,(R (zp true [37,47,61] [] 0 0 (by decide)) u112 112),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z2946,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R Z775 u80 80),(R (zp true [22,47] [16] 1 0 (by decide)) u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1589,(R (zp true [14,22,47] [] 0 0 (by decide)) u112 112),Z1589,Z1589⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [6,63] [46] 0 1 (by decide)) u64 64),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨(R Z3210 u94 94),(zp false [39,53,54] [] 0 0 (by decide)),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 26 5 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u92 Z1035 92),(zp true [7,11,31] [] 0 0 (by decide)),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨bk45.1.1.2.2.2.2,(R (zp true [21,31,47] [] 0 0 (by decide)) u112 112),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨Z2667,(R (zp false [54,63] [46] 0 1 (by decide)) u64 64),Z2667,Z2667⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 57 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1185,(zp true [11,14,38] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨Z2066,(R (R (zp true [28,47,61] [] 0 0 (by decide)) u93 93) u112 112),Z2066,Z2066⟩,⟨Z2815,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),Z2815,Z2815⟩⟩,⟨⟨(R u90 Z495 90),(R (zp true [11,47] [32] 0 0 (by decide)) u112 112),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u92 Z1391 92),(zp true [11,31,35] [] 0 0 (by decide)),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk43.2.1.2.1.2.1,(R (zp true [47,61,62] [] 0 0 (by decide)) u112 112),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u16 Z795 16),(R (R (zp true [28,47] [16] 1 0 (by decide)) u93 93) u112 112),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R Z1620 u93 93),(R (zp true [14,31,47] [] 0 0 (by decide)) u112 112),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zu 62 1 [58,54,30] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 35 4 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R Z1093 u93 93),(zp true [7,14,61] [] 0 0 (by decide)),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1966,(R (zp true [22,28,62] [] 0 0 (by decide)) u93 93),Z1966,Z1966⟩,⟨bk113.2.2.1.1.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z330,(zb 61 5 (by decide)),Z330,Z330⟩,⟨(R u24 Z1203 24),(R (zp true [11,19,47] [] 0 0 (by decide)) u112 112),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2096 u112 112),(zp true [31,37,62] [] 0 0 (by decide)),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2835,(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),Z2835,Z2835⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [14,37] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1471,(zp true [11,37,55] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk45.1.2.2.1.2.1,(R (zp false [3,63] [40] 1 0 (by decide)) u64 64),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3105,(zp false [20,30,51] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R Z908 u26 26),(R (zp true [31,47] [32] 0 0 (by decide)) u112 112),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1731,(R (zp true [19,21,47] [] 0 0 (by decide)) u112 112),Z1731,Z1731⟩,⟨bk49.1.2.1.2.1,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 42 2 (by decide)),Z141,Z141⟩,⟨(R u24 Z1109 24),(R (zp true [7,28,62] [] 0 0 (by decide)) u93 93),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z2000,(R (zp true [26,28,61] [] 0 0 (by decide)) u93 93),Z2000,Z2000⟩,⟨Z2760,(zp false [3,39,53] [] 0 0 (by decide)),Z2760,Z2760⟩⟩,⟨⟨Z353,(zp true [7,31] [32] 0 1 (by decide)),Z353,Z353⟩,⟨(R u24 Z1220 24),(zp true [11,21,61] [] 0 0 (by decide)),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2203,(zp true [31,55,61] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨Z2868,(R (zp false [6,39,63] [] 0 0 (by decide)) u64 64),Z2868,Z2868⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [19,59] [32] 0 1 (by decide)) u124 124),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1573,(R (zp true [11,55,59] [] 0 0 (by decide)) u124 124),Z1573,Z1573⟩,⟨bk109.2.1.2.1.1,(R (zp false [5,51] [46] 0 1 (by decide)) u70 70),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R Z3180 u64 64),(R (R (zp false [29,33,63] [] 0 0 (by decide)) u64 64) u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z960,(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),Z960,Z960⟩,⟨Z1784,(zp true [19,31,41] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk113.1.2.1.2.1,(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 23 1 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u24 Z1002 24),(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1876,(zp true [21,22,31] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨Z2639,(zp false [30,57] [46] 0 1 (by decide)),Z2639,Z2639⟩⟩,⟨⟨Z188,(zb 51 4 (by decide)),Z188,Z188⟩,⟨(R u24 Z1155 24),(R (R (zp true [7,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2054,(R (zp true [28,31,37] [] 0 0 (by decide)) u93 93),Z2054,Z2054⟩,⟨Z2784,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),Z2784,Z2784⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(R (zp true [11,28] [32] 0 1 (by decide)) u93 93),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R u92 (R u90 Z1347 90) 92),(zp true [11,26,61] [] 0 0 (by decide)),(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨bk107.1.2.2.1.2.1,(R (zp true [38,47,61] [] 0 0 (by decide)) u112 112),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z2958,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z2958,Z2958⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(R (zp true [26,28] [32] 0 1 (by decide)) u93 93),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1593,(zp true [14,26,31] [] 0 0 (by decide)),Z1593,Z1593⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨(R Z3234 u64 64),(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 28 5 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1050,(zp true [7,11,41] [] 0 0 (by decide)),Z1050,Z1050⟩,⟨bk109.1.1.2.2.1,(zp true [21,31,62] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R Z2676 u124 124),(R (R (zp false [3,5,29] [] 0 0 (by decide)) u70 70) u94 94),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u14 Z267 14),(zb 59 1 (by decide)),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1189,(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),Z1189,Z1189⟩,⟨Z2074,(zp true [31,35,38] [] 0 0 (by decide)),Z2074,Z2074⟩,⟨Z2819,(R (R (zp false [5,29,30] [] 0 0 (by decide)) u70 70) u94 94),Z2819,Z2819⟩⟩,⟨⟨(R u90 Z505 90),(R (zp true [11,59] [16] 1 0 (by decide)) u124 124),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u92 (R u90 Z1441 90) 92),(R (zp true [11,31,47] [] 0 0 (by decide)) u112 112),(R u92 (R u90 Z1441 90) 92),(R u92 (R u90 Z1441 90) 92)⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [3,5] [46] 0 1 (by decide)) u70 70),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [18,30,63] [] 0 0 (by decide)) u64 64),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [28,61] [32] 0 1 (by decide)) u93 93),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R Z1624 u93 93),(zp true [14,31,62] [] 0 0 (by decide)),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨bk113.1.1.2.2.1,(zp false [17,54] [46] 0 1 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨(R Z87 u70 70),(zb 38 0 (by decide)),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u24 Z1097 24),(zp true [7,19,55] [] 0 0 (by decide)),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z1980,(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),Z1980,Z1980⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z334,(zb 62 2 (by decide)),Z334,Z334⟩,⟨(R u24 Z1207 24),(zp true [11,19,62] [] 0 0 (by decide)),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2839,(R (R (zp false [5,54,63] [] 0 0 (by decide)) u64 64) u70 70),Z2839,Z2839⟩⟩,⟨⟨Z565,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),Z565,Z565⟩,⟨Z1490,(zp true [11,38,55] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R u90 Z923 90),(R (zp true [31,59] [16] 0 0 (by decide)) u124 124),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1755,(R (zp true [19,22,47] [] 0 0 (by decide)) u112 112),Z1755,Z1755⟩,⟨bk49.1.2.2.2.2.2,(zp false [20,33] [40] 1 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨Z162,(zb 44 2 (by decide)),Z162,Z162⟩,⟨Z1114,(zp true [7,31,41] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z2018,(zp true [26,31,41] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨Z2768,(R (zp false [3,57,63] [] 0 0 (by decide)) u64 64),Z2768,Z2768⟩⟩,⟨⟨(R u16 Z358 16),(R (zp true [7,47] [32] 0 0 (by decide)) u112 112),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u24 Z1224 24),(zp true [11,22,31] [] 0 0 (by decide)),(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨bk43.1.2.2.2.2.1,(zp true [35,37,38] [] 0 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨Z2874,(zp false [9,18,30] [] 0 0 (by decide)),Z2874,Z2874⟩⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(zp true [21,31] [32] 0 1 (by decide)),(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨Z1577,(R (zp true [11,59,62] [] 0 0 (by decide)) u124 124),Z1577,Z1577⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [5,57] [40] 1 0 (by decide)) u70 70),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3185,(R (R (zp false [29,51,63] [] 0 0 (by decide)) u64 64) u94 94),Z3185,Z3185⟩⟩,⟨⟨Z979,(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),Z979,Z979⟩,⟨bk107.1.1.2.1.2.2,(zp true [19,31,61] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [29,39] [40] 0 0 (by decide)) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 17 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 24 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1018,(R (zp true [59,61] [32] 0 1 (by decide)) u124 124),Z1018,Z1018⟩,⟨Z1884,(R (zp true [21,28,31] [] 0 0 (by decide)) u93 93),Z1884,Z1884⟩,⟨Z2647,(zp false [33,57] [40] 1 0 (by decide)),Z2647,Z2647⟩⟩,⟨⟨Z192,(zb 53 1 (by decide)),Z192,Z192⟩,⟨Z1159,(zp true [11,14,19] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z2058,(R (zp true [28,31,55] [] 0 0 (by decide)) u93 93),Z2058,Z2058⟩,⟨Z2795,(R (zp false [5,18,51] [] 0 0 (by decide)) u70 70),Z2795,Z2795⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [11,31] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R (R u90 Z1358 90) u94 94),(R (zp true [11,28,37] [] 0 0 (by decide)) u93 93),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨bk107.2.1.1.2.1.1,(R (zp true [41,47,61] [] 0 0 (by decide)) u112 112),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u90 Z2979 90),(zp false [17,39,51] [] 0 0 (by decide)),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u16 Z784 16),(zp true [26,41] [32] 0 1 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1606,(R (zp true [14,28,31] [] 0 0 (by decide)) u93 93),Z1606,Z1606⟩,⟨bk49.1.1.1.1.2.2,(zp false [9,53] [40] 1 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zu 62 1 [63,60,58] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(m.conC 11 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1063,(zp true [7,11,61] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨Z1939,(R (zp true [21,47,61] [] 0 0 (by decide)) u112 112),Z1939,Z1939⟩,⟨(R Z2680 u124 124),(R (R (zp false [3,5,63] [] 0 0 (by decide)) u64 64) u70 70),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z316,(zb 59 4 (by decide)),Z316,Z316⟩,⟨Z1193,(zp true [11,19,22] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z2079,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),Z2079,Z2079⟩,⟨Z2823,(R (R (zp false [5,29,53] [] 0 0 (by decide)) u70 70) u94 94),Z2823,Z2823⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [11,62] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u92 Z1447 92),(zp true [11,31,62] [] 0 0 (by decide)),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨bk43.2.2.1.1.1,(zp false [3,18] [46] 0 1 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R Z3047 u124 124),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [31,37] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u24 (R u16 Z1639 16) 24),(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),(R u24 (R u16 Z1639 16) 24),(R u24 (R u16 Z1639 16) 24)⟩,⟨bk113.1.1.2.2.2.2,(zp false [18,20] [46] 0 1 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zu 63 1 [62,55,31] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 38 5 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1101,(R (zp true [7,21,47] [] 0 0 (by decide)) u112 112),Z1101,Z1101⟩,⟨Z1990,(R (zp true [22,38,47] [] 0 0 (by decide)) u112 112),Z1990,Z1990⟩,⟨Z2742,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),Z2742,Z2742⟩⟩,⟨⟨Z341,(zp true [7,11] [16] 1 0 (by decide)),Z341,Z341⟩,⟨(R u24 Z1211 24),(zp true [11,21,31] [] 0 0 (by decide)),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u24 Z2847 24),(zp false [6,18,30] [] 0 0 (by decide)),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u92 Z605 92),(zp true [19,31] [16] 1 0 (by decide)),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u14 Z1527 14),(zp true [11,41,55] [] 0 0 (by decide)),(R u14 Z1527 14),(R u14 Z1527 14)⟩,⟨bk109.2.1.1.2.1,(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨bk109.2.2.2.1.2.1,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨Z932,(zp true [31,61] [16] 1 0 (by decide)),Z932,Z932⟩,⟨Z1771,(zp true [19,26,31] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨bk113.1.2.2.1.2.1,(zp false [20,54] [40] 1 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 5 1 (by decide))⟩⟩,⟨⟨⟨Z172,(zb 47 0 (by decide)),Z172,Z172⟩,⟨(R (R Z1143 u88 88) u94 94),(zp true [7,31,61] [] 0 0 (by decide)),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2025,(zp true [26,31,61] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨Z2772,(R (R (zp false [5,6,63] [] 0 0 (by decide)) u64 64) u70 70),Z2772,Z2772⟩⟩,⟨⟨(R u16 Z364 16),(zp true [11,14] [16] 1 0 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1254,(zp true [11,22,55] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨bk43.1.2.2.1.2.1,(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z2883,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),Z2883,Z2883⟩⟩,⟨⟨Z724,(R (zp true [21,59] [32] 0 1 (by decide)) u124 124),Z724,Z724⟩,⟨Z1581,(R (zp true [14,19,47] [] 0 0 (by decide)) u112 112),Z1581,Z1581⟩,⟨(R u45 (R u14 Z2336 14) 45),(zp false [6,18] [46] 0 1 (by decide)),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3196,(R (R (zp false [29,57,63] [] 0 0 (by decide)) u64 64) u94 94),Z3196,Z3196⟩⟩,⟨⟨Z984,(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),Z984,Z984⟩,⟨bk107.1.1.2.2.2.1,(zp true [19,37,55] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.2.2.1,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 18 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 26 0 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1025,(zp true [7,11,21] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1888,(zp true [21,31,35] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨Z2654,(zp false [53,54] [46] 0 0 (by decide)),Z2654,Z2654⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(m.conC 3 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1163,(R (zp true [11,14,28] [] 0 0 (by decide)) u93 93),Z1163,Z1163⟩,⟨Z2062,(R (R (zp true [28,38,47] [] 0 0 (by decide)) u93 93) u112 112),Z2062,Z2062⟩,⟨Z2803,(R (R (zp false [5,20,29] [] 0 0 (by decide)) u70 70) u94 94),Z2803,Z2803⟩⟩,⟨⟨(R u14 Z472 14),(zp true [11,41] [16] 1 0 (by decide)),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R Z1382 u28 28),(R (zp true [11,28,55] [] 0 0 (by decide)) u93 93),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk107.2.1.1.2.1.2,(R (zp true [47,55,61] [] 0 0 (by decide)) u112 112),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R u90 Z2991 90),(zp false [18,24,30] [] 0 0 (by decide)),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R (zp true [28,31] [16] 1 0 (by decide)) u93 93),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨Z1616,(zp true [14,31,35] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨bk49.1.1.2.2.2.2,(zp false [17,18] [46] 0 1 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zu 62 1 [63,58,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 35 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1072,(zp true [7,14,31] [] 0 0 (by decide)),Z1072,Z1072⟩,⟨Z1955,(R (zp true [22,26,47] [] 0 0 (by decide)) u112 112),Z1955,Z1955⟩,⟨bk49.2.1.2.2.1,(R (zp false [3,9,63] [] 0 0 (by decide)) u64 64),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z324,(zb 61 1 (by decide)),Z324,Z324⟩,⟨(R Z1197 u88 88),(zp true [11,19,35] [] 0 0 (by decide)),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2087,(zp true [31,37,41] [] 0 0 (by decide)),Z2087,Z2087⟩,⟨Z2831,(R (zp false [5,33,53] [] 0 0 (by decide)) u70 70),Z2831,Z2831⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [14,31] [16] 1 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u92 Z1456 92),(zp true [11,35,55] [] 0 0 (by decide)),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R (R Z2294 u112 112) u124 124),(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z899,(zp true [31,41] [16] 1 0 (by decide)),Z899,Z899⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (zp true [14,47,61] [] 0 0 (by decide)) u112 112),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨Z2522,(zp false [18,51] [46] 0 1 (by decide)),Z2522,Z2522⟩,(R (R (zl 63 1 [62,61,59,47,31] (by decide)) u112 112) u124 124)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 41 4 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1105,(zp true [7,26,31] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨(R Z1994 u70 70),(R (zp true [22,47,61] [] 0 0 (by decide)) u112 112),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2750,(zp false [3,30,39] [] 0 0 (by decide)),Z2750,Z2750⟩⟩,⟨⟨Z349,(R (zp true [7,28] [32] 0 1 (by decide)) u93 93),Z349,Z349⟩,⟨(R u24 Z1216 24),(zp true [11,21,41] [] 0 0 (by decide)),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2177,(R (R (zp true [31,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z2177,Z2177⟩,⟨(R u24 Z2856 24),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (zp true [19,47] [16] 1 0 (by decide)) u112 112),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u14 Z1535 14),(R (zp true [11,47,55] [] 0 0 (by decide)) u112 112),(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨bk109.1.2.2.1.1,(R (R (zp false [5,29] [46] 0 1 (by decide)) u70 70) u94 94),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R Z3153 u93 93),(R (R (zp false [29,30,63] [] 0 0 (by decide)) u64 64) u94 94),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨Z945,(zp true [35,37] [32] 0 1 (by decide)),Z945,Z945⟩,⟨Z1779,(R (R (zp true [19,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1779,Z1779⟩,⟨bk113.1.2.2.2.1,(zp false [24,30] [46] 0 1 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 11 2 (by decide))⟩⟩,⟨⟨⟨Z178,(zb 47 4 (by decide)),Z178,Z178⟩,⟨(R (R (R Z1147 u70 70) u88 88) u94 94),(R (zp true [7,35,47] [] 0 0 (by decide)) u112 112),(R (R (R Z1147 u70 70) u88 88) u94 94),(R (R (R Z1147 u70 70) u88 88) u94 94)⟩,⟨Z2046,(R (zp true [26,38,47] [] 0 0 (by decide)) u112 112),Z2046,Z2046⟩,⟨Z2776,(R (R (zp false [5,9,29] [] 0 0 (by decide)) u70 70) u94 94),Z2776,Z2776⟩⟩,⟨⟨(R u24 Z369 24),(zp true [11,21] [16] 1 0 (by decide)),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1276 u26 26),(R (zp true [11,26,28] [] 0 0 (by decide)) u93 93),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨bk43.1.2.1.2.2.1,(zp true [37,38,55] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R Z2891 u88 88),(R (zp false [9,54,63] [] 0 0 (by decide)) u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z767,(zp true [22,31] [16] 1 0 (by decide)),Z767,Z767⟩,⟨Z1585,(zp true [14,22,26] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk109.2.1.2.2.1,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨(R Z3206 u94 94),(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z989,(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),Z989,Z989⟩,⟨Z1850,(R (zp true [19,47,55] [] 0 0 (by decide)) u112 112),Z1850,Z1850⟩,⟨bk113.2.1.1.1.2.2,(R (R (zp false [29,63] [40] 1 0 (by decide)) u64 64) u94 94),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 20 4 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u24 Z996 24),(R (R (zp true [47,59] [32] 0 1 (by decide)) u112 112) u124 124),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1862,(zp true [19,55,62] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨Z2633,(zp false [30,51] [46] 0 1 (by decide)),Z2633,Z2633⟩⟩,⟨⟨Z185,(zb 48 4 (by decide)),Z185,Z185⟩,⟨(R u24 Z1152 24),(zp true [7,38,55] [] 0 0 (by decide)),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2051,(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),Z2051,Z2051⟩,⟨Z2781,(R (R (zp false [5,17,29] [] 0 0 (by decide)) u70 70) u94 94),Z2781,Z2781⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(zp true [11,26] [32] 0 1 (by decide)),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u92 (R u90 Z1335 90) 92),(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨bk107.1.2.2.2.1.2,(R (zp true [37,47,62] [] 0 0 (by decide)) u112 112),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2947,(zp false [17,20,30] [] 0 0 (by decide)),Z2947,Z2947⟩⟩,⟨⟨Z776,(R (zp true [22,47] [32] 0 1 (by decide)) u112 112),Z776,Z776⟩,⟨Z1590,(zp true [14,22,61] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [9,17] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3211,(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 28 0 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R Z1038 u88 88),(zp true [7,11,35] [] 0 0 (by decide)),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨bk45.1.1.2.2.2.1,(zp true [21,31,55] [] 0 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨Z2670,(R (zp false [57,63] [46] 0 1 (by decide)) u64 64),Z2670,Z2670⟩⟩,⟨⟨(R Z244 u70 70),(zb 57 3 (by decide)),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1186,(zp true [11,14,41] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z2067,(R (R (zp true [28,47,62] [] 0 0 (by decide)) u93 93) u112 112),Z2067,Z2067⟩,⟨Z2816,(R (zp false [5,20,54] [] 0 0 (by decide)) u70 70),Z2816,Z2816⟩⟩,⟨⟨(R u90 Z499 90),(R (zp true [11,47] [32] 0 1 (by decide)) u112 112),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1397,(zp true [11,31,37] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk43.2.1.2.2.1.1,(R (zp true [59,61,62] [] 0 0 (by decide)) u124 124),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z796 16),(R (R (zp true [28,47] [32] 0 1 (by decide)) u93 93) u112 112),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1621 u93 93),(zp true [14,31,55] [] 0 0 (by decide)),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨bk113.1.1.1.1.2.2,(zp false [17,30] [46] 0 1 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 36 4 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R Z1094 u93 93),(zp true [7,19,22] [] 0 0 (by decide)),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z1969,(zp true [22,31,41] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨bk113.2.2.1.1.1,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z331,(zb 62 0 (by decide)),Z331,Z331⟩,⟨(R u24 Z1204 24),(zp true [11,19,55] [] 0 0 (by decide)),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z2100 u112 112),(zp true [31,38,41] [] 0 0 (by decide)),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2836,(R (R (zp false [5,51,63] [] 0 0 (by decide)) u64 64) u70 70),Z2836,Z2836⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [14,47] [16] 1 0 (by decide)) u112 112),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1473,(zp true [11,37,62] [] 0 0 (by decide)),Z1473,Z1473⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [3,63] [46] 0 1 (by decide)) u64 64),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [20,30,63] [] 0 0 (by decide)) u64 64),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R u90 Z920 90),(R (zp true [31,47] [32] 0 1 (by decide)) u112 112),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1742,(zp true [19,22,26] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk49.1.2.2.2.1,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨Z159,(zb 42 4 (by decide)),Z159,Z159⟩,⟨(R u24 Z1110 24),(zp true [7,31,35] [] 0 0 (by decide)),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z2006,(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),Z2006,Z2006⟩,⟨Z2762,(zp false [3,39,54] [] 0 0 (by decide)),Z2762,Z2762⟩⟩,⟨⟨Z354,(zp true [7,35] [32] 0 1 (by decide)),Z354,Z354⟩,⟨(R u24 Z1221 24),(zp true [11,21,62] [] 0 0 (by decide)),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2204,(zp true [31,55,62] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨Z2869,(zp false [6,53,54] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(zp true [21,22] [16] 1 0 (by decide)),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1574,(zp true [11,55,61] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨(R u109 Z2328 109),(R (zp false [5,53] [40] 1 0 (by decide)) u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3181 u64 64),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z967,(zp true [35,62] [32] 0 1 (by decide)),Z967,Z967⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [19,31,47] [] 0 0 (by decide)) u112 112),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [29,33] [40] 0 0 (by decide)) u94 94),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 14 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 23 2 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z1005,(R (zp true [55,59] [32] 0 1 (by decide)) u124 124),Z1005,Z1005⟩,⟨Z1879,(R (zp true [21,22,47] [] 0 0 (by decide)) u112 112),Z1879,Z1879⟩,⟨Z2643,(R (zp false [30,63] [40] 1 0 (by decide)) u64 64),Z2643,Z2643⟩⟩,⟨⟨Z189,(zb 51 5 (by decide)),Z189,Z189⟩,⟨(R u24 Z1156 24),(R (zp true [7,47,61] [] 0 0 (by decide)) u112 112),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z2055,(R (zp true [28,31,38] [] 0 0 (by decide)) u93 93),Z2055,Z2055⟩,⟨Z2785,(R (R (zp false [5,17,63] [] 0 0 (by decide)) u64 64) u70 70),Z2785,Z2785⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(zp true [11,31] [16] 0 0 (by decide)),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u92 (R u90 Z1348 90) 92),(zp true [11,26,62] [] 0 0 (by decide)),(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨bk107.1.2.2.1.2.2,(R (zp true [38,47,62] [] 0 0 (by decide)) u112 112),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z2960,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z2960,Z2960⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),(zp true [26,31] [16] 1 0 (by decide)),(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨Z1603,(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),Z1603,Z1603⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [9,29] [46] 0 1 (by decide)) u94 94),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(R (zl 62 0 [63,60,54,46,30] (by decide)) u64 64)⟩⟩,⟨⟨⟨Z35,(zb 29 2 (by decide)),Z35,Z35⟩,⟨Z1051,(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),Z1051,Z1051⟩,⟨bk109.1.1.2.1.2,(R (zp true [21,37,47] [] 0 0 (by decide)) u112 112),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2677,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),Z2677,Z2677⟩⟩,⟨⟨Z270,(zb 59 2 (by decide)),Z270,Z270⟩,⟨Z1190,(zp true [11,14,61] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z2075,(zp true [31,35,41] [] 0 0 (by decide)),Z2075,Z2075⟩,⟨Z2820,(R (R (zp false [5,29,33] [] 0 0 (by decide)) u70 70) u94 94),Z2820,Z2820⟩⟩,⟨⟨(R Z507 u78 78),(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u92 (R u90 Z1442 90) 92),(zp true [11,31,55] [] 0 0 (by decide)),(R u92 (R u90 Z1442 90) 92),(R u92 (R u90 Z1442 90) 92)⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,6] [46] 0 1 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨bk107.2.2.2.2.2.2,(zp false [18,33,51] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [28,62] [32] 0 1 (by decide)) u93 93),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1625,(R (zp true [14,35,47] [] 0 0 (by decide)) u112 112),Z1625,Z1625⟩,⟨bk113.1.1.2.1.2.1,(zp false [17,57] [46] 0 1 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 38 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u24 Z1098 24),(R (zp true [7,19,59] [] 0 0 (by decide)) u124 124),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1981,(zp true [22,31,62] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨Z2731,(zp false [3,20,39] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z335,(zb 62 3 (by decide)),Z335,Z335⟩,⟨(R u24 Z1208 24),(zp true [11,21,22] [] 0 0 (by decide)),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [31,38,61] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2840,(R (R (zp false [5,57,63] [] 0 0 (by decide)) u64 64) u70 70),Z2840,Z2840⟩⟩,⟨⟨Z567,(zp true [14,61] [16] 1 0 (by decide)),Z567,Z567⟩,⟨Z1521,(zp true [11,38,61] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk109.1.2.2.2.1,(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨bk45.2.2.1.2.2.2,(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),bk45.2.2.1.2.2.2,bk45.2.2.1.2.2.2⟩⟩,⟨⟨(R u90 Z924 90),(R (zp true [31,59] [16] 1 0 (by decide)) u124 124),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1768,(zp true [19,22,61] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk49.1.2.2.2.2.1,(zp false [20,39] [40] 1 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 3 1 (by decide))⟩⟩,⟨⟨⟨Z164,(zb 44 4 (by decide)),Z164,Z164⟩,⟨Z1115,(R (zp true [7,31,47] [] 0 0 (by decide)) u112 112),Z1115,Z1115⟩,⟨Z2020,(R (zp true [26,31,47] [] 0 0 (by decide)) u112 112),Z2020,Z2020⟩,⟨Z2769,(R (zp false [5,6,18] [] 0 0 (by decide)) u70 70),Z2769,Z2769⟩⟩,⟨⟨(R u24 Z359 24),(R (zp true [7,47] [32] 0 1 (by decide)) u112 112),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1225 24),(zp true [11,22,37] [] 0 0 (by decide)),(R u24 Z1225 24),(R u24 Z1225 24)⟩,⟨bk43.1.2.2.2.1.2,(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2877,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),Z2877,Z2877⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R (zp true [21,47] [16] 1 0 (by decide)) u112 112),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨Z1578,(zp true [11,61,62] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (zp false [5,57] [46] 0 1 (by decide)) u70 70),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3186,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z3186,Z3186⟩⟩,⟨⟨Z980,(zp true [37,55] [32] 0 1 (by decide)),Z980,Z980⟩,⟨bk107.1.1.2.2.1.2,(zp true [19,31,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 17 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 24 2 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1019,(R (zp true [59,62] [32] 0 1 (by decide)) u124 124),Z1019,Z1019⟩,⟨Z1885,(R (R (zp true [21,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1885,Z1885⟩,⟨Z2648,(zp false [39,51] [46] 0 1 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z193,(zb 53 2 (by decide)),Z193,Z193⟩,⟨Z1160,(zp true [11,14,21] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z2059,(R (R (zp true [28,31,59] [] 0 0 (by decide)) u93 93) u124 124),Z2059,Z2059⟩,⟨Z2796,(R (zp false [5,18,53] [] 0 0 (by decide)) u70 70),Z2796,Z2796⟩⟩,⟨⟨Z455,(zp true [11,35] [32] 0 1 (by decide)),Z455,Z455⟩,⟨Z1360,(R (zp true [11,28,38] [] 0 0 (by decide)) u93 93),Z1360,Z1360⟩,⟨bk107.2.1.1.1.2.1,(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R u90 Z2982 90),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u16 Z786 16),(R (zp true [26,47] [16] 1 0 (by decide)) u112 112),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1607,(R (R (zp true [14,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1607,Z1607⟩,⟨bk49.1.1.1.2.1,(zp false [9,53] [46] 0 1 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zu 62 1 [63,60,54] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 33 0 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1064,(zp true [7,11,62] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨Z1943,(R (zp true [21,47,62] [] 0 0 (by decide)) u112 112),Z1943,Z1943⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z319,(m.conC 0 (by decide)),Z319,Z319⟩,⟨Z1194,(zp true [11,19,26] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨Z2081,(zp true [31,35,61] [] 0 0 (by decide)),Z2081,Z2081⟩,⟨Z2827,(R (R (zp false [5,29,54] [] 0 0 (by decide)) u70 70) u94 94),Z2827,Z2827⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(zp true [14,22] [32] 0 1 (by decide)),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨(R u92 (R u90 Z1450 90) 92),(zp true [11,35,37] [] 0 0 (by decide)),(R u92 (R u90 Z1450 90) 92),(R u92 (R u90 Z1450 90) 92)⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,20] [40] 1 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3054,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z3054,Z3054⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [31,37] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u92 Z1658 92),(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨bk113.1.2.1.1.2.2,(zp false [18,24] [46] 0 1 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zu 63 1 [61,55,31] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 39 4 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1102,(zp true [7,22,31] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨(R Z1991 u70 70),(R (zp true [22,41,47] [] 0 0 (by decide)) u112 112),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2746,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z2746,Z2746⟩⟩,⟨⟨Z343,(zp true [7,11] [32] 0 1 (by decide)),Z343,Z343⟩,⟨(R u24 Z1212 24),(zp true [11,21,35] [] 0 0 (by decide)),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2155,(zp true [31,41,61] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨(R u24 Z2850 24),(zp false [6,18,53] [] 0 0 (by decide)),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u92 Z611 92),(zp true [19,31] [32] 0 1 (by decide)),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1528,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z1528,Z1528⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [5,20] [46] 0 1 (by decide)) u70 70),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨bk109.2.2.2.1.1,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨Z936,(zp true [31,61] [32] 0 1 (by decide)),Z936,Z936⟩,⟨Z1772,(R (zp true [19,26,47] [] 0 0 (by decide)) u112 112),Z1772,Z1772⟩,⟨bk113.1.2.1.2.2.2,(zp false [20,54] [46] 0 1 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 5 4 (by decide))⟩⟩,⟨⟨⟨Z173,(zb 47 1 (by decide)),Z173,Z173⟩,⟨(R (R Z1144 u70 70) u88 88),(zp true [7,31,62] [] 0 0 (by decide)),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2032,(zp true [26,31,62] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2773,(R (zp false [5,9,17] [] 0 0 (by decide)) u70 70),Z2773,Z2773⟩⟩,⟨⟨(R u24 Z365 24),(zp true [11,14] [32] 0 1 (by decide)),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1266,(R (zp true [11,22,59] [] 0 0 (by decide)) u124 124),Z1266,Z1266⟩,⟨bk43.1.2.2.1.2.2,(R (zp true [35,47,61] [] 0 0 (by decide)) u112 112),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨(R Z2888 u88 88),(R (zp false [9,29,54] [] 0 0 (by decide)) u94 94),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u16 Z732 16),(zp true [21,61] [32] 0 1 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1582,(zp true [14,19,62] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk45.2.1.2.1.2.1,(zp false [6,20] [40] 1 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3198,(zp false [30,39,51] [] 0 0 (by decide)),Z3198,Z3198⟩⟩,⟨⟨Z985,(R (zp true [41,47] [16] 1 0 (by decide)) u112 112),Z985,Z985⟩,⟨Z1837,(R (zp true [19,38,47] [] 0 0 (by decide)) u112 112),Z1837,Z1837⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 18 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 26 1 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u92 Z1029 92),(zp true [7,11,22] [] 0 0 (by decide)),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1889,(zp true [21,31,37] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨Z2660,(zp false [53,57] [40] 1 0 (by decide)),Z2660,Z2660⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 54 5 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1164,(zp true [11,14,31] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z2063,(R (R (zp true [28,41,47] [] 0 0 (by decide)) u93 93) u112 112),Z2063,Z2063⟩,⟨Z2804,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),Z2804,Z2804⟩⟩,⟨⟨(R u14 Z477 14),(zp true [11,41] [32] 0 1 (by decide)),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R Z1383 u28 28),(R (R (zp true [11,28,59] [] 0 0 (by decide)) u93 93) u124 124),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2241 107),(R (zp true [47,55,62] [] 0 0 (by decide)) u112 112),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u90 Z2992 90),(R (zp false [18,24,63] [] 0 0 (by decide)) u64 64),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R (zp true [28,31] [32] 0 1 (by decide)) u93 93),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1617,(zp true [14,31,37] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨(R u49 Z2505 49),(zp false [17,20] [40] 1 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zu 62 1 [63,54,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 35 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R Z1089 u93 93),(R (zp true [7,14,47] [] 0 0 (by decide)) u112 112),(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z1959,(zp true [22,26,62] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨Z2705,(zp false [3,17,18] [] 0 0 (by decide)),Z2705,Z2705⟩⟩,⟨⟨Z325,(m.conC 7 (by decide)),Z325,Z325⟩,⟨(R Z1198 u88 88),(zp true [11,19,37] [] 0 0 (by decide)),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2088,(R (zp true [31,37,47] [] 0 0 (by decide)) u112 112),Z2088,Z2088⟩,⟨Z2832,(R (R (zp false [5,33,63] [] 0 0 (by decide)) u64 64) u70 70),Z2832,Z2832⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [14,31] [32] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R (R u92 Z1464 92) u124 124),(zp true [11,37,38] [] 0 0 (by decide)),(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨bk45.1.2.2.2.1,(zp false [3,30] [46] 0 1 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R Z3076 u28 28),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R Z904 u26 26),(zp true [31,41] [32] 0 1 (by decide)),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.1.2.2.2,(zp false [18,54] [46] 0 1 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(R (zl 63 1 [62,61,55,47,31] (by decide)) u112 112)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 41 5 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u24 Z1106 24),(R (zp true [7,26,47] [] 0 0 (by decide)) u112 112),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R Z1995 u70 70),(R (zp true [22,47,62] [] 0 0 (by decide)) u112 112),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2754,(zp false [3,33,39] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨Z350,(zp true [7,31] [16] 0 0 (by decide)),Z350,Z350⟩,⟨(R u24 Z1217 24),(R (zp true [11,21,47] [] 0 0 (by decide)) u112 112),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2178,(R (zp true [31,47,61] [] 0 0 (by decide)) u112 112),Z2178,Z2178⟩,⟨(R u24 Z2859 24),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R (zp true [19,47] [32] 0 0 (by decide)) u112 112),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R u14 Z1539 14),(R (R (zp true [11,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [5,30] [40] 1 0 (by decide)) u70 70),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3158,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3158,Z3158⟩⟩,⟨⟨Z957,(zp true [35,41] [32] 0 1 (by decide)),Z957,Z957⟩,⟨Z1780,(R (zp true [19,28,62] [] 0 0 (by decide)) u93 93),Z1780,Z1780⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [29,30] [40] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 11 4 (by decide))⟩⟩,⟨⟨⟨Z179,(m.conC 10 (by decide)),Z179,Z179⟩,⟨Z1148,(zp true [7,35,55] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z2047,(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),Z2047,Z2047⟩,⟨Z2777,(R (zp false [5,9,51] [] 0 0 (by decide)) u70 70),Z2777,Z2777⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),(zp true [11,21] [32] 0 1 (by decide)),(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨(R Z1279 u26 26),(zp true [11,26,31] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨bk43.2.1.1.2.1.2,(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R Z2892 u88 88),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R Z772 u80 80),(zp true [22,31] [32] 0 1 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1586,(R (zp true [14,22,28] [] 0 0 (by decide)) u93 93),Z1586,Z1586⟩,⟨bk109.2.1.2.2.2.1,(zp false [6,30] [46] 0 1 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨(R Z3207 u94 94),(zp false [39,51,53] [] 0 0 (by decide)),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u24 Z990 24),(zp true [41,62] [32] 0 1 (by decide)),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1853,(R (R (zp true [19,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1853,Z1853⟩,⟨bk113.2.1.1.2.2.2,(R (R (zp false [29,63] [46] 0 0 (by decide)) u64 64) u94 94),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 20 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 20 5 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z999,(R (zp true [47,61] [32] 0 1 (by decide)) u112 112),Z999,Z999⟩,⟨Z1863,(zp true [19,61,62] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨Z2636,(zp false [30,53] [46] 0 1 (by decide)),Z2636,Z2636⟩⟩,⟨⟨Z186,(zb 48 5 (by decide)),Z186,Z186⟩,⟨(R u24 Z1153 24),(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z2052,(zp true [26,61,62] [] 0 0 (by decide)),Z2052,Z2052⟩,⟨Z2782,(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),Z2782,Z2782⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (zp true [11,28] [16] 0 0 (by decide)) u93 93),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R u92 (R u90 Z1336 90) 92),(zp true [11,26,55] [] 0 0 (by decide)),(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨bk107.2.1.1.1.1,(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z2949,(zp false [17,20,53] [] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(zp true [22,55] [32] 0 1 (by decide)),(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨Z1591,(zp true [14,22,62] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [9,18] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3229,(zp false [51,53,54] [] 0 0 (by decide)),Z3229,Z3229⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 28 1 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1042,(zp true [7,11,37] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1913,(R (zp true [21,31,59] [] 0 0 (by decide)) u124 124),Z1913,Z1913⟩,⟨Z2673,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),Z2673,Z2673⟩⟩,⟨⟨(R u14 Z261 14),(m.conC 2 (by decide)),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1187,(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),Z1187,Z1187⟩,⟨Z2068,(R (zp true [28,61,62] [] 0 0 (by decide)) u93 93),Z2068,Z2068⟩,⟨Z2817,(R (zp false [5,20,57] [] 0 0 (by decide)) u70 70),Z2817,Z2817⟩⟩,⟨⟨Z500,(zp true [11,55] [16] 1 0 (by decide)),Z500,Z500⟩,⟨Z1412,(zp true [11,31,38] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk43.2.1.2.1.1,(zp false [20] [40,46] 1 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨bk43.2.2.2.2.2.1,(R (R (zp false [18,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u16 Z797 16),(R (zp true [28,55] [32] 0 1 (by decide)) u93 93),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R Z1622 u93 93),(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨bk113.1.1.1.1.2.1,(zp false [17,51] [46] 0 1 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 37 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1095,(zp true [7,19,31] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1970,(R (zp true [22,31,47] [] 0 0 (by decide)) u112 112),Z1970,Z1970⟩,⟨bk113.2.2.1.2.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z332,(m.conC 6 (by decide)),Z332,Z332⟩,⟨(R u24 Z1205 24),(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z2101 u112 112),(R (zp true [31,38,47] [] 0 0 (by decide)) u112 112),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2837,(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),Z2837,Z2837⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1477,(zp true [11,38,41] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨(R u45 Z2312 45),(R (zp false [5,9] [40] 1 0 (by decide)) u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨bk45.2.2.2.1.1,(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z921,(zp true [31,55] [16] 1 0 (by decide)),Z921,Z921⟩,⟨Z1748,(R (zp true [19,22,28] [] 0 0 (by decide)) u93 93),Z1748,Z1748⟩,⟨bk49.1.2.2.1.2.2,(zp false [20,30] [40] 1 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 0 4 (by decide))⟩⟩,⟨⟨⟨Z160,(zb 44 0 (by decide)),Z160,Z160⟩,⟨(R u24 Z1111 24),(zp true [7,31,37] [] 0 0 (by decide)),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2012,(zp true [26,31,35] [] 0 0 (by decide)),Z2012,Z2012⟩,⟨Z2763,(zp false [3,39,57] [] 0 0 (by decide)),Z2763,Z2763⟩⟩,⟨⟨(R u16 Z355 16),(R (zp true [7,47] [16] 0 0 (by decide)) u112 112),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u24 Z1222 24),(zp true [11,22,26] [] 0 0 (by decide)),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2205,(R (zp true [31,59,61] [] 0 0 (by decide)) u124 124),Z2205,Z2205⟩,⟨Z2871,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),Z2871,Z2871⟩⟩,⟨⟨(R u16 (R u14 Z674 14) 16),(R (zp true [21,28] [16] 1 0 (by decide)) u93 93),(R u16 (R u14 Z674 14) 16),(R u16 (R u14 Z674 14) 16)⟩,⟨Z1575,(zp true [11,55,62] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [5,53] [46] 0 1 (by decide)) u70 70),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨(R Z3182 u64 64),(R (R (zp false [29,39,63] [] 0 0 (by decide)) u64 64) u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z968,(zp true [37,41] [16] 1 0 (by decide)),Z968,Z968⟩,⟨bk43.1.1.2.2.1.2,(zp true [19,31,55] [] 0 0 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk49.2.1.2.1.2.2,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩,(zb 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 23 4 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1008 24),(zp true [55,61] [32] 0 1 (by decide)),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1882,(zp true [21,26,31] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨Z2645,(R (zp false [30,63] [46] 0 1 (by decide)) u64 64),Z2645,Z2645⟩⟩,⟨⟨Z190,(zb 52 1 (by decide)),Z190,Z190⟩,⟨(R u24 Z1157 24),(R (zp true [7,47,62] [] 0 0 (by decide)) u112 112),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z2056,(R (zp true [28,31,41] [] 0 0 (by decide)) u93 93),Z2056,Z2056⟩,⟨Z2786,(R (R (zp false [5,18,29] [] 0 0 (by decide)) u70 70) u94 94),Z2786,Z2786⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(zp true [11,31] [16] 1 0 (by decide)),(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R u92 (R u90 Z1349 90) 92),(R (zp true [11,28,31] [] 0 0 (by decide)) u93 93),(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨bk107.1.2.2.1.1,(R (zp true [41,47,55] [] 0 0 (by decide)) u112 112),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R Z2971 u26 26),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u16 Z782 16),(zp true [26,31] [32] 0 1 (by decide)),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1604,(zp true [14,26,61] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [9,30] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(R (zl 62 0 [63,58,54,46,30] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 30 0 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1056,(zp true [7,11,55] [] 0 0 (by decide)),Z1056,Z1056⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [21,41,47] [] 0 0 (by decide)) u112 112),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R Z2678 u124 124),(R (zp false [3,5,51] [] 0 0 (by decide)) u70 70),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z300,(m.conC 8 (by decide)),Z300,Z300⟩,⟨Z1191,(zp true [11,14,62] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨Z2076,(R (zp true [31,35,47] [] 0 0 (by decide)) u112 112),Z2076,Z2076⟩,⟨Z2821,(R (R (zp false [5,29,39] [] 0 0 (by decide)) u70 70) u94 94),Z2821,Z2821⟩⟩,⟨⟨Z512,(zp true [11,61] [16] 1 0 (by decide)),Z512,Z512⟩,⟨(R u92 Z1444 92),(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,9] [46] 0 1 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨bk107.2.2.2.2.2.1,(zp false [18,39,51] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [31,35] [16] 1 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u24 Z1627 24),(R (zp true [14,37,47] [] 0 0 (by decide)) u112 112),(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨bk113.1.1.2.1.1,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zu 63 1 [62,61,55] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 38 2 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u24 Z1099 24),(zp true [7,19,61] [] 0 0 (by decide)),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1983,(R (zp true [22,35,47] [] 0 0 (by decide)) u112 112),Z1983,Z1983⟩,⟨Z2734,(zp false [3,24,39] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z336,(zb 62 4 (by decide)),Z336,Z336⟩,⟨(R u24 Z1209 24),(zp true [11,21,26] [] 0 0 (by decide)),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp true [31,41,47] [] 0 0 (by decide)) u112 112),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2841,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z2841,Z2841⟩⟩,⟨⟨(R Z589 u28 28),(zp true [14,61] [32] 0 1 (by decide)),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u14 Z1522 14),(zp true [11,38,62] [] 0 0 (by decide)),(R u14 Z1522 14),(R u14 Z1522 14)⟩,⟨bk109.2.1.1.1.1,(R (zp false [5,18] [40] 1 0 (by decide)) u70 70),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨bk45.2.2.1.2.2.1,(R (zp false [24,39,63] [] 0 0 (by decide)) u64 64),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩,⟨⟨(R u90 Z926 90),(R (zp true [31,59] [32] 0 0 (by decide)) u124 124),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1769,(zp true [19,22,62] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨bk49.1.2.1.1.2.2,(zp false [20,51] [40] 1 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨Z166,(zb 44 5 (by decide)),Z166,Z166⟩,⟨Z1128,(zp true [7,31,55] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z2021,(zp true [26,31,55] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨Z2770,(R (R (zp false [5,6,29] [] 0 0 (by decide)) u70 70) u94 94),Z2770,Z2770⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),(zp true [7,55] [32] 0 1 (by decide)),(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨(R u24 Z1226 24),(zp true [11,22,41] [] 0 0 (by decide)),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨bk43.2.1.1.1.1,(zp true [35,37,55] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2878,(zp false [9,20,57] [] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨(R u14 Z688 14),(R (zp true [21,47] [32] 0 1 (by decide)) u112 112),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1579,(R (zp true [14,19,28] [] 0 0 (by decide)) u93 93),Z1579,Z1579⟩,⟨bk45.2.1.2.2.1,(R (R (zp false [5,63] [40] 1 0 (by decide)) u64 64) u70 70),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3189,(R (R (zp false [29,53,63] [] 0 0 (by decide)) u64 64) u94 94),Z3189,Z3189⟩⟩,⟨⟨Z981,(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),Z981,Z981⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [19,35,47] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.2.1.1.1.1,(R (zp false [29,53] [40] 0 0 (by decide)) u94 94),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(zb 17 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 24 3 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u92 Z1023 92),(zp true [7,11,14] [] 0 0 (by decide)),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1886,(R (zp true [21,28,55] [] 0 0 (by decide)) u93 93),Z1886,Z1886⟩,⟨Z2651,(R (zp false [51,63] [40] 1 0 (by decide)) u64 64),Z2651,Z2651⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 53 4 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1161,(zp true [11,14,22] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z2060,(R (zp true [28,31,61] [] 0 0 (by decide)) u93 93),Z2060,Z2060⟩,⟨Z2797,(R (zp false [5,18,54] [] 0 0 (by decide)) u70 70),Z2797,Z2797⟩⟩,⟨⟨Z459,(zp true [11,37] [32] 0 1 (by decide)),Z459,Z459⟩,⟨Z1371,(R (zp true [11,28,41] [] 0 0 (by decide)) u93 93),Z1371,Z1371⟩,⟨bk107.1.2.1.2.2.2,(zp true [41,61,62] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z2989,(zp false [18,20,30] [] 0 0 (by decide)),Z2989,Z2989⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1608,(R (zp true [14,28,61] [] 0 0 (by decide)) u93 93),Z1608,Z1608⟩,⟨bk49.1.1.1.2.2.1,(zp false [9,57] [40] 1 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zu 62 1 [63,60,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 33 1 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1065,(zp true [7,14,26] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1944,(R (zp true [22,26,28] [] 0 0 (by decide)) u93 93),Z1944,Z1944⟩,⟨bk49.2.1.2.2.2.2,(zp false [3,6,39] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z321,(m.conC 1 (by decide)),Z321,Z321⟩,⟨(R Z1195 u88 88),(R (zp true [11,19,28] [] 0 0 (by decide)) u93 93),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2082,(zp true [31,35,62] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨Z2828,(R (R (zp false [5,29,57] [] 0 0 (by decide)) u70 70) u94 94),Z2828,Z2828⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [14,28] [32] 0 1 (by decide)) u93 93),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u92 (R u90 Z1451 90) 92),(zp true [11,35,41] [] 0 0 (by decide)),(R u92 (R u90 Z1451 90) 92),(R u92 (R u90 Z1451 90) 92)⟩,⟨bk107.2.1.2.1.1,(zp false [3,24] [46] 0 1 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R Z3073 u64 64),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [31,38] [16] 1 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R (R (R Z1675 u80 80) u88 88) u94 94),(R (zp true [14,47,55] [] 0 0 (by decide)) u112 112),(R (R (R Z1675 u80 80) u88 88) u94 94),(R (R (R Z1675 u80 80) u88 88) u94 94)⟩,⟨bk113.1.1.1.1.1,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(R (R (zl 63 1 [62,61,59,55,47] (by decide)) u112 112) u124 124)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 41 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1103,(R (zp true [7,22,47] [] 0 0 (by decide)) u112 112),Z1103,Z1103⟩,⟨(R Z1992 u70 70),(R (zp true [22,47,55] [] 0 0 (by decide)) u112 112),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2748,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z2748,Z2748⟩⟩,⟨⟨Z344,(zp true [7,14] [32] 0 1 (by decide)),Z344,Z344⟩,⟨(R u24 Z1213 24),(zp true [11,21,37] [] 0 0 (by decide)),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2175,(zp true [31,41,62] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨Z2852,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z2852,Z2852⟩⟩,⟨⟨(R Z613 u80 80),(zp true [19,37] [32] 0 1 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u14 Z1529 14),(zp true [11,41,61] [] 0 0 (by decide)),(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨bk109.2.1.1.1.2,(R (zp false [5,24] [40] 1 0 (by decide)) u70 70),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z941,(zp true [31,62] [16] 1 0 (by decide)),Z941,Z941⟩,⟨Z1775,(zp true [19,26,62] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [20,63] [40] 1 0 (by decide)) u64 64),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 6 0 (by decide))⟩⟩,⟨⟨⟨Z174,(zb 47 2 (by decide)),Z174,Z174⟩,⟨(R (R (R Z1145 u70 70) u88 88) u94 94),(zp true [7,35,37] [] 0 0 (by decide)),(R (R (R Z1145 u70 70) u88 88) u94 94),(R (R (R Z1145 u70 70) u88 88) u94 94)⟩,⟨Z2043,(R (zp true [26,35,47] [] 0 0 (by decide)) u112 112),Z2043,Z2043⟩,⟨Z2774,(R (zp false [5,9,18] [] 0 0 (by decide)) u70 70),Z2774,Z2774⟩⟩,⟨⟨Z366,(zp true [11,19] [16] 1 0 (by decide)),Z366,Z366⟩,⟨Z1267,(zp true [11,22,61] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨bk43.1.2.2.1.1,(R (zp true [35,47,62] [] 0 0 (by decide)) u112 112),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨(R Z2889 u88 88),(R (R (zp false [9,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z750,(zp true [21,62] [16] 1 0 (by decide)),Z750,Z750⟩,⟨Z1583,(zp true [14,21,31] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨(R u45 (R u14 Z2338 14) 45),(zp false [6,20] [46] 0 1 (by decide)),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3201,(zp false [33,39,51] [] 0 0 (by decide)),Z3201,Z3201⟩⟩,⟨⟨Z986,(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),Z986,Z986⟩,⟨Z1847,(R (zp true [19,41,47] [] 0 0 (by decide)) u112 112),Z1847,Z1847⟩,⟨bk113.2.1.2.1.1,(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 18 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 26 2 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u92 Z1030 92),(zp true [7,11,26] [] 0 0 (by decide)),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1890,(zp true [21,31,38] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨Z2661,(R (zp false [53,63] [40] 1 0 (by decide)) u64 64),Z2661,Z2661⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 55 3 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1165,(zp true [11,14,35] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨Z2064,(R (R (zp true [28,47,55] [] 0 0 (by decide)) u93 93) u112 112),Z2064,Z2064⟩,⟨Z2807,(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),Z2807,Z2807⟩⟩,⟨⟨(R u90 Z488 90),(R (zp true [11,47] [16] 0 0 (by decide)) u112 112),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1385 u28 28),(R (zp true [11,28,61] [] 0 0 (by decide)) u93 93),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2242,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u112 112) u124 124),Z2242,Z2242⟩,⟨(R Z2993 u124 124),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R (zp true [28,35] [32] 0 1 (by decide)) u93 93),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨Z1618,(zp true [14,31,38] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨bk113.1.1.1.2.1,(zp false [17,24] [46] 0 1 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zu 62 1 [60,58,30] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 35 2 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R Z1090 u93 93),(zp true [7,14,55] [] 0 0 (by decide)),(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨Z1962,(R (zp true [22,28,31] [] 0 0 (by decide)) u93 93),Z1962,Z1962⟩,⟨bk113.2.2.1.2.1,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z328,(zb 61 2 (by decide)),Z328,Z328⟩,⟨(R Z1199 u88 88),(zp true [11,19,38] [] 0 0 (by decide)),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2091,(R (zp true [31,37,59] [] 0 0 (by decide)) u124 124),Z2091,Z2091⟩,⟨Z2833,(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),Z2833,Z2833⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [14,31] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1467,(zp true [11,37,41] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk45.2.1.1.1.1,(zp false [3,39] [46] 0 1 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨(R (R Z3077 u28 28) u64 64),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R Z905 u26 26),(R (zp true [31,47] [16] 0 0 (by decide)) u112 112),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [14,61,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.2.1.1,(R (zp false [18,63] [46] 0 1 (by decide)) u64 64),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(R (R (zl 63 1 [62,59,55,47,31] (by decide)) u112 112) u124 124)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 42 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u24 Z1107 24),(R (zp true [7,28,31] [] 0 0 (by decide)) u93 93),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1996,(R (zp true [26,28,31] [] 0 0 (by decide)) u93 93),Z1996,Z1996⟩,⟨Z2757,(R (zp false [3,33,63] [] 0 0 (by decide)) u64 64),Z2757,Z2757⟩⟩,⟨⟨Z351,(zp true [7,31] [16] 1 0 (by decide)),Z351,Z351⟩,⟨(R u24 Z1218 24),(zp true [11,21,55] [] 0 0 (by decide)),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2201,(R (zp true [31,47,62] [] 0 0 (by decide)) u112 112),Z2201,Z2201⟩,⟨(R Z2861 u64 64),(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [19,47] [32] 0 1 (by decide)) u112 112),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R Z1541 u26 26),(R (zp true [11,47,61] [] 0 0 (by decide)) u112 112),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨bk109.1.2.1.2.1,(R (zp false [5,30] [46] 0 1 (by decide)) u70 70),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3176,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3176,Z3176⟩⟩,⟨⟨Z958,(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),Z958,Z958⟩,⟨Z1781,(zp true [19,31,35] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk113.2.1.1.1.1,(R (zp false [29,30] [40] 1 0 (by decide)) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 13 1 (by decide))⟩⟩,⟨⟨⟨Z180,(zb 48 0 (by decide)),Z180,Z180⟩,⟨(R u24 Z1149 24),(zp true [7,37,38] [] 0 0 (by decide)),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2048,(R (zp true [26,47,55] [] 0 0 (by decide)) u112 112),Z2048,Z2048⟩,⟨Z2778,(R (zp false [5,9,53] [] 0 0 (by decide)) u70 70),Z2778,Z2778⟩⟩,⟨⟨(R u24 Z372 24),(zp true [11,22] [16] 1 0 (by decide)),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u90 Z1284 90),(zp true [11,26,37] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u43 Z2225 43),(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk49.2.2.2.1.1,(zp false [17,18,39] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R Z773 u80 80),(zp true [22,37] [32] 0 1 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1587,(zp true [14,22,31] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk109.2.1.2.1.2,(zp false [6,51] [46] 0 1 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨(R Z3208 u94 94),(zp false [39,51,54] [] 0 0 (by decide)),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z992,(R (zp true [47,55] [16] 1 0 (by decide)) u112 112),Z992,Z992⟩,⟨Z1856,(R (zp true [19,47,61] [] 0 0 (by decide)) u112 112),Z1856,Z1856⟩,⟨bk113.2.1.1.1.2.1,(R (R (zp false [29,63] [46] 0 1 (by decide)) u64 64) u94 94),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 20 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 23 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u24 Z1001 24),(R (zp true [47,62] [16] 1 0 (by decide)) u112 112),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1875,(R (zp true [21,22,28] [] 0 0 (by decide)) u93 93),Z1875,Z1875⟩,⟨Z2637,(zp false [30,54] [46] 0 1 (by decide)),Z2637,Z2637⟩⟩,⟨⟨Z187,(zb 51 2 (by decide)),Z187,Z187⟩,⟨(R u24 Z1154 24),(R (zp true [7,47,55] [] 0 0 (by decide)) u112 112),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2053,(R (zp true [28,31,35] [] 0 0 (by decide)) u93 93),Z2053,Z2053⟩,⟨Z2783,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),Z2783,Z2783⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (zp true [11,28] [32] 0 0 (by decide)) u93 93),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u92 (R u90 Z1337 90) 92),(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp true [38,47,59] [] 0 0 (by decide)) u112 112) u124 124),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z2957,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),Z2957,Z2957⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R (zp true [22,59] [32] 0 1 (by decide)) u124 124),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1592,(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),Z1592,Z1592⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [9,20] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨(R Z3232 u64 64),(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 28 4 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1044,(zp true [7,11,38] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨bk109.1.1.2.1.1,(zp true [21,31,61] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R Z2675 u124 124),(R (zp false [3,5,18] [] 0 0 (by decide)) u70 70),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u14 Z262 14),(zb 59 0 (by decide)),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1188,(zp true [11,14,55] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z2069,(zp true [31,35,37] [] 0 0 (by decide)),Z2069,Z2069⟩,⟨Z2818,(R (R (zp false [5,20,63] [] 0 0 (by decide)) u64 64) u70 70),Z2818,Z2818⟩⟩,⟨⟨(R u90 Z501 90),(zp true [11,55] [32] 0 1 (by decide)),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u92 (R u90 Z1440 90) 92),(zp true [11,31,41] [] 0 0 (by decide)),(R u92 (R u90 Z1440 90) 92),(R u92 (R u90 Z1440 90) 92)⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [3,5] [40] 1 0 (by decide)) u70 70),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨bk107.2.2.2.1.1,(zp false [18,30,54] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [28,59] [32] 0 1 (by decide)) u93 93) u124 124),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1623,(zp true [14,31,61] [] 0 0 (by decide)),Z1623,Z1623⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,53] [46] 0 1 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 37 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u24 Z1096 24),(R (zp true [7,19,47] [] 0 0 (by decide)) u112 112),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1975,(zp true [22,31,55] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨bk113.2.1.2.2.2.2,(zp false [3,18,51] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z333,(zb 62 1 (by decide)),Z333,Z333⟩,⟨(R u24 Z1206 24),(zp true [11,19,61] [] 0 0 (by decide)),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2102,(zp true [31,38,55] [] 0 0 (by decide)),Z2102,Z2102⟩,⟨Z2838,(R (R (zp false [5,53,63] [] 0 0 (by decide)) u64 64) u70 70),Z2838,Z2838⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [14,55] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1489,(R (zp true [11,38,47] [] 0 0 (by decide)) u112 112),Z1489,Z1489⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [5,9] [46] 0 1 (by decide)) u70 70),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨bk45.2.2.2.2.2.1,(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩,⟨⟨Z922,(zp true [31,55] [32] 0 1 (by decide)),Z922,Z922⟩,⟨Z1754,(zp true [19,22,31] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk49.1.2.2.1.2.1,(zp false [20,30] [46] 0 1 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 44 1 (by decide)),Z161,Z161⟩,⟨Z1112,(zp true [7,31,38] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z2017,(zp true [26,31,37] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨Z2764,(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),Z2764,Z2764⟩⟩,⟨⟨(R u24 Z356 24),(R (zp true [7,47] [16] 1 0 (by decide)) u112 112),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1223 24),(R (zp true [11,22,28] [] 0 0 (by decide)) u93 93),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2206,(R (zp true [31,59,62] [] 0 0 (by decide)) u124 124),Z2206,Z2206⟩,⟨Z2872,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),Z2872,Z2872⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(zp true [21,31] [16] 1 0 (by decide)),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1576,(R (zp true [11,59,61] [] 0 0 (by decide)) u124 124),Z1576,Z1576⟩,⟨bk45.2.2.1.1.1,(R (zp false [5,54] [40] 1 0 (by decide)) u70 70),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨(R Z3184 u64 64),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z969,(zp true [37,41] [32] 0 1 (by decide)),Z969,Z969⟩,⟨bk43.1.1.2.2.1.1,(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk49.2.1.2.1.1,(R (zp false [29,33] [46] 0 1 (by decide)) u94 94),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,(zb 17 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 23 5 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u92 Z1017 92),(zp true [55,62] [32] 0 1 (by decide)),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1883,(R (zp true [21,26,47] [] 0 0 (by decide)) u112 112),Z1883,Z1883⟩,⟨Z2646,(zp false [33,53] [40] 1 0 (by decide)),Z2646,Z2646⟩⟩,⟨⟨Z191,(zb 53 0 (by decide)),Z191,Z191⟩,⟨(R u24 Z1158 24),(zp true [7,55,61] [] 0 0 (by decide)),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2057,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u93 93) u112 112),Z2057,Z2057⟩,⟨Z2787,(R (zp false [5,18,30] [] 0 0 (by decide)) u70 70),Z2787,Z2787⟩⟩,⟨⟨Z406,(zp true [11,31] [32] 0 0 (by decide)),Z406,Z406⟩,⟨(R u90 Z1353 90),(R (zp true [11,28,35] [] 0 0 (by decide)) u93 93),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨bk107.2.1.1.1.2.2,(R (R (zp true [41,47,59] [] 0 0 (by decide)) u112 112) u124 124),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z2978,(R (R (zp false [17,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u16 Z783 16),(zp true [26,37] [32] 0 1 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1605,(zp true [14,26,62] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨(R Z2456 u64 64),(zp false [9,51] [46] 0 1 (by decide)),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(m.conC 5 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1057,(R (zp true [7,11,59] [] 0 0 (by decide)) u124 124),Z1057,Z1057⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [21,47,55] [] 0 0 (by decide)) u112 112),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R Z2679 u124 124),(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z310,(zb 59 3 (by decide)),Z310,Z310⟩,⟨Z1192,(zp true [11,19,21] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨Z2078,(zp true [31,35,55] [] 0 0 (by decide)),Z2078,Z2078⟩,⟨Z2822,(R (R (zp false [5,29,51] [] 0 0 (by decide)) u70 70) u94 94),Z2822,Z2822⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(zp true [11,61] [32] 0 1 (by decide)),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨(R u92 Z1445 92),(zp true [11,31,61] [] 0 0 (by decide)),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,17] [46] 0 1 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨bk107.2.2.1.2.2.1,(zp false [18,53,54] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [31,35] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u24 (R u16 Z1633 16) 24),(zp true [14,37,62] [] 0 0 (by decide)),(R u24 (R u16 Z1633 16) 24),(R u24 (R u16 Z1633 16) 24)⟩,⟨bk113.1.2.1.1.1,(zp false [18,20] [40] 1 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zu 63 1 [62,61,31] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 38 3 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1100,(zp true [7,21,31] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1986,(R (zp true [22,37,47] [] 0 0 (by decide)) u112 112),Z1986,Z1986⟩,⟨Z2737,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),Z2737,Z2737⟩⟩,⟨⟨Z340,(zb 62 5 (by decide)),Z340,Z340⟩,⟨(R u24 Z1210 24),(R (zp true [11,21,28] [] 0 0 (by decide)) u93 93),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [31,41,55] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u24 Z2844 24),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u92 Z599 92),(zp true [14,62] [32] 0 1 (by decide)),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1523,(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),Z1523,Z1523⟩,⟨bk109.1.2.2.1.2,(R (zp false [5,18] [46] 0 1 (by decide)) u70 70),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨bk109.2.2.2.1.2.2,(zp false [24,53,54] [] 0 0 (by decide)),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩,⟨⟨(R u90 Z927 90),(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1770,(R (zp true [19,26,28] [] 0 0 (by decide)) u93 93),Z1770,Z1770⟩,⟨bk113.1.2.2.1.1,(zp false [20,53] [40] 1 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨Z167,(m.conC 4 (by decide)),Z167,Z167⟩,⟨(R (R (R Z1142 u70 70) u88 88) u94 94),(R (zp true [7,31,59] [] 0 0 (by decide)) u124 124),(R (R (R Z1142 u70 70) u88 88) u94 94),(R (R (R Z1142 u70 70) u88 88) u94 94)⟩,⟨Z2022,(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),Z2022,Z2022⟩,⟨Z2771,(R (zp false [5,6,54] [] 0 0 (by decide)) u70 70),Z2771,Z2771⟩⟩,⟨⟨(R u24 Z363 24),(R (zp true [7,59] [32] 0 1 (by decide)) u124 124),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u24 Z1227 24),(R (zp true [11,22,47] [] 0 0 (by decide)) u112 112),(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨bk43.1.2.2.2.1.1,(zp true [35,38,55] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2880,(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),Z2880,Z2880⟩⟩,⟨⟨(R u14 Z696 14),(R (zp true [21,59] [16] 1 0 (by decide)) u124 124),(R u14 Z696 14),(R u14 Z696 14)⟩,⟨Z1580,(zp true [14,19,31] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk45.2.1.2.2.2.1,(zp false [6,17] [46] 0 1 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3195,(R (R (zp false [29,54,63] [] 0 0 (by decide)) u64 64) u94 94),Z3195,Z3195⟩⟩,⟨⟨Z983,(zp true [37,62] [32] 0 1 (by decide)),Z983,Z983⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [19,37,47] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 24 5 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u92 Z1024 92),(zp true [7,11,19] [] 0 0 (by decide)),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1887,(R (zp true [21,28,62] [] 0 0 (by decide)) u93 93),Z1887,Z1887⟩,⟨Z2653,(R (zp false [51,63] [46] 0 1 (by decide)) u64 64),Z2653,Z2653⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 54 0 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1162,(zp true [11,14,26] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨Z2061,(R (zp true [28,31,62] [] 0 0 (by decide)) u93 93),Z2061,Z2061⟩,⟨Z2801,(R (R (zp false [5,18,63] [] 0 0 (by decide)) u64 64) u70 70),Z2801,Z2801⟩⟩,⟨⟨(R u14 Z466 14),(zp true [11,38] [32] 0 1 (by decide)),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R Z1381 u28 28),(R (R (zp true [11,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp true [47,55,59] [] 0 0 (by decide)) u112 112) u124 124),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u90 Z2990 90),(R (zp false [18,20,63] [] 0 0 (by decide)) u64 64),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R (zp true [26,59] [32] 0 1 (by decide)) u124 124),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1615,(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),Z1615,Z1615⟩,⟨bk49.1.1.2.1.2.1,(zp false [9,57] [46] 0 1 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zu 62 1 [63,58,54] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 33 2 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1071,(R (zp true [7,14,28] [] 0 0 (by decide)) u93 93),Z1071,Z1071⟩,⟨Z1946,(zp true [22,26,31] [] 0 0 (by decide)),Z1946,Z1946⟩,⟨bk49.2.2.1.2.1,(zp false [3,9,39] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z323,(zb 61 0 (by decide)),Z323,Z323⟩,⟨(R Z1196 u88 88),(zp true [11,19,31] [] 0 0 (by decide)),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2085,(zp true [31,37,38] [] 0 0 (by decide)),Z2085,Z2085⟩,⟨Z2830,(R (R (R (zp false [5,29,63] [] 0 0 (by decide)) u64 64) u70 70) u94 94),Z2830,Z2830⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(zp true [14,31] [16] 0 0 (by decide)),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R u92 (R u90 Z1453 90) 92),(R (zp true [11,35,47] [] 0 0 (by decide)) u112 112),(R u92 (R u90 Z1453 90) 92),(R u92 (R u90 Z1453 90) 92)⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [3,29] [40] 0 0 (by decide)) u94 94),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R (R Z3074 u28 28) u64 64),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z883,(zp true [31,38] [32] 0 1 (by decide)),Z883,Z883⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [14,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u113 Z2521 113),(zp false [18,30] [46] 0 1 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R (zl 63 1 [62,61,59,55,31] (by decide)) u124 124)⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 41 2 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1104,(zp true [7,22,62] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨(R Z1993 u70 70),(R (R (zp true [22,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2749,(R (R (zp false [3,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2749,Z2749⟩⟩,⟨⟨Z346,(zp true [7,22] [32] 0 1 (by decide)),Z346,Z346⟩,⟨(R u24 Z1214 24),(zp true [11,21,38] [] 0 0 (by decide)),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2176,(R (zp true [31,47,55] [] 0 0 (by decide)) u112 112),Z2176,Z2176⟩,⟨(R u24 Z2853 24),(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z618,(R (zp true [19,47] [16] 0 0 (by decide)) u112 112),Z618,Z618⟩,⟨(R u14 Z1533 14),(zp true [11,41,62] [] 0 0 (by decide)),(R u14 Z1533 14),(R u14 Z1533 14)⟩,⟨bk109.1.2.1.2.2.2,(R (R (zp false [5,29] [40] 1 0 (by decide)) u70 70) u94 94),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z944,(zp true [31,62] [32] 0 1 (by decide)),Z944,Z944⟩,⟨Z1778,(R (zp true [19,28,31] [] 0 0 (by decide)) u93 93),Z1778,Z1778⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨Z176,(zb 47 3 (by decide)),Z176,Z176⟩,⟨(R (R Z1146 u70 70) u94 94),(zp true [7,35,38] [] 0 0 (by decide)),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2044,(R (zp true [26,37,47] [] 0 0 (by decide)) u112 112),Z2044,Z2044⟩,⟨Z2775,(R (zp false [5,9,20] [] 0 0 (by decide)) u70 70),Z2775,Z2775⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),(zp true [11,19] [32] 0 1 (by decide)),(R u24 (R u16 Z367 16) 24),(R u24 (R u16 Z367 16) 24)⟩,⟨(R Z1275 u26 26),(zp true [11,22,62] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨bk43.1.2.1.2.2.2,(zp true [35,61,62] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R Z2890 u88 88),(R (zp false [9,51,63] [] 0 0 (by decide)) u64 64),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z764,(R (zp true [22,28] [32] 0 1 (by decide)) u93 93),Z764,Z764⟩,⟨Z1584,(R (zp true [14,21,47] [] 0 0 (by decide)) u112 112),Z1584,Z1584⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (zp false [6,29] [40] 0 0 (by decide)) u94 94),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3205,(R (zp false [33,39,63] [] 0 0 (by decide)) u64 64),Z3205,Z3205⟩⟩,⟨⟨Z988,(zp true [41,55] [32] 0 1 (by decide)),Z988,Z988⟩,⟨Z1849,(zp true [19,41,55] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨bk113.2.1.1.2.1,(R (R (zp false [29,63] [40] 0 0 (by decide)) u64 64) u94 94),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 18 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 26 4 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1031,(R (zp true [7,11,28] [] 0 0 (by decide)) u93 93),Z1031,Z1031⟩,⟨bk45.1.1.2.2.1,(zp true [21,31,41] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2664,(R (zp false [53,63] [46] 0 1 (by decide)) u64 64),Z2664,Z2664⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(m.conC 9 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1167,(zp true [11,14,37] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z2065,(R (R (R (zp true [28,47,59] [] 0 0 (by decide)) u93 93) u112 112) u124 124),Z2065,Z2065⟩,⟨Z2810,(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),Z2810,Z2810⟩⟩,⟨⟨Z489,(R (zp true [11,47] [16] 1 0 (by decide)) u112 112),Z489,Z489⟩,⟨(R u92 Z1388 92),(R (zp true [11,28,62] [] 0 0 (by decide)) u93 93),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk43.2.1.2.1.2.2,(R (R (zp true [47,59,62] [] 0 0 (by decide)) u112 112) u124 124),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z2999,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R (zp true [28,41] [32] 0 1 (by decide)) u93 93),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R Z1619 u93 93),(zp true [14,31,41] [] 0 0 (by decide)),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zu 62 1 [60,54,30] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 35 3 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1091,(R (zp true [7,14,59] [] 0 0 (by decide)) u124 124),Z1091,Z1091⟩,⟨Z1965,(R (R (zp true [22,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1965,Z1965⟩,⟨bk113.2.2.1.1.2.2,(zp false [3,17,39] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z329,(zb 61 4 (by decide)),Z329,Z329⟩,⟨(R u24 Z1202 24),(zp true [11,19,41] [] 0 0 (by decide)),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2094,(zp true [31,37,61] [] 0 0 (by decide)),Z2094,Z2094⟩,⟨Z2834,(R (R (zp false [5,39,63] [] 0 0 (by decide)) u64 64) u70 70),Z2834,Z2834⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [14,35] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1468,(R (zp true [11,37,47] [] 0 0 (by decide)) u112 112),Z1468,Z1468⟩,⟨bk45.1.2.2.1.1,(zp false [3,51] [46] 0 1 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R (zp false [20,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z906,(R (zp true [31,47] [16] 1 0 (by decide)) u112 112),Z906,Z906⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [19,21,31] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [20,29] [40] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(R (R (zl 63 1 [61,59,55,47,31] (by decide)) u112 112) u124 124)⟩⟩,⟨⟨⟨Z139,(zb 42 1 (by decide)),Z139,Z139⟩,⟨(R u24 Z1108 24),(R (R (zp true [7,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1999,(R (R (zp true [26,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1999,Z1999⟩,⟨Z2758,(zp false [3,39,51] [] 0 0 (by decide)),Z2758,Z2758⟩⟩,⟨⟨Z352,(zp true [7,31] [32] 0 0 (by decide)),Z352,Z352⟩,⟨(R u24 Z1219 24),(R (zp true [11,21,59] [] 0 0 (by decide)) u124 124),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2202,(R (zp true [31,55,59] [] 0 0 (by decide)) u124 124),Z2202,Z2202⟩,⟨Z2867,(R (R (zp false [6,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2867,Z2867⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [19,55] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1572,(R (zp true [11,47,62] [] 0 0 (by decide)) u112 112),Z1572,Z1572⟩,⟨bk109.1.2.1.1.2,(R (zp false [5,33] [40] 1 0 (by decide)) u70 70),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R Z3179 u64 64),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z959,(zp true [35,55] [32] 0 1 (by decide)),Z959,Z959⟩,⟨Z1782,(zp true [19,31,37] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [29,30] [46] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 13 5 (by decide))⟩⟩,⟨⟨⟨Z182,(zb 48 2 (by decide)),Z182,Z182⟩,⟨(R u24 Z1150 24),(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z2049,(R (R (zp true [26,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z2049,Z2049⟩,⟨Z2779,(R (R (zp false [5,9,63] [] 0 0 (by decide)) u64 64) u70 70),Z2779,Z2779⟩⟩,⟨⟨(R u24 (R u16 Z373 16) 24),(zp true [11,22] [32] 0 1 (by decide)),(R u24 (R u16 Z373 16) 24),(R u24 (R u16 Z373 16) 24)⟩,⟨(R u90 Z1290 90),(zp true [11,26,38] [] 0 0 (by decide)),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨bk107.1.2.2.2.2.1,(R (R (zp true [37,47,59] [] 0 0 (by decide)) u112 112) u124 124),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z2942,(zp false [17,18,51] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R Z774 u80 80),(zp true [22,41] [32] 0 1 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1588,(zp true [14,22,41] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨(R (R Z2381 u78 78) u112 112),(zp false [6,54] [46] 0 1 (by decide)),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨(R Z3209 u94 94),(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z993,(R (zp true [47,55] [32] 0 1 (by decide)) u112 112),Z993,Z993⟩,⟨Z1858,(R (zp true [19,47,62] [] 0 0 (by decide)) u112 112),Z1858,Z1858⟩,⟨Z2626,(zp false [30,33] [46] 0 1 (by decide)),Z2626,Z2626⟩,(zb 20 2 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
