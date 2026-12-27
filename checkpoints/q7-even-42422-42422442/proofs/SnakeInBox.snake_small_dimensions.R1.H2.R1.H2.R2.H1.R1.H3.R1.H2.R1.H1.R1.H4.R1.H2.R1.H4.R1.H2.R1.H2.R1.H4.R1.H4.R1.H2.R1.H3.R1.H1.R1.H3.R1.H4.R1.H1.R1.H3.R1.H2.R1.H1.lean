import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s23418 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391835) (lf 90117) (lf 90117)) (node (lf 127554691580068) (lf 139651667968076) (lf 127554691580068) (lf 127554691580068)) (node (lf 8781650092016033906830) (lf 87970057420808) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 139104396091621)) (node (node (lf 1138699) (lf 12214362166) (lf 1138699) (lf 1138699)) (node (lf 16308920467) (lf 1080962878159061044) (lf 16308920467) (lf 16308920467)) (node (lf 974937) (lf 936826793187737614) (lf 974937) (lf 974937)) (lf 16443662515)) (node (node (lf 88520417992841) (lf 1008913531800387648) (lf 88520417992841) (lf 88520417992841)) (node (lf 12953575607) (lf 9298086866831360507980) (lf 12953575607) (lf 12953575607)) (node (lf 15101305045) (lf 114359947362360) (lf 15101305045) (lf 15101305045)) (lf 2072701)) (node (node (lf 1008911880453079184) (lf 100066161770526) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 99135164195684672269221896) (lf 122609506451536) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241477) (lf 1098976173398360114) (lf 15638241477) (lf 15638241477)) (lf 3408159))) (node (node (node (lf 1204363) (lf 3309929) (lf 1204363) (lf 1204363)) (node (lf 1400971) (lf 7084306415907579953182) (lf 1400971) (lf 1400971)) (node (lf 53331750395921) (lf 8560036922513145774088) (lf 53331750395921) (lf 53331750395921)) (lf 69826572574827)) (node (node (lf 5167521805) (lf 17047249022) (lf 5167521805) (lf 5167521805)) (node (lf 64324987297813) (lf 8264961099116549947444) (lf 64324987297813) (lf 64324987297813)) (node (lf 2023647) (lf 1153011674492731412) (lf 2023647) (lf 2023647)) (lf 16980549845)) (node (node (lf 12013723795) (lf 1080980471888609364) (lf 12013723795) (lf 12013723795)) (node (lf 17114325151) (lf 1004392885984198664) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517712) (lf 1071971071261786192) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 115457101795695841518534718)) (node (node (lf 125905692598437) (lf 138549740404776) (lf 125905692598437) (lf 125905692598437)) (node (lf 8560262142083443769480) (lf 1044957720237375526) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257831) (lf 1153049061915164752) (lf 15638257831) (lf 15638257831)) (lf 3260715))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 16040419471) (lf 9298113863140357341214) (lf 16040419471) (lf 16040419471)) (node (lf 132506252353741) (lf 8781587002582412951560) (lf 132506252353741) (lf 132506252353741)) (lf 17114718415)) (node (node (lf 43432789811215) (lf 954870334661230632) (lf 43432789811215) (lf 43432789811215)) (node (lf 93696104730988573316399126) (lf 8855446060660679245876) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 761931) (lf 936838893184614436) (lf 761931) (lf 761931)) (lf 2023655)) (node (node (lf 10671546515) (lf 123154966773776) (lf 10671546515) (lf 10671546515)) (node (lf 1613893) (lf 122604942196748) (lf 1613893) (lf 1613893)) (node (lf 876647) (lf 140748494602276) (lf 876647) (lf 876647)) (lf 17249050865)) (node (node (lf 127005875314855) (lf 112162266251316) (lf 127005875314855) (lf 127005875314855)) (node (lf 59928551661581) (lf 127558314950704) (lf 59928551661581) (lf 59928551661581)) (lf 15638241481) (lf 3195197))) (node (node (node (lf 11208351879) (lf 112163272884259) (lf 11208351879) (lf 11208351879)) (node (lf 1369155863667154984) (lf 9297978760649094119464) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1990867) (lf 1153025967607234572) (lf 1990867) (lf 1990867)) (lf 132507192107241)) (node (node (lf 1187857) (lf 1080971125033140276) (lf 1187857) (lf 1187857)) (node (lf 137451705614506) (lf 8265060184905422045248) (lf 137451705614506) (lf 137451705614506)) (node (lf 1728715) (lf 1071950180540858410) (lf 1728715) (lf 1728715)) (lf 135256306680024)) (node (node (lf 10551960965571011592206) (lf 9371756716550672252944) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412670170696942895236) (lf 1071979316391034894) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990851) (lf 140748897321002) (lf 1990851) (lf 1990851)) (lf 3350935)) (node (node (lf 57727112241161) (lf 109964048269376) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707800064226900869260) (lf 1071979320820219984) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16040943819) (lf 3375437)))) (node (node (node (node (lf 155655) (lf 3440993) (lf 155655) (lf 155655)) (node (lf 127554691563656) (lf 138552290541646) (lf 127554691563656) (lf 127554691563656)) (node (lf 62127843434573) (lf 1062937482117349384) (lf 62127843434573) (lf 62127843434573)) (lf 132507057627309)) (node (node (lf 2885804043) (lf 13423108168) (lf 2885804043) (lf 2885804043)) (node (lf 64325255864371) (lf 954863188104085558) (lf 64325255864371) (lf 64325255864371)) (node (lf 778263) (lf 8781587005880947834894) (lf 778263) (lf 778263)) (lf 68727329300565)) (node (node (lf 114908697043081) (lf 1144021520621748288) (lf 114908697043081) (lf 114908697043081)) (node (lf 12953575607) (lf 8265096221399022469198) (lf 12953575607) (lf 12953575607)) (node (lf 16980353237) (lf 134151156957240) (lf 16980353237) (lf 16980353237)) (lf 141304224719085)) (node (node (lf 352291) (lf 123155906297886) (lf 352291) (lf 352291)) (node (lf 114912455614601) (lf 17181696160) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676901) (lf 1044949469739221048) (lf 15906676901) (lf 15906676901)) (lf 3178789))) (node (node (node (lf 1597587) (lf 3244397) (lf 1597587) (lf 1597587)) (node (lf 130303739125901) (lf 864785697058848798) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843385361) (lf 936823494652854280) (lf 62127843385361) (lf 62127843385361)) (lf 69826438291535)) (node (node (lf 112711552835723) (lf 878307491057238046) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702322458773) (lf 7822284277342989189172) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023575) (lf 936830091722686484) (lf 2023575) (lf 2023575)) (lf 16443416757)) (node (node (lf 5704425477) (lf 1135030264486920288) (lf 5704425477) (lf 5704425477)) (node (lf 35738356228145) (lf 1004407179635572744) (lf 35738356228145) (lf 35738356228145)) (node (lf 123709890961569) (lf 1071984265401319528) (lf 123709890961569) (lf 123709890961569)) (lf 9445881521099734106334)) (node (node (lf 125906229502117) (lf 12886310976) (lf 125906229502117) (lf 125906229502117)) (node (lf 7181295691) (lf 122606955462698) (lf 7181295691) (lf 7181295691)) (node (lf 15503777959) (lf 1153052360450097232) (lf 15503777959) (lf 15503777959)) (lf 3244337))) (node (node (node (lf 13221601413) (lf 3375485) (lf 13221601413) (lf 13221601413)) (node (lf 16040583311) (lf 918828893258481704) (lf 16040583311) (lf 16040583311)) (node (lf 123709085524113) (lf 1153055654153191432) (lf 123709085524113) (lf 123709085524113)) (lf 62129856946257)) (node (node (lf 87420906365067) (lf 109964250415176) (lf 87420906365067) (lf 87420906365067)) (node (lf 1107989974220161190) (lf 9372026952319524274228) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 679963) (lf 140748495519780) (lf 679963) (lf 679963)) (lf 17114783975)) (node (node (lf 12282159239) (lf 7527028265980833103888) (lf 12282159239) (lf 12282159239)) (node (lf 97926681115941660810297348) (lf 1044957718492545036) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 1044925280483213348) (lf 1892581) (lf 1892581)) (lf 141304224686273)) (node (node (lf 127005875298439) (lf 131953475846196) (lf 127005875298439) (lf 127005875298439)) (node (lf 100344827939109294114947084) (lf 17181597744) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132506789159081) (lf 3211583))) (node (node (node (lf 40134926016521) (lf 810727101253836816) (lf 40134926016521) (lf 40134926016521)) (node (lf 11216124835161333628944) (lf 9371810772940340330536) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 102762974726248130400632900) (lf 8781587004781436207116) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 132507192074449)) (node (node (lf 26939175854089) (lf 878307492667850806) (lf 26939175854089) (lf 26939175854089)) (node (lf 1126004372394033306) (lf 8855365002464456196160) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1663131) (lf 104464342564912) (lf 1663131) (lf 1663131)) (lf 8523849851)) (node (node (lf 88521357582479) (lf 8855337954478412857360) (lf 88521357582479) (lf 88521357582479)) (node (lf 5302181895) (lf 122605479002132) (lf 5302181895) (lf 5302181895)) (node (lf 7315726437) (lf 127550328602672) (lf 7315726437) (lf 7315726437)) (lf 3178765)) (node (node (lf 31338833158153) (lf 123158187999296) (lf 31338833158153) (lf 31338833158153)) (node (lf 61028197556295) (lf 1099005867393450088) (lf 61028197556295) (lf 61028197556295)) (lf 1941613) (lf 3359055)))) (node (node (node (node (lf 1138821) (lf 3539297) (lf 1138821) (lf 1138821)) (node (lf 1342130965958639626) (lf 138552693194836) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 44535523123217) (lf 6125057697579801018376) (lf 44535523123217) (lf 44535523123217)) (lf 139104127393965)) (node (node (lf 13624254603) (lf 14228676692) (lf 13624254603) (lf 13624254603)) (node (lf 3825639461) (lf 1144026467081896012) (lf 3825639461) (lf 3825639461)) (node (lf 103367511432038938879508502) (lf 801728704534691860) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 112434676543674628493180980)) (node (node (lf 936828446616682632) (lf 1144024269602144328) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 140200686117023) (lf 9371954912317672259668) (lf 140200686117023) (lf 140200686117023)) (node (lf 778319) (lf 1071961175657136190) (lf 778319) (lf 778319)) (lf 1153060609606910172)) (node (node (lf 1400995) (lf 11544100904) (lf 1400995) (lf 1400995)) (node (lf 128106595131529) (lf 1004407181514620964) (lf 128106595131529) (lf 128106595131529)) (node (lf 9003074085041038983332) (lf 8781587032269226901566) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3309861))) (node (node (node (lf 4630585349) (lf 3457393) (lf 4630585349) (lf 4630585349)) (node (lf 129753983303820) (lf 7822230222052832739358) (lf 129753983303820) (lf 129753983303820)) (node (lf 114912858316945) (lf 936823494652919816) (lf 114912858316945) (lf 114912858316945)) (lf 140203907735783)) (node (node (lf 774698310208405636) (lf 954870333990141982) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134152566636692) (lf 9298077846437966217268) (lf 134152566636692) (lf 134152566636692)) (node (lf 5973385289) (lf 8707800032884510294036) (lf 5973385289) (lf 5973385289)) (lf 134705544077493)) (node (node (lf 98966046916740) (lf 86871082516496) (lf 98966046916740) (lf 98966046916740)) (node (lf 12953567392) (lf 1062972116733624328) (lf 12953567392) (lf 12953567392)) (node (lf 9445746397716005191888) (lf 140753461575790) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 9408965512754617893054)) (node (node (lf 8412526040113556504708) (lf 14228488276) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758980235) (lf 1044957720505810986) (lf 13758980235) (lf 13758980235)) (lf 13282160193960349040680) (lf 3359031))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 130854635782286) (lf 8264952085320225423400) (lf 130854635782286) (lf 130854635782286)) (node (lf 8265082710607389065360) (lf 747685508469276684) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 62129856716849)) (node (node (lf 113810124972175) (lf 131954482970736) (lf 113810124972175) (lf 113810124972175)) (node (lf 35737953558569) (lf 7822284278442500816950) (lf 35737953558569) (lf 35737953558569)) (node (lf 104576584825608356753915930) (lf 1044926383753330726) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16577896681)) (node (node (lf 10671579275) (lf 9297915697060171284496) (lf 10671579275) (lf 10671579275)) (node (lf 112713432342661) (lf 122606285078542) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876131) (lf 91263223595046) (lf 1876131) (lf 1876131)) (lf 17248821441)) (node (node (lf 31338833174565) (lf 109963377180726) (lf 31338833174565) (lf 31338833174565)) (node (lf 130306155323589) (lf 122609505796152) (lf 130306155323589) (lf 130306155323589)) (lf 7449976939) (lf 3522881))) (node (node (node (lf 110510650499205) (lf 13087522846) (lf 110510650499205) (lf 110510650499205)) (node (lf 92487031301390908245950482) (lf 9298113868637915480104) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134705007206549) (lf 720657313769357326) (lf 134705007206549) (lf 134705007206549)) (lf 141303419314385)) (node (node (lf 44533509398541) (lf 1135014320695902262) (lf 44533509398541) (lf 44533509398541)) (node (lf 1024053) (lf 7600977402648716738632) (lf 1024053) (lf 1024053)) (node (lf 6510321741) (lf 129753110380592) (lf 6510321741) (lf 6510321741)) (lf 16980599027)) (node (node (lf 8191210140077751713934) (lf 8265069165716397735952) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15503843527) (lf 122606553661476) (lf 15503843527) (lf 15503843527)) (node (lf 7852630117) (lf 1062963868517138480) (lf 7852630117) (lf 7852630117)) (lf 3293455)) (node (node (lf 57728186064937) (lf 116561655005256) (lf 57728186064937) (lf 57728186064937)) (node (lf 100949364644900102929465358) (lf 7674476113383164837896) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 13429734148749317144652) (lf 3539279)))) (node (node (node (node (lf 1138823) (lf 3309923) (lf 1138823) (lf 1138823)) (node (lf 11611234443) (lf 139653010145376) (lf 11611234443) (lf 11611234443)) (node (lf 53331750395977) (lf 8560027915313891016712) (lf 53331750395977) (lf 53331750395977)) (lf 9298240007368015970476)) (node (node (lf 13624500363) (lf 16107724912) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864341) (lf 1135039059036438640) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777815) (lf 1098966279941685268) (lf 1777815) (lf 1777815)) (lf 16443662517)) (node (node (lf 3422724115) (lf 1135019269370642508) (lf 3422724115) (lf 3422724115)) (node (lf 1564831) (lf 1004379691844468744) (lf 1564831) (lf 1564831)) (node (lf 1827023) (lf 1071964474192019524) (lf 1827023) (lf 1827023)) (lf 14093884496544902529118)) (node (node (lf 10773348921001831055364) (lf 112161460944936) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8560262142083443769540) (lf 1004396186532397094) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449927719) (lf 1153035866970128452) (lf 7449927719) (lf 7449927719)) (lf 3227943))) (node (node (node (lf 4630683653) (lf 3195253) (lf 4630683653) (lf 4630683653)) (node (lf 11476983951) (lf 7527136360068471586846) (lf 11476983951) (lf 11476983951)) (node (lf 123709085573265) (lf 7674701293364533772296) (lf 123709085573265) (lf 123709085573265)) (lf 17114718443)) (node (node (lf 918828891648401540) (lf 1135014319085289502) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34638441930791) (lf 8265096207105371308084) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777877) (lf 765702107344224292) (lf 1777877) (lf 1777877)) (lf 8523800679)) (node (node (lf 116560313360516) (lf 105562780467216) (lf 116560313360516) (lf 116560313360516)) (node (lf 565315) (lf 1004384090159480844) (lf 565315) (lf 565315)) (node (lf 9445746397715736690848) (lf 1153012775078117412) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 17249067233)) (node (node (lf 10847144904496058220550) (lf 17047060606) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1679437) (lf 14965735472) (lf 1679437) (lf 1679437)) (lf 132506789404841) (lf 3211577))) (node (node (node (lf 9597689991) (lf 3506559) (lf 9597689991) (lf 9597689991)) (node (lf 62126769446953) (lf 7379517376979811090472) (lf 62126769446953) (lf 62126769446953)) (node (lf 8855446076609772716176) (lf 1044923083876270092) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 62129454063665)) (node (node (lf 10671480967) (lf 878307492533633076) (lf 10671480967) (lf 10671480967)) (node (lf 12819259563) (lf 9371900852629469298742) (lf 12819259563) (lf 12819259563)) (node (lf 1810587) (lf 93469226172458) (lf 1810587) (lf 1810587)) (lf 17248887001)) (node (node (lf 221197) (lf 1080958478233501712) (lf 221197) (lf 221197)) (node (lf 117111747289221) (lf 122605076414478) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892515) (lf 140748628885542) (lf 1892515) (lf 1892515)) (lf 3227907)) (node (node (lf 26940786663433) (lf 123157516910646) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886822541) (lf 1071979319612260414) (lf 130305886822541) (lf 130305886822541)) (lf 16846266603) (lf 3260741))) (node (node (node (lf 7379454313395251101828) (lf 12080144436) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12148170899) (lf 819754099771097140) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406036) (lf 1044923084010487822) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1153054011731804368)) (node (node (lf 10035389090457605734408) (lf 918841539252813888) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 69823350956087) (lf 8855392028460266979400) (lf 69823350956087) (lf 69823350956087)) (node (lf 761941) (lf 97867272749106) (lf 761941) (lf 761941)) (lf 17114816747)) (node (node (lf 123708011454609) (lf 9372080975723843518480) (lf 123708011454609) (lf 123708011454609)) (node (lf 1646665) (lf 14161281072) (lf 1646665) (lf 1646665)) (node (lf 7852564517) (lf 1071984262045827120) (lf 7852564517) (lf 7852564517)) (lf 3375389)) (node (node (lf 128104447402149) (lf 116561923440716) (lf 128104447402149) (lf 128104447402149)) (node (lf 8781650092566125297862) (lf 1153002877594271752) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507057873069) (lf 3473749))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 155653) (lf 155653)) (node (lf 1044928033423917192) (lf 116562057658446) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1712209) (lf 87970057486344) (lf 1712209) (lf 1712209)) (lf 132507057823917)) (node (node (lf 1006739467) (lf 13087719478) (lf 1006739467) (lf 1006739467)) (node (lf 8929043885775664726162) (lf 1144013272942362676) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 729111) (lf 140747018207246) (lf 729111) (lf 729111)) (lf 16846315699)) (node (node (lf 114908697059465) (lf 1080971125838446656) (lf 114908697059465) (lf 114908697059465)) (node (lf 1581247) (lf 8855446073854818779212) (lf 1581247) (lf 1581247)) (node (lf 15101305037) (lf 127554087092280) (lf 15101305037) (lf 15101305037)) (lf 8389615725)) (node (node (lf 123158188531856) (lf 105563719991326) (lf 123158188531856) (lf 123158188531856)) (node (lf 99135754527527676485861384) (lf 127558315409512) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241445) (lf 140749434191922) (lf 15638241445) (lf 15638241445)) (lf 3473695))) (node (node (node (lf 1335435) (lf 3342697) (lf 1335435) (lf 1335435)) (node (lf 1925291) (lf 7822176178857304195102) (lf 1925291) (lf 1925291)) (node (lf 62127843418129) (lf 1153012773199069192) (lf 62127843418129) (lf 62127843418129)) (lf 69826572574823)) (node (node (lf 9887797105876965343236) (lf 107213927727134) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 99517816152213) (lf 9297978767246163886132) (lf 99517816152213) (lf 99517816152213)) (node (lf 1826967) (lf 765693304271880212) (lf 1826967) (lf 1826967)) (lf 16980549813)) (node (node (lf 7748434236364146507923) (lf 1135023667417153620) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581121) (lf 1004396184519131144) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348696) (lf 1098992669026058320) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 141304358985975)) (node (node (lf 99517145063557) (lf 139649252048936) (lf 99517145063557) (lf 99517145063557)) (node (lf 8560262142083443753096) (lf 1062972118746890278) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911047) (lf 8781713142954398154832) (lf 16040911047) (lf 16040911047)) (lf 3309867))) (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (node (lf 12819161231) (lf 9371900839435329765406) (lf 12819161231) (lf 12819161231)) (node (lf 123709085556881) (lf 9002947931467330224136) (lf 123709085556881) (lf 123709085556881)) (lf 9372026984762366017742)) (node (node (lf 43432789794823) (lf 1135014319756378152) (lf 43432789794823) (lf 43432789794823)) (node (lf 100617327796375) (lf 9298167918430513791028) (lf 100617327796375) (lf 100617327796375)) (node (lf 1007709) (lf 1044925284241702948) (lf 1007709) (lf 1007709)) (lf 2023607)) (node (node (lf 12282159251) (lf 131951059927056) (lf 12282159251) (lf 12282159251)) (node (lf 46734412161093) (lf 1004407179904008204) (lf 46734412161093) (lf 46734412161093)) (node (lf 942183) (lf 801730897383931940) (lf 942183) (lf 942183)) (lf 17249050849)) (node (node (lf 12282290311) (lf 113261777895476) (lf 12282290311) (lf 12282290311)) (node (lf 100344827939109294114947140) (lf 129757338239024) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 15638241449) (lf 3244349))) (node (node (node (lf 11208417415) (lf 138551552344099) (lf 11208417415) (lf 11208417415)) (node (lf 1369155862660448272) (lf 7822284270745919422504) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1728659) (lf 7674728317161321299980) (lf 1728659) (lf 1728659)) (lf 141303419363565)) (node (node (lf 9346855575561) (lf 1135006073083625524) (lf 9346855575561) (lf 9346855575561)) (node (lf 137451705614490) (lf 9371864829330008408128) (lf 137451705614490) (lf 137451705614490)) (node (lf 2056403) (lf 140748898172970) (lf 2056403) (lf 2056403)) (lf 140753999036632)) (node (node (lf 10551960982613777399830) (lf 7527136352371890192400) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412670172895966150788) (lf 140752454795278) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990819) (lf 1153035865225297962) (lf 1990819) (lf 1990819)) (lf 3514795)) (node (node (lf 31339370061861) (lf 112163071557696) (lf 31339370061861) (lf 31339370061861)) (node (lf 8707854109071898132620) (lf 140752455336016) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16040943787) (lf 3391821)))) (node (node (node (node (lf 548871) (lf 3473761) (lf 548871) (lf 548871)) (node (lf 1400875) (lf 139651802185806) (lf 1400875) (lf 1400875)) (node (lf 44535523155985) (lf 1071944681372106760) (lf 44535523155985) (lf 44535523155985)) (lf 139104127590605)) (node (node (lf 9597722763) (lf 13423370312) (lf 9597722763) (lf 9597722763)) (node (lf 3557187621) (lf 1080963977670688822) (lf 3557187621) (lf 3557187621)) (node (lf 974919) (lf 1153035863346249742) (lf 974919) (lf 974919)) (lf 68727329169461)) (node (node (lf 114909770817677) (lf 918844288233209928) (lf 114909770817677) (lf 114909770817677)) (node (lf 106115691372703) (lf 8855446074954330406990) (lf 106115691372703) (lf 106115691372703)) (node (lf 16980353229) (lf 17181179960) (lf 16980353229) (lf 16980353229)) (lf 9445872513900345131228)) (node (node (lf 417827) (lf 131951999451166) (lf 417827) (lf 417827)) (node (lf 128106595147913) (lf 1004393987374891044) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547845) (lf 1062963868517138488) (lf 16443547845) (lf 16443547845)) (lf 3195173))) (node (node (node (lf 7158066364012550996100) (lf 3260781) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 954857689606422558) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192721) (lf 1044909887320358920) (lf 62128917192721) (lf 62128917192721)) (lf 140203907735787)) (node (node (lf 95117487743109) (lf 900827138461597726) (lf 95117487743109) (lf 95117487743109)) (node (lf 99517749035156) (lf 9298023803242437673012) (lf 99517749035156) (lf 99517749035156)) (node (lf 9076798002143725928598) (lf 1098959680723943444) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 139104664461525)) (node (node (lf 5704687637) (lf 1135039060579942512) (lf 5704687637) (lf 5704687637)) (node (lf 4362543153) (lf 950373879711924232) (lf 4362543153) (lf 4362543153)) (node (lf 141302345474257) (lf 140753058922600) (lf 141302345474257) (lf 141302345474257)) (lf 9445881521099733975230)) (node (node (lf 8412526040113757855906) (lf 13423181896) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5302214667) (lf 1004407181917274154) (lf 5302214667) (lf 5302214667)) (node (lf 9076870068535266164902) (lf 8781713156148537688168) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162419))) (node (node (node (lf 11074183301) (lf 3391869) (lf 11074183301) (lf 11074183301)) (node (lf 104465014505614) (lf 1080958479844114472) (lf 104465014505614) (lf 104465014505614)) (node (lf 132505178546321) (lf 720654015100207116) (lf 132505178546321) (lf 132505178546321)) (lf 62129856946225)) (node (node (lf 9731956875) (lf 112163273670732) (lf 9731956875) (lf 9731956875)) (node (lf 1107989974220161174) (lf 9372080995515052818484) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1007691) (lf 91270202916902) (lf 1007691) (lf 1007691)) (lf 17114783927)) (node (node (lf 819742003734659206) (lf 7600815242275805528080) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 97926681115943859833552900) (lf 1071979316256817164) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925349) (lf 1098968476816965668) (lf 1925349) (lf 1925349)) (lf 141304224555201)) (node (node (lf 8486322021408760414342) (lf 138550545711156) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100344827939109294114897932) (lf 17181696048) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 15638012073) (lf 3350935))) (node (node (node (lf 79791760605864921497911300) (lf 878300893047848976) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1466419) (lf 8265069178910537269288) (lf 1466419) (lf 1466419)) (node (lf 102762089264516544363790356) (lf 1153035863212032012) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 141303419347177)) (node (node (lf 44531361898505) (lf 900827140072210486) (lf 44531361898505) (lf 44531361898505)) (node (lf 532533) (lf 9298086860234290741312) (lf 532533) (lf 532533)) (node (lf 2056347) (lf 107762877497392) (lf 2056347) (lf 2056347)) (lf 8523833459)) (node (node (lf 8191210140627843104918) (lf 7600977371862391160848) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13893181639) (lf 1004410478975811604) (lf 13893181639) (lf 13893181639)) (node (lf 7852597349) (lf 129749620293680) (lf 7852597349) (lf 7852597349)) (lf 3244301)) (node (node (lf 57728185999397) (lf 131954281152576) (lf 57728185999397) (lf 57728185999397)) (node (lf 61028197556239) (lf 1099008066416705644) (lf 61028197556239) (lf 61028197556239)) (lf 68727060930661) (lf 3408207)))) (node (node (node (node (lf 1204357) (lf 3162467) (lf 1204357) (lf 1204357)) (node (lf 1342130965958639626) (lf 139652204838996) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 62128917192783) (lf 738665108900970504) (lf 62128917192783) (lf 62128917192783)) (lf 9298240007368016167116)) (node (node (lf 10403045515) (lf 15033720928) (lf 10403045515) (lf 10403045515)) (node (lf 3825639445) (lf 1008922876307046484) (lf 3825639445) (lf 3825639445)) (node (lf 1827033) (lf 87970862792724) (lf 1827033) (lf 1827033)) (lf 13724936101521842143284)) (node (node (lf 936836693155233932) (lf 927853686511222860) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1564855) (lf 9298239993616737894484) (lf 1564855) (lf 1564855)) (node (lf 1040479) (lf 140750240350270) (lf 1040479) (lf 1040479)) (lf 1139548161054703836)) (node (node (lf 1466531) (lf 98967321215016) (lf 1466531) (lf 1466531)) (node (lf 128107668971721) (lf 1004410480049553444) (lf 128107668971721) (lf 128107668971721)) (node (lf 1892455) (lf 1153049060707205182) (lf 1892455) (lf 1892455)) (lf 3326245))) (node (node (node (lf 2483134469) (lf 3482023) (lf 2483134469) (lf 2483134469)) (node (lf 1062944631225090188) (lf 8264952079822667284510) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085573321) (lf 1044909887320424456) (lf 123709085573321) (lf 123709085573321)) (lf 16175194343)) (node (node (lf 918813498284261508) (lf 1008895937332641822) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1499191) (lf 9371864822732938641460) (lf 1499191) (lf 1499191)) (node (lf 6510288969) (lf 1153035863748902932) (lf 6510288969) (lf 6510288969)) (lf 9298262528114529304756)) (node (node (lf 116558232961156) (lf 11543904272) (lf 116558232961156) (lf 116558232961156)) (node (lf 17181450430) (lf 1071979315988381704) (lf 17181450430) (lf 17181450430)) (node (lf 8302034753247350751392) (lf 747687701318516772) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 17249067261)) (node (node (lf 1368103) (lf 15033794656) (lf 1368103) (lf 1368103)) (node (lf 15772278987) (lf 1071979318270083114) (lf 15772278987) (lf 15772278987)) (lf 108807456308923179341512744) (lf 3424567))) (node (node (node (lf 1006706695) (lf 3408255) (lf 1006706695) (lf 1006706695)) (node (lf 130854635749518) (lf 8855247895680004816936) (lf 130854635749518) (lf 130854635749518)) (node (lf 8855378520966094717072) (lf 87970325856268) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 62129722695761)) (node (node (lf 13892722831) (lf 138551552737404) (lf 13892722831) (lf 13892722831)) (node (lf 35737953542185) (lf 9371810780636921724982) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827037) (lf 1062940782262845478) (lf 1827037) (lf 1827037)) (lf 17249001705)) (node (node (lf 1302683) (lf 810742500590780432) (lf 1302683) (lf 1302683)) (node (lf 125908377215173) (lf 1004393985898496014) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925351) (lf 1044926379994775590) (lf 1925351) (lf 1925351)) (lf 9482770506746634698944)) (node (node (lf 22542605918217) (lf 112162400469046) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724033677) (lf 127558314950712) (lf 114912724033677) (lf 114912724033677)) (lf 7315742763) (lf 3547567))) (node (node (node (lf 110512261177481) (lf 1409187) (lf 110512261177481) (lf 110512261177481)) (node (lf 11289920812058490978322) (lf 9298167911833444024360) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 134704470204565) (lf 87970460073998) (lf 134704470204565) (lf 134704470204565)) (lf 1153054011731837160)) (node (node (lf 44533509398537) (lf 1144021519950659638) (lf 44533509398537) (lf 44533509398537)) (node (lf 173731159212084) (lf 8265060189303468556360) (lf 173731159212084) (lf 173731159212084)) (node (lf 8389402717) (lf 130852622024752) (lf 8389402717) (lf 8389402717)) (lf 16980599019)) (node (node (lf 106113677910161) (lf 8855364976076177129488) (lf 106113677910161) (lf 106113677910161)) (node (lf 13893165191) (lf 116009618112550) (lf 13893165191) (lf 13893165191)) (node (lf 7315693637) (lf 1071971067906097200) (lf 7315693637) (lf 7315693637)) (lf 3375377)) (node (node (lf 57727649128457) (lf 131954818023496) (lf 57727649128457) (lf 57727649128457)) (node (lf 100949364644900102929432590) (lf 720654014831771656) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 13429788191944845590604) (lf 3375445)))) (node (node (node (node (lf 1204359) (lf 3178857) (lf 1204359) (lf 1204359)) (node (lf 15772000427) (lf 138554572243056) (lf 15772000427) (lf 15772000427)) (node (lf 62127843418185) (lf 1153011673687425032) (lf 62127843418185) (lf 62127843418185)) (lf 9298226494919463764140)) (node (node (lf 7453250302387237781643) (lf 16912769148) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3557072917) (lf 1144046258291196016) (lf 3557072917) (lf 3557072917)) (node (lf 2023635) (lf 140748226986004) (lf 2023635) (lf 2023635)) (lf 139104664576213)) (node (node (lf 10134659219) (lf 1144026468625399884) (lf 10134659219) (lf 10134659219)) (node (lf 2089151) (lf 1004380791356112904) (lf 2089151) (lf 2089151)) (node (lf 2089183) (lf 140750643003460) (lf 2089183) (lf 2089183)) (lf 14093884496544902398014)) (node (node (lf 10773348927598900822020) (lf 116559507521576) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7969930299079227113608) (lf 122606686961702) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040927463) (lf 1153052359644790852) (lf 16040927463) (lf 16040927463)) (lf 3162411))) (node (node (node (lf 4630814725) (lf 3228021) (lf 4630814725) (lf 4630814725)) (node (lf 16040419495) (lf 7822347315643144585246) (lf 16040419495) (lf 16040419495)) (node (lf 132505178595473) (lf 7674728314962298044424) (lf 132505178595473) (lf 132505178595473)) (lf 16040943823)) (node (node (lf 1171471) (lf 1144021518340046878) (lf 1171471) (lf 1171471)) (node (lf 34638307680295) (lf 8855392017465150701620) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101272265) (lf 90170691289124) (lf 15101272265) (lf 15101272265)) (lf 8523800631)) (node (node (lf 1237015) (lf 112159850332176) (lf 1237015) (lf 1237015)) (node (lf 1614019) (lf 122606285062156) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 1153014974101405732) (lf 843877) (lf 843877)) (lf 17249067201)) (node (node (lf 12282306727) (lf 100067638165556) (lf 12282306727) (lf 12282306727)) (node (lf 42336231399437) (lf 122608297689136) (lf 42336231399437) (lf 42336231399437)) (lf 15638257865) (lf 3227961))) (node (node (node (lf 10134560903) (lf 3539327) (lf 10134560903) (lf 10134560903)) (node (lf 62125695639569) (lf 7527091329569755938856) (lf 62125695639569) (lf 62125695639569)) (node (lf 696403) (lf 140748226920460) (lf 696403) (lf 696403)) (lf 13577312605488510992464)) (node (node (lf 13892706439) (lf 918841538447507508) (lf 13892706439) (lf 13892706439)) (node (lf 12013887643) (lf 9298167919530025418806) (lf 12013887643) (lf 12013887643)) (node (lf 1827019) (lf 93469226237994) (lf 1827019) (lf 1827019)) (lf 1153056760913527000)) (node (node (lf 172045) (lf 1144008873016803344) (lf 172045) (lf 172045)) (node (lf 8412670172896167502018) (lf 1004417075643023374) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990891) (lf 1153051258119880742) (lf 1990891) (lf 1990891)) (lf 3252619)) (node (node (lf 57727649128487) (lf 131953610063926) (lf 57727649128487) (lf 57727649128487)) (node (lf 130306960629901) (lf 1062972120760156228) (lf 130306960629901) (lf 130306960629901)) (lf 15906726091) (lf 3293509))) (node (node (node (lf 900812293645844612) (lf 13087703092) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16308936883) (lf 864790096044884020) (lf 16308936883) (lf 16308936883)) (node (lf 9002984002601856041108) (lf 1071944681774759950) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1153054011597586640)) (node (node (lf 79724190736521) (lf 927847087293972544) (lf 79724190736521) (lf 79724190736521)) (node (lf 69823350956063) (lf 8855446071655795523656) (lf 69823350956063) (lf 69823350956063)) (node (lf 8389369933) (lf 1098976176351641650) (lf 8389369933) (lf 8389369933)) (lf 2089211)) (node (node (lf 105563922088080) (lf 92369580261406) (lf 105563922088080) (lf 105563922088080)) (node (lf 44535120437257) (lf 14966587440) (lf 44535120437257) (lf 44535120437257)) (node (lf 6778560549) (lf 140753058463792) (lf 6778560549) (lf 6778560549)) (lf 3391773)) (node (node (lf 128104447402121) (lf 123158993305676) (lf 128104447402121) (lf 128104447402121)) (node (lf 8191291231262545068174) (lf 738678308946083848) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 139104127639757) (lf 3359063))))) (node (node (node (node (node (lf 286725) (lf 3375457) (lf 286725) (lf 286725)) (node (lf 1044928033423917192) (lf 123159127523406) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535523156041) (lf 936836692550746120) (lf 44535523156041) (lf 44535523156041)) (lf 139104396091597)) (node (node (lf 2885787659) (lf 12886237248) (lf 2885787659) (lf 2885787659)) (node (lf 1482805) (lf 900819992575541302) (lf 1482805) (lf 1482805)) (node (lf 680007) (lf 140747018272782) (lf 680007) (lf 680007)) (lf 9224480056519836713138)) (node (node (lf 114909770817679) (lf 1135014321366990912) (lf 114909770817679) (lf 114909770817679)) (node (lf 12953575583) (lf 9298167931624653324364) (lf 12953575583) (lf 12953575583)) (node (lf 16980386013) (lf 129753110380600) (lf 16980386013) (lf 16980386013)) (lf 8389566573)) (node (node (lf 303139) (lf 112160789856286) (lf 303139) (lf 303139)) (node (lf 128106595147973) (lf 129757338665068) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443613413) (lf 140750239547448) (lf 16443613413) (lf 16443613413)) (lf 3490079))) (node (node (node (lf 1597579) (lf 3178861) (lf 1597579) (lf 1597579)) (node (lf 95119232770189) (lf 9297915704756752678942) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192777) (lf 7674611221371986198536) (lf 62128917192777) (lf 62128917192777)) (lf 69826572574799)) (node (node (lf 95117487743115) (lf 819744752982736926) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702322573477) (lf 7527136372163099492404) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023623) (lf 1153014973027663892) (lf 2023623) (lf 2023623)) (lf 16443547861)) (node (node (lf 1220629) (lf 1144030866671910996) (lf 1220629) (lf 1220629)) (node (lf 4362592313) (lf 122604673695752) (lf 4362592313) (lf 4362592313)) (node (lf 1585320401457348688) (lf 140751448309840) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 141304358887615)) (node (node (lf 125906229469349) (lf 12081004596) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663051) (lf 1071979318001647654) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 9003074071839315427408) (lf 16040911015) (lf 16040911015)) (lf 3178801))) (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (node (lf 16040583335) (lf 9298167906335885885470) (lf 16040583335) (lf 16040583335)) (node (lf 132505178579089) (lf 1153035862943596552) (lf 132505178579089) (lf 132505178579089)) (lf 1974385)) (node (node (lf 9961376916589078724614) (lf 107214598930486) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 135801968418983) (lf 9371954894725486215220) (lf 135801968418983) (lf 135801968418983)) (node (lf 761883) (lf 1071946882005975076) (lf 761883) (lf 761883)) (lf 17114783987)) (node (node (lf 10671546503) (lf 138548129792016) (lf 10671546503) (lf 10671546503)) (node (lf 55531042086981) (lf 1004410478438940684) (lf 55531042086981) (lf 55531042086981)) (node (lf 942187) (lf 9002812838871671652388) (lf 942187) (lf 942187)) (lf 17249050817)) (node (node (lf 15503646887) (lf 116560312827956) (lf 15503646887) (lf 15503646887)) (node (lf 100344237589254090412032012) (lf 130856849883184) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16175145161) (lf 3277117))) (node (node (node (lf 13356032135) (lf 13087408144) (lf 13356032135) (lf 13356032135)) (node (lf 1369155863667154960) (lf 8265006128515753967656) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 1744981) (lf 1153029266142167052) (lf 1744981) (lf 1744981)) (lf 132507192107217)) (node (node (lf 26939175854093) (lf 1135014320561684532) (lf 26939175854093) (lf 26939175854093)) (node (lf 137451705548954) (lf 7822347334334842257472) (lf 137451705548954) (lf 137451705548954)) (node (lf 1728667) (lf 97867272699952) (lf 1728667) (lf 1728667)) (lf 140753864818904)) (node (node (lf 10551960982613777399822) (lf 7527172381168909221904) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630279) (lf 122606285127700) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 1153052357899960362) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227913)) (node (node (lf 26940786647049) (lf 113262583201856) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854109071898083468) (lf 1062977070374420584) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 15772246187) (lf 3457357)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 163830118498314) (lf 123159530176596) (lf 163830118498314) (lf 163830118498314)) (node (lf 53331750412361) (lf 1098966279136378888) (lf 53331750412361) (lf 53331750412361)) (lf 139104127590573)) (node (node (lf 10403029131) (lf 13691805772) (lf 10403029131) (lf 10403029131)) (node (lf 3557187605) (lf 1080969475228827712) (lf 3557187605) (lf 3557187605)) (node (lf 581655) (lf 738678309751390228) (lf 581655) (lf 581655)) (lf 64328208916533)) (node (node (lf 114909770817673) (lf 927851487487967304) (lf 114909770817673) (lf 114909770817673)) (node (lf 12953575583) (lf 8855446078252865290324) (lf 12953575583) (lf 12953575583)) (node (lf 1135030266232471756) (lf 936853186835775550) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 1153060609606975724)) (node (node (lf 1351843) (lf 138549069316126) (lf 1351843) (lf 1351843)) (node (lf 128107132035269) (lf 122606552743972) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547813) (lf 1062977062656868408) (lf 16443547813) (lf 16443547813)) (lf 3227941))) (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (node (lf 95119165653132) (lf 1008900885134966814) (lf 95119165653132) (lf 95119165653132)) (node (lf 114912858317001) (lf 140746615554056) (lf 114912858317001) (lf 114912858317001)) (lf 132507192090831)) (node (node (lf 112711552868493) (lf 918841536971112478) (lf 112711552868493) (lf 112711552868493)) (node (lf 134152566751396) (lf 9371810779537410097204) (lf 134152566751396) (lf 134152566751396)) (node (lf 1777753) (lf 140747420925972) (lf 1777753) (lf 1777753)) (lf 139104664461493)) (node (node (lf 117110136283283) (lf 1144046259834699888) (lf 117110136283283) (lf 117110136283283)) (node (lf 1441187619047669808) (lf 1004417075240370184) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 123709890896033) (lf 1071986464424575084) (lf 123709890896033) (lf 123709890896033)) (lf 9445881521099197104318)) (node (node (lf 8412490009117514285188) (lf 13691617356) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893214411) (lf 1004410480452206634) (lf 13893214411) (lf 13893214411)) (node (lf 1908841) (lf 1153052362060709992) (lf 1908841) (lf 1908841)) (lf 3195187))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (node (lf 130854635782310) (lf 1135001675372658728) (lf 130854635782310) (lf 130854635782310)) (node (lf 132506252353681) (lf 1152999579327774732) (lf 132506252353681) (lf 132506252353681)) (lf 62129856913489)) (node (node (lf 9731956871) (lf 123156846370912) (lf 9731956871) (lf 9731956871)) (node (lf 1107989974220062870) (lf 7527136373262611120182) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 614427) (lf 91270202982438) (lf 614427) (lf 614427)) (lf 16577781943)) (node (node (lf 253979) (lf 8264898028930557345808) (lf 253979) (lf 253979)) (node (lf 117111747322053) (lf 1099000914021089292) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990885) (lf 140748494667812) (lf 1990885) (lf 1990885)) (lf 17248952545)) (node (node (lf 1384489) (lf 139650057355316) (lf 1384489) (lf 1384489)) (node (lf 130305886871749) (lf 1004410480989077554) (lf 130305886871749) (lf 130305886871749)) (lf 8855486620552901755048) (lf 3375425))) (node (node (node (lf 92918464454791) (lf 1135014318145765392) (lf 92918464454791) (lf 92918464454791)) (node (lf 11289650596080848748562) (lf 9298086847040151207976) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 102762974726248130400632852) (lf 1153049057351761932) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 132507057856721)) (node (node (lf 44533509398543) (lf 918841538581725238) (lf 44533509398543) (lf 44533509398543)) (node (lf 8389140533) (lf 9371873836529263165504) (lf 8389140533) (lf 8389140533)) (node (lf 9224371956932425629850) (lf 114359947362352) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 8523833451)) (node (node (lf 8191210140627843104910) (lf 8265060158517142978576) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15503794375) (lf 1044957719029415956) (lf 15503794375) (lf 15503794375)) (node (lf 7047258181) (lf 17180327984) (lf 7047258181) (lf 7047258181)) (lf 3293453)) (node (node (lf 57727112224777) (lf 138551351017536) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929465414) (lf 140753462091886) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 68727060930637) (lf 3457359)))) (node (node (node (node (lf 1335429) (lf 3195235) (lf 1335429) (lf 1335429)) (node (lf 1342130965958639626) (lf 131956428636256) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 53331750412305) (lf 738665109437841416) (lf 53331750412305) (lf 53331750412305)) (lf 9298240007368016167084)) (node (node (lf 11476787339) (lf 15033983072) (lf 11476787339) (lf 11476787339)) (node (lf 7852204085) (lf 1080980470345105492) (lf 7852204085) (lf 7852204085)) (node (lf 1777863) (lf 936836693356052500) (lf 1777863) (lf 1777863)) (lf 16980549875)) (node (node (lf 936836693155233928) (lf 954875284275494988) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12819292319) (lf 9372081013107238862932) (lf 12819292319) (lf 12819292319)) (node (lf 778271) (lf 936856485370658884) (lf 778271) (lf 778271)) (lf 1153060609204256988)) (node (node (lf 10773132748219717271556) (lf 100066832859176) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 128107132035209) (lf 1044957720103157796) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449944167) (lf 1153052359242137662) (lf 7449944167) (lf 7449944167)) (lf 3162407))) (node (node (node (lf 4630618117) (lf 3506545) (lf 4630618117) (lf 4630618117)) (node (lf 129753983254668) (lf 9297969747952281223198) (lf 129753983254668) (lf 129753983254668)) (node (lf 114912858284177) (lf 1062924286098341896) (lf 114912858284177) (lf 114912858284177)) (lf 17114734831)) (node (node (lf 918828891648401546) (lf 1080971123556745246) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 34638441930803) (lf 7822347327737772490804) (lf 34638441930803) (lf 34638441930803)) (node (lf 15101272277) (lf 1153052356423565332) (lf 15101272277) (lf 15101272277)) (lf 2023543)) (node (node (lf 116560313360530) (lf 98965710602256) (lf 116560313360530) (lf 116560313360530)) (node (lf 17181450400) (lf 1099000913752653832) (lf 17181450400) (lf 17181450400)) (node (lf 9445746397716005191840) (lf 747687701855387684) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 141304359002305)) (node (node (lf 10846928731713944436742) (lf 16107536496) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 13893197963) (lf 1099000916034355242) (lf 13893197963) (lf 13893197963)) (lf 16175145191) (lf 3506487))) (node (node (node (lf 2617319431) (lf 3441023) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176328683662) (lf 9297969753449839362088) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8855446076609906966672) (lf 87970325921804) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 62129722695729)) (node (node (lf 10671480971) (lf 139651064365182) (lf 10671480971) (lf 10671480971)) (node (lf 11511056563710617616424) (lf 8265096208204882935862) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1810635) (lf 1071947981517602854) (lf 1810635) (lf 1810635)) (lf 17248985321)) (node (node (lf 1269907) (lf 819749699845537808) (lf 1269907) (lf 1269907)) (node (lf 117111478853765) (lf 1004396184921784334) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990887) (lf 140748628820006) (lf 1990887) (lf 1990887)) (lf 3187075)) (node (node (lf 57727112241189) (lf 113261912113206) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306155323533) (lf 130856849883192) (lf 130306155323533) (lf 130306155323533)) (lf 7449960491) (lf 3178821))) (node (node (node (lf 756683911430455428) (lf 1597612) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12282405043) (lf 9298239969427482083368) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834406084) (lf 87970460139534) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1085498367919587536)) (node (node (lf 10035389073414974177288) (lf 900827140743299136) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1564735) (lf 8855355999663247949896) (lf 1564735) (lf 1564735)) (node (lf 794717) (lf 134151156957232) (lf 794717) (lf 794717)) (lf 2072827)) (node (node (lf 123705863954577) (lf 9298086833846011674640) (lf 123705863954577) (lf 123705863954577)) (node (lf 15503777927) (lf 122606687879206) (lf 15503777927) (lf 15503777927)) (node (lf 7315693605) (lf 140751447654448) (lf 7315693605) (lf 7315693605)) (lf 3440913)) (node (node (lf 57728185999369) (lf 138551887888456) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644899552838074382) (lf 7674485120582419595272) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 13429788193594314358860) (lf 3391829)))) (node (node (node (node (lf 1335431) (lf 3211625) (lf 1335431) (lf 1335431)) (node (lf 11611234443) (lf 139654083887216) (lf 11611234443) (lf 11611234443)) (node (lf 44535388905489) (lf 747672308155727880) (lf 44535388905489) (lf 44535388905489)) (lf 9298240007367613317292)) (node (node (lf 1155085) (lf 16913031292) (lf 1155085) (lf 1155085)) (node (lf 7852171301) (lf 7084369478396991160372) (lf 7852171301) (lf 7852171301)) (node (lf 1728663) (lf 738671706507608084) (lf 1728663) (lf 1728663)) (lf 139104664576181)) (node (node (lf 10403094675) (lf 1008922875703066708) (lf 10403094675) (lf 10403094675)) (node (lf 17114325151) (lf 1004384089891045384) (lf 17114325151) (lf 17114325151)) (node (lf 1826975) (lf 1044949473497514064) (lf 1826975) (lf 1826975)) (lf 14093884496544365527102)) (node (node (lf 99517413531813) (lf 123156577386536) (lf 99517413531813) (lf 99517413531813)) (node (lf 8560226109437932765320) (lf 122606687027238) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577798375) (lf 8707908152260916215888) (lf 16577798375) (lf 16577798375)) (lf 3195179))) (node (node (node (lf 9463472261) (lf 3277173) (lf 9463472261) (lf 9463472261)) (node (lf 12819193999) (lf 8265096195010743402526) (lf 12819193999) (lf 12819193999)) (node (lf 123709085556937) (lf 8560226073697495678984) (lf 123709085556937) (lf 123709085556937)) (lf 17114718439)) (node (node (lf 17043571204107) (lf 900827139132686376) (lf 17043571204107) (lf 17043571204107)) (node (lf 93696104730989123407855638) (lf 9298113875234985246772) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843417) (lf 801730904363253796) (lf 1843417) (lf 1843417)) (lf 2023667)) (node (node (lf 2080563219) (lf 113259361976336) (lf 2080563219) (lf 2080563219)) (node (lf 1630403) (lf 1004393985764278284) (lf 1630403) (lf 1630403)) (node (lf 876645) (lf 90163711967268) (lf 876645) (lf 876645)) (lf 141304358904001)) (node (node (lf 11342766215) (lf 105565196386356) (lf 11342766215) (lf 11342766215)) (node (lf 59928820162629) (lf 116011630624816) (lf 59928820162629) (lf 59928820162629)) (lf 15638257833) (lf 3277113))) (node (node (node (lf 11208302727) (lf 107212987195422) (lf 11208302727) (lf 11208302727)) (node (lf 62126769446929) (lf 7600878305864728363048) (lf 62126769446929) (lf 62126769446929)) (node (lf 1745107) (lf 738667308461096972) (lf 1745107) (lf 1745107)) (lf 13577312605488510795824)) (node (node (lf 13892837519) (lf 1008905283517022260) (lf 13892837519) (lf 13892837519)) (node (lf 16845791403) (lf 9371954895824997842998) (lf 16845791403) (lf 16845791403)) (node (lf 2056415) (lf 855777398426681386) (lf 2056415) (lf 2056415)) (lf 140753999134952)) (node (node (lf 1279072873453092876) (lf 8855247882485865283600) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 7822338331541218279556) (lf 1044957718626762766) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925315) (lf 1153052357631524902) (lf 1925315) (lf 1925315)) (lf 3285391)) (node (node (lf 31338833174537) (lf 138550679928886) (lf 31338833174537) (lf 31338833174537)) (node (lf 8707854109071898132676) (lf 1099000917779185732) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 15906726059) (lf 3408201))) (node (node (node (lf 900812294115631238) (lf 12214255651) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 12282388627) (lf 954862088592457780) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 140748226936846) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1990771)) (node (node (lf 88520417992845) (lf 954870336271843392) (lf 88520417992845) (lf 88520417992845)) (node (lf 69823216672799) (lf 8265069198701746569292) (lf 69823216672799) (lf 69823216672799)) (node (lf 761933) (lf 104464342564920) (lf 761933) (lf 761933)) (lf 2056435)) (node (node (lf 123156108132496) (lf 11544018974) (lf 123156108132496) (lf 123156108132496)) (node (lf 57729259970569) (lf 14161281080) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906709733) (lf 1071986461069115440) (lf 15906709733) (lf 15906709733)) (lf 3440925)) (node (node (lf 128104447385737) (lf 131955086458956) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092566125297806) (lf 747685508200841224) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 139104127639725) (lf 3424599))))) (node (node (node (node (node (lf 90119) (lf 3408225) (lf 90119) (lf 90119)) (node (lf 127554691580040) (lf 131955220676686) (lf 127554691580040) (lf 127554691580040)) (node (lf 53331750412365) (lf 1044923083607834632) (lf 53331750412365) (lf 53331750412365)) (lf 139104396091565)) (node (node (lf 5033271307) (lf 13087801408) (lf 5033271307) (lf 5033271307)) (node (lf 3825639475) (lf 918834391085056054) (lf 3825639475) (lf 3825639475)) (node (lf 974931) (lf 8707800029585975410702) (lf 974931) (lf 974931)) (lf 2007157)) (node (node (lf 88520417976457) (lf 1144019869408149568) (lf 88520417976457) (lf 88520417976457)) (node (lf 17114341567) (lf 9372081008709192351820) (lf 17114341567) (lf 17114341567)) (node (lf 14832804045) (lf 130852622024760) (lf 14832804045) (lf 14832804045)) (lf 14020088513050675347548)) (node (node (lf 319523) (lf 116558836432926) (lf 319523) (lf 319523)) (node (lf 128107132035271) (lf 130856850292846) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676933) (lf 140750642249784) (lf 15906676933) (lf 15906676933)) (lf 3522847))) (node (node (node (lf 1335443) (lf 3195245) (lf 1335443) (lf 1335443)) (node (lf 130303739125925) (lf 810742501530304542) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750363153) (lf 74770549178376) (lf 53331750363153) (lf 53331750363153)) (lf 69826438324303)) (node (node (lf 112709673787531) (lf 878301993499017246) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702322573461) (lf 7600923348458071916596) (lf 134702322573461) (lf 134702322573461)) (node (lf 1630359) (lf 1153019371074240532) (lf 1630359) (lf 1630359)) (lf 16443547829)) (node (node (lf 5704425491) (lf 1135030262339436640) (lf 5704425491) (lf 5704425491)) (node (lf 4362592305) (lf 122604673761288) (lf 4362592305) (lf 4362592305)) (node (lf 1585320401457315920) (lf 1062977066146562152) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 140204578824383)) (node (node (lf 99517413499013) (lf 12215222326) (lf 99517413499013) (lf 99517413499013)) (node (lf 5302231115) (lf 122606955397162) (lf 5302231115) (lf 5302231115)) (node (lf 16577781927) (lf 1153051260938453072) (lf 16577781927) (lf 16577781927)) (lf 3211569))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (node (lf 16040386703) (lf 864785697729937448) (lf 16040386703) (lf 16040386703)) (node (lf 132506252353737) (lf 1153051256106614792) (lf 132506252353737) (lf 132506252353737)) (lf 62129856946281)) (node (node (lf 9961593089371192508422) (lf 107215270019136) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 855784546461073558) (lf 9298239976024551850036) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1007699) (lf 1098968479770247204) (lf 1007699) (lf 1007699)) (lf 16577880247)) (node (node (lf 12282224791) (lf 139647641436176) (lf 12282224791) (lf 12282224791)) (node (lf 97926681079912863791333380) (lf 1004417075508805644) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 1153019372147982372) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141304224686305)) (node (node (lf 15503515783) (lf 123157382692916) (lf 15503515783) (lf 15503515783)) (node (lf 100344827885064449117683724) (lf 134155384815664) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16175145129) (lf 3326269))) (node (node (node (lf 1122313) (lf 107213927612432) (lf 1122313) (lf 1122313)) (node (lf 11216124835161333628944) (lf 9298023796645367906344) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 64327135043605) (lf 8707800028486463782924) (lf 64327135043605) (lf 64327135043605)) (lf 141303419363561)) (node (node (lf 44531361898509) (lf 1144021519816441908) (lf 44531361898509) (lf 44531361898509)) (node (lf 137450900242586) (lf 8265069192104676802624) (lf 137450900242586) (lf 137450900242586)) (node (lf 2056395) (lf 10737877040) (lf 2056395) (lf 2056395)) (lf 2056315)) (node (node (lf 10551960982613777367054) (lf 8265042144118633463824) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 5302198343) (lf 1004396185324437524) (lf 5302198343) (lf 5302198343)) (node (lf 1876069) (lf 114354578456624) (lf 1876069) (lf 1876069)) (lf 3293449)) (node (node (lf 57727649128485) (lf 116561118134336) (lf 57727649128485) (lf 57727649128485)) (node (lf 1695823) (lf 1071984269629177960) (lf 1695823) (lf 1695823)) (lf 9224444023324234301610) (lf 3490125)))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (node (lf 163834346430498) (lf 131955623329876) (lf 163834346430498) (lf 163834346430498)) (node (lf 62127843434569) (lf 140748226887688) (lf 62127843434569) (lf 62127843434569)) (lf 130307497500845)) (node (node (lf 11476770955) (lf 13826023502) (lf 11476770955) (lf 11476770955)) (node (lf 7852171315) (lf 1144024268058640456) (lf 7852171315) (lf 7852171315)) (node (lf 974871) (lf 87970862727188) (lf 974871) (lf 974871)) (lf 13724936101522781798452)) (node (node (lf 720655664502898824) (lf 1135017070347386952) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 17114341567) (lf 9298167936022699835476) (lf 17114341567) (lf 17114341567)) (node (lf 794719) (lf 1044939577892864062) (lf 794719) (lf 794719)) (lf 1153060609606975708)) (node (node (lf 1368227) (lf 139648580960286) (lf 1368227) (lf 1368227)) (node (lf 114912455598217) (lf 122606552809508) (lf 114912455598217) (lf 114912455598217)) (node (lf 15369543845) (lf 1153029269497610302) (lf 15369543845) (lf 15369543845)) (lf 3260709))) (node (node (node (lf 2483101701) (lf 3375473) (lf 2483101701) (lf 2483101701)) (node (lf 129753983303844) (lf 7084360459103108497438) (lf 129753983303844) (lf 129753983303844)) (node (lf 123709085573325) (lf 7674647250169005228040) (lf 123709085573325) (lf 123709085573325)) (lf 16175194347)) (node (node (lf 112711552835717) (lf 954852741804097566) (lf 112711552835717) (lf 112711552835717)) (node (lf 134152566751380) (lf 9298059832039456702516) (lf 134152566751380) (lf 134152566751380)) (node (lf 6510288981) (lf 1153029266679037972) (lf 6510288981) (lf 6510288981)) (lf 139104664330421)) (node (node (lf 117110136283269) (lf 1144052856904466556) (lf 117110136283269) (lf 117110136283269)) (node (lf 141300197744801) (lf 1044957718224109576) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345375905) (lf 140753327358060) (lf 141302345375905) (lf 141302345375905)) (lf 9445881518900173848766)) (node (node (lf 8412526037914533249156) (lf 13825835086) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15772262603) (lf 1004417077522071594) (lf 15772262603) (lf 15772262603)) (lf 62129453998121) (lf 3227955))) (node (node (node (lf 13221798021) (lf 3359103) (lf 13221798021) (lf 13221798021)) (node (lf 130853293572238) (lf 7084360464600666636328) (lf 130853293572238) (lf 130853293572238)) (node (lf 8855446076609906966728) (lf 1153002877862707212) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 62129856913457)) (node (node (lf 10671497359) (lf 123158389948512) (lf 10671497359) (lf 10671497359)) (node (lf 35737953558581) (lf 7600923349557583544374) (lf 35737953558581) (lf 35737953558581)) (node (lf 1007643) (lf 936839992696242214) (lf 1007643) (lf 1007643)) (lf 17249001717)) (node (node (lf 10671579283) (lf 8855193839290336739344) (lf 10671579283) (lf 10671579283)) (node (lf 125907840344261) (lf 140752454778892) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876163) (lf 1153035864822644772) (lf 1876163) (lf 1876163)) (lf 17248952513)) (node (node (lf 26940786663461) (lf 105565330604086) (lf 26940786663461) (lf 26940786663461)) (node (lf 130305886871693) (lf 122608700391480) (lf 130305886871693) (lf 130305886871693)) (lf 1925227) (lf 3506497))) (node (node (node (lf 110510650499207) (lf 10940039198) (lf 110510650499207) (lf 110510650499207)) (node (lf 11289920813158069854242) (lf 8265096200508301541416) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 121510330671253) (lf 1153052355886694412) (lf 121510330671253) (lf 121510330671253)) (lf 141303419347153)) (node (node (lf 26939175837705) (lf 954870335600754742) (lf 26939175837705) (lf 26939175837705)) (node (lf 1024065) (lf 9371900858127027437632) (lf 1024065) (lf 1024065)) (node (lf 6510321749) (lf 127554087092272) (lf 6510321749) (lf 6510321749)) (lf 17114833147)) (node (node (lf 8191210140627843072142) (lf 8855355968876922372112) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13490512007) (lf 1062972117538930708) (lf 13490512007) (lf 13490512007)) (node (lf 7047258149) (lf 1044949469739221040) (lf 7047258149) (lf 7047258149)) (lf 3244303)) (node (node (lf 31339370061833) (lf 139650862661696) (lf 31339370061833) (lf 31339370061833)) (node (lf 100948774286038799349235726) (lf 720652915320127496) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 13429788193594314408036) (lf 3490127)))) (node (node (node (node (lf 1597573) (lf 3228003) (lf 1597573) (lf 1597573)) (node (lf 1417387) (lf 138553498501216) (lf 1417387) (lf 1417387)) (node (lf 62127843434513) (lf 7674584199774221926408) (lf 62127843434513) (lf 62127843434513)) (lf 8855504637150434525356)) (node (node (lf 13624270987) (lf 16107462768) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864357) (lf 1144030865128407124) (lf 64325255864357) (lf 64325255864357)) (node (lf 2023641) (lf 1044923084413141012) (lf 2023641) (lf 2023641)) (lf 16443662549)) (node (node (lf 936836693155217544) (lf 1080976073842098252) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 17114325175) (lf 9372081019704308629600) (lf 17114325175) (lf 17114325175)) (node (lf 1843423) (lf 1044942876427747396) (lf 1843423) (lf 1843423)) (lf 2089087)) (node (node (lf 10773348927599102173218) (lf 105564391079976) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 128107668906121) (lf 140752454975524) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047274535) (lf 8707800059272789360708) (lf 7047274535) (lf 7047274535)) (lf 3211559))) (node (node (node (lf 2483200005) (lf 3178869) (lf 2483200005) (lf 2483200005)) (node (lf 12819194023) (lf 7822239229252087496734) (lf 12819194023) (lf 12819194023)) (node (lf 132506252353743) (lf 140746615619592) (lf 132506252353743) (lf 132506252353743)) (lf 16175194319)) (node (node (lf 918828891447050372) (lf 1134996726899245086) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339772796967) (lf 9298086853637220974644) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564368585) (lf 747687708834709540) (lf 14564368585) (lf 14564368585)) (lf 8523800691)) (node (node (lf 954862087049461892) (lf 100065222246416) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1597507) (lf 1004380791624548364) (lf 1597507) (lf 1597507)) (node (lf 9445746397716005126304) (lf 8560036937906308562980) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 17249067249)) (node (node (lf 10847144912192706764834) (lf 16912842876) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8634004080183119200394) (lf 140752455024682) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 132506789404873) (lf 3178809))) (node (node (node (lf 2617368583) (lf 3473791) (lf 2617368583) (lf 2617368583)) (node (lf 35737416572945) (lf 7084369471799921393704) (lf 35737416572945) (lf 35737416572945)) (node (lf 8855446076609906933904) (lf 936836692819181580) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 62129722499121)) (node (node (lf 13892706443) (lf 878301994975412276) (lf 13892706443) (lf 13892706443)) (node (lf 1405158271937331252) (lf 9298113876334496874550) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 2056413) (lf 140748629737510) (lf 2056413) (lf 2056413)) (lf 17248985305)) (node (node (lf 1269899) (lf 918828891647868944) (lf 1269899) (lf 1269899)) (node (lf 125908377247941) (lf 122605076348942) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892547) (lf 1044926379994841126) (lf 1892547) (lf 1892547)) (lf 3219847)) (node (node (lf 31339370061863) (lf 116560447045686) (lf 31339370061863) (lf 31339370061863)) (node (lf 130306960629957) (lf 1004417078864248894) (lf 130306960629957) (lf 130306960629957)) (lf 16040960235) (lf 3227973))) (node (node (node (lf 900799099506311300) (lf 12080021539) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 133602945179827) (lf 9372080988917983051816) (lf 133602945179827) (lf 133602945179827)) (node (lf 8117540287063797563540) (lf 936836692953399310) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1153054011731837136)) (node (node (lf 10035389090457605750796) (lf 918839888039215168) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 35738356211743) (lf 8265069196502723313736) (lf 35738356211743) (lf 35738356211743)) (node (lf 6241820749) (lf 17181179952) (lf 6241820749) (lf 6241820749)) (lf 17114816755)) (node (node (lf 123708011454623) (lf 8855446040869469945872) (lf 123708011454623) (lf 123708011454623)) (node (lf 8486430125394151096454) (lf 122606956314666) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564549) (lf 1062977062656868400) (lf 7852564549) (lf 7852564549)) (lf 3522833)) (node (node (lf 92919941079177) (lf 139651399532616) (lf 92919941079177) (lf 92919941079177)) (node (lf 131405666967695) (lf 7674512142180183867400) (lf 131405666967695) (lf 131405666967695)) (lf 139104396091627) (lf 3424597)))) (node (node (node (node (lf 1597575) (lf 3228009) (lf 1597575) (lf 1597575)) (node (lf 15772000427) (lf 139654889193596) (lf 15772000427) (lf 15772000427)) (node (lf 62128917192781) (lf 7674593206973476683784) (lf 62128917192781) (lf 62128917192781)) (lf 1957999)) (node (node (lf 1140957189) (lf 17046986878) (lf 1140957189) (lf 1140957189)) (node (lf 7852171285) (lf 7822239241346715402292) (lf 7852171285) (lf 7852171285)) (node (lf 1827015) (lf 9002749779680795328532) (lf 1827015) (lf 1827015)) (lf 16980549861)) (node (node (lf 12013707411) (lf 1008922877850550356) (lf 12013707411) (lf 12013707411)) (node (lf 12819292319) (lf 116009215262728) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 1062963872007028816) (lf 1843297) (lf 1843297)) (lf 14093884494345342271550)) (node (node (lf 95119098552453) (lf 131952670539816) (lf 95119098552453) (lf 95119098552453)) (node (lf 8560262138234951729288) (lf 1004417077253636134) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257863) (lf 8781695128555888640080) (lf 15638257863) (lf 15638257863)) (lf 3244331))) (node (node (node (lf 10000343173) (lf 3342709) (lf 10000343173) (lf 10000343173)) (node (lf 16040583339) (lf 8855392005370522796062) (lf 16040583339) (lf 16040583339)) (node (lf 114912724066449) (lf 8707800026287440527368) (lf 114912724066449) (lf 114912724066449)) (lf 16040911055)) (node (node (lf 17043571204103) (lf 918841537642201128) (lf 17043571204103) (lf 17043571204103)) (node (lf 93696104730989123407757334) (lf 9371900851529957670964) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777865) (lf 90170691354660) (lf 1777865) (lf 1777865)) (lf 2089207)) (node (node (lf 3691241495) (lf 116557896908816) (lf 3691241495) (lf 3691241495)) (node (lf 1663171) (lf 122604942131212) (lf 1663171) (lf 1663171)) (node (lf 942181) (lf 1044925280483147812) (lf 942181) (lf 942181)) (lf 141304358772929)) (node (node (lf 15503532199) (lf 109963242962996) (lf 15503532199) (lf 15503532199)) (node (lf 44535388872717) (lf 122608700391472) (lf 44535388872717) (lf 44535388872717)) (lf 16175145189) (lf 3178813))) (node (node (node (lf 13355786375) (lf 107214597963811) (lf 13355786375) (lf 13355786375)) (node (lf 1369129474381381648) (lf 8264961092519480180776) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1728707) (lf 1153014972490792972) (lf 1728707) (lf 1728707)) (lf 13577312605488242360368)) (node (node (lf 7600770206283894702214) (lf 1008913530995081268) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 104465551409306) (lf 7600977398250670227520) (lf 104465551409306) (lf 104465551409306)) (node (lf 1826971) (lf 936842191719497770) (lf 1826971) (lf 1826971)) (lf 140753999134936)) (node (node (lf 1302559) (lf 9297969740255699828752) (lf 1302559) (lf 1302559)) (node (lf 8412634141899923931268) (lf 1062972117136277518) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925283) (lf 140748897255466) (lf 1925283) (lf 1925283)) (lf 3293443)) (node (node (lf 57728185999399) (lf 139650191573046) (lf 57728185999399) (lf 57728185999399)) (node (lf 8117504253868195217548) (lf 1062965524495695952) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16846282987) (lf 3424585))) (node (node (node (lf 900812294115631236) (lf 12215148598) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 16308953267) (lf 1008905284121002036) (lf 16308953267) (lf 16308953267)) (node (lf 729159) (lf 1153011674090078222) (lf 729159) (lf 729159)) (lf 7852679219)) (node (node (lf 114908697059469) (lf 1008911880586788928) (lf 114908697059469) (lf 114908697059469)) (node (lf 1432213955031851062) (lf 8855365009061525962828) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 1024093) (lf 107762877497400) (lf 1024093) (lf 1024093)) (lf 2056427)) (node (node (lf 123158188531870) (lf 98966650126366) (lf 123158188531870) (lf 123158188531870)) (node (lf 99135754527527676485877828) (lf 14966587448) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443580645) (lf 140753461166128) (lf 16443580645) (lf 16443580645)) (lf 3359007)) (node (node (lf 92919873962120) (lf 138552156323916) (lf 92919873962120) (lf 92919873962120)) (node (lf 8781650092566125265038) (lf 765699906710355976) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 130307900154029) (lf 3359067))))))
set_option maxRecDepth 524288 in
private def p23418 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xca43278a7b15021d3c33c47d5865e31123d5c5610dfa00ac30dc15505c509be0c382b704dd0f3e6148c310656089c08c81cd079e090411c823d0122307c61c85f584c2383438a43cf985230c4195822517e204640ce8227039a38245fa811101ca21a412f87a50eaa1e541338c1f03f208ec048867512b9099e38a80571872099c0dc42bb830e06dc0dc82bb00ae30e411e8bf484cf16642fa40059656023c2ee883b187615dc0c68047036204640e68e09165a00143aa87950f56099c61782a305ba0b6c13c82d917ee30e44098715183e06f41e7802b103a0cfc3ab84ed10720f6c34987010c351c560c382b9036e06d42cc8057188209045fa43cf8232073461481f9047630f4620834b8b2a193c2d84267831619fc415826e800b30a41958b2b011e177441d8c3b0aee0ce40c680470362001408c81cd165a1e943ea80b1016e03841dc83db079e099c38a834b0c8a2fdc23286150dea13b408e8132800b04640e68e090006001401c8bf705520a8c6218c2f0aee19fc13987ab0eaa206c41b868f107b1c0430a8c450c8a198c3358c411bde30f241dc04707b202da415c2b5056e30e4414c237183d204e232846718761f6619d875d87b20d8a38ac3390aee119c1a543d787ae0f34276470d908a1eaa2fac23f188117be2e885950bde151c41288451025046608c8c3084171c3426b87148233046402585f4823304646218c45041616245248bf118520cac704818d16562cb452381af044e30940c485f5054630bc33f8e070f361e7c3aa875b0f4a1ebc13782b3056a0adc61c8c1f0eba30f40f8825f01ca090c5fa475d8b42072c03180650db21b4c25545f5949237e21c2c33b06c5084e03284aa84171d7470d804f067630a41958119188630fc382821312ae15c45248bf11c12082c612838507720d8c2328df7054630bc33f869110761d6c3e182f2870b1d7470d8a4917e20e1461782a31bed0e163ae8c29065604646218c3f0e0a084c4ab85711c1209ac33f838510521d6c41d868e870b0cec08c8c43187e1c142b88c29031a2cac59685f30bea173c3228655012230f42cd85650b9a1af41c2868509ce1bdc321824107f51d76614832b0232310c61f87050426255c2b88a4917e2063461d8339006a0f040ad8bf7009606bc1518c2f0cfe1f641a38379107a1d7441585f50c8a19540488c3d0b36173241eca4917e230fc08c8c430ae230a419587050426255c704815b17ee063402581af054630bc33f883c8fb304646218c3f0e0a15c470487d90eba20f641e868e949b1f64525c82d1079084e5248a47009637e2105c119188630fc2b88a49041608c46fa8212949330a41958119188638240238a47044a08ac6128c3f03121c147038dff05e5209e710882692af30fc7048c290b0606a461e865503e2294c527895714a9291e614832b0232310c0c681ad0b06162461e8c3f0caa07c43828a4b148e29344abc7490cf5084e61d8bf1185230fc1f083c1042629244ab809103ae091c60f42138ba6062410941198232085c7084e21908e1e9a708c58d031a384208cc58d031a0464708c1ab035a0aa40238df884db056c5f84119984a06242c68e09185206347108c3f1c22174c11880471c0e06bc3cd879f05520a943aa875b17ee30c461787a5104a1ebc08c832b04ca09b4139826101c20acc15b853f03e2307c2f88c3d077216840598019039538861158bf11c420aa46fb4e2184562fc42c6818d035e012c6fb4213810a0f0410985f09c3f09245fa4e1d908a1e5270dc18d009e163c0d74e11987e38446144e099c1230bc1438c309c33198c62247998eb61e6270bc5d3041d38267048bf7023e012c14281309c2b184c709c5d90bb613b2708c655187a1b546224e0f84c238363ca88450f4907262b2802b0392159401586cd02920b32705c18d0b1a1a040d88013050538261498c309c0f38141078bf10ba608ac61f4e05810a0832701c7971c03211c3ce426d823209b26ffc3e50f7d37f619d804f0b1e0d7a6fdc187036d37e65f88df782b62fda1f2c8450f3509c62ee86168013002413843e187ca13541f0476d90061db23ebc8410fad084e41287550f36084a6fac18d009e163c0d64df390821e326f8c75b102e151a6f7c5950b61255e5f88bf5022203944ab461d8a0212d429946198c32152c30e4ded8312015c0dc4deb90a21dfa6eac0550b2e06e204cc09909d9363628b842f075a0fea5dfc5191ba92ef65df8bbd095535ae6b586590cae36326b5cd690ca635aa6f4c2e707471bfc37e856482a30544015439d874612541ce4de7867611cc2c583628bc317842ef84ec9bcb201c6f1c84d0fe91fde0a8809a8efb13e4235815d0fee210c3be4de18ef621344034ddf874e0f123f7c3b5080108160c6818f04091d8e3b187ee8913123c244871a9bbb14641b583ad085a0fea6edc21704a1376637a8dd7842e0b926eac36b07fd374e37d872c9ba3145c21e85030a61373e37a87129b9b09041724dcb8e360b863c2880f10b10b7e17084eb05bd37260a0814f02e1371e2fd860b0ac9371628a814d1b79370e2fe860d0ac937060a9816a9b7f0ce4212841f068d36f617b8db89b77143c25784ef0a4536e609f81629b6f13c421083c48123310461f864b18510236046809109d936d60c4820e9b67047c1414db1830a06626d7c0450165) (ReplayFast.packedGroup 6 0x310c3d287bf103615ac13082f30c9e19546208c3f0b12175c41e4009800a307c6128189023207347048c3104da002461782b7036e1e5c3ab879d0f5a09bc2a2820e801304640e68c31183e002461c82b91c1230a41948005184a062413681b705fe1e52004cc3118520cac1b1826d0012001460f8c25023207347048c290b92068c15182a517ee002c61f85d30bea1d5404945c9860629ea005cb2d031a046410385830016166c2eb866106c6185438a86170a1617243a2870e8e2b139c37887270aca190c19e824907f517261b18119040e002c2c185d71c12166c0c68a7b118e099e13d856480170d8c1368119186200240028c1f184a07347048c29188217542e485f50eaa1e9412f80e104ce29ec0d182a300162fda2fac1890f2a1e6c0dc8007042117261958c2886c709b46188005183e30940c48119039a30a41b18c410baa17240dc800700a208443cd87550f4a0cac08c819d033e00240e68e09185206341308091045631145f88c05065e2364015811f1bed17260028c25188217540c48119039a30a43ca87970eaa1d5c3d2879d042202145f8822b0122150e195826086c7001461281891c0e04641368005183e30940e6879d0eae1e5c6f68e1e84db30c4614832b1862307c1b182b918720464136819d1c123014622832f13790d8e08c826d183e00146128189039a0d8c00387c103690d8e08c8c1f0b3231042a08005184a06240e682110f3a1d5c3cb81b500ae2fd41248c39000a30940c48119039a1504108879b0eaa1edc6188e0918520ca416a426d983e16646208541023230c40028c25031207347048c2904da011c0d18bf110720214124821118721e6c19482b905fd09b62a08005184a06241078c2918620cac1368119039a38243cd82ff8eaa1edc16a426d800a30c42a08c1f0b32310415c8c39184a062413687550f3608440448e1e84db30a4618818d0232081c2c181b1183e0cac38a8bf700120734049c7a504be0384005c15b01622fc2004c0930a860024617800b0022307c08c81cd1852063461882070b0606c415182a517ee310c19582ff0f361d543d2881b104a20dc12f80e10b92024c29d8599188209b45fa80e517e202e41dc8363187e1c142f943638232073470485d7102620f43484093801230bc008818d001604641038583036200140e682a317ee024c60f836318491726008818d0016046410385830362002461782a317ee024c0028c1f184a07342a083639bda2fd4136c08b04d90bfe0408005184a025e0c4820c81270024617800b010200440028c25031204640e68e09031a1e543cb87550eae206c41b879d042214f42a285cf0ba630fc2c481b105460a945fb8c43107a09b44098690801302040028c25031200243cb87570f3a0832004c0810012001404b4009800a307c61281890232073470485410a8608443ce879f0eae1d6c61887970f5e0022005c005183e30940c48119039a38240058c2f01261e743cf87570eb61e5c3d782ff0a8630c4004c2b7001206d217fc005001630bc049879d0eae1e5c04bcc1f184a062408c81cd0bea06da049c005184a0624703400b8102001460f8c25031204640e682ff001630fc11885d3011608445fa879f0f3237b2005c2ff023206740d08081004a00840088005183e30940c481cd031a2cac59687c9036e06e46f682b300162fd4141809701261bf4172855b0cfa1a04276820d0492310c3cf8c410eb6175440b85470ad615dc61e8c3b07ae37f41b185c90a12184a3e4c005184a06243e0c7970eae1e7470342ff8102001460f8c25031204640e68c290a82164c2cc821118821e6c3ce87550eae30c43d287c90656098412f86450f8230fc11585d717e203945fa80d70492190c61c871705720bfa3e0c119039a0014612818901021504108879b0eaa1e946148c31065609843df819d1c1217a41188c45011602a41258c05065e2a942f682f28f5717546204715854630bc2fac2b71861099e3ea8c04800b30a4618832b000a30e44148187000a30e46188119039a30a411f823d17ea099c3ca87550f4a1efc130864510560242002cc310232073441d87550f2a00141e7c715183d00163d58005079e04642fa811903f230f43e08c288beb06ec5454005823207e461e87ab05ea17d40d283cf186230a415a8c2f054a310c11c881f000a30fc32a8705151a2a64434c7450665207e5f8811903f230f41e78c2917ea044407289590f8308ec3278c408f57088441d87550f2a21a432282f5023217d40d281a3079e30c40e68e091852063438a8261183e1e9c3d481f9037a06ec11d81bf0eae1d6c61e86750f82207c3d582b5185e0a9462182f30ad620f23d5c8c50056159413c87aa90d330c408c81cd0bba178c620867503f2307c0c382b90b3206da41dc119039a30a43d2883b0c8a098241dc7a5107604640e68c29011e02545f88bf501ca097a41dc7bf10561e9408c85f503460f3c0e68c2904c2097c04880e1048202c45fa80e517e120ae08c85f5034a0f3c2ee883a8beb0f3c6188119039a30a40c6882b03f2160c60f81b1008e20e4120823d18720ca438a85f50f2a191404887550bba1efc41dc6150e023824179483997e238246148bf5022203944a945f5823220ac0fc8c1f1862073461483290be920ae1e78c31023238246148c3d040e08dc11d8c391882)) (q (ReplayFast.packedGroup 6 0x38a64c882571ad9389e03489aa8f6311743d8434d88ba0d32418c8331061389624c84a90dbd388e36085b50db511e623c8e218dea0c6c5fb4dc18dea0c745fbc51b0e661afc3954479937226a423c897c8f631a845fb449d85d6289a23cc31908f21bd40a98e1905c911e618c89b3132211e416889a688f31bd40a982e304d6064c17282211b82126409d849d028a269c17c86bb057a1ec442888051b760bac43a89b1134a1a842848e0d08f137060a9883f8a3a370441f81709c3f0bac4a94e198d86382c0a38239059938463a087f49887144c6214e0d825e04b40154e0b8a3a051c0a981709c1314243894e07814205726ffc7490665372e1d684ec902f143c27986e9102d0b263bf884f02c6133c38d42c7858e12a41644c439b96058a3cec79d1c42097a39ac51b0e6a310a6fcc4d709b20b8a107c317041d15160b18545065937de3a483349bdf116c1a184688ff721443fd84909bcf133c3e34dcd8a2e111c25d853099fb0a2c65f47d18fa61f42674c8570fdb20cc3f64c458bda02841e44c438dde1caa620c6af187f14243874a558a2a0bf452a48178e36205c2914c3d9b9a291a61dc51d063a3702618c3a3186130e623084ec98630c4c17182e504fe1f0a617c43b07fd30a637487c6984b140c2208530983f0bd41984a558dd229546dc4c178966109c2904bf78a1211e241fc0cf030520363e687cf10a2203c3bf880d107e058a5fac4d909d61c4a3d5c45d0f551e1e3e9878697e309d43618b2b86260b2a3e0c51d0f812a6628184430a65257628e814702a60c544ae4a8d9a160cac67b47b390861eca53dc6c10d7a159252ac2e10f8d294e37a870e949f1f343e78851101e1dfc4068163098a148a524c51d0632370241bc8370efd1bde23086f70d09291e28d86fb063a1cc24acc45d12b12576067817092b3141c23c495788ba11e21a6c34d08e9236667e832b19d1231e22e84749097203c406407f8a360c8431a872e80fb01f4007807e908b1414387483f8906148a41ec6390c7a159241dc6990d4e159241cc27505bd18c613a82e28c5718ac31885648ef7144c3bd483790a220123bdc523100a21443bf884f0ef520ae406880f0f9d20a625f85c50dc5207e3748dbb0f8e205e402881390a2213a3fac50b0c0a1c423eec6c3028e1f6e13a82ca8fab144c35d82f90e351f264028dba8f8f144c35d82fd0e351f160e287c3844615923e0c315028e37023dfc5170ad51ee61b583a08f37213442547958fea1e3642687dc8f0b13e422d84af08da37946dd477b82c6123c38d475586361caa30ec6fb0d7e146c39d83070e5515ae25e856a8bc3117435285e10ac917d634a869f0ac916a640787848b4f21343bd456b8a0a1d0c29a45458efe21443e643cf8efe21443bc43638a2e1872194c6bf05771aa415bc4b90dbd066601d8198856b16a42d384aa841f1bec365872a8017063c2d4800a841b011405b411984361592002cc31023230e461483270f6e02446178005182e0ad40f185f50f16211c3dc82d4823308340028119182d08360488c2f000a305c0c2820f183e08dc1228243184a31045fa87970f3e21043c6820c841f02446178005182e0a2c1078c25000a305c2fa853b0f122fd442282490ad5083e0488c2f047e31042cc82bb0f2a21143c48091185e001460b820d851617d205cc25f1c421e2a048c005182e30a41068c250eaa1e244228795186202e461c81e3079e0834612823b000a305c614820d184a1d543c588470f4e30c405c8c390652078c130864505221e3442087c305e61c0462080910c9e177461e857d0a8908366188c29000a305c0f18185041e1d543c488450f360d8c1068c1f01120ada107c005182e061462085d5041e1e7c420878d0eab30c40028c171852078c14885f4817330c40028c171852078c0c282d9184a0a442fa8789108a1e6c3aa8c31000a305c61481e3052230942fa8789108a06141228363183d02d605a801101711ede61880050522305a3cbc5d5042117d60028c17030a17d229dc057030a1e5c0dc853b0a82065c3ad82108f2f06143ca8797108a211c3c4879d032e14f410845f5832e17240ca8575188617d461f47ad905a1f12108c08904211eae28084788ec31b0c3aec4bf0b961b823adc3e50f111d5e40187da8eab1eac10747278b3a15922f7c6470bdd1c561b7802a8dcb0ce423383488dbb0614044820d0f3e21043c6819a8d1f022417f46158baa36d22fac585000a305c016803b006e00cc61d8bf717e20cec239875c8b9306142bc829d032d15ae62085990baa17d22a2c2170c290d8e3cd8795041e08342a0800703710bfe0c2820c823330a40f18c30801701940e54009809a379a002cc29023207340028c25031200240fc8c31187a002c1958e070f361d543d2826104be193c32a8c41187e08ac5f880e5056f091c5fa400b800a309400585d3187e16242ea8c410b9e151429e8c311c1230a41958e190c2a3114380870905e6310c3e3868f0ec220fa136c6dd092e1b92005c11900160694614800918620cac0fc8c3d000a30940c481cd1c12083c3cd87550f4a1efc13082f30c8a193c32a8701188230fc2eb8614836f055c0aa802a801730a4618832b000a382453d800b01270c0c16f400b985204640048c31065607e461e8005184a06240e68e09041e06ec3cd8e0b0eaa) (q (ReplayFast.packedGroup 6 0x1241ae4e9f86ce214274ec5c70dc53a6e2e3826c9d3305c474bc0d501b200aa293c6370a4d3a5635f87289d2709fc3424c638142318a748c6bb1c7d3a3e2e185649d1b163c1c24e8b8fda202a744c48d07dd3a1e20388509d0b18941f983f1091a3a0e26681609d03204c3f486e90c4a1c6424583f29cff01741004e7d8b4e057273dc6a104d939e625284009bab02846ea4e7780920d7a73ac3ed19d21c62739c6a1118d39c625b86a506a6231a737c5cb0b860d7a736c3210e571bec3954e6b8fda1e0a24ec687093939a637487189bab13f42d387e302ba13341e2431f863e3752733c4cb0e311c6e267871a9ccb0884172435586aa0e6a731cdeb1026379e6f387d2900712d44014e618aca0ecc31683f89cbf054c0b84e53804204c2612c6c3028e30923cac79508d117ae2f587068f8f0bf472987c69cbb0dac1fd4e5b9c461f7c38747fd86ce0fba2d8c5b10ffa207272cc3af09d9395e25e874d0a7139562828e4e828705240a14e5390b216a40b34e51897a1d342984e4f897a1d0c2984e4d81a60ff2725c63707f937966f284689c9313d4291814d1c8f20146f58160879f0f3c0b04e3780e612fc2e58e369c8b0d0c1c483c31c871f943fc4e0789ee0d0c70383888ec70fb432d8763106939060a0802a9c7f1ba438d4e3d8bda197270bc4cd07dd36c62b78db082470504091475f88fa37f415845478ebe151a702c58106bd37560dd82cc985f023c05b4c178bda196a527c1bb040d21461d383ec909b09d41634847918e255c097835e908701341af484183760b1a419c62507d920b636186e0904701ec01f804308f520660a4805f80be12aa40ac357118d203640688151986078c681481583ce07c465f480d99de32ec0f58ce6900714042984143828600aa2f0c6970bc111d622e84749003143c52747ff8a1e20323bec45b0ef9149e28c8c2e8423143c60b41998af606620c3c187042114560f08dd48313062470243478312385a0b2c51502c906d60c381b484e7143c293418b831609ca0dcc187037108560c4821486730ce41a3434986720d220cbc185032d066e0c2819a87df14441f7446d88b611b2234c45b08d1149628785248e37144c38d41618a2a05820b3c51502cd1c76289871c8e33144c38c47218a261c821fac51107e90fce28883f287db14441f643f18a220fc20cac18503290036420800c8ecb21043b247bb90821eea3fec8470ff91e2e423878a8fcb20cc3f24491908612423acc84d0eb11f8e42687e289a3214426847cb8f96208a3b8c8030ee11d9e40187668f7b20b43de45479032151a3fec8150a8d13463ff84d08eb3200426844918ffa1242006c7590019382e09f81638a2a058a290c50f0a410d3625b850706991c7e289871e9533145c54c479783121e5a6e9c51b1ba51fbe28c87ee836306340d841af831a06ba1adc33b06b50d8619d83608d0b1184342412388c6048a0d5c18d035506b60c681ac8397063c0e545378a2e14da29ac5170a6914ce28b85328a63145c298447d88ba11f223bc45d08ed11ee22e847a876f0cfc1db435d86760d721afc33b06bd0fee28c83fa8a73145c29c4377867a0dda1fec51907f90fe628c83f887ff14641ff44018a321002398c51b0e611ca628d87288e5b146c396428383260a0a6d9c1931b6505be28e816e82d714740b5416d8a3a05b2395c51b0e551cbe28d872e97ef0c5470546f78dde2fda362c6c50ded372628e8dc89c7712fc2e286e082e314740b84e3986da12aa6d3c41f0bda369a71bc36b086a0e821f1c3ad07c538d62e286da9c6700f403a47558a361afc3aa4e31871612aa717c315028e0b2a612c3150fb5203e0a68a548fcf203c3f3478d8a2e30921c0c3671bbe0e043c687e29c53160c2e64e278d7e1cdc70fc51b0eab1bec3aa4e078f2a0dfa291c50f0a4530fe3508c3e8fbf1bcc37885648c03210c3ef45f78c0217dc2b2484f90a2144c427871a8f5f21043d74dbd8d861dee35186de8ad71dec2418481188511ae04e83c88713116c23542c98712057c164850513521d0c25e8e2d1b7215aa4aac2eb134915ae4c8856b12aa09646b6447588ea0d341a986169b73145c29a8531165711340bd45458a2a15123bac7df10861dd23d8c4fd1c0d0b2616489b28eff12e43d842c9871226a428a84f505d61dfc2568483090212bc2598db9136226944d58509069a38b44d687330e8226e44da82fb0592107c42888050a491dfe1c489a91b7a083c4dc86c305d613d40a6851505f6148c40289a510a209d43bf816302762caa6dec389135213d40a685150a4620144d388510efe36f26e8c2d104b20cb26dcc6a30d4229f26c2c18d05592f2639986bf0dbd2a061a1837e9453012c099420f8a361ccc1074479855a11e4157475f801a200c3af495b839e339a4aac2eb15011f4e28a82fd1b71127622d812508d911e602581ac871311e4282838914521d0c716849c8eef1f4c3bb43898a0a26444d487431c5a0e242b5c2d313490e2628287431c5a145c25e856b02ea26a40a986f512aa0c5470581470d86387c4c882570a2e14c406a80dd179213b4255833f12b637441c38389076e35ec616854b0abe07b40d58d4092b7264403e8e2718591fa642887e892ab1d0c28b856b02ea26a437a831917ee38a44aa895b05f23612716c6f50d461c3a715c6f50c61) (ReplayFast.packedGroup 6 0x252628c8517129a252c203894896ef137c26e851b0a2e134c59d822504562ddc5c28b7b1ed6191432a8b8317121b543898ee70ea53dae5bd8b7f0656174c1308f270f493da6019819497a73da45e98bb903ce2e3a7b4cf69178207ac5c64f6983c607c45ca4c2783ce07b46134f67897e01ea1c7c38f1bf93d962ea82631c02085277cc30d1df11dee3a2877a9ec70d9c20683ee9df305cc77c4f6181ba2fda7afc68105053cb601e80fb1e592bc620f8af09ebb10242078af295e3104c2128af09eb7175c3094e73897214247394f598722160402183609d7b102c75e4f578afa161436d4f55896610342904f53896609ca2f7c5690bdd3d4623f848d0a4220dc0b14f4f882618946c587190902122c2908e8b07d9362e42b88590fda212c1f6847f0a4119fe2e186e084df19fc1374d89808616041c8835e9acf362c6b386551b11185e2ee8589044e185a7a6cd2d19e619546944f4b820e04341ef4c219842352469b81dd183130867a581d103d230827a5cc3303a6355a7a4c83110153d1e284850b0709307600a8023016130462c3858b041507860f081e703b607cc60841e183c207b40ea8c1c83c307846094f45802602ca7a1c011004204ca7a0c00f003604ca79fc58903593cf60c781cb003e370a79dc777102126ae25789aa81f3028407c41e183c234ca79cc045026d3cde28084b50a6924ee49d8421085627f249dc943083e24ea79ac3f109821482799c4f10a413cc60248f2c9e5f03a463e4f2d811602ca795c04b08f93ca6025804f08ed374e6e985229e4f0f946da4eeb9dd6201a792c5b90c6619e273ec781014213f473e4f2389960fb23f3c3a70c4a0f243f387189e3f231c78f89569e43255c463811f1e3f01340984f1d89ae136417247d3842e08ba170c2fd05c21f4a630c0a118c13c6e022804908ed05be3ef871082a305ac0b7816d028a054278cc0cb019a00aa0d8c04703613c5e2d987cb0f253b0e09f814d05fa3b0c0b14f1589ce0f72789c15302d93c467618e0a9de73c441468ef29e23324414d8cbc9e1f1d243fa48178d76205a0b5c14f028205aa345c68b0f09048e0a781229e1b085c1184f0b8a163c26308871090431d9c41043f787ee1152783c03d01653c162038f03874e0fc2780c2f113193bfe10b82de8e5b139c3964efd8c4a1c7a77dc15505051a0e34182829c830514720483388360e9c1b388329df3033c0b64ef78c0e082a77ac0dd02d93bce1458c8c8df31be43984ef18c0e08ba2cfc04d07090e4e2618522870f0e4c1c384aa8b3b167c2ce84aa9dd71f8c1e447358afe1cd2774cee91dd5213e42785209dd30a3c77441b18b1208ac0d84eeb9dd633ea777c34307113bb604480969dd70a2c6634ee9853a32f2773c3031bad3b9610b822c9db7085c1734ecd897614d275cc37d1a35380670087a69d6b312c5f980ef18e5393e21585249c8b1cf41cc4ddd81420d0c6324c458d863b6a427c84f100926b62da826c935720dc76c41398a1618141ee41358272004c09a487381ba3772236c46d0f8b3b544d445a9897e17141cc446d88da26a43a789b488db26c44d4846d0b521a7e3a88eb88b5305dc3e289a712fa1a7c4dc87d30b52216417e86bb029a04fc3a5850518861c7c26586e70c4a26bc38885e90a0a13e47278e2d080610cc21789a5135626b409587dd8962391234fc7c510ea21cc3a58505097a1a7a3e2c177134e25f40a689b714aa3b32236c46d1361025604a802a8e6b15f4105446d8f8a3ad44d48ed30e6a26cc3a284f90c8a36ec4038de3188a11b4092812b134a1a8c158820b0b121f72622c7450c8a1a1c3ee820b0afa09b23eec6f502a60c1452982e50416142c1384735936625f46dd8805102637ac4d38de70e6a1afc4dc430b86161f723e2c9b10f8a26a44d989b712fa05cc4998c45134e1b0c1858147059609d417889a4988b36ec40387e3100a204c27c842b0c3a054c18289b90dd21aec38c861f0c4a26bc06e8171094e10041d283ad188a26b242ac30110a93b3e0d982528f8b26c44d489b3136e0bc44d28ecf134e3ae443a8873065e09d442a82c705be1a9c34c87c490ab1b0c42a82750dc20b1c15782ad0096160c0fc81ac9dc710dc31b86789dc31354298426784ce11e26ffc3091bfd374e73188048e7b010c1c24635867e13b2183c73d060e18d46e94edf8e9e3ae276ec74f1da93b6e3a788289db313bc2904ec3906e36ea170c2e10e3d1a7e37786bf0e522f2437187110d3e1a542cd8ec29daf1d4476ac30306653b4e3a28eb88e77170c13643118e760c441994ed18b5a197a767c81f1d9b18744dc4ecb895205c2715c1c300551cd66f389b9060e1cd242ac499092e0c043ed47b38f6a1ecc2d488551bcd28a635182751c560abc156811d14513b260dd82009d8f06f40ff4ec58b0a3b0e2eb85649d83178c2b24e8381823a0c1f84ebf84460b9275ec0c101e93aee06081609d730c241994eb783ca35b275ac9b1095e26ca759c58706bd1f4e0a687d29c8705340b1437786ee12aa3fec0c10ff911a627b8ddf1c8611a23f3c7e710b130a609f8c290d76124442a4e899bd61fa46c6ce8902c10dce1b980db1b193ac62828e2c9bc337842914eaf818231da756c6fb0e613aae1b583f89bab37544034ea989960f22753c84b0a493a9635e86849d471814222867a9d43)))) (q (q (ReplayFast.packedGroup 6 0x2e522c9cb8d178207545cd40039ed6000a2bcc4d309260a8c15289568aeb15f437045158a2e1474070817c8317193c13040038316000c04e8ee488e706fc100445781723da20c5c18b07ef2e1411ecb7b06562dfa0c5c4df09ba062c1528eda831706740c5823c84c71ba42b5423d8a2e2994269849312ae298c25784f50a3a288428d8a69055e09d46e98a568317137c26e82a31db5015e02a8598800f022410a4003929e2ddc1428b570006001c01781950f121e2c70e83e50f4e062c11e823516963de402b8b48847b2ddc4a78b570006001c142802f032a1e2470e83e50f161e9c0c58229011e137428d851709a608f412f82630646191422b8bed1ede1d4a11ec5190a3a038407483f701be090411c823d00a22e945ec81b505722f521fbcb6108ae09841958b588317019c0c2822f045a11cc2ba85791ef2080c1fb818b01d22d7428a8b528317175c7bc85190a36145c13186450c86164c0c585150cb22e7c1ea8b75021611521fbcf7900ce146424f85170926167c131864507ee02b407e80ff07422e045788f5d14d50fde4a483f68b3f0384079824907ee19143328261064e2f5a1fbc51d0a32022c06f80510bae146c28b86430b2606e45cf83d507ed15e65d28055037215046da45758a3214742ba808b00c2037c07082470486097c1938bd88aeb15d43478b608aeb146428d85d70b4a190c322866504c603a40798b5a88e72ecc7bc8bb10a2a2e64122824717562d5419380e904bd001e0018b57129e2ddc1428217045e08b40038bb3166611cc29f8b610a762e9401e857517ce15bc0cb85790f1115d602e81fb00f20e545f080ed129114fe28c851d0ae9001e28c851d1ef2001c5d88b2f0a7e15d45ae453f9ef214ec5d0853f0f4a15e61f2868e800f15bc0cb87890f160f943d38007164615e43478b1a8af3145c2bc86450cb200141ea80ff07ed15e6130832704922ca2003c56f032e1e2c3d385190a3a14fc2cf80070aeb022c2bc40078ade065c3c587a7000e15d4130459f8a32145c1ea866502121152003c56f032e1e2c3d3800704c615d632c8baf16b614ec5cf453f8bae146428d82470b4a190c322866504c2001c131405780ae08ec59e40578b2e06e402b8241166d11ce0838b8688af191428c851b0bc608ec32182410b26166c0c5865516be3dec5d1418b97423dec5ae4003842e000a003c32b17a203b45ac4003850a253c5ab84570aea2ddc11780030f121e4470e83e50eae1d9c0c5853f0af600ec239859f000e0dec3d783d50eb51ebe30a8bae800f146428e833907721d6c00380e101d203cc5ad808b01be01440308599173d001e131806b0ca2001c5d787938baa08523adc5190a2e113c3d7864501c2098a2cfc0670a32127c28b849306f20e6c1cf83d50cda1154070810b01fe01ac0298b5088e714fc01d857b0aea167c1bc859508e5167e3ad83390f9619442cf83d5015a1e4a3e5c75b0a32145c13180e10f5e1e4c20884271616182457e47af8a32145c1ea84508f27146428e87928eb7146428b851d0772167c13180e108a21d6c3c9cbaf165a17543cb821516b602045c1475b8a32145c210840b083a2bda2cfc5190a2e14743228651089e2ebc59685d50f2e08545ad80810af303ec5c144738c2a2c8c5d88395175e1944130832b1751062e001828500920f642c3835f06f215e42ca818a80070a140ca8003032d062e2c3804907b20d7c0c585d50f120f942394579850a0de42ca818b0baa00bc2bc875b0329062e5d8859f031516562b7864f0b2a3c5c0cb457986f20a1401781950f221e4c3b387cb0af215bc2d9c64f0b2a16ca2bcc5791762167e1c68baf0ca203cc131457986f2012410a8081000e01ac2b3c0e1016514fe30a8bac88e701241ec835f1b6a062e59183911761000e2bc856f0af614fc29e8567050a00b40008003005e00dc23982150f3e1ebc2cf8b6b17ba0a9c0c58bcc8b3f0f641af859f00122fa46c48b348b3f2c741c88b6c8aeb06143d487a51be60f940cc8195032e000401780370ace14f42b785790aea2534114821508e72eb45b38bb507b211cc2cf494d96622f9222bcb57129e2ddc142823508ae19144a687a91be62c660ca8b19032d25364a6826088af0a1459c81970f221e2c3ab87a7129a146428b826104be19440708b4708ae11541e8837907722d1401d8338967315bc2bc8b49169a1b545a74b198af22d342b78b490af62d14017803716323d6459c4b5796de253c5bb8285167e2eec5e1822f174e2da43c48e1d07ca2f6c5e2824504922e6c29d8b5697b717543cb821516ae001c121859917352f0e5b78bbb167e253c1428229178615d40cb87891c3a08f411b823f16ae2e6c5e280570b312f1e1978bca96df137c26e82f51bad2da60c2849f0942128c2498199032a17245de8037178e0f640048b6896632cc45b78beb17b63d662398f589ef7015c0dc4f279e4e1e227bcc59b0a32146c2eb86610c8516662cc81b8929f3dac4a74f778bfe15924a7cb77129d2d0604580de929f145c28e817f16e125361958b409297053427a815c9293146428b894b129a25242098609129d3dc626f84dd1ee13dce7b986e29eeb17142284f738dbe16d441d4ed9895e3b627b8c27505cd3dbe35187129edb0f9404b4b7796ee2e147b5c4df09ba3b9a5c2c5170a3a05fa5c1c05901bd) (q (ReplayFast.packedGroup 6 0x2ee630f8eac87df102c1f747fd883a0e9c3fe47ab896a1eaa5dbc1a9045d1c5619e8714976b161c11742718dea0b946ec8270976706ec5a847b988660dac25d8e450f712ec60dd81fe975f0d043438b2495bb0bec17b8adc975b1aac3068712975710d45df4485874e1fa4268848510a12ea60238b6c974f0a6c6a54ba5856a072a5c6c54917192e8e0278e8c9743012c0d742bd8f660bf415e4b9f824a2e760ce82b0879706340c8822c8393064c13e81c8878f0f1c26083ca973703340de824e973306741164b97851a360a5cac6af0ebd2e4e1c68e04972316240d74b8f8bba184a5c6c5530c252e2e6078f2f19ed2e1e24b849905952e160de8202970703041f74b8180b201d25bfc1c305992dde0dd824a96eb362c38f4b71880e3cca5b7c21d05c92db62c681ae96d710ec31b8e4c96d3085c1264b6781b600aa5b2c30714252d7e5af820896c7069c11a4b618bf215925afce7f00ed0c2618483308f23094c3c8825095d3101c5744b5d868636625adc41906863794290445987fa10041b584588df33d6c37c86128133146c37d809905c91d7e4ab84b70ebd2d660c682aa92d310644b44475896e11d25abc1a50561134e24b849909a51ee625d84330f712d566d28cb108ce365a5a9c4c31d512d46189884c969f06740ff4b4d867a117c2554b4b814a02ac01541b18cd606c41044b4987420e6c2c0838492e3016401e8078914f108c20f840912e11e563ca837e8fdf035c3f748a5914a229c01548b7916e22e40154b4786323c4a5a2c0d3086a39725a1c4bb086614ca59fc4f71ddd16560f38594967b13d46e94b3b9ad6359a3e3c13f0f8d2ce62588e06929b063c4a6428983d6309a137c28904dd066637487d4830b06140cc44df896a137a59bc6f518811b1613d86c4966b1894791871c96671ba417d856a9663054c28e86f50a1613b246cc3a71ec50c9646c8325064e339a597c30f0ded2cb63a28b298d46082a593c8d311a3232c2f688d08fcf10243f34b25896a14044634b19867e0cf421c80d307f526ae6ce8d6f0c96367a0f0c1e11841244e24781628163005c01280b1016e04e62228138921b1bd4388481f903e101c20c890c903f244c206890a82730cec19f81388f7b13c420383a71dd63b622d4c33b067a16a23bdc4b908ed177e4d581628b97067410445c391f20d0c47e459f833a0ab228ac4231c79137e280847689a706ec18982cc8927085c0d4822c88af16f4747432f8b36177c2b24003963a0cc412f823d000611b42bc84dd09be0b8a16ac17d0661097e58e825f05aa0cc212fc25f01c2172c58e42d58a2a097e001851b137208f4249859f050a170c12f8b3f171a2ee47b4878f0f7a0cbc22b82fd05a90cbe2698bc71639097e24984d30b3e2c7440f832f047a0a1412f87a91be61dec5cb481f8b86124c11e859f050a115c17e825f0f5237cc3dd877b05aa2e3a3bdcf691631115e11e828517762e4422b8b4289a7124c2cf823d050a2cec5b8845716f5124e2498b1d09a6172e2e180030a32145c2e5877b136626bc49989b7082a13cc2928805060237ac4098de7134d172e28d89b88b87000c28e897c89a7124c17a8b1d0006134c19a874f0e8a146428d85170a3a25f44d989b9135e26d44db84f30dd23d3c266856a89a7038424980030b3e264458e832f020e03f408581ff046e09145e58bb716c62fb45f180891649124e001859f13222c7411e833106662ca440f820903fe063c0de8b2708da011426984930daa170c2e588c706be0cec0538e0c964f000c594804509be13745934b29963a0ccc19880030b3e26441588b29020e1b541044b29963a0cc428b851d02f92c9e058808f05c91dee25084930ef52c963288f648ecf1d3c199459f8ece127c58e8bd30eb60c242cf47d98092161c3ec4b2380da3b1a590c6330c5e159258ec003047a26a258dc2a305c52bde0c9819105cd29ae2f3856494d3137c26e82e3046e0b9a532c5d7049d298e0238f3e94af0bec50c47658eca1e7a510c5c70ea5253e2c18a20847b253c11e4a2183fa01040d6475b83f61d6a4a7c3231709252626f84dd1bad24062d28642903f145c28e87a7820e05f229fc5a50395000e26e84df1dce000a26dc3a70dd23d3a251cf5b04a1127e24f84a3171a07a459244a383de078c590449f97722e3c0f28b2687ef0e5403c400389be13742508493042e0b9c24f82a50dc2137426f821705ce127c1518003170a2d940ad8b3a8007127c1158b8509ba134c26f821705ce127c15287130af206a41fb827b03263dc426d84a10a36145c24984a30a7e000c2b285e70c5e1e9a001c0030b4218c63188b7a8a7f146c28b88e91212241447e881f1201127e26e84df042e0b9c13d81931ee2000c0e682850942146c28b849317a608b411787670afa14fc2d08f3d0396003c00f85650b9e17e43a986df0d521f645c2849f16e215ec01d819b0f120f946da8ba703ca2c8a29fc53f129125362ab81c7005525267bc87af049e1f2e2d081ca8f5f017402c824e8f4f1d4c36f4791843238aa251c51d1305127e24f84a10946124c5c98bbd03c62f3a3b3c76717722e340e88b9a8ecf1d9c5c581e317391d9e0eb81cf171d1d6e2d0875780ba072a347c5d3042918c65ba81d716fd167e26f84dd0c61166670082648b27164c2cc8b8b03ce2e822ccc1db039e) (ReplayFast.packedGroup 6 0xc0c4344fad82aa3d7a7d5c6111e193ea66e1820a8b3b16742e64ded842e37b23bccd8d0ef13e9e0678b469f4b160436d4fa382e63e8618283309f3f12fc1d04ba18b1a2e827cec193031e0b1a6f6c1530df60c7417241879c3a0f946f68541030d3e6e303874112193e662be861282e30c8406e873109ce13ac20084a702e13e5e15b8a2194421b827cac2ad1bea231a7c9c6f5064630fc23642078412081c0d181bd1799294e3a28a529f231d1419a4545829a15127c7c19303220ba27c6c3c30c8e0dfa071cc5301c6300264ec18f0322093a5d3cc9d053e2e9a6a1c29d1a853e2e1478d4496df00ac0db8b6e9f13142c3088dce9d4b15941d1869904f63a92417c625082e1ba428a882f1f0f1fa440988511f0b122c38c4a958bda2a525e0c50317813e0e20f852494d7054c5354f818c0e1d045944ecb833a115c1004e1f8d7e1ce470f4e5d9cb21592535c3191bb129362178e5c8fb71b0c3ed471b9c0a20121c9c7cd07261ffc40984810e351b96765873089c3051c41f446188be118427084e314d51a4e3498c93052a3262349c293053e34222bbc5770d25001e2e980068d27119c3728a4d0d253bd62a985cc9b2b16846c843e18c120f826c8c00b0396018c255494f86063bfa3b8c227129d039e0738c52818f02243cb80c70ee21e8a688cd911a2214bc6ca4e75889220ce25d8530890f0c3477a41598bda0e9c27f86250dd2144c1b388331cea1fac24387e30eb205641e44d8d8fd237ac0a68d8c857b1aec15e4d4783a607946aa428b851632841468d4685170a6c1458ca69b670a9c6d94f7f9b4a0e7a7bec30306613cfe4028e478c4a3812241c14d1c8e14921e7cde109060f3a79dc14d1e212c160c6818f03fd252e27e84ff16090f3e0a683cf12953bae27a894b0b4e201c2924e6789f60e9c20385ed1dd6149207bc3f51e7603da6d0c0971c0637ea6c0c041035f160c0d74d7b9b0235ec3268d749b0319443278da097430aa45d04d4b882a3a4a04cc31d02a61bec28d8098987b054c37d8c3c96372c6c1004d459a9635141488d809a970a1c1458d4a9c0b1fa440983f08bbb17742ec82e49c031dec35948358106028a390c05d03ee01ea260cd3d1a92076c69a4377856a0dda246c6bb057d11fe590867287eb13c4210852484e720bc41a87e91096149413984c108fe0fb208ec11d02610fc61f983f10916399a0b0c4151c12201479f816082cf059c0b2848d091e133426783f519d21c82655c4151e5e38044028e048e531bec3944c9d99560a7464e4a538a121a845294f7b889a395a7bcc4bd0e7214d27b8c4f50a453dbe17d8f23902637ac7914f6b8e8220a2702c16702ca120c7024e098fd237ac7044e018f0638043f6847f07e50586292827309820582749c4f30a49385e20a8b839c2e20145c148158d4a12e440a4e798d8e3a4a59fc4b1167d25c607d8970966713cc5994c298a2630a21c0c40507011cbe73c872e9ed316ec36d4f658d420d327b1c2a51ebb1a043594f5985f618944004e8d827e3a32735c2f705f62b625c1c0c1082a3ab413984c5098211fc0b28e6b1705058624181609e7f13142924161818205841f84f3d8c82244a703c0c1082a3ab429282f5100a1cc46f587e90c3e381a79ac42b1e67398c7874f2f882a385a791c16502ce133c2444ead882a149470b88048c7f18fc200491386363ab2400cdeb10261c7438f84cf12250e4e17d87cd0f9e2004409884b072612223f7c3710fdd3c5e03b82069e1f20142924837906e1492784c6f50e8a3c22777c45704113b6e2f48f0c839309fc0e44e118dea3842763c6f51e1d0cb6168832c9d531c7c2458b349d3f088404d4e8f8e8a38b2746c6bb1885134e36185c709a61b824acc4b912b13a0e2e2839c9cff0e8c41d867e9c2f1fa46f580c102ce05942468e168c6b117c31a4b5983262d62732c0d3086239761d683fc9c8b18443894dcb8a32372a1acc35908ed38f61b885aa9c5703047424b6781ae2d9a703ce07082a3a0a704c0c11d06381e24683f2885b0eb42168eaa987315941d18c389c0b13142904d8d874e03046c64e018f0637ac3f688051e69379e085867a86d70dac2934de189ea37844a54ae9883e2ba26f2c5ad0cb52f360db8bcc9bbf0054013813088fb255c23e84b71bf936962c383849b3f33240e78cd69b3b0bac4e34d99884a09ca6cbc3671ea620143f48e869b070c4c6ed4d6b86260c926b3c2590a892b061758ac09963085c1254c278d5e1eaa5e2c27517893086094854697db19446804beb8d363a4a5f4c1a70459015e0ec805697cf0bac4e64be585d62722193cd13064e33da5f0c19303220b7a5eec6af1c112e562848b948a4f034c2934bdb82b6316a5ecc25117af01840e54bd58b0e161446347f1808a04ca0b0c7f10f0e058210cc2191c192f4e0ce87d297a32d2c1164bcf827e27723bec0a106861df22a2c2f7027e15125e6ce6500552f2e18d86ca978f17b454d4a8b8bda2a2a0cdc57b03352f161898efe975f3c6c059470787862ebc3834bc3880a3a7a5e0c42f0a650d5e1ab8b24977b13cc2914bb599ee303c0f28cc892eb02844ba46cb842e3c721f7c3a707dd026604c84ec8d5b1b3471c469d8d960c5c75645e58d5a1a742b2446b845e08b42f4846a876f37f45da835e81331bec04c82e50bca0eda5ddc40b1bbd))) (q (ReplayFast.packedGroup 6 0x114445e8b5d118115a618c892489b704dc43288d109e6223c20a851f066e24bc4318919074e13c42928805100e20443f488130fc61f4446b864509b623c435d82f90faa1c7c12b86eb0dda18a446183190b8e15a40c18d0e8ad316c42b685690785249619d83371b1e364c2b685b091af24bc3a98fdd125523462798dc1113913ce28f84f308aa223c4328017004a02cc44687010a9e157430984150142319c78688d08eab245c3a98fdd123513ce76e888f10ca01fc279841506760cf42ab801f0a4a201440387e910261f8c26d875511d223e44848e91074e1ba47c382f51352187c10b8251049a02ec0e588d90b8e23d425f839f03ee11aa3aac701111e2194279841500fe149440287e909b63f8227fc4bf073d136e4478fd117ee12fc05d888d11b2222a22fc1830f81103627884da826f103409b8864881b223c20a81370a3e0cfc22f877b11223b644028813081a2cc444e87550306187418288a10dd20bc443d8c25110604e427f4755867e117c598889d1db22014409888f0f82220c5a380bb06323f9445086e90faa3a0444384ff8ece2262206c88f082a1dec4488ed9100a37ac00b8029026604dc28f8025003e037c438817d01823cbc0a68c7105ea3aec095813b027e21ec3ed88828273189435d8718826f3fac28f8fe30eaa13fc09b888f0aba155c3bd813902fe3d544028deb0fd2235c76e864311322284191840d1d09235e2098edd1131103605d8d8308d904e63aa851f1fd613fc09b888f0272100c2228525100a228444c8f590612221a09cc7551fd6223c2ae85570272190c44c84131a420f8631288a0827304e47eb88a1113a222c599840d110e1d3c69241379fd6147c27f8755111e15742ab83e1124a235c47881390c8604da492c14d11e624bc4928f1105ee24243a2890d11a904de28f84ff0676235c4ed88f1026e189473988e90f9223ba46bce63100a3d5209bc33b002e00a44ed88f10c4a39cc3a2850b1d1e23bc09b8cb511ad0f867f5814d0a3e13fc3aa888f0aba155c1f086431fb6295459989db11d2104c1818525100a3a0405d8251042e23127edc14d1fb623cc292813f100a120c6f580bb1c160bd4128821711a90f8619d83e111aa0cec1f0814d14aa23127f5cfe310e132d60958cb49fd302b439747558eaa1ccc30e889d1fa70bbc443477b8676005c01484b90a0e231c7e985070ef5146e18d86fb0a360cfc22f86cb09d93f9e6e28413106d3f8e7f18fa69fcb1bec31a8bcb10e93f8e0b98887067e117c59882ef11393f8644e8f5511062284402881303313eae0568faa9f1b142419d801700523e3423b4eaf88163aba7efc6070ce53e367ef88c689df104c76c88090c02201c3f184ef09660d9c1d383431f1a365a7efc6af02610f8622280ad07c12d6e2578b5a9fbb223c2ae85570c8a189432184551b513f6e206841312223f5c4964d45900a2dc2187c30f0665350e6a28d43052a351245bc33b002e00a4012801f116239cc45b44ff89ea13fc27c8fd49eab3d54292888b0806104c2d4889892430cec4908e7312553f6622385a88f1b12f43a6878c9faf112c2d44eb99d7234aa492c33b124a39cc4974fd5867624a4739891e80ff1afc39b807e89bf0cec00b802909be2c947e9c6a902612d363618b4c89c31bd431a4315862a138240bc2f9102d18d628e81530c692d3628b84bd169936060fe8d809fa31b0c28e8147169939f60a68e7d1c853f3e27184dd09553f3628488c69f97140c2984b618c062d827e4c4bd0e721b6a7b1ccaf02b6319272dc58d1ec51f960728bee878b1f941e245478a8e0cec73945478972396a23ccd8508f10d161a285469f27078c6aa471b8826189438d4f7b8b8e19ea6d0c5971b411d2e4db8f7b1f3e1d2c7c94f9f935226dc3a182eb1d6226923a3c5050e8e12f46dc4f7b8f7e26da6dec743097a36f2754c1d11ad11f2640087c89d3b04fc3d9848c987b12f43a68e9c82cf105c0b34c3b8d521eaa3b9c8130fd2189420b8ea8863b102c3b9416785f618941f880c102cd05b60a98c3b063a12a461e816c9cc303745a3482985de26da3cac1751ef50c7e0a386c3063d1de60a687790f61162e25e8dcd088e1714414850104da12942c5473d831e0634100458b87323e7c2c5873c86ef129435e8e608427084c1bb444189620d0c20283670f290e3640187ab164a16040268b93071a11042e64db38d0236ca7e3c4d70bcd3f1636085b50dc53b1633d8ec50cf11f0e3e182509f87088c174470b8a12117473986a10efe09b415b833b0b0201346ef84a10d821af408e85650fbe1c2a67eccfd19f136be0458dae9aaf007c014814b169935466ab81e71aa13f060f28cb69cb739cc35085091822396a595cf371656200a315c6970c551c2e709870a9f7f010c759432d894a1b6a12bc257065937d66fa847a90030bec40043f18f0e216c3c187ed018218941f84ebd9d7a2cfa795c04f1e553ef672084aa87e70d9c20883f28e371c6c76c490d8a1618444864fa582ea3e9a75ec7f30fd22f0a423c501096a1aa45928fa5108d1cbe0ce8ee48e5b1cb43974773814236343b98ebc9f4305dc7d04fbb8d52256203bc03d00ee00640594fb98d7e1d725ddc4fd01422eea736c6bf0e7239b27d9c13b1f653ede70689569f6b060c5a34b33829a2cca7d9c3191cbd3ec63518f889f5f) (q (ReplayFast.packedGroup 6 0x1afc6e08a470df6146c30f8635164e365c139850d0a4a119440288070fd21f8c7818e8707860f241b48083006a03143b787d7069215b432d82ef12410dfe0a9837f02a6187428d89a886ff3be44844337826e037c086888d111e101c27883a7066e0dfc35d8b750d76189419b839f09660d9c20384f10a22148442788051012131c3f488d9092202ec7d9439f88a222621bfc95d11050cde4ae8fa711060be40b9888684e3101c2788481091614847458850821b04dc447855d0aae09c4438810d122e104c19b8643123618941bf88051cc6381447680bb1b06232a1bfc4f50a490cde44789170826187471088f912323a4c4028deb119637144768bc505e2236a086c13701be09c4086861d1c423f4c18d861d0a3e24140bf8324821b22642ae85570c86223c438810d066e101c2788525100a0dfc7ac88a086ff101c2788525100a1fa478180bb1212398c4748d8313510cde1f0888e821b15742ab864310e22284447840709e21034312810d0a4a20147028e63017623c46c188d2821b147c447840706760cf43a282731a62366c6d4810d0216113c63784bf078237941cf427181be04dc44780170052009400f8fd7103e09c422f83eb115a22ac1d3836709662dc4402880710121fa440987e30c02236405d8337114a360c45143378ac222ec7eb88ab096613c442e83371dba22a43ea81990dd60dfc45b43eb911e04dc06f8fd7103e09c422f85111dba158426d83eb11ea23e448488e906ce12cc09f82fd0d762dc44028deb0ff6132470543eb826e037c7eb881f07d6246c48888f309e212cc29088051bd637121f5c13701be3f5c40f83eb121623ac2788f3287d70bec4478fd7103e0cec19b836709663d4c40288071012204c7b78e630fc618041f588ed10be13c4279848f091238fc37588f11ce623bc1bfc343078617bc1bf44f39ea620146f58e4289df07c40f58c1289b7221c2b08fd7111622847a982fb100a3c8c05d8d8310e9117e2288d97111911467eb888a84e3223430f8fd7103e223c6cb888a81eb12cc5e187e91a89037e09b888f004a007c432827101be117c07a84ef08a2187c447841509b61afc39b872b05ea32ac45688b91e063a2c6a544db8c3e223c20a8161115a22e445d86e909b5114620a84511172158449785150ece241417d8b8288a3114427988bb0ac31afc39b872889e713cc20a8e931b1a201228ac41505ea2e0a279ce271235114627784150dd211445c18e930f8e0bd417d88050fd213cc6ed87fd1192231462289a889e710545c182fb1dba23e2277c415018222b445c8e2711761ba426d861f08a3114445144db89e20e9c6c58f870e322014240852088a3085c00b8029004a007c6c18251114a0bd474888591096352a07ac45f003e009406f88650a3e223c19d833d09b6114425f85c5073e019c07a80c10e0222dc4568017004a02cc05087bd0bd23c3445140f58e02105427788ad116e13c42578521014220443bb80f489df1d0419d8e73082a13bc76c831d100a382430f8fdf119513be18e891489b710542d484db018231dc3a0851f1daa060226dc7010676005c01288ad116e22ac1a180b318c5117e4478865082a147c19d833d08aa117c26d870109e6030445688b5115222dc710825d09de3b6445d88ab1016189425f839910623b42279c4db08be147c22a801f004a037c4478865082a15742ab851519161ccc3218c890c4a22ec279891a8a2b147c45a891709e7060475744db88be147c22a801f004a037c4478865082a15742a7861309b61afc37d84f3190e145445a891709e2381a28ac4150a2a2e0c0b082f51771145645685ed117113ce20a80c1115a22d445c88a91226097430f82730a29136e2a7855d0c26147c22a801f004a037c44784150eaa235c3a98da71916030445a445f8a3e115400f802501be223c432855d0aae117c30e864309b6030445688b51176103445c44db8a9e15743098415190e322459384db116a24b449586e90f8e360c4ed44db8c96320222fc7450a3e115400f802501be223c43284150c3a117c06088b51fba22ea22fc415191509c609b888f09e6054c468845f1dba136c37a8153060a0b9417185610052153c1388b2d1c320a0a26dc92f123224ac1d384f11e9e1b9c77389b688bf04dc46884f3111e219420a851f0676005c19e802508be23e448284f11ce623f405984af0142148440388110fc61ddc5dd85c311ea12fc26d85c5073e019c07a80bb1f69136e484888f0aba155c22a864312061894634445f826e23444478865082a147c00b802509ea02cc22f84db08aa16c429288050ad2245c47682f90ee515a620a851f0ad116c600b80250166105428f891b0ad302840c18c5689b704dc26d88d10ad229ac46a456989b6147c22f84f510ca223c20a8525100a204c2b488630d760be438f4569826e136c27a888f10ca105429288110fa2201440987410c8a147c22f8017004a02cc31486270b6216b443182f90faa095c37586ed10c215a2431ca6b118916c63a08017004a04dc059888f10ca105428f85b111da02846358f7518d916c644786270c5204dc27a8865082a149440887d1100a204c3a08017004a02cc17c87d504ae1bac2d888610ddb0c6463045b18e82191409b85b1117e0c642e389248b631d043228137067639cc4478865082a147c2b485c50b8e) (ReplayFast.packedGroup 6 0x166c12944c99f220c8c264846c8b732cbc509455d9d8e283a29dc21706063c7416f86f50e8a1c3c7d68dd889f72d845e9429981be0a621e3c235045a2f545c740df9bfa037a19ac6250dd213ec2f683a71f0e1f84424870685333ca42ae8b6d08f9024e0c8819301250a1e02381ae84d30bbc4e5423f822a00f408941ad89b20b9a019c033047e3bc40c68607046202ac3a4820b1bee042c37880fd0cee05bc0d68b6d0c5e17920d6c033047e1d2430382311bee042c7bd41ab850e0a4c65340b7801e006405b403380661d240d587491cf506ae191846d0669061e37a82e682df0cfc1e340338e9200cc19a818d0e6a0c8c23685090d3621d4302816f03560a642dc85f70e2105be0c6873518822e5409787df0b7206b2058c84f049900ce11f80b11bfe1d24191864501c20cd423688750a121a6c364899102de04043ad885f006634ec6a08c7f10ba34e2019c3230066357c6418d55052214ea019c64504d21ea43d28df307ca21840198797000e061c6ae86611ab500ce0198c5e90c33134019c2910065217e6b08d6d190a356442ec269030e1e92364c85d0d921d6c42f8d6d039e356242fc1d11f2521766a68d4103de075c60d875b1a7102c63a48323066a02c4083846d0a121a6c0b78991103f1b246a68d4103de306a364c6c9186e078c61646c983d23ada0b7c7350b7207fc0c785f702dd0a660c686c9035508fe6fb823f06460a6423645b784f2186a21dc6330b6e19e2196c49506590a660c884e0847f1d24303820b03220ccc11f821b0cee19cc21d801705311fd633b859b0cf51bc60858de70b3619da34dc5090de21a6c38743c7867a0f1c00b46058e921fd42228ea30c0a207a427c637002e2c82013c015004e04cc5ac481f865e19da40ac6a313591b262dc87de8beb367c67b43c788760fea0a8ce9702a10a8620d8343078d0a662da85f4852f0a8414b829919410a8665682a11a990fc61d383f08c7b190c19042958c7a1b24489428f80423d12146c28d050e20541488295197a2e8467d428d99f233f4146828f19262e84684481599f20a4c648468385be1a0c17247fd8ffa32fc14d8c928ffb0a441498c8c8ff71fec14e8295197d1fee6848291198d1f762858e448f8f09d40e182c68f3b1bd45e6479184f61a123c1c78303d207bc69f47839ad207946a44777897a14ca3b9c41f182d0ba637d82e88edf19243288cf08eab04d427982ac8e5b12fc35f87371c691cae59288430f5503ce1528b6c81d703ac07680f317e503ae60080eb18e51ca66768c0501de315a34ac6950d091c9e25c84aa8e4710e472646e597421b92390c12b13cd17860088e528b0316042bf88c6856f13ac26b84b9056e1b8c2cd85e08e3b10b455846ed9cea05ea372ce1b0b1a380231ac04b035d18a62c48585068d189e0d0822d045e183c05945f185de1d2a2f7c74d1d35175618c8e988ba30a5414987848b87192c2e883c10be116c610081d5132116a60428f6c806700cc0f18194831707c40c5458b8b1a1b822bbc0431b4915a61bc807c80d7014c074806a8abb37f45d088c68aaf109c2158af48a8f06a4119453d896237ba28dc125167d145628a8423083e259a28ac96508562bca1fcc4d507f114467c58d42868f2e9c1498291052a327a10ac53d042906d60da8e03068d13de363872689e7047c099439385f60e4a01cc0390aed120e27a848289c31d042a3444189ee110226dc74d0b1513262858f08898f13c45ad44c18e863ac2245c6bf1f9112260208720890b13d44a543e18dfa0f82240cb19002d11de1158a6288bf141c40a4451993a1e42207c4171c550fce2888484857b04fc15e43f189ee1f721f5c4b31b310f863638bea87931c6467483f2873f342c67b81ef07361d6c607439b99ee342c0eb8cd681ef108407b437f838a0b321b4c6fd1cf10d662ea879d1b6907ae283835883ab07ac0ea84c103ae077c69f41eb86d235440f181eb1aa50da669a8d3303e234da0eac1cf03aa3aa21a4c40712e50cde49d8941142a108c4fd43219e9a0c84325864f1a4d0c86678864719dd0bb66988d250c9234ba0b8c30501a23c4a094c3210c82037439681710e461b9204fc4f9013e04a40ae427382f614da09bc3a708d5037e46382a908ed031628484e0802f005c43880c51dae221c06f81371141037e062801701be0bbc44c8273089a395444e427386460cdc44e40df818a037c1918017111e059c139833710da0bb44358bc510cd0cde0bd87be84e7223c17d80c501be2d3409d827305f6390a139c625097a0cec19f833d0f061e1c3f6885b1dfa1c7424586e9166a100c204840f1caa24644878a990a063d2c1cd40df81be220a09bce1f018904360a6816481bf031470f80c5111e0bbc06f810d125e1d0c2828e2d05d6239a086cdc50f0e216c17b86bb021a1d0c2828e2d1dfa0bac470410d9dfa24aa06fc3231f3e2274041c5051f3501fe20b83f0802f01fc06f801705de24a453588ce802f020c086886509be0cec00b8025113222443a6878d1fb202cc4468ddd1115043625e8fd101be020c447855d0aae19147368643021a2194312841711060be418c8d10821b0bbc497850509c1037e0628fa1110d031603f889481073e9c03f8175112901fe09b80df021a0cdc041807f1141020e446837f02a6223c20384f1074e057c070851f1142))))) (q (q (q (ReplayFast.packedGroup 6 0x17c43888f0b026a29ac306817b0dda0d6c0858f6313820d0c4df412985d622ec23282c1025209641898a29126909664a0851b128d04a619188bb05d60b040bf8d6b11760bac16084f9062a04a44d389d9130226ec7d58217095e36ec3e4814d05f6236440288071012187c312856b083e3dbc3f1860113aa132c7a8846b01762eac0ce89d1132a16bc540412985d6119417c8383042e0964094814d0a8a3c4447788f911262254478819d11561a8c0098754825326240948dbb1056374212cc383042e3eac17c86bb05d613e412c8129029a04fc73182e111b23c4462187e10ca226744e384cb033a11aa094c97f0d4604a21c1c9b31d8625f218aca19131e23544ef42c18dea0c8c0a98a6b0632246418a82e30592126425485dd04d60b044a988670a190b06535865f0f6a2164191891902760c641c180cf05f21aec38f82c10c3e3b3a32fc84b1b7626ca2eec2c9118a143453c451b926e3b0c498412990de21c44bd897d0252167a286c6f51f1e1a8c3c882e50dc2088c22b438394d626e207cc423096201a42d7834301f21dd41c1449d893a0aaa0b3c81702ce0bbc28d448183ea197a0b3c2ef14360bbc45d8481102e287c4a289dd05d6272c27c825d0be21aec17c84bd08ca0c8c10b850d02f626340a68bcf1cc6059c2a28c430fc2282416884cb178226844ff819d1169143617c889b113a054c18c89211dfe1b9c37f87d510b61f446e889a10bba1432475ca7b0dc1177677f8bd30bba09ec36089168bbb3bfc13d85dc815302a40578e411d3117765e985dd11d524860a983191bad247e1758aca902f120445d8816921f0be44c6814d1e22285a40bc32303061d4c546448185de205c240851b85d617c45e289ca83830704100448191760bbc50f89dd1436205c24086bb05f23e944c682eb1cc60b843e687f30c3e189444d89cb1ba228244d089b701a6293471b88f113fe146c4fa48f1842e067445582790555205e45d82ef06461d4c40b895d0626243a40bc9b7143e285c2578dbb100a37ac40988f1102e37144ee48f1842e0c8c0a980cf063237245f082e50d0623a437387d511e123a610b8153019e0c6448c8dc904960b94128814511d216941d1491b9666277240bc989131e263440b89809233054c18c883e8efb12c43be49178c1e3dda48acbd916d124461b384051671243e0bf83269217370c5e9490986460b22482c09b1c81240e1178287046123f61178ba9046123e64e382cf13b123d62328135064605fc4c0897f02560b3c64948ef91de2762479ca5d14b203d452d48ef85a22672109c387042520f63208017107923b616882cf14a123ae22b8ecb0dc206fc41d48d5829a2352345c12b0d15239e25f86da9177239c45d48e99696124a473cdc111c30bbc6f689b691b704ac4dd48d993f63c444e948d785de27fa46ac2f71e21234e17789dc91a30bbc50b48cf88863f2a465c2eb05de28d2464c2ef1489230e1778ada91830bac1778ac29177388445d48bf85d626ea32ec41f0cb922ee45d82ef1c3e285a134c2eb04d122ee45d88bd85de263245dc4af1ee220146f58dc505de26dc4ee8bc511730bac4e548b794d62a2245ac42308d522961758ab8911f0bbc58746ed8dda3b323a4c70114d61d2a1d9c3b30bcd0b2e36382ca8e0f107c20c8af888b30e8c7e1856488ab195468e40999dae02620acc40902b103de05080f682e7116422a40999f5e0262094c21704f222aa04cc7490e0e229404c884913ae284444789f9141e054c77c893f01420fd473388051406204c09481731425143610b8bd3033a184c2c2822d056201142794099961e1c1c4528305111e14344fc8099162222d43b38b0c916b2b5435d86e902a63be449f80a1123e0c145f084fd0bda1f9c58480dd1526397c10b8ee7093212a40a288ad84a2092c37f85a51cfe14fa04cc1531df224fc58789f90df604a418380991dce2c2422a8619152a102c5ef48a59422261c452870794221c1c1918bc508da0c22455c19d16462f42454c4e709d23b9a447ced7111d22964eb861d101e284a451cbc5152522465358a92911f0ee40b88a0c879318941e4488d89ea393a364c1a70285075636481d4814f029c1d8815701963a7a445c0dd002e0c644458be11d2d222e30480af16c517a62f48bd290db3a9c3e7458b8b06162a435cad916662b5a2dcc2eb157515762008016899302bc5f4442d85d60bbc55e42d585d628c210dc5ff043608c20b8c42d02e2279c16a860482e327e4216817114220bc44e282d5978a26c20b8c4f50aba16e416a8bf702e23d8405d85251e7e280a16ac51f06020b547d589b0885b27e4264842c8e631afc3984865815a3c32431c2ef15ad218610b8e5f04a2092c0a2853e90bf02b42498f771e19217606e87a988021e5e2538e5e87a70f4c11a442d942210b417789e6885b28444eb87a9141e10b40a981711d262014409817314261bec42e4173860a1aec37487190272187c4d88797140505c62158413127e280c0b98170885b261c216861d1425217677389b08f531ea44c38849860a1d9a3d4c9d7101e2d923cbc0dd1bb51d26508870785e22712264c9f90e0e132239aca6b152d1c1e7d889b0885b1aec59e82e10966187c31289f1085a280a264c4c90e0d1c3e1758a9e8e0f18144f346f194d626c2302c2eb1389132626489f88bcb) (q (ReplayFast.packedGroup 6 0x2c4c27a841f106e371205fc0bf0e920662267cfa90be10fee0c98d84833300340cc80be865f10dc06e8ee11c9506661e6826909be14040a986a90f5604bc096819909be0c6435487ab025a04bc612850102a612f428e83fb093a17c45f08921042e2f4c74b85d50dfa12a40a286e10b021f2c197825487f70c640a985f117c2248410b80a91d2e17542738904879b0bbc5084345863203743cb83fa83331e343a68dcd108e1cac25485510ba9031625c86a91f6d02fe1e680bf001a066419180c5068a0c8c0c187c1116d0d1619184cf018b03143bf8e73068a377c2f0804d0a59133e17c893f112205c41fa8805100e204440985a70fa21f5412b82eb099e27144d887b113361a8c5cf4199817e0664177832303061f044ee4199817e00341e6819905de0be419181830e2e0c6448c8b4701ba035468980170ea6226c4a28a091c82105468689b70cde04a445c450d82a60c6429e419983322304191818309721aa41778829124e24a406cc319168e035406c86cb1f6d0666216893f111e06646128862833305c41fa88110fa2201c3f188051026108405082f90faa066412b82eb16a626dc53885e91579132e0cc8a10879b02fc28e800d02a6132c22e850d1b821bd428486a10efe39cc1a284ed024a0d041758af70e262b144b084e1079a13d45648ab308563754727453d9f1e3a62296ce411231143617788e1143d142e15a84f388ba117c28384db87463972269c6c114f60e8c72c43d7880e0f5c78244cb8996370439a44cb85de20a46f68b14817f3e9400680bf09961dfc739804d0646031437a8153019e0c6448c8dc91f1e05143ce44cb90520bbc1918269113622744744219825a06744558b230431131e36184b91f2d11a635484b914420aea1a2c0c50d52054c22e851d0dea11a42848344817f1bc4216832305de248c05f449d88ba2f5470a44698dea054c57b851d0a12054c22e877f1ce6013435084b906b6373c7598e1317aa29ec2b284418b761b821ebce8b0a490ec639986ef187d0e062f6865c86ef063c0c8824a868b39cc1eb8dce864f1b0c15d431582e22c3a170c0ad01920ec410e87f68583005c78c42bf893a0ab2100c0cd1e322d2c0d38ee482cf29ec7b9410d8d821af45b0407d8c122192006c00d00fa22ec191810d0e82059c3a3816f04021b0c7b582c105d6271c4df84c71c222702100c8f51b3a12bc1708b3d11b5059e3a0889f11420bac4e686a3102a0d6c2fb820a821b01f445d8167021a36ec4028deb062a22f40a682fb02c604ec5f88268821b22ec006807d02ce13e419182010d86234425e878d0e9a136c6dc8fc50dc61b7c26a85ad0d0e22f417d82ef113a27d444d89ff0a7a0bac22087f3139628246f5883b086e043431680bb07f9080645d800d00fa08040b383450f1a1d3426d88bd05f6119417789dd179e27d44ff89a10d76398c3d9834305a20afc3f98d870a8a073c59f8ba31d42056c62e4201801a119419388bb00fa059c18a88bb02ce080445d837702cd0c9e2e38326862b147c18a891b1301080600685c708ca0804193c4d306263b2472d8840840300342e3873d00fa11941918345097a1d342f78c3d1b723b8c7e286bd002e1acc762858d0b0a14b41008673048a0c9a1bbc00d0b8e01f45d9873d068a12f43a685ef1dc63f143538699002e213c3398b610be10d16461831585de243a169c8ed14be0b4c550413d81ba3722041c2ef123d01f6006813d00fa020c2f8407d801a04f4134878d09b61e343ca834511ae01f427c82ef128a27d44d080a109620d0c20e806907020c5450443458e9a1e3425e85c71d361a1c35386e31f8a1cf446b82ef128a22744fa80a109620d0c20e8469141210dc1bb4315886e0012160c6871d363bdc164413d801a04f4160816f0e820b840958a6b13490b863c286871dee2552160cd9d112622543a083230d460d6c10585f71c46126448c416f86463e043a086a31d360b2209ec13d04d1059e1778a1e827b003418c813d0646060c192413d8646033c0b780bf817e20a2094c217034e08ba05fc3191dfe064c47440bd8d760b8201fc35b0d46142c6e7860b1b8e17ec53d85bd0dc10036006803f17c9027e09589c8807f00fc2608166807f00345f2809f001a059c45d846509e600fc50e409f801a059c45d82eb17ca287423282c1007f09744ed82f9142a3cec4c5400d825203840b38323001a1efc3a4817a801b04a445d803f068a36746dd88070b4e201421580e10646060c18a831305d625fc4e6887910ee26940a682fb1ede177c10b809f017e02f409e8cdd001a1e7c7764315895e0c54175897f07072cf44dd4345807e059c5358954807f04a40b388bb0a1a119401f825d862628a201fc6a304ba13e418a85dd1b7610ac40288070b4e1f8c01f89a7110221f44c08f89029a0bec3e4856b1ede177c4e9809f0c42188c26586eb017e02f409e80a1068a36da01fcdbb10221f4425780e10646060c27c846507060be46e9803f04ae25ea2eec0e10646060c23289d9131226cc2a2803f11dd14360b3812909e7038419181830a1900fe3518b9d033a167c2798045007e08b4192823703fd14365a38a4902a629ac18c80dd093212a400b850d1211146e1758a3286b71bd435e827b0d29096635d862505c104a60b3846506461bd417581290e861efc72a84c10a0a) (ReplayFast.packedGroup 6 0xc9c3a1870b01bf1aa43d5812f164a140425e83231e6e200c376817b119e042c06f8eb3046a17c20b1cb2508721124221872b1d662e4c2a4854b0c79047635487ab025e2c9428084bd0e723de4245880302f6233c5c94083807e003429680831b7a1812041c00d017e00fc29685050e86020c71685b88107261c19187bf02f6395421c84c11c3e0bac54f8abf04b22ad201fc083007e04743bf81631bbe13820b1c741166d0476041803f001a05bc302403f810602fc006803f0332058c175877f0d42142425c8f211bbe39cc19d804d0bc2050c08e845d07c226947c48dcf030e3acc30b8dc30ec216ec356899314d2164a0b1c03f0b7200fc0b181b3041e05c427a841f0a4a20141758abf14fa3dbc40080bb0c3e360a0d9c03f05a9066605f8083001a00fc0cc81b307621dfc739804d0a12117408e825717ce2f9437a88bf09ea0bac7998317083e372c4e0425785d625fa0d9c51b158205340d982d305d62a846b38a5083671bd43bf8e7306761a8428484b905d61c4c46e8a7f17aa17f47c4884314f61d720ccc03f114a13d40b882d50b72107c29288051bd637143874163914a00fe3518163033212e4284877f1ce620b47c68581025e00fc3518275065211e201fc77f025e12e4351882d1f1a39cc73786a304ea361401f419984ba058e0cc82c702c60c5417c877f025a12e47c684f506460cdc17d839306b6276c4cf8897017a0b4412b861f1d3a250c16481b30402085c127435b85f6053427a856b0dce1dfc09784b91f1a39cc28486a306460b243ee8bdd1d662f542fe83cf10fe0d6c6e18a7b08810f3e1c982fb1e66374420f8998866f053427a89df05ee1ffc4d18dd114390be635182f91316260437a84f5064625ec6e882c90f9e1f744258f8313090be64c782f913010c56191817f062a1dfc25c8f8d09ea0f3c1f589db112e3ccc01f8337043226d21f5c77f025e12e47c68e730a121a8c1f5887f134e373c01f85fd17aa39bc47543eb8efe04bc25c8f8d1ce613d405e8dd31e66194432684b307d63d94444803e87d739bc67743cf89ea287444f89df1b8a37ac4028525007e107c50043158efe39cc09784b91f1a1424351886f007e0d6c6e78e6f0dc21b046e1897c82c70b1c0cc84f502e2058c1e78e6b06290f3e51b8a3f1486288c20f82f910da37420b1c199058e05c427a81631426283c4eb841f1e65058e0b884f5146e28fc45888af14861aec20f82f90a4a20141ad88130e3e3bf430f8a3b02c628aa163c6ef0e66310437b82f503320b1c4c38315829a13d43ff8a0f13ae37444cd42c782e213d43518fb917921c1c2568521100a37ac4c38dc513ad0666351870106463f540cc82c7097214243bf8e73105a1604097831505920ca635182751b9e3e2415685fd1d6606342dd8ea4862b1dfc09784b90d4620b428485811ce616f47378315119a00fa18ac59f0fba064c3ef42c7914606663808fd51c420664163814d062a23bc4ec8a151ace267218ac2c715ba1dfc09284b9062a27644a08893027e39f401f89fa862b1dfc449821913650b1e3bf812f1ce6142425c86a3116628b41ad8dcf1f12370c75986c10881066671087011faa2c3451e891d15aa39ac5888e63017a1f3430f862506b637445848a6f1526058e48586c1037e16f471e40838106058c134416584ea2d44189818f08b1058e5e288288107059405f800d02c60b1c46588c109ea0bac177842d11ca238c4af8aa305ee37146f5880504222abc0cc8083017a3ab41fa861f0e3a2ada0ccc6bf0e6e15840cc872c858f02fc0b2816311960b1c27a831505d60bbc0418ac712be3cd455143158d7e0bac17785df158d0b1e0b188c083330b1c3154163817e0594006819905de0ca445e814d05f62f3c0b18deb0f0e201442d83150d52234427a85230a4a25142598421079e27d218ac717111e132c18a432985de0fac1948a1e87d70bbc7138b14879f0d344ff4199817e05940cc88bd05de285c27a891b128a3cd450d4199817e00340cc882905de287c35f86a909721b14370831b1796244c5f0858110790c9e05f88bc82cb059413442c789721a942df86da857b213c3e1426b842e245211ec2f107d5059605f852d058e389c25c8323047a1aa413586c3064e20b42638e3b02fe16fc33882bd022a045c05d809d08d2049445e83cf029a05943c085a702ba20a4056848482cb053452b816488d31aa425c8fbb1cee11ea15ec45d1032208a135c52d017e0b1c713826b117a13d435482ef143e27747998b3d096627d41a689ff080e0dac504426b817e14b41638e271192003456e814d08d223bc1778829162e3f544938adb179e085c3d9848d057a02f435d81b304d6187c621824f0dce08040aa82e688d30c8c23485c70e7a1b0435e82ef10523f5427d43298e6e0ca22efc2eb05de3cf427a8aa31fce2ada2eec2df1df60b921f5caa1101e2b12163c2c704d10c5e27a89c31fce26ea174c6970d4a14f2163c8d109ea14b405f832302fe0b1c3a98327117a0bbc50f8a1b13ba02f4799865119ed0b1e05f88d10a5a22f417486a90d7e12e416342e9829a13d435482ef1436277417b8dc50ffe37ac6e8880513420fac7dc89f4858f20b413a83170d3a0b1c7ce85450476160426c82e88a8b1b1429ec83d122514b600683cc862b21ac51b419985de2904587831515ae))) (q (ReplayFast.packedGroup 6 0x53a22cc31904a10fa67d182e1801a0b8453589a885c3003406889bd04d30bc44f6414f9392273438d89c2827726fc06cc2f113e90356134871881a303540068887110a116428f82e101a2060c0a789ef0276279c35484b901b1053e6f684588277147c06a800d05c203446dd88070fc620144098809095e116c49c818313da30944e78887110a116427a850f0d761ba438c83191232053c10b8151168e04ec0d380dd092227941f48625082a13ec445846b13c50b86535845881a311646f680d5001a116444288870936147c06883191232248410b818709521bf41f682b681a327bc442888705c2278c35489ed0a3e27ac3a9840d13ca034418c8e251cbd0b8625c86a908ba054c28e82e112b2117c28380bf090e3834228837506bd126e06a800d13da279c6dd88051026309422c8ded001a03544e78887110a11644f786bb0dd21c6418c8268890f1aa422e850708be114410784da88b3003406a89a8859709dc16543ed8cc62edc4274393801a11b206ac8490c3a035202bc1d900ad0dde0708392806307cc01840838dfe020a191c6bd07d903ee07d832286530f64194425f8af2097a15ec3770579114624d84d2856f137415b4427807e114207cc25b01f10f5e769853a876b13c41eb4235841e115c370414581ba005c74b4137834e0ac4022822c82531bfc75f40d58a16035444b8a1d11320c3427a8a1b1f461ba418589db0d76051410b8eff04f204a42928805100e204c3f187190c3e094406e8e97140e069c264813713f904a64a181291275051606a89b48253109c20a89f310e6281a06ac50b1f460c3427a830b17c20ed410b8921066222a43738487111a201406a8a1f114204a424c84a9028a05a4456412991423bfc13c821717c2054c72f85d501ba069c2648a0b045a280404e8e6681ab204c49086e711520c2c18680d513ba1aec09c87190a1a282206ac81312421bfc1868eff04f60cc410b8be10616035424c84a9028a05a412582510c3e14fc2d28e69046a1aec441856481ab204c49086ff061a3bfc13c821717c2054c1858e5f0176035406e8459002e27542ea86bb034e13240948e69045a2e347cc861f1e0e172c1354487928a251c49b86bb090e14944028813027239a449e850d8c3e2172243c40308260d1449e43b5926626e44468805061a0c2c24389b7111a20144098be1001a1ba443a89a708da04e435d89af1cd2037430f8e5f0f52051426a83b50189121e0a9830d1e26121c05d8459135d142e18288688a0b0cec70641d583aa1d5c40f44ff8b4a19e227dc00d13d5137e0698baa899f1a9c39d44cd8d7e14f434c854488cf119c67544cb8d5212e441644c783e2075c66844ad8686101468a43c58ff213341e2448f824a1dfc39043b388ca00341d9448d951e2a1440789b689171d344f544858e8627b2234c00d11ed05ae6008cef03da32ea0a8c16b02a1116620b8e4688a7107c4b140b59b8602d2220c33d12ed10b627f844e883712542528f56881f1afc47343f78fbe1a146e143ed89721a5c36d43eb801a23fa05acc1d1b8e02d21f0c5730c9603942e1882704c90f3e01a8834879b041c783405f80b6017a1d9c72113790e4e214851486ff11743934369831a059a19bc18d066d0d7e28e8fbc862b0c5410440579c1e015a1adc37908a50d5e1bc835e80630df401843378b1a213a035c39500d507ee02e81fb069101ae3348336806300c42b6806b104216ca1a4c03d02120fda19ac335067f10842ab433d869225ba19bc59b03fa38a219ac335083e25a219ac96f084a2592194c5871ced0c9e03587651dd90c8e01e8b80818f106c4b6405380a6031a18bc5130eb21fac4298f8507d90c5601e8b5e85fb076469c42fb8d9a0dfa17cc2fd1d19023622e808c80ff01fc3128ebb081e123c3f688571cd104661d1811885ef117428542ef88120cd2175c6c704fe38ba16ac5a316d1053e0a0814f107d0b4e18982171dfe376413f8dc311fa2fd2168c1530ba90b26780897e858f13e427e89f8816306fc05842698c3e061a08cc11905c9097605d8b4684af102c3bc42358d4e19fa10cc40b1b19083e37e8790840f2c1410341eb97c22f320d9cb051ddd038e75a80e301d21f920ccc715074102360468bae830f3bfc10b8279040209420b7ce410a190596358835682c7085c5cc83d917a5037e13c8122817f04bc0f540838c5a087c1d9403f867a0cfc2ae400d801a02fc01f808306461d3459587470799020e04180df0d421aa413440df807e020c06f8501097a058c79083131dfe17c20b1c03f01061eac592804d09be037c28084bd105a16040aec3131f3a0da41898b510f8e07140db8164823b06dc27940df807e020c28084bd017e0c8c26f80df04d21d0c3df86a10efe39cc376817b1bbe0134467835f0a92153426740df810600fc05f80df0e8604741778a1a823b020c01f80bf02de037c3a18323023a0d8c0bd88d30d521eac26f82f71b8a0bbc6f587cd1ba21d2c44d82191341047635487ab025e049406f8743164a0c8c08e84bd0a5e058c469814d0a020bdc09f8dc50f02169c177874b030e066474680bd098618940ae809d03662d0c4ba8b0083670d7c75982170a8d06664bc8e7d160d061e17b8dc51bd61f343a58dd117820f4450f80bd0c4a2f4c53641638a5e1aa43d5812f02c505be01f8083017e) (q (ReplayFast.packedGroup 6 0x24400180d1097218743548097010e00fc0658223001637e415688c7034a0cec019400b8606024c06582230d5212e476a827b04be0b7416d800b0676355c23d86d31635002e04983030016115c58d403f8d5212e41818331012606f404d823b0442088c11c803f046a38345ab8a7a813706f40df86a909723c7416f88c712ae09ec13c825f05460cec0268f191c1a04740db81eb1cde139c10481070135021e35484b9010e37e47ca4087816e032c35484b904f609e412f82db01860ac409780870a0e1dec22f845109e63c642f286e0810f03442d8809f0b5a1b4c6ab8f1904a6187c04389db101e2a6a065c6a909723c7412588c712ae03340658504816f1aa425c80b7047608841118239007e03547dd80bf08be04b44a6826681ab1aa425c861901aa37e415684791ce20a6206ac239047600fc11182210d5212e40a6845d09ea09ec13c825f05ba0b6c06182b1025e3834106894d00ba04446c885650806027c36985910a4a0d04237880709da1f8c1d283c30e062a2c17c8bc681870a8c6fa40b78d5212e422e8f1d05be231c4ab827904be0cec0268f1904a2187c2d2853f1b22017435a80b7069a123425980c3177902de27a80b70222100c29280c3900a204c73489b8813f2a1c4078a90812f1aa425c80930606253c36588c712ae0cec15181871dca1f4c2eb80ad0b0e184a048c30117c20872043c41f0ee63d24749403394f608d2001c51f01a2000c07080268007000c068851f004f05f47be4003813212bc01380870066000c3458edf0c3a027a001c099004e000c04b80910c3a273204bc3010ece021e0138003013212bc30e808702561a2c2e88097026a027c3a28cac813f287c59e89dc812f3b4c04c8027010e1744257812b1bc213d46dd88071bc60e2401a87850d1a02743458003136e286c09a83091e1a085c3148ca3010a06243cf87a30fae1db46df80a319520ee40828f5b1b05021e043861d0132009c00189cd012312bc1c140879da6187404c8027000604d44e683011f3a0acc6dd8807095e02446f089cb09ea378c2578389006a053422d850f001a1ba43ac83bb010e028c3b587690f760f9404b89a5042e0b5c65140918602027c4e5887710f621e44d288a9042e0b7c13e815b0186270c5a280d3137e32c45bb81c313262d2c76d80908187103406140919b7621e443b880b1062201c3f18425054216bc32d89c10186187c73289c2804f3ebc00180d10591002e18182af16ae0ac413d8279034607ac78c806d037a081c129824b0b363b02001cedd013212bc001800b09ea36ec01380908187053427a8dbb100a143c22d86e909a2201c3cd81391bc6204c25783ab0c4a1c6c1d48e690186049a048c14d01a2147c0be8c1f05d5009e4038de301aa0872005c0d11261000e0138099000613d42578dbb100e378c06a861d06060874199874513ba12bc27a8dd3143d000e27a8099095e009c6dd88071bc6035430e821d0006276c6e98a1c800713d404c84af1b76201c6f180d5043a0c0c198880b1062187400189df027e392405d88a101220e4c4a78217030e32c413d82791156187c00585a50a7e217c007805d1402268c3b985ed070216b40f985af03e227dc7bf8c348123026430e8de311420c0c19983310e0213d425780d50a3e003424b84bf0dae083c236894f042e061c6588279026e1694099885f05620d740d485651eb618ec578844f16aa17b4500400389ea02642578dbb100e378c06a821d06060ccc1988701101620c44028813001a2cf4001846d129e085c13d82791106061c10088ab0c3e32c429f8e69001616940318f4100ba1ad442f809109563f3c2728ee68123187c28f84bf0dae1b6415881a90aca3d6c31d8af1089e23cc0488b3b03de120210ec303109a2f1441c81c50476215411c8223007e20ea06ac193031a0afa013c0d1004e0c0c19987451319009e013821d0c3a026425780d109ea148c40288130606263c43889810dd21aec06a897c843b026425780d109ea09d41808f9d05be1f6c29188071bc60afc438897d043a1b22175cf11126d049e35c86b71be2049c3b58de1079e0e2209cc6890bd5020e5b0808302710b8635382b0824f049c61042cd8856114a14bc6d31c61053e3238d72828f2f6c64d413d8d8238e2068c0d105c104ee6078cf701de316a09cc1a10ac903de10e868281a30c44182815301a2003407b8a530e8a1bd404c813505ca04e4095878519361a1c14e846d1f12082c6508ef70c2d04e607b80d107ae269207bc30501ee04ec09c8767143504e61f48945143e03444468805102626dc4ee830502a6085c77386830dce372409c80dd141104ee17880f7060a03444e689cb02761d9c4e4413b8dd203444dd83e9126a0c140a9888d100a2694409821702721a0c09e89c281ef0c140a9851d028e2fdc36180bb05d63e7416680f7029e0bc444e813b09720dfc17b836513fe0fd440287e907de11aa09dc0f7029e0bc43618305028e0b340688099026a04ac3c28687090e286c3a78c451d360a5c09d8489134201a45fc4487813203dc1788a1f17ee02ec38d846b9ec228220a7c0f707d20bc44a240f78d860c140a382cd1f3a0bac5fb80bb02a60fa4068851d10f624d40a7809908ba12e417b82b5138203dc4d281190ece1a944e4867f04b6264a0a7c3050ece03445fb80bb1ec2) (ReplayFast.packedGroup 6 0x1f603e80028703240c001437791fa000a1b4cded00050d7e5ce8002869b2d3c00142a18542000a14cc29900050d065b48002867f1f4c001433d9dca000a19dcd8300050cd6365800286672f4c0014331884e000a12fc25f00050c7e2498002862f252400143159bb6000a119c23300050c462ff8002861f17f4001422b8456000a0d3c1a7000508961128002845308a400140af815e000a113c2270005087e10f8002833b0674001430d8bf2000a185c60900050c263078002860f183400141a18342000a182c603000506a60d48002845b08b400140a5814a000a055c0ab00050c0e0bc82de86031844001420b80061d0c48640b79006140425a877f0d4239cc34d8301108a082c02686f307a23acc05b8474860330443558b2485fb071412542fb878e000a17cc01709f502b6056800285ef2f1400141eb862607ac175c31316fd0b7615f86e0830f178c1184157830e055a0a7c187029d05060c38140816f061c05b4027830e009a16dc18716cd036e0c380da8107061c0414151830e054216bc18707ed02d60c380b485ab061c1b44167830e059a169c18705a504660c38118857b061c15e410d830e0432168c187122d02a60c380a8818b061c06242c9830e1142160c1871ee50afe0c38a7a8577061c74c42b7830e0ada159c18709ed0a860c38b608533061c76541eb830e07aa14bc1871d49099e0c3847e8367061c0d9425f830e2d2a0a1c187028506de0c381b684a7061c3ef424b830e20ea11ec187074508d60c38de88467061c6e14231830e1592015c187005508be14687fb1b661ff206ac18701a908860988135009a3f320b5c17902d508761bc85cc82d3061c255835f02d21fda10dc5851eb9085e6af8d630ca235920a2c217028a086c20584151605086e2208217914e085c209841712d9085e453896b08562bf20a2cb0b067a108457f412382460512106c6070005081e0068201802e22120f3c01707d507261e58002838708bc00141ab9f12000a0d2c4d71e2902560c381910129068e5358002833f3e040014187802e00344434017802e000a0bec17702f3085c00141778462000a0b7c229185d05ae119800282bb0c4c41c415784ea0ab4189815d170e162a0a7c31305f630c200cc1a505c1002e30f84de8007053c4d9800b001a26a40018a53136e187400c400b801a26a40018a53136e0344005897c8033006417880d1144e2a0c4078a78829f00344d48751001a1f120a0c22102dd024604880a6827b003457041398a122eb2093cd7b1afe36b432c8da8823b213c2d540c3818635bc6bb86491af1030e06186530c9a35f2061c14f1ae1029e4d586510cae36aa048c64f0cb2368a00cced30032005c4db4087818e094200fcce703e6300a00cc09105e2269400bcedd1f5e005c7d1801f002e3df40bc8a17003e005c7be81790031009631283168033187400c80251126087200fc0030972007c00b80870d520fec18182171dfe1b2c09b82790ebe231c06382a3076e09443e98e711eb500964c489d9101e286200fc025002e02b41e58fe90606029c7868ee51dfe08740d3827b04f2030c0638cb10a7e169400f885e804b187409380171efa05e40438a17002e05e4056802505e20c0446f821b014e3b9408e8efe810f005c7be8179010d049e7be861d002e02b410d83031dca085c4548e1b1e3a0f7c08284311962240412840c781a60b02043c0870005024e049833512ce031c4bb40179f5e005a08ec1a1033e0722088c4c305f1024e19f837715f6107458140179dae005a014c1ab172e32b2013c3a3036e00ac17182810231005e76e801680430ac408f82ac802f044418180931152085c77f8f1d004e054c49081290dfa00845e9872f04f200a42a780170c260f541a24029833a3b2c22b80a9036606fc18a86131e0e20ec7388f430561008618f89210dfa138c0a98129042e3c744a480210d06006c00980290282189c61c8457037e047478b411182221a7c09c41119dba049c09e8a6112a229d40888a7702ae3b5c539415789ea03442158f33144904460888127027a3df453980d102f904f60938f7d027205dc4ca897b0222203c4d14139824e009c068899c81b7035c06d8e0c82571aa415d826d0d820e32093ced7004e049c068830b0031049e0138f7d061a0344430816901ba285c186876701a2049c4a0825b1429049e1868eff01261d9c30e80d11432250400b8217003228545028279105e0b4426489fa823b12fc09e41118e7e0c3a07bc2970b39035637d81b705c9032e0ef8cca816f17f46e18a7b1ed1008e0118015031a06441e580b30c1208ba04dc16b01362fec0f98cc2813f02dc04f8d4705f9030e10b826b16d22e34264894c816f027c60d81cf1845027e6168d471a8100ce1e883d28043055c01080f6804b0bc411e8a328033285c17889c68023009400c8011004200ca04dc16b03ce079460340979e42186c78f40878606024c7be8949042e0ccc0be8f1d05be12e479086970d4a1b3c36a8087012e0a0c2ee8d5702420e8c7e781bf05a9025e5bb8101149d021e10b8f1d11fa1b9477280ad01fa128a005c00b0122025c1838086812f002c28f80d10606024c76a8f7d1152085c4a7817d16d609ec00b83ed030d002e28f80d10016009a043c9a7101e26e201fcc0d0e0a3022019cbe116dd002e76a80930606)))) (q (q (ReplayFast.packedGroup 6 0xf4a071c10f01c60f4a243c49902863652242c2f907a217b41db4481889606821bec37d034110de25d81a0878b20cc0d042eb89721aa435f85750df109ce00683d0816705e40598273038502ce059827302f902ce3c6843705d613540238e4b01ae02ca00bc01707890fbe00b83ee87d7005c1f54195802e065209ec01702790b3600b82cc8767005c1d9447f802e121223dc017091511a600b846888f3005c3904475802e2c720c0c017030111be00b88fa82f7005c0bd446d802e2b4a235c01715c5119e00b8ade88b3005c5524457802e28e2229c0171599114600b8ae48883005c5534431802e2bb2216c01713c910ae00b8ace884f005c5734425802e2bba210c01713cd103600b8ad087f3005c57543d1802e278a1dbc01713d90ea600b89e886f7005c4e74377802e27ba1bac01715550d5600b8a9c8697005c3a9433b802e241a19bc017145d0cbe00b89828647005c55642eb886e3942059c0d3016509ce00b8437066e19ac330832304e614a426a832f16d605ea139c017086e0cdc3358531092a0bac2938272866f1d3477143238a7214dc24a83f88407063c0c681e183c2080c0b7429f84f60b9a10dcef304360c8c663829f19190c8e14e829b193106c63a081b0841b244c19e863904190bee01581b704be3a7a14ac3b71d7a191c4884293896e01c41aa4289874e10241b385af0ec509ae1d68eab034109a62818776847f0a5418d869d04d508be17883bc841b162430941c786320c0a0d0c00d034105fe00b817e8363067c01441a1802e27820c4c5c7033a08220c1c017030505be0068017132d04ee3548b24820b12d4280828905f503b63a6802881b333d42338c8e81630dd40e3404b816200a43a683bd040e05e411681c30cd60c14331830d00961ebc796803d036e0cec127825106321e9c07680d9079e04140df822e820b0ea411a40ed840e0a3c11787fb1ebe11cc11a404b802e05e40e180290cc619ac116874d077a06c4025833b04a20c640bf822e8097005c014874d009603f40c1404b80521d041de880d009503663378663047e0454089816f0f5e097a058c30b067d00a600b8029041a0ef400682688097005c00680ec805300a419f40018ade0d2c40d881d07ca1e2c3c980011b6100a606c8029009604d400b81a1077a081c058817f19360a4c68540298052081c25c81050b8e16fc2da83811c3618d410f847b0d2e08c2082c0290ce60c8c19b826c81b312f401482070096171c0d0867304ce18cc31786bd0db60ea40588017081a36e2025c02902f20ddc1c0826c805b01a40734029840e04341868305005a12f41de8c3d1f8a1b8c36f83a90c6a00a2016c3050456089c1e88b91009601040168e1b077a062400b813b041a0ef406c8665028e05fc0c1810508b104ee00b80e1030604ea0c4cbf9052630da06cce83031231ac632837b01b106260c4815b1949062604281890f461db40ad80a3195e0efc65943d1802e171c1038645016205fc6958ce319ee316c0c483e50f4a0f446854417845225c4127440d82f206b2058c31902f202c41c142d985b2396c10d81c288031004216440b8a963bd21ffc15306320b921fec22d07aa070a1fdc301038506d615c81b4859f15fc1d442898a62042c29a41ed83da0a22130c5d303e2165c1308db4800f166400342618f3e0f943cc87a51bf60b3c13043f78cae33da156c24b04ee0ab21f8c5510abe184c0c841eb832609f40a181ea851330cc1448c1482233ccc2628110878b03444f4414182a60c642db814105c90d0e05084fd0efa2cfc1a183c487df003424789bc832306340c881c287db07dc3ab43eb85f2279420489e2804300843f8838882e31e140b843e989aa3f1a1ebc5e30bae070a1e9c017001a24e21e8c1f10a850f3e1a38021023e14441de41c7838e16aa1e5c1f509dd0d1e1588145868e0ef2049c403028a2efc04943c78e0a342204cc09915510f0e336816a877b00341ddc017137902c6058823c814f05e405343b981760c52107c563041d0b7610382dc828306440a040b18ab202c20e0c5bd03810ede20283f0833700ec0cd408b831e022a0c3c191030d0b8e1898be1047a0b8c094827f04610ea60c9868104610b562a682d485a7081c16941d5839a075216bc30705ad04665f081188593128416442eb886e037417541ad89ae06b2175c637075102c62aa8549016103b61788a66814f0c4c7ce82eb014e0b7a075c5a109fd039e6248705188d025602c809481cb03940738c4b01e231ca073c0ed01cd03a60758ced18ee03a4602420f8496083a1d5cced19e20ef467541cf97fa30040e78bfa87530ffc1fe84951dc1022e045806100550b9e0db82e6830f166c0c342e98d7e0ba203dc37900f50e967b3882c83e7078c61541ed8f0607cc0f68d3c85e701cc3ab41f383e61e0a072cced18ae039463b41958c8a0034574841315bd00be01781948187003417940a784fa00aa048c0c30122195405343a39b22093a1c9c6bd0d82055e12982330e2504e63618275055e0ab40258156816f1d0c05b40038272000a013c0270005008e01180028107020c00140338066000a008c011000504de09b800285af0b5c00142d385a6000a08cc119000509ae1358002871b32c400143898e5e000a0b1c16300050436086800285a30b4400140a98152000a1c1c9210005) (q (ReplayFast.packedGroup 6 0x27e1898be109d6053a04dc313060609f417b877f09721a841104093834211241e9408d888e0682043c43d0341013e5d186a1011a013c0438e6f1c35021e5d1804f0b1e3d1c23e808d1bfa063415180870e260e4c2dd82d6810f37f4046858f031a021a046cba31bfa12dc027858f1e8e063435083930dc1022e046808b067d02367df85771b1212dc183808c811736242c78ba31bfa12dc045808d861e1a8416e408b9bfa010c2c78f471746362435084b70e261bcc16e40878b76094a03bc39d06f900c65a8803102b9019600683b680c706ec0ce80370532070415640538866068201bc21f0025009e2e3873d02f20ccc0ce8027061a11cc14b40318272088c17e402f8ab60c34133402783520c140e14023846208f414f401b8386006c1828023002600a40138029045a008c00982bf052e060c2da8633016211cc0b78e330135009e25e81668037006c01481c3060a009c00980310b8a10ec14b818f17c2080c01784268063006c01481c3060a0c2c0138013034200c414b819308d22f840d6802f1ca2079c20c8d24806308b40e180eb1e4a18cc0b78417013d00be11681c301fa041c64e8661048a0782013c22d0212070c00d844b065219b40d0810b0061006e00981c3045a006c01383d5021604242248f99020a06847508030804f08b405682f9002608b40e18f99005e041c013402f8386004c7cc801b05f207840938245097a3c74298401b802608b40e180ad014a3e6400d83cd03e5006e0e18013045a02b430985871f3200bc084801b086a0684018ceb9181d006e11680ad0026070c7cc86130b0e2e3400d802f021203fc3218c7d19ee34c46078d2b0062346a017c2f9004f33dc69286591a55006e0e18013045a02b47cc82f90036049c3208092803708b405681c30026184c2c28f99021203fc00d8641081e113a00dc5871d2a106c273840080270f5c009801b0636094200dc54b0aa6157c009822d00ee02ac05280cd0636009a009c07707ae157c116801300362e6c12f401b80ee023417c801b0026070c2ed83d70ab6157c2a9854b045a05bc01780370b9a2d14168823304be10241a587af000a35d40f28d4e806f0f5c2ad855f0aa6070c0938233069500be017807700260f5c2af822d04be1ebc0f9402f811a006c009806300ee0f5c2ad855f0aa6152c11681c30b9a12f4168825f01561ebc1b78b490f561b54401401b83860c342ad855f0aa6019403b83d7045a03fc12781090216004c2af825f037a05bc00d84490115006e0b7834b1769004e03b81c30ab6157c2a9822d0036004c2318233061a0be40db802f1c260b4428b8519069610245f1810b171100be0e185d90036004c2af81b705ca0b9c13c822d0aa6156c119830d00c601dc1a385db07ae173c043810b021203fc12781cb039a014c01b85010a560b646718db50f3e00bc6f98c1b0b923122017c79f1be6332410d802e806f08b40e183db0696113c1bc8c7d19ee33246718c0f193600dc193405381c20f9c391834b18fa34c46718053181d021e03b81c30bb60f5c726822d0386157c00d80130bb20b9c1ed81b705ca09e42a9855b04660c3403b82f900c603841a383d7016a093c0e581cd010e0d2c20482171aea36a40068358816b08b40e183db0bb2006c009855f036e0b9417382790aa6156c119830d00ee0be403180fd010e0d2c049c4091a49021e28082d90289018e0e185d90abe08b402280630036047c17340638abe0f5c116804500ee018c18d808680cb08cc0e140638386156c2af855304660f5c11680450abe01dc063824f068e070c2ed855305f61ebc0328063037a05bc049851703e60754369837f0265024e1eb822d008a157c03b80c7049e070c2ed808d05f606f40b783470aa60d2c0ea408d861a070a045c40b03d901de0e185d907fe08b40b9828f0386024c1a383d700ee0934128848f011605ec0f984bd03860d3409b86d51e3a14d203bc22d02e6024c0e1834700ee05ec046407782f60a140b983d7016a08b41a381c3091e093c3ad8093061a17642a5831b05f212f40c087d900ee1ee4006842d033618946708d291a3231ec662856f00761b720cdc00d06ed00066768d211a3a337c0008cc0816b05ec0e1822d068e024c0b9808d0aa60f4c05a81d502de07fc1218b8a816b024c25e80b5045a070c2ec809302e60604147813702660ac205ac6d503e50236147855f0ab6154c05a85d90506066c28b828f1de63ba479c84b908e202320cdc00d06ea0d5419b814d14aa0c6c19141818a2e140404641738622070a049c1c30622070c116830d0abe156c2a980b50bb20f5c049834b06361cc2049c1c3061a17642ed83d7033605cc0498d2507fe06020cdc22d068e0a2c0e185d90b9e3cc4121834d050a0ffc0c08d1b1992338c793819a869b17642ad85dc851708b4147834707ae156c127834d1b5e0a0c14583bc869b070c11683d7049e123c04f834d02dd0e1e2a9854b0b9a1b0c1c3434787ae08b40e18347091e0c4c128448f86223cb21a3cbb1091e0f5c2a9854b045a0b8c1898155049a09440458045068d123e0f9816f0daa207a1e5c21f038507ce104816f03db07b41e5878303e63062246c00d021d122e68f8d210c9633b2244c32b1a010fde69283f71a5d109e03985f502dd10260ca813d08120034213410f802e0cba072c11301ca) (ReplayFast.packedGroup 6 0x3a62d081fb01d1027e00385a102f2070c2be818f039a027c082801f002608c43ad813d001e0b3c13b87fb077904f666d81e3197104160038179038615f40e685a1031e090c5eb82df00260b0c16782310ff60b2c1de409f800e05e40e1857d045a07342d0818f03f619b417c821d04b6041404f80a501562ed4369849f0222121c1094111963e07bc5be40e9833202f2065c23b046e08a4003823903f600f419880070cee1b541e7401f81d20452003c1cd101a032c0038cef19ce07d46008041029e017409e84771722314c113801f02b6323c151814905bd007e02083a51742056c6474007839a001c406801f03e207bc6038041172211dc62c82270196056c64b82a305be090c1898110803f0734406800708ee032c0c68d0318aa007c020814f00ba089c5c881a102e2193c68385a50a7e175c12583a482e30be40b882648343336c2d487a482e30c9454682430cde044a065c0cb098e340c0ed8ccc819733bc0658ce6829f20340e6805d008201d20a4c243022104f6406800719de339c0fa8c010082077c665805d039a053c190800719de339c0fa8c01039a077c665805d101a01040a780910212314c67882f9029204fc1c78ceb03620f04032815b027a1c140058170829f06bc29f4007901a07340a781ab03e2076c32a801f199a06840d68247048a08ec63a8325000e336a0d6c2f90122341c0818109029231d462a838f19fe00341f041a1901a07340d581f1003e01040ed81a1199906ae0a7880d1a060cac0f781d7180e334402e8041035a072c03a80411a060cac0d581af848a08ec16f8177058a0b0c05280a683570c840488d2903560be20d6c0410b4a0c840488d2905f206840d5c1030212052463c8c59071e0f8468b41a180ba01d20a7cd0503e2349a088c18f0456038c02e875700820b9c37a807500f6044c088814f1719024604881a0801f0b7c18982450486063c2d0875b0f96003c071828d035607bc0f28cbf035e160c23b8235047a13a42f3829683572fcc6018eed03c61e845fd87ad08ee030c01f86d5181d068633a82f8833305ac1e1857d0439038606d80e0832b047c04581268327021c1e24183886e021c299418181ae12aa0bdc043026105d65d182e1070905ce0d480eb0b210386058811e80f3038403c416181c20d6a03ac0e100e90576070856882ab03840bd4117822e0f4a089c11307a5045608a83d2822304441e94105820a0f4a038c07107a5053e24083d280e701cc1e9406f80de0f4a056c0ad07a5052622283d2828f110c1e9414588720f4a085c10b07a503f607e83d2827f11341e9410382060f4a084c10907a5034e06983d2819f033c1e9413982ea0f4a036c06d07a5033606683d2819303241e940a5814a0f4a055c0ab07a5041e08383d2820304041e9402f8abe00ba09bc41d0685035635e820e81a32f8406a400b81a2002a05bc4e1016d01e61bc807882670de41b0413186f20d72093c3a10341047e1cc81a0823b0d440d04111887e0682082c435034101c603881a081ff17140d0407380e6068207ac353034103ae1a781a081b716ec0d040d787160682063c397034103162e081a081830e440d040bd872a0682037c06f034102ee25b81a0816b0dbc0d040b186da068204fc4bf0341026e0068452812f00341bd4083801a10b203ec00d0855013e006846c809b156c16a404b86e218fa008c2790359002e27a800d0136002c02680650162053402782f90096027c30f86370c66025c03e80b5074e101c1da80f504e2362c29280bb034239a440284b708960cec6f587e907e6020c42886e702f20bd41b282e500220e34149815505e617140cc407d80160be403e804a813f002c02680b1009e053403284f5001a027c17a826306ed027e04d804d00ca02c4005804f013e025c02582f909ea01f405a84071e1e05341d3840707723a2205ac00d0169027e025800b009a02c402782f9029a019404d84f5001a0dac06981a109663dc44028deb01060bd418a408384c6382c236404b80160134058804f05f20534032809b09ea00341e9804b05ea098c70b846d012e382c31b8deb100a14941fa8211080609ac235404b87a6002c02680b1009e0be4032809b09ea003404f861f0096025c20a80c10a4a120c402813f0432114c1858179068205dc12880611681012e1e9809f0c3e2f8417c817906060d0478e825101ae018428c845d097203140258f2905b6048414082b501062e9204fcbe105f201940b080970c6e0bc425c83bd02f21aa419a825101b6255a04bc00d0862203c215404f9c4e0be2026c00b03620be2005c09b001a02c404b80c70a1239cc3bf86a1024a01340d58dcf1d66013c04f846b0016114a04fc41f013e3baa005c00d022202f4166800b0329031e058809701360034032837b029a003452a8376816b11ac4078452812f12e418d83b10d7e2f8403282e9016a0bc479e806506361bec322800d0882025c22c8e67018e027410640978a0e025a063ce67013a05f205ac31b17c20ec432284cd08be0bac0d4833e8163147c246409f813a0cf204dc3130136147c0bc8f1d0972027c7948f1b0459027e18983030d86027c00881ea813f0bdc0bc8313060609f409884b91e3a3c7c3528be105d205fc361827f047a071404f84a70292050c05886d5023a0d2a058c2b7028e1fbc12a80a51681))) (q (ReplayFast.packedGroup 6 0x240ba40178e9a12f461e86e302ba03fa005c00b08ca00341d4810f002e12bc0bf802703362cf404b82f7026a0eec1d985d11925009e710800d00820ddc35f802705f2002c1d4806505e20eec00b817f0402133479e8083082600040bc81a9045a0ff404e83d1090a1ef2020c00d00160ea4257810f00ca0bc41dd8b3d00770bdc04b4027801a005c0bf8007004e05ba005c00d0752002c2104027836201941788027077900e618c8153057605442538168806b04e40678b468053387c218846f02be05543df83f905e21104407803100f9004e01484bd011a03fc33d86790bae18cc12586db065a004c15f401f81a6044a009c587023d0006692800719da00040098179045a330401a8d15030a1e241f28e1d0af600ec66f8039003e0fec05780451a42011c39280411b6a1b74028854118ee091c0dc8cce808f09a41a540458026330401a8d1502f206143c483e50c2a337a00fc489008e004c66080351a2a05e40c2878907ca337c00f86151a41007e0098179045a00040e1803507ae01242b38045007a325400f86d51f320ac41f74049802605e46608cdf01020bfa023c013198200d468a80b9030900060098179000e070c0238d250cc60002023c01302f2070c3358d24806b004c0bc803503860f641164035806a05e4009822d001e0124737403582f2004c6608d1d0ade001c67681c3045a003c3ec858707b201241ab80350b2a065c6928d210f1e198c7ad8a4b0116081469280bb08ca004c6608d1d0ade1c041878709032a348c05886910cfa08c2020c17901a100fe05a805f024d00d60098cc1053a0a6c69180091929007e68e8c0500ee3452009c00f000e05e466f803f002608ac62b80e5006a0214124824703fa34346678d1d1a020ae46d0401399da003c0ce817919be347c00f81f703fa333c68e80131a0209841de401f82f2337c01f8007003e301412482471a1a333c02a81b51a0100fe676800f033a348401f822b008202441de81fd03f234043db8ccf0656015a01fcced001e05e466f8c57006a02140fe87931a3a34041f2832b0f4a062a01cc2911a0100d639481168027195c22a400f82de001e003800f002607640f78ccc8027001c0078ccb03ba339a003c013000e073402e82f9012a00fc01a81c302ee160c01c81090692011c12d805b16f203dc67b403980c2001c02e82f9001e016401c86d519ed018601a800f19a633c40eb8d048073001c04a805d039a004c01a81c30b060be4020859b043a03041c08285001e01646658cd919ce33d467583ab0ba615c438280390be6323c41282a30e1a09bc67240598cae333c0eb8d008083122c3b78cf30cae34b201ac1cd006a11dc044800f013e333201fc00f0c6100d604a81cd006a05740098007045a01040e680bd01ca016403a403580c2314c0038095007e02f401a8cec807f2de404a8047007d00d60098cd9010a001c0608ceb077e00d4051876b0ed21f5c1f28215067101860038095002608b46c08475008207242be805d05f2003c0e6825b00c2030c035859b0bae011c072821d04620afc02c80d70956031c05382de818f048413b802b0192052a061c00f00ba0be412d80c3018e075c66a8651199d031e5f68d0681870254009800f0206093a030c06116e500fe0038013045a360423a8041007d029e035824901c90256007809480bb003c02e809598022ff40eb8c0280bb0734009800f000e0174335866702ee03ec1274013801e001c0098095044a038c0538c01044e302406182411816192c17c8671181d030e5f78c01022e03c460240a78026001c0078095044a038c0538ccb18a203bc113811719a6090466a864b05f219c466b40a783ba07646734095839e02540e981d9197502560078fc11995004e0098095013f02244ad8cbe811f023c2b34095802602240078ccc8113003c0448ccb03c632da044c1d703a232ea009c00f008e004c5b98b7900c3075c5be405d801e0e6a023c00f000e1b641cd4013800e360423a8041002600fe00381cd00f6017c36186d3073d004e0038d8108ea089402087710b0602f40728095007e046c009403f800e36040208225017a039404a87710b0600fc09082af01fe1b5434c82f9030e0bb201fc0071b0211d42c18013800e02f40e680ff01ee0fdc17c400f800e004c02e81cd000e004c04480e3044a018401f800f19b607bc5ff403f839a001c009808901c60a1c1128477008e01842c185a1031e09ec0798231013e09141f4815700ca00fc0f783c71a09027e00385a1039a004c04480e3050e09d402380f304f6089400f818f0b0601841288f1d057a20f40ab82f9043a096c049834b073d022603080070026160c2d0818f039a08e41218bd705be20e418b8111058609fc143838104620a8417c838704b6045a030c0070026073404f806118e6038c23b8225050e33c466c828501121a3c3d087ad0186001c3828cf70daa33d2030c0070026160c2d0818f039a018411c824317ae0b7c78e82e304fe09d41698325036e18d470d86e51e561a4c06c8098813f004c003805d8eb60bdc6c04013800e063c0e6809f16f62de465d8ce703d230043ad805d0196070c11680130afa00f415980e9014e029403c80c7030103a601e814300ea0292065c09f039a001c65d8ce703d230040748ced0eb608e411d8cf301ca08a4065876f05f1) (q (ReplayFast.packedGroup 6 0x81c0058003016e0194000c001045d000e000800d07760bc4032800100160034002809908b2000c1d981370012001c22040098002003412b81a3066d001e0298e548007003400084590132000c17c800b00023954049814507de0a540414005801a1084002815b0006001c0d1800b02aa1efa003c00b05f2003472a8093028a020c14a83d0800b002c3df81a302aa002c3a18001001a001409a8479189d001672a810b0f7d000e00080ed001500060048003000a002c000850302aa060a000c0050012000c005800d02aa0cbc1e88001000e10b40b78257063a06740928067006e0ac415586810365001600580050276002c00280090006003c0aa8363025e00440ce8033002d0046004800302de0554003400f805e0016001800d065e002c015800f040e00140318096800b004c007816f002a00240028010802b0024034800b001a0c7401480b305f203e417b840c8023003c008400582de01a40a6800b001a1e3428182f9085201fc014842f06e60012009c00f0016387c17b804e800b001403c80af003d003e007800b1c3e066a007c00b101e00aa000c0b300a60be421180008013000c005800d0032008400780930012140400984571c3e394423582f904b20042009c00b001e024c00488030032003423d847f1c3e0bbc0cd401185ee026a004c003001600640108e1f001e024c72a80650012004c17c82c707ce003419783d10842066c1f5814d074e116c374802480130024083817d0012002c0108577020e003c03780710202024c21b80e1039205e417b831f004608b41f68a64801f006c008830d060a003c005813f0b6a394426b84d9004d003e00d8011060a0c34005800f0e9a002c0e68015027e19e4319884f04961af425e86da802b007400a807b040500460058011005713040324011801e006401081cd07ce004200dc00f039a008400c83e700560194016801b002100b600580210056019400781cd00320f9c3a68011801a00441e8402b80161d0c594401b8322002c09f87f50cee18bc19f81a9046212f4026400f82de0024007816f005a0e240ce80370042002407e810b015608a401580310036198c182866b193a093c5c281bf004500c67cc8208805b0ccc0b7402b9caa002a013caf7052d0086056817d015a07240058003001a0c040328e1f065e066c018880f012d007e1d683e306120f7c02181328033002c006842d028a3954006802d0336000c1978065101e00ea007c1070711002600580090016003c0a381450126003400c8467005a0034235800308ae002c00f89f90d5230ec592812f101e2e4c2658452803f003423583670006115c22d84b118520bdc22940198016003c0a280830016003c09f82f90126387c0ac819a802305bc17c85ed001a10b40ac828906ee187c11f400f8032002c013801f001e02940558115019a05e425e8e570a660fc4008802a801f002c3bb8179003e029401e84d709b2004457b802b00da003a00fc117003e01cc007401f803e006400583630042002c1b1800d006a27e42288405000100d600683d1095a020a013c7bf001500860bd81310156045a00cc269001500263df80648007000c01a800a800700841398009005a009c0058003086e309405081a300ca006401783830dfe0c640e38be1054e2c9407a82dd01b608f2017cc3b001500662f684fd00160034206842507061aec37484e70fce0064228402d9c3e002a013c02104e6028427c8003004200243228c25001600341bd836903361aec0d18383090a1b9c27387e7010600660298344800700240018687003200840168027026e09ca016c00d0841009e006812506be0f4407c816e8033000c3438021001612d42808957164a04bc00bc00b096a140400b83568007008400486450016145c0a98019096a1404001849d07060ccc273802680071bd43578c2700062c9409783568033054c01080090c8a002c28b81a306320e0c0e3833509c6139c13c802707120ccc3f880191c29009e18c8be102a604a4004842900421914005816f02ba01a4002816101ba3984025852f04963122010c0090016009c0168429004205bc0ae825b00d200142978c2c80430084103815301be0c6405483888043309401780211b66071a010c19d004100be00584bd0a06145c22e80bf02ca3eec0968153063205040bc8be10152139c1648038805b002c04384370a2e00bc075815306320e0c0948be10dfa08f415f80db005900be01781530016021c21b80e10a0600fc188830901aa0c6408c403f834a0f7457b83af052e03140b9402f8016140c0c98087086e145c35386990d9e1b54016c15306320e0c08c84e301c202c401f811d02c601d4093402780161efc0058269085e020c0b6800b0a06060c0328009184a00341bd819b0d761ba412e83c8802f2f542c781c3011e05aa004c00b05f202cc6128517001a12f40cf874d085a0194004818902de005c3538013082201a400280270b6a1b443368669040e0b041e5821f034e0a94154846102460e8a013c6a700161d3425e8203005e059a009c00b0e9a03fc1018012802f002c059800d085a1d3400b80ff082201a4002866d01cd005e005874d097a1b6c101810d005a004a004c2f900161d3425e8fc5002e1af400485c7099e081c01782308013005c252874d097a1e340ae812b011a03fc136811f0086) (ReplayFast.packedGroup 0 0xb0006000410580648007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23418 : (runProg 6 (evenMask 217) (s23418,get4 s23418 0) p23418).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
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
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h22 h30 h64 h76 h78 h87 h88 h92 h93 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u29 := (R u93 Z1466 93)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s23418 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z5035 u12 12) u76 76),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2048,(R (R Z6767 u16 16) u88 88),Z2048,Z2048⟩,Z2771⟩,⟨⟨Z194,(R (R Z4075 u12 12) u76 76),Z194,Z194⟩,⟨(R u93 Z1299 93),(R Z5439 u22 22),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u43 Z2213 43),(R Z7112 u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u113 Z2928 113)⟩,⟨⟨Z384,Z4572,Z384,Z384⟩,⟨(R u93 Z1599 93),Z5821,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u109 Z2356 109),(R (R Z7356 u16 16) u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3158⟩,⟨⟨(R Z827 u78 78),(R (R Z4925 u12 12) u76 76),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1859,(R Z6272 u16 16),Z1859,Z1859⟩,⟨(R u113 Z2551 113),(R Z7695 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3799,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 (R u87 Z1082 87) 93),Z5198,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z2064,Z6801,Z2064,Z2064⟩,Z2789⟩,⟨⟨(R u14 Z262 14),(R (R Z4120 u12 12) u76 76),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1327,Z5593,Z1327,Z1327⟩,⟨(R u107 Z2236 107),(R Z7201 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u124 Z2984 124)⟩,⟨⟨(R u65 Z446 65),Z4680,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u87 Z1618 87),Z5972,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R Z2457 u16 16),(R Z7385 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3237⟩,⟨⟨Z922,(R (R Z4950 u12 12) u76 76),Z922,Z922⟩,⟨Z1888,Z6384,Z1888,Z1888⟩,⟨(R u113 Z2605 113),(R Z7836 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1190 87),Z5301,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2089,Z6871,Z2089,Z2089⟩,(R u87 Z2833 87)⟩,⟨⟨Z309,Z4292,Z309,Z309⟩,⟨Z1386,Z5643,Z1386,Z1386⟩,⟨(R u45 Z2299 45),(R Z7301 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R u107 Z551 107),(R (R Z4746 u12 12) u76 76),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1731,(R Z6064 u92 92),Z1731,Z1731⟩,⟨(R u49 Z2495 49),(R (R Z7433 u64 64) u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u124 Z3301 124)⟩,⟨⟨Z971,(R (R Z4983 u12 12) u76 76),Z971,Z971⟩,⟨Z1962,(R Z6476 u88 88),Z1962,Z1962⟩,(R u124 Z2668 124),Z3599⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3942,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1223 u22 22) u23 23),Z5361,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7015 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2867⟩,⟨⟨Z353,Z4456,Z353,Z353⟩,⟨(R (R u93 Z1514 93) u94 94),Z5763,(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,⟨(R u109 Z2322 109),(R Z7329 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u124 (R Z3102 u92 92) 124)⟩,⟨⟨(R Z746 u16 16),Z4837,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1781,Z6160,Z1781,Z1781⟩,⟨(R u113 Z2518 113),(R (R Z7596 u64 64) u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3328⟩,⟨⟨Z999,(R (R Z5012 u12 12) u76 76),Z999,Z999⟩,⟨Z1992,Z6664,Z1992,Z1992⟩,(R u113 Z2719 113),Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3760,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z5040 u12 12) u76 76),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2052,(R Z6775 u16 16),Z2052,Z2052⟩,Z2776⟩,⟨⟨(R u1 Z206 1),(R (R Z4086 u12 12) u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1311,(R Z5448 u22 22),Z1311,Z1311⟩,⟨(R u43 Z2221 43),Z7160,(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2963⟩,⟨⟨Z392,Z4588,Z392,Z392⟩,⟨(R u87 Z1603 87),Z5838,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2361 109),(R (R Z7360 u16 16) u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3195⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4932 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1870,(R (R Z6292 u16 16) u64 64),Z1870,Z1870⟩,⟨(R u113 Z2555 113),(R Z7754 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3813,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1131,(R Z5212 u22 22),Z1131,Z1131⟩,⟨Z2068,(R Z6823 u88 88),Z2068,Z2068⟩,Z2804⟩,⟨⟨Z283,Z4216,Z283,Z283⟩,⟨Z1353,Z5611,Z1353,Z1353⟩,⟨(R u107 Z2240 107),(R Z7251 u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u124 Z2988 124)⟩,⟨⟨(R u14 Z477 14),Z4704,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1630,Z6000,Z1630,Z1630⟩,⟨Z2474,(R Z7389 u16 16),Z2474,Z2474⟩,Z3258⟩,⟨⟨Z927,(R (R (R Z4956 u12 12) u22 22) u76 76),Z927,Z927⟩,⟨(R u45 Z1904 45),(R Z6412 u92 92),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2617 113),(R Z7841 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1194 87),(R Z5319 u22 22),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2093,(R Z6883 u64 64),Z2093,Z2093⟩,Z2843⟩,⟨⟨Z328,(R Z4336 u22 22),Z328,Z328⟩,⟨(R Z1408 u92 92),Z5649,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2308 45),(R (R Z7306 u16 16) u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u107 Z558 107),Z4791,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1755,Z6084,Z1755,Z1755⟩,⟨(R u113 Z2506 113),(R Z7448 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3305⟩,⟨⟨Z982,(R (R Z4987 u12 12) u76 76),Z982,Z982⟩,⟨Z1967,(R (R Z6490 u64 64) u88 88),Z1967,Z1967⟩,Z2673,Z3608⟩⟩,⟨⟨⟨Z160,Z3997,Z160,Z160⟩,⟨(R Z1227 u22 22),Z5381,(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨Z2176,Z7024,Z2176,Z2176⟩,Z2872⟩,⟨⟨Z359,Z4476,Z359,Z359⟩,⟨(R u93 Z1518 93),Z5770,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2326 109),(R (R Z7335 u16 16) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u45 Z3108 45)⟩,⟨⟨Z755,Z4872,Z755,Z755⟩,⟨(R u43 Z1802 43),(R Z6188 u88 88),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2523 49),(R (R Z7647 u88 88) u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3372⟩,⟨⟨Z1003,(R (R Z5016 u12 12) u76 76),Z1003,Z1003⟩,⟨Z2008,Z6684,Z2008,Z2008⟩,Z2734,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3764,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z5045 u12 12) u76 76),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2056,Z6779,Z2056,Z2056⟩,Z2780⟩,⟨⟨(R u65 Z227 65),(R (R Z4100 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u30 Z1318 30),(R Z5487 u22 22),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u43 Z2225 43),(R Z7177 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2971⟩,⟨⟨(R Z402 u88 88),Z4620,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1608,Z5856,Z1608,Z1608⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7374 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3208 u94 94)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4937 u12 12) u22 22) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1879,Z6320,Z1879,Z1879⟩,⟨Z2574,Z7805,Z2574,Z2574⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1145 u88 88) u94 94),Z5241,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2079,(R Z6842 u92 92),Z2079,Z2079⟩,Z2818⟩,⟨⟨(R Z294 u78 78),Z4232,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1359 u92 92) u94 94),Z5630,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u43 Z2244 43),Z7279,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2992⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4734 u12 12) u76 76),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),Z6016,(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,⟨Z2482,(R (R Z7396 u16 16) u64 64),Z2482,Z2482⟩,Z3263⟩,⟨⟨Z934,(R (R (R Z4960 u12 12) u22 22) u76 76),Z934,Z934⟩,⟨(R u109 Z1925 109),Z6432,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R Z2650 u60 60),Z3572⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,⟨(R (R u87 Z1198 87) u88 88),Z5347,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2097,(R Z6918 u16 16),Z2097,Z2097⟩,Z2850⟩,⟨⟨Z335,(R Z4356 u22 22),Z335,Z335⟩,⟨Z1418,Z5666,Z1418,Z1418⟩,⟨(R u45 Z2312 45),(R Z7315 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u124 Z3080 124)⟩,⟨⟨(R u109 Z659 109),Z4797,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1770,(R Z6108 u16 16),Z1770,Z1770⟩,⟨(R u113 Z2510 113),(R (R Z7502 u88 88) u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R u124 Z3309 124)⟩,⟨⟨Z991,(R (R Z4993 u12 12) u76 76),Z991,Z991⟩,⟨Z1981,(R Z6548 u92 92),Z1981,Z1981⟩,(R u49 Z2682 49),Z3619⟩⟩,⟨⟨⟨Z180,(R (R Z4056 u12 12) u76 76),Z180,Z180⟩,⟨Z1278,Z5406,Z1278,Z1278⟩,⟨Z2200,(R Z7037 u16 16),Z2200,Z2200⟩,Z2883⟩,⟨⟨Z369,Z4508,Z369,Z369⟩,⟨(R u30 (R u14 Z1538 14) 30),Z5789,(R u30 (R u14 Z1538 14) 30),(R u30 (R u14 Z1538 14) 30)⟩,⟨(R u45 Z2331 45),(R (R Z7339 u16 16) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 Z3137 109)⟩,⟨⟨Z776,Z4884,Z776,Z776⟩,⟨(R u107 Z1827 107),(R Z6236 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2527 49),(R Z7674 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3388⟩,⟨⟨Z1007,(R (R Z5023 u12 12) u76 76),Z1007,Z1007⟩,⟨Z2020,Z6725,Z2020,Z2020⟩,(R Z2757 u22 22),Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3773,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1071 87),(R (R Z5050 u12 12) u76 76),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2060,Z6788,Z2060,Z2060⟩,Z2784⟩,⟨⟨(R u65 Z239 65),(R (R Z4108 u12 12) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1323,(R Z5504 u22 22),Z1323,Z1323⟩,⟨(R u107 Z2230 107),(R Z7186 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u124 Z2976 124)⟩,⟨⟨(R u1 Z414 1),Z4644,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 (R u87 Z1612 87) 93),Z5956,(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7380 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z906 u22 22),(R (R Z4944 u12 12) u76 76),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1884,Z6352,Z1884,Z1884⟩,⟨(R u49 Z2588 49),(R Z7822 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3843,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1186 87),Z5269,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2084,Z6857,Z2084,Z2084⟩,(R u87 Z2828 87)⟩,⟨⟨(R Z299 u78 78),Z4248,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1365,Z5638,Z1365,Z1365⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7294 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R u43 Z3016 43)⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4741 u12 12) u76 76),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6036,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2486,(R Z7410 u64 64),Z2486,Z2486⟩,(R u124 Z3296 124)⟩,⟨⟨(R Z959 u23 23),(R (R (R Z4965 u12 12) u22 22) u76 76),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1943,(R (R Z6456 u88 88) u92 92),Z1943,Z1943⟩,Z2661,Z3582⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3885,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1219,Z5354,Z1219,Z1219⟩,⟨Z2101,(R Z6927 u16 16),Z2101,Z2101⟩,Z2859⟩,⟨⟨(R u87 Z343 87),Z4432,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u93 Z1503 93),Z5697,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2317 109),(R (R Z7320 u16 16) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u124 Z3095 124)⟩,⟨⟨(R u30 (R u14 Z679 14) 30),(R Z4809 u22 22),(R u30 (R u14 Z679 14) 30),(R u30 (R u14 Z679 14) 30)⟩,⟨Z1775,(R Z6132 u92 92),Z1775,Z1775⟩,⟨(R u113 Z2514 113),(R (R Z7530 u64 64) u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3321⟩,⟨⟨Z995,(R (R Z4997 u12 12) u76 76),Z995,Z995⟩,⟨Z1988,Z6620,Z1988,Z1988⟩,(R u113 Z2712 113),Z3637⟩⟩,⟨⟨⟨Z190,(R (R Z4071 u12 12) u76 76),Z190,Z190⟩,⟨(R u93 Z1286 93),(R Z5431 u22 22),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2204,(R Z7063 u16 16),Z2204,Z2204⟩,(R Z2891 u88 88)⟩,⟨⟨(R Z379 u16 16),Z4560,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1579,Z5803,Z1579,Z1579⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z7343 u16 16) u92 92),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,(R u109 Z3145 109)⟩,⟨⟨Z823,Z4903,Z823,Z823⟩,⟨Z1837,(R (R Z6246 u16 16) u88 88),Z1837,Z1837⟩,⟨(R u49 Z2531 49),(R Z7679 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3451⟩,⟨⟨Z1019,(R (R Z5030 u12 12) u76 76),Z1019,Z1019⟩,⟨Z2043,(R Z6763 u64 64),Z2043,Z2043⟩,Z2764,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1038 u88 88),(R (R Z5036 u12 12) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2049,(R (R Z6769 u16 16) u92 92),Z2049,Z2049⟩,Z2773⟩,⟨⟨(R u1 Z195 1),(R (R Z4076 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1304,(R Z5442 u22 22),Z1304,Z1304⟩,⟨(R u43 Z2214 43),(R (R Z7117 u64 64) u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u113 Z2937 113)⟩,⟨⟨Z386,Z4576,Z386,Z386⟩,⟨(R u93 (R u87 Z1600 87) 93),Z5828,(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R u109 Z2357 109),(R (R Z7357 u16 16) u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u30 Z3167 30)⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R (R Z4927 u12 12) u76 76),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1863,(R Z6276 u16 16),Z1863,Z1863⟩,⟨(R u113 Z2552 113),(R (R Z7696 u64 64) u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3800,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 (R u87 Z1083 87) 93),Z5202,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z2065,(R Z6805 u64 64),Z2065,Z2065⟩,Z2792⟩,⟨⟨(R Z270 u22 22),(R Z4196 u22 22),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1341,Z5596,Z1341,Z1341⟩,⟨(R u107 Z2237 107),(R Z7217 u92 92),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u124 Z2985 124)⟩,⟨⟨Z455,Z4688,Z455,Z455⟩,⟨Z1625,Z5980,Z1625,Z1625⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7386 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3238⟩,⟨⟨Z923,(R (R Z4951 u12 12) u76 76),Z923,Z923⟩,⟨Z1889,Z6388,Z1889,Z1889⟩,⟨(R u113 Z2613 113),Z7837,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1191 87),Z5302,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2090,Z6872,Z2090,Z2090⟩,Z2834⟩,⟨⟨Z318,Z4308,Z318,Z318⟩,⟨Z1400,Z5645,Z1400,Z1400⟩,⟨(R u45 Z2300 45),(R Z7302 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨(R u107 Z554 107),(R (R Z4747 u12 12) u76 76),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1742,Z6072,Z1742,Z1742⟩,⟨(R u49 Z2496 49),(R Z7434 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R u124 Z3302 124)⟩,⟨⟨(R u87 Z979 87),(R (R Z4984 u12 12) u76 76),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1964,(R Z6480 u88 88),Z1964,Z1964⟩,(R u124 Z2669 124),Z3601⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3966,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1224 u22 22) u23 23),Z5376,(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7016,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2868⟩,⟨⟨Z354,Z4462,Z354,Z354⟩,⟨(R (R u93 Z1515 93) u94 94),Z5767,(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,⟨(R u109 Z2323 109),(R (R Z7331 u16 16) u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u124 (R Z3103 u92 92) 124)⟩,⟨⟨(R Z747 u16 16),Z4860,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1782,(R Z6168 u64 64),Z1782,Z1782⟩,⟨(R u113 Z2519 113),(R Z7622 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3337⟩,⟨⟨Z1000,(R (R Z5013 u12 12) u76 76),Z1000,Z1000⟩,⟨Z1993,(R Z6672 u64 64),Z1993,Z1993⟩,(R u113 Z2720 113),Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3761,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1042,(R (R Z5041 u12 12) u76 76),Z1042,Z1042⟩,⟨Z2053,(R Z6776 u16 16),Z2053,Z2053⟩,Z2777⟩,⟨⟨(R u65 Z221 65),(R (R Z4088 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u30 Z1312 30),(R Z5450 u22 22),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u43 Z2222 43),(R Z7162 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2965⟩,⟨⟨Z394,Z4592,Z394,Z394⟩,⟨Z1604,Z5843,Z1604,Z1604⟩,⟨(R u109 Z2363 109),(R (R (R Z7361 u16 16) u64 64) u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3205⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4933 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1873,Z6296,Z1873,Z1873⟩,⟨(R u113 Z2556 113),(R Z7755 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3814,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1140,(R Z5216 u22 22),Z1140,Z1140⟩,⟨Z2069,(R Z6824 u88 88),Z2069,Z2069⟩,Z2815⟩,⟨⟨Z285,Z4220,Z285,Z285⟩,⟨(R (R Z1354 u92 92) u94 94),Z5615,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u107 Z2241 107),(R Z7255 u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2989⟩,⟨⟨(R u14 Z478 14),Z4716,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u30 Z1636 30),Z6006,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨Z2475,(R (R Z7391 u16 16) u64 64),Z2475,Z2475⟩,Z3260⟩,⟨⟨Z931,(R (R (R Z4957 u12 12) u22 22) u76 76),Z931,Z931⟩,⟨(R u45 Z1905 45),Z6420,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2626,Z7843,Z2626,Z2626⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3874,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5323 u22 22),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2094,(R Z6885 u16 16),Z2094,Z2094⟩,Z2844⟩,⟨⟨(R u87 Z329 87),(R Z4340 u22 22),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1409 u92 92),Z5652,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2309 45),(R (R Z7308 u16 16) u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z559 u76 76),Z4792,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1756,Z6092,Z1756,Z1756⟩,⟨(R u113 Z2507 113),(R Z7451 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3306⟩,⟨⟨Z986,(R (R Z4989 u12 12) u76 76),Z986,Z986⟩,⟨Z1969,(R (R Z6492 u64 64) u88 88),Z1969,Z1969⟩,(R u124 Z2674 124),Z3613⟩⟩,⟨⟨⟨Z164,Z4000,Z164,Z164⟩,⟨Z1254,Z5398,Z1254,Z1254⟩,⟨Z2177,(R Z7026 u64 64),Z2177,Z2177⟩,Z2877⟩,⟨⟨Z360,Z4480,Z360,Z360⟩,⟨(R u30 (R u14 Z1531 14) 30),Z5772,(R u30 (R u14 Z1531 14) 30),(R u30 (R u14 Z1531 14) 30)⟩,⟨(R u109 Z2327 109),(R (R Z7336 u16 16) u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u45 Z3117 45)⟩,⟨⟨Z773,Z4876,Z773,Z773⟩,⟨(R u107 Z1815 107),Z6208,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2524 49),(R (R Z7648 u88 88) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3375⟩,⟨⟨Z1004,(R (R Z5017 u12 12) u76 76),Z1004,Z1004⟩,⟨Z2012,Z6696,Z2012,Z2012⟩,Z2745,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3765,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1067 u22 22) u29 29),(R (R Z5046 u12 12) u76 76),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z2057,(R Z6781 u88 88),Z2057,Z2057⟩,Z2781⟩,⟨⟨(R u65 Z231 65),(R (R Z4102 u12 12) u76 76),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u30 Z1319 30),(R Z5494 u22 22),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u107 Z2227 107),(R (R Z7178 u16 16) u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z2972 u60 60)⟩,⟨⟨(R Z403 u88 88),Z4624,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u93 (R u87 Z1609 87) 93),Z5858,(R u93 (R u87 Z1609 87) 93),(R u93 (R u87 Z1609 87) 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7376 u16 16) u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4939 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1880,Z6324,Z1880,Z1880⟩,⟨Z2575,(R Z7811 u64 64),Z2575,Z2575⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1146 u94 94),Z5242,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2080,(R Z6843 u92 92),Z2080,Z2080⟩,(R u87 Z2820 87)⟩,⟨⟨(R Z295 u78 78),Z4234,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1360,Z5631,Z1360,Z1360⟩,⟨(R u43 Z2247 43),(R Z7282 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2997⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R (R Z4736 u12 12) u22 22) u76 76),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u94 94),Z6020,(R (R (R Z1673 u88 88) u92 92) u94 94),(R (R (R Z1673 u88 88) u92 92) u94 94)⟩,⟨Z2483,(R Z7399 u88 88),Z2483,Z2483⟩,(R u124 Z3291 124)⟩,⟨⟨Z936,(R (R (R Z4961 u12 12) u22 22) u76 76),Z936,Z936⟩,⟨(R u109 Z1930 109),Z6440,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2651,Z3575⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3882,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u87 Z1199 87) u88 88),Z5348,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2098,(R (R Z6920 u16 16) u88 88),Z2098,Z2098⟩,Z2852⟩,⟨⟨(R u87 Z336 87),(R Z4364 u22 22),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1424,Z5671,Z1424,Z1424⟩,⟨(R u109 Z2313 109),(R Z7316 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u124 Z3083 124)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4800 u22 22),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1771,Z6116,Z1771,Z1771⟩,⟨(R u113 Z2511 113),(R Z7507 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3314⟩,⟨⟨Z992,(R (R Z4994 u12 12) u76 76),Z992,Z992⟩,⟨Z1982,(R Z6552 u92 92),Z1982,Z1982⟩,(R u49 Z2688 49),Z3620⟩⟩,⟨⟨⟨Z186,(R (R (R Z4062 u12 12) u22 22) u76 76),Z186,Z186⟩,⟨(R Z1279 u29 29),Z5410,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2201,(R (R Z7056 u16 16) u88 88),Z2201,Z2201⟩,(R Z2888 u88 88)⟩,⟨⟨Z372,Z4512,Z372,Z372⟩,⟨(R u30 (R (R Z1541 u22 22) u29 29) 30),Z5791,(R u30 (R (R Z1541 u22 22) u29 29) 30),(R u30 (R (R Z1541 u22 22) u29 29) 30)⟩,⟨(R u45 Z2332 45),(R (R Z7340 u16 16) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 Z3139 109)⟩,⟨⟨Z811,Z4885,Z811,Z811⟩,⟨(R u107 Z1828 107),(R Z6238 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2528 49),(R Z7675 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3392⟩,⟨⟨Z1008,(R (R Z5025 u12 12) u76 76),Z1008,Z1008⟩,⟨Z2021,(R Z6732 u16 16),Z2021,Z2021⟩,(R Z2759 u22 22),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3793,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1072 87),(R (R Z5052 u12 12) u76 76),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2061,(R Z6792 u64 64),Z2061,Z2061⟩,Z2785⟩,⟨⟨Z244,(R (R Z4114 u12 12) u76 76),Z244,Z244⟩,⟨(R u30 Z1324 30),(R Z5505 u22 22),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u107 Z2233 107),(R (R Z7187 u16 16) u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2978⟩,⟨⟨(R u65 Z434 65),Z4648,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 (R u87 Z1613 87) 93),Z5960,(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7382 u16 16) u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z908 u22 22),(R (R Z4946 u12 12) u76 76),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1885,(R Z6356 u88 88),Z1885,Z1885⟩,⟨(R u113 Z2602 113),(R Z7831 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3845,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1187 87),Z5292,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2085,Z6863,Z2085,Z2085⟩,(R u87 Z2829 87)⟩,⟨⟨Z300,Z4252,Z300,Z300⟩,⟨Z1371,Z5639,Z1371,Z1371⟩,⟨(R u107 Z2273 107),(R (R Z7295 u16 16) u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u43 Z3018 43)⟩,⟨⟨Z512,(R (R Z4743 u12 12) u76 76),Z512,Z512⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6040 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2490 49),(R Z7422 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u124 Z3297 124)⟩,⟨⟨(R u87 Z967 87),(R (R Z4979 u12 12) u76 76),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1950,(R Z6464 u88 88),Z1950,Z1950⟩,(R u124 Z2662 124),Z3583⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3886,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1220,Z5355,Z1220,Z1220⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6931 u16 16) u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2861 u64 64)⟩,⟨⟨(R u87 Z345 87),Z4440,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u93 Z1509 93),Z5700,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2319 109),(R (R Z7322 u16 16) u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u124 Z3099 124)⟩,⟨⟨(R u30 (R u14 Z688 14) 30),(R Z4812 u22 22),(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨Z1778,Z6148,Z1778,Z1778⟩,⟨(R u113 Z2515 113),(R Z7563 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3322⟩,⟨⟨Z996,(R (R Z4998 u12 12) u76 76),Z996,Z996⟩,⟨Z1989,Z6640,Z1989,Z1989⟩,(R u113 Z2713 113),Z3639⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z4072 u12 12) u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u93 Z1287 93),(R Z5433 u22 22),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2205,(R Z7065 u16 16),Z2205,Z2205⟩,(R Z2892 u88 88)⟩,⟨⟨Z380,Z4562,Z380,Z380⟩,⟨Z1582,Z5807,Z1582,Z1582⟩,⟨(R u45 Z2337 45),(R Z7351 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R (R Z4921 u12 12) u76 76),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1850,(R (R Z6248 u16 16) u88 88),Z1850,Z1850⟩,⟨(R u49 Z2532 49),(R (R Z7681 u64 64) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3452⟩,⟨⟨Z1025,(R (R Z5031 u12 12) u76 76),Z1025,Z1025⟩,⟨Z2044,(R Z6764 u16 16),Z2044,Z2044⟩,Z2768,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3758,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1039 u92 92),(R (R Z5037 u12 12) u76 76),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2050,(R Z6773 u16 16),Z2050,Z2050⟩,Z2774⟩,⟨⟨(R u1 Z200 1),(R (R Z4082 u12 12) u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1307,(R Z5445 u22 22),Z1307,Z1307⟩,⟨(R u43 Z2216 43),(R (R Z7136 u64 64) u92 92),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2942⟩,⟨⟨Z388,Z4584,Z388,Z388⟩,⟨(R u93 Z1601 93),Z5830,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u109 Z2358 109),(R (R Z7358 u16 16) u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u30 Z3176 30)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4929 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1866,(R Z6280 u16 16),Z1866,Z1866⟩,⟨(R u113 Z2553 113),(R (R Z7747 u64 64) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3810,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1127,Z5206,Z1127,Z1127⟩,⟨Z2066,Z6812,Z2066,Z2066⟩,Z2795⟩,⟨⟨Z276,Z4206,Z276,Z276⟩,⟨Z1342,Z5609,Z1342,Z1342⟩,⟨(R u107 Z2238 107),(R Z7226 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u124 Z2986 124)⟩,⟨⟨Z459,Z4692,Z459,Z459⟩,⟨(R u30 Z1626 30),(R Z5984 u88 88),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7387 u16 16) u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3246⟩,⟨⟨Z924,(R (R (R Z4953 u12 12) u22 22) u76 76),Z924,Z924⟩,⟨Z1890,Z6392,Z1890,Z1890⟩,⟨(R u113 Z2614 113),Z7838,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1192 87),Z5305,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2091,(R Z6873 u64 64),Z2091,Z2091⟩,Z2840⟩,⟨⟨(R Z321 u23 23),(R Z4324 u22 22),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1401,Z5646,Z1401,Z1401⟩,⟨(R u45 Z2301 45),(R Z7304 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u107 Z556 107),(R (R Z4749 u12 12) u76 76),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1748,Z6076,Z1748,Z1748⟩,⟨(R u49 Z2499 49),Z7442,(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R u124 Z3303 124)⟩,⟨⟨(R u87 Z980 87),(R (R Z4985 u12 12) u76 76),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1965,(R Z6484 u88 88),Z1965,Z1965⟩,(R u124 Z2671 124),Z3602⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3976 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1225 u22 22) u23 23),Z5377,(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨Z2155,(R Z7021 u64 64),Z2155,Z2155⟩,Z2869⟩,⟨⟨Z356,Z4464,Z356,Z356⟩,⟨(R (R u93 Z1516 93) u94 94),Z5768,(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,⟨(R u109 Z2324 109),(R (R Z7332 u16 16) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u124 (R Z3104 u92 92) 124)⟩,⟨⟨(R Z748 u16 16),Z4868,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1784,(R Z6172 u16 16),Z1784,Z1784⟩,⟨(R u113 Z2521 113),(R Z7631 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3353⟩,⟨⟨Z1001,(R (R Z5014 u12 12) u76 76),Z1001,Z1001⟩,⟨Z1995,Z6676,Z1995,Z1995⟩,(R u113 Z2726 113),Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R Z5042 u12 12) u76 76),(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z2054,(R Z6777 u16 16),Z2054,Z2054⟩,Z2778⟩,⟨⟨(R u65 Z225 65),(R (R Z4092 u12 12) u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u30 Z1313 30),(R Z5469 u22 22),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u43 Z2223 43),(R Z7173 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2966⟩,⟨⟨Z397,Z4596,Z397,Z397⟩,⟨(R u87 Z1606 87),Z5853,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R Z2381 u78 78),(R Z7371 u16 16),(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R Z3206 u94 94)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4935 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1875,(R Z6304 u88 88),Z1875,Z1875⟩,⟨(R u113 Z2557 113),(R Z7759 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3491⟩⟩,⟨⟨⟨Z35,Z3823,Z35,Z35⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5217 u22 22),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2076,(R (R Z6828 u64 64) u88 88),Z2076,Z2076⟩,Z2816⟩,⟨⟨Z289,Z4224,Z289,Z289⟩,⟨(R (R Z1355 u92 92) u94 94),Z5616,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2242,(R (R Z7256 u64 64) u92 92),Z2242,Z2242⟩,Z2990⟩,⟨⟨Z495,Z4720,Z495,Z495⟩,⟨(R (R Z1650 u16 16) u64 64),Z6008,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2476,(R Z7392 u16 16),Z2476,Z2476⟩,Z3261⟩,⟨⟨Z932,(R (R (R Z4958 u12 12) u22 22) u76 76),Z932,Z932⟩,⟨(R u109 Z1918 109),Z6424,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2628,(R Z7847 u64 64),Z2628,Z2628⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5325 u22 22),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2095,(R Z6900 u64 64),Z2095,Z2095⟩,Z2846⟩,⟨⟨(R u87 Z332 87),(R Z4350 u22 22),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R Z1411 u92 92),Z5664,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2310 45),(R (R Z7310 u16 16) u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4794,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1768,Z6096,Z1768,Z1768⟩,⟨(R u113 Z2508 113),(R (R Z7452 u64 64) u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u124 Z3307 124)⟩,⟨⟨Z989,(R (R Z4990 u12 12) u76 76),Z989,Z989⟩,⟨Z1975,Z6508,Z1975,Z1975⟩,Z2677,Z3614⟩⟩,⟨⟨⟨Z173,Z4044,Z173,Z173⟩,⟨(R Z1275 u29 29),Z5401,(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2178,(R Z7030 u64 64),Z2178,Z2178⟩,Z2878⟩,⟨⟨Z363,Z4484,Z363,Z363⟩,⟨(R u30 Z1532 30),Z5773,(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u109 Z2328 109),(R (R Z7337 u16 16) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u45 Z3119 45)⟩,⟨⟨Z774,Z4878,Z774,Z774⟩,⟨(R u107 Z1818 107),Z6216,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2525 49),(R (R (R Z7651 u64 64) u88 88) u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3378⟩,⟨⟨Z1005,(R (R Z5019 u12 12) u76 76),Z1005,Z1005⟩,⟨Z2017,(R Z6708 u64 64),Z2017,Z2017⟩,Z2748,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3767,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1068 u23 23) u29 29),(R (R Z5047 u12 12) u76 76),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2058,(R Z6783 u92 92),Z2058,Z2058⟩,Z2782⟩,⟨⟨(R u65 Z232 65),(R (R Z4104 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 Z1320 30),(R Z5495 u22 22),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u107 Z2228 107),(R Z7182 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u124 Z2973 124)⟩,⟨⟨(R Z404 u88 88),Z4628,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u93 Z1610 93),Z5862,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7377 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3210 u94 94)⟩,⟨⟨(R Z904 u22 22),(R (R Z4940 u12 12) u76 76),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1882,Z6332,Z1882,Z1882⟩,⟨(R u49 Z2576 49),(R Z7816 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3831,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1147 u88 88) u94 94),Z5245,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2082,(R Z6844 u92 92),Z2082,Z2082⟩,(R u87 Z2822 87)⟩,⟨⟨(R Z297 u78 78),Z4240,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1361,Z5632,Z1361,Z1361⟩,⟨(R u107 Z2269 107),(R Z7291 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z2999⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4738 u12 12) u76 76),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u94 94),Z6024,(R (R (R Z1677 u88 88) u92 92) u94 94),(R (R (R Z1677 u88 88) u92 92) u94 94)⟩,⟨Z2484,(R Z7401 u92 92),Z2484,Z2484⟩,Z3294⟩,⟨⟨(R Z957 u23 23),(R (R (R Z4962 u12 12) u22 22) u76 76),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u109 Z1931 109),Z6444,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u124 Z2659 124),Z3578⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3883,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1200 87),Z5350,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2099,(R (R Z6922 u16 16) u92 92),Z2099,Z2099⟩,Z2853⟩,⟨⟨(R u87 Z340 87),(R Z4368 u22 22),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1435 u60 60),Z5693,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u109 Z2315 109),(R Z7317 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u124 Z3089 124)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4801 u22 22),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1772,Z6120,Z1772,Z1772⟩,⟨(R u113 Z2512 113),(R (R Z7511 u64 64) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3318⟩,⟨⟨Z993,(R (R Z4995 u12 12) u76 76),Z993,Z993⟩,⟨Z1985,(R Z6560 u92 92),Z1985,Z1985⟩,(R u49 Z2694 49),Z3632⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R (R Z4064 u12 12) u22 22) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u93 Z1281 93),Z5413,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2202,(R (R Z7058 u16 16) u92 92),Z2202,Z2202⟩,(R Z2889 u88 88)⟩,⟨⟨(R Z375 u16 16),Z4556,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1572,Z5792,Z1572,Z1572⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7341 u16 16) u88 88),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z812,Z4887,Z812,Z812⟩,⟨(R u107 Z1830 107),(R Z6240 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2529 49),(R (R Z7677 u64 64) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3394⟩,⟨⟨Z1009,(R (R Z5027 u12 12) u76 76),Z1009,Z1009⟩,⟨Z2022,Z6742,Z2022,Z2022⟩,(R Z2760 u22 22),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3794,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1076 93),(R (R Z5053 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2062,(R Z6794 u88 88),Z2062,Z2062⟩,Z2786⟩,⟨⟨Z247,(R (R Z4116 u12 12) u76 76),Z247,Z247⟩,⟨(R u30 Z1325 30),Z5588,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u107 Z2234 107),(R Z7192 u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2979⟩,⟨⟨(R u65 Z437 65),Z4674,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1614 93),Z5964,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7383 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z920,(R (R Z4947 u12 12) u76 76),Z920,Z920⟩,⟨Z1886,(R Z6364 u92 92),Z1886,Z1886⟩,⟨(R u113 Z2603 113),Z7833,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3847,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1188 87),Z5298,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2086,Z6869,Z2086,Z2086⟩,(R u87 Z2831 87)⟩,⟨⟨Z302,Z4280,Z302,Z302⟩,⟨Z1383,Z5641,Z1383,Z1383⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z7296 u16 16),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨(R u43 Z525 43),(R (R Z4744 u12 12) u76 76),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6048,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2491 49),(R (R Z7424 u88 88) u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3299⟩,⟨⟨(R u87 Z968 87),(R (R Z4981 u12 12) u76 76),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1955,(R Z6466 u88 88),Z1955,Z1955⟩,(R u124 Z2663 124),Z3585⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3906,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1221,Z5356,Z1221,Z1221⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6936 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2864 u64 64)⟩,⟨⟨(R u87 Z346 87),Z4450,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u93 Z1510 93),Z5701,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2320 109),(R Z7324 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u124 (R Z3100 u92 92) 124)⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z4834,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1779,Z6152,Z1779,Z1779⟩,⟨(R u113 Z2516 113),(R Z7565 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3324⟩,⟨⟨Z997,(R (R Z5000 u12 12) u76 76),Z997,Z997⟩,⟨Z1990,Z6648,Z1990,Z1990⟩,(R u113 Z2714 113),Z3653⟩⟩,⟨⟨⟨(R Z192 u76 76),(R (R Z4073 u12 12) u76 76),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u93 Z1292 93),(R Z5437 u22 22),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2206,(R (R Z7067 u16 16) u64 64),Z2206,Z2206⟩,Z2893⟩,⟨⟨Z381,Z4568,Z381,Z381⟩,⟨Z1591,Z5818,Z1591,Z1591⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z7354 u16 16) u92 92),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R (R (R Z4922 u12 12) u22 22) u76 76),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1853,(R (R Z6254 u16 16) u92 92),Z1853,Z1853⟩,⟨(R u113 Z2549 113),(R Z7682 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3454⟩,⟨⟨Z1031,(R (R Z5032 u12 12) u76 76),Z1031,Z1031⟩,⟨Z2046,(R Z6765 u16 16),Z2046,Z2046⟩,Z2769,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3759,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z5038 u12 12) u76 76),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2051,(R Z6774 u16 16),Z2051,Z2051⟩,Z2775⟩,⟨⟨(R u1 Z201 1),(R (R Z4084 u12 12) u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u30 Z1308 30),(R Z5446 u22 22),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u43 Z2217 43),Z7159,(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z2946⟩,⟨⟨Z390,Z4586,Z390,Z390⟩,⟨(R u93 Z1602 93),Z5837,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u109 Z2360 109),(R (R Z7359 u16 16) u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4931 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1869,(R Z6284 u16 16),Z1869,Z1869⟩,⟨(R u113 Z2554 113),(R (R Z7753 u64 64) u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3811,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1128,(R Z5209 u22 22),Z1128,Z1128⟩,⟨Z2067,(R (R Z6819 u88 88) u92 92),Z2067,Z2067⟩,Z2801⟩,⟨⟨Z277,Z4208,Z277,Z277⟩,⟨Z1343,Z5610,Z1343,Z1343⟩,⟨(R u107 Z2239 107),(R Z7247 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u124 Z2987 124)⟩,⟨⟨(R u14 Z466 14),Z4702,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u30 Z1627 30),(R Z5992 u92 92),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7388 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3252⟩,⟨⟨Z926,(R (R (R Z4954 u12 12) u22 22) u76 76),Z926,Z926⟩,⟨(R u45 Z1892 45),(R Z6404 u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2616 113),(R Z7839 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1193 87),(R Z5317 u22 22),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2092,(R Z6880 u64 64),Z2092,Z2092⟩,Z2841⟩,⟨⟨(R Z323 u23 23),(R Z4332 u22 22),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1407 u92 92),Z5648,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2307 45),(R Z7305 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u107 Z557 107),(R (R Z4750 u12 12) u76 76),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1754,Z6080,Z1754,Z1754⟩,⟨(R u49 Z2505 49),(R Z7443 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3304⟩,⟨⟨(R u87 Z981 87),(R (R Z4986 u12 12) u76 76),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1966,(R Z6488 u88 88),Z1966,Z1966⟩,(R u124 Z2672 124),Z3604⟩⟩,⟨⟨⟨Z141,(R Z3992 u22 22),Z141,Z141⟩,⟨(R Z1226 u23 23),Z5380,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2175,Z7023,Z2175,Z2175⟩,Z2871⟩,⟨⟨Z357,Z4468,Z357,Z357⟩,⟨(R (R u93 Z1517 93) u94 94),Z5769,(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,⟨(R u109 Z2325 109),(R (R (R Z7333 u16 16) u88 88) u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3105⟩,⟨⟨(R Z749 u16 16),Z4871,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u43 Z1789 43),Z6184,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2522,(R (R Z7646 u88 88) u92 92),Z2522,Z2522⟩,Z3357⟩,⟨⟨Z1002,(R (R Z5015 u12 12) u76 76),Z1002,Z1002⟩,⟨Z1996,Z6680,Z1996,Z1996⟩,Z2731,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R Z5043 u12 12) u76 76),(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z2055,(R (R Z6778 u16 16) u64 64),Z2055,Z2055⟩,Z2779⟩,⟨⟨(R u65 Z226 65),(R (R Z4096 u12 12) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u30 Z1314 30),(R Z5480 u22 22),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u43 Z2224 43),(R (R Z7176 u16 16) u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z2968 u60 60)⟩,⟨⟨(R Z400 u88 88),Z4616,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u87 Z1607 87),Z5855,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7372 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3207 u94 94)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4936 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1876,(R Z6312 u92 92),Z1876,Z1876⟩,⟨(R u113 Z2558 113),(R Z7802 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3826,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1143 u88 88) u94 94),Z5237,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2077,Z6833,Z2077,Z2077⟩,(R u87 Z2817 87)⟩,⟨⟨Z292,Z4230,Z292,Z292⟩,⟨(R (R Z1356 u92 92) u94 94),Z5623,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u43 Z2243 43),(R Z7277 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2991⟩,⟨⟨Z505,Z4732,Z505,Z505⟩,⟨Z1661,Z6012,Z1661,Z1661⟩,⟨Z2481,(R (R Z7394 u16 16) u64 64),Z2481,Z2481⟩,Z3262⟩,⟨⟨Z933,(R (R (R Z4959 u12 12) u22 22) u76 76),Z933,Z933⟩,⟨(R u109 Z1924 109),Z6428,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2647,Z3557⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3880,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u87 Z1197 87) u88 88),Z5342,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2096,(R Z6916 u64 64),Z2096,Z2096⟩,Z2847⟩,⟨⟨(R u87 Z334 87),(R Z4352 u22 22),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1414,Z5665,Z1414,Z1414⟩,⟨(R u45 Z2311 45),(R Z7314 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u124 Z3079 124)⟩,⟨⟨(R u109 Z657 109),Z4795,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1769,(R Z6100 u64 64),Z1769,Z1769⟩,⟨(R u113 Z2509 113),(R Z7478 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R u124 Z3308 124)⟩,⟨⟨Z990,(R (R Z4992 u12 12) u76 76),Z990,Z990⟩,⟨Z1979,(R Z6544 u92 92),Z1979,Z1979⟩,Z2681,Z3618⟩⟩,⟨⟨⟨Z174,(R (R Z4054 u12 12) u76 76),Z174,Z174⟩,⟨(R Z1276 u29 29),Z5403,(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2199,(R Z7035 u64 64),Z2199,Z2199⟩,Z2880⟩,⟨⟨Z365,Z4492,Z365,Z365⟩,⟨(R u30 (R u14 Z1535 14) 30),Z5778,(R u30 (R u14 Z1535 14) 30),(R u30 (R u14 Z1535 14) 30)⟩,⟨(R u45 Z2330 45),(R (R Z7338 u16 16) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 Z3134 109)⟩,⟨⟨Z775,Z4879,Z775,Z775⟩,⟨(R u107 Z1819 107),Z6220,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2526 49),(R Z7673 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3385⟩,⟨⟨Z1006,(R (R Z5020 u12 12) u76 76),Z1006,Z1006⟩,⟨Z2018,(R Z6715 u16 16),Z2018,Z2018⟩,(R Z2756 u22 22),Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3769,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 (R u87 Z1070 87) 93),(R (R Z5049 u12 12) u76 76),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z2059,Z6787,Z2059,Z2059⟩,Z2783⟩,⟨⟨(R u65 Z233 65),(R (R Z4106 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1322,(R Z5498 u22 22),Z1322,Z1322⟩,⟨(R u107 Z2229 107),(R Z7183 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u124 Z2975 124)⟩,⟨⟨(R Z405 u88 88),Z4636,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u93 Z1611 93),Z5868,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7378 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3211⟩,⟨⟨(R Z905 u22 22),(R (R Z4942 u12 12) u76 76),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1883,(R Z6348 u64 64),Z1883,Z1883⟩,⟨(R u49 Z2579 49),Z7819,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3842,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1185 87),Z5252,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2083,(R (R Z6847 u64 64) u92 92),Z2083,Z2083⟩,(R u87 Z2823 87)⟩,⟨⟨(R Z298 u78 78),Z4246,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1362,Z5636,Z1362,Z1362⟩,⟨(R u107 Z2270 107),(R Z7293 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u43 Z3011 43)⟩,⟨⟨(R Z510 u78 78),(R (R Z4739 u12 12) u76 76),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1678,Z6032,Z1678,Z1678⟩,⟨Z2485,Z7406,Z2485,Z2485⟩,(R u124 Z3295 124)⟩,⟨⟨(R Z958 u23 23),(R (R (R Z4964 u12 12) u22 22) u76 76),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1939,(R Z6448 u64 64),Z1939,Z1939⟩,Z2660,Z3581⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3884,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1218,Z5353,Z1218,Z1218⟩,⟨Z2100,(R Z6926 u16 16),Z2100,Z2100⟩,Z2856⟩,⟨⟨(R u87 Z342 87),Z4424,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R Z1436 u12 12) u60 60),Z5696,(R (R Z1436 u12 12) u60 60),(R (R Z1436 u12 12) u60 60)⟩,⟨(R u109 Z2316 109),(R (R Z7319 u16 16) u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u124 Z3090 124)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4805 u22 22),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1774,(R Z6124 u88 88),Z1774,Z1774⟩,⟨(R u113 Z2513 113),(R Z7526 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3320⟩,⟨⟨Z994,(R (R Z4996 u12 12) u76 76),Z994,Z994⟩,⟨Z1986,Z6608,Z1986,Z1986⟩,(R u113 Z2708 113),Z3635⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4069 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1284,Z5417,Z1284,Z1284⟩,⟨Z2203,(R Z7062 u16 16),Z2203,Z2203⟩,(R Z2890 u88 88)⟩,⟨⟨(R Z377 u16 16),Z4558,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1578,Z5797,Z1578,Z1578⟩,⟨(R u45 Z2334 45),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u109 Z3143 109)⟩,⟨⟨Z813,Z4894,Z813,Z813⟩,⟨Z1833,(R Z6244 u16 16),Z1833,Z1833⟩,⟨(R u49 Z2530 49),(R Z7678 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3399⟩,⟨⟨Z1018,(R (R Z5028 u12 12) u76 76),Z1018,Z1018⟩,⟨Z2032,Z6758,Z2032,Z2032⟩,Z2762,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3795,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1077 93),(R (R Z5056 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2063,Z6800,Z2063,Z2063⟩,Z2787⟩,⟨⟨(R u14 Z258 14),(R (R Z4118 u12 12) u76 76),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u30 Z1326 30),Z5592,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u107 Z2235 107),Z7200,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u124 Z2983 124)⟩,⟨⟨(R u65 Z440 65),Z4676,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u87 Z1615 87),(R Z5966 u16 16),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2435,(R Z7384 u16 16),Z2435,Z2435⟩,(R Z3236 u64 64)⟩,⟨⟨Z921,(R (R Z4948 u12 12) u76 76),Z921,Z921⟩,⟨Z1887,Z6380,Z1887,Z1887⟩,⟨(R u113 Z2604 113),Z7834,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3849,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1189 87),Z5299,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2088,Z6870,Z2088,Z2088⟩,(R u87 Z2832 87)⟩,⟨⟨Z305,Z4284,Z305,Z305⟩,⟨Z1385,Z5642,Z1385,Z1385⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z7297 u16 16) u92 92),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R u43 Z531 43),(R (R Z4745 u12 12) u76 76),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6056 u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2492 49),(R Z7429 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3300⟩,⟨⟨(R u87 Z969 87),(R (R Z4982 u12 12) u76 76),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1956,(R Z6468 u88 88),Z1956,Z1956⟩,(R u124 Z2665 124),Z3598⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3926,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1222 u22 22) u23 23),Z5358,(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6970 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2865 u64 64)⟩,⟨⟨Z348,Z4452,Z348,Z348⟩,⟨(R (R u93 Z1513 93) u94 94),Z5761,(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,⟨(R u109 Z2321 109),(R Z7326 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u124 (R Z3101 u92 92) 124)⟩,⟨⟨Z724,Z4836,Z724,Z724⟩,⟨Z1780,Z6156,Z1780,Z1780⟩,⟨(R u113 Z2517 113),(R (R Z7577 u64 64) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3325⟩,⟨⟨Z998,(R (R Z5001 u12 12) u76 76),Z998,Z998⟩,⟨Z1991,Z6658,Z1991,Z1991⟩,(R u113 Z2718 113),Z3654⟩⟩,⟨⟨⟨(R Z193 u76 76),(R (R Z4074 u12 12) u76 76),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u93 Z1293 93),(R Z5438 u22 22),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u43 Z2212 43),(R Z7081 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u49 Z2902 49)⟩,⟨⟨Z383,Z4570,Z383,Z383⟩,⟨(R (R Z1594 u23 23) u29 29),Z5819,(R (R Z1594 u23 23) u29 29),(R (R Z1594 u23 23) u29 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z7355 u16 16) u92 92),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R (R Z4924 u12 12) u76 76),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1858,(R (R Z6256 u16 16) u92 92),Z1858,Z1858⟩,⟨(R u113 Z2550 113),(R (R Z7686 u64 64) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3460⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R (R Z5034 u12 12) u76 76),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2047,(R Z6766 u16 16),Z2047,Z2047⟩,Z2770,Z3733⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23418 ok23418)
