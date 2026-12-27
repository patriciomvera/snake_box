import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s22802 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138548666662956) (lf 57349) (lf 57349)) (node (lf 31339638579221) (lf 1117009268706312276) (lf 31339638579221) (lf 31339638579221)) (node (lf 2056413) (lf 6567806583544469602324) (lf 2056413) (lf 2056413)) (lf 141304291885304)) (node (node (lf 2885804043) (lf 12080889908) (lf 2885804043) (lf 2885804043)) (node (lf 33539064487979) (lf 1071979316391034894) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892455) (lf 7010528451209908797478) (lf 1892455) (lf 1892455)) (lf 3195205)) (node (node (lf 10671546503) (lf 12080021548) (lf 10671546503) (lf 10671546503)) (node (lf 13490512007) (lf 1071984269629177960) (lf 13490512007) (lf 13490512007)) (node (lf 140203773452495) (lf 9002857882564526833714) (lf 140203773452495) (lf 140203773452495)) (lf 13087522968)) (node (node (lf 31338833174537) (lf 1144030862041055278) (lf 31338833174537) (lf 31338833174537)) (node (lf 5436448841) (lf 8781388846397831544844) (lf 5436448841) (lf 5436448841)) (lf 141303956283609) (lf 12080930868))) (node (node (node (lf 1335443) (lf 954863186761908278) (lf 1335443) (lf 1335443)) (node (lf 64324987297813) (lf 136353267253326) (lf 64324987297813) (lf 64324987297813)) (node (lf 2089183) (lf 6272640672762163413028) (lf 2089183) (lf 2089183)) (lf 3326217)) (node (node (lf 1171471) (lf 116561118740564) (lf 1171471) (lf 1171471)) (node (lf 11658900734477227950124) (lf 950352991003951142) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1908841) (lf 8781496947082539794470) (lf 1908841) (lf 1908841)) (lf 3424599)) (node (node (lf 499725) (lf 13690830892) (lf 499725) (lf 499725)) (node (lf 8560226109437932765320) (lf 6272631650169745866760) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528305913909) (lf 1071960072789655608) (lf 66528305913909) (lf 66528305913909)) (lf 1335454)) (node (node (lf 32438747504683) (lf 927840484519788596) (lf 32438747504683) (lf 32438747504683)) (node (lf 12544182333624451366932) (lf 9445498654650347634700) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 17114816755) (lf 1335354))) (node (node (node (lf 10000375941) (lf 16644243576) (lf 10000375941) (lf 10000375941)) (node (lf 1098977826827436180) (lf 1004406080123928584) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1876131) (lf 801730897383931940) (lf 1876131) (lf 1876131)) (lf 3326245)) (node (node (lf 1712269) (lf 92362869407784) (lf 1712269) (lf 1712269)) (node (lf 140200686117023) (lf 1004407181917274154) (lf 140200686117023) (lf 140200686117023)) (node (lf 1117020816129196200) (lf 846770192461004842) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3260777)) (node (node (lf 1351717) (lf 900818886352863278) (lf 1351717) (lf 1351717)) (node (lf 59928551661581) (lf 936823494652919816) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104664330421) (lf 8560226102284798001212) (lf 139104664330421) (lf 139104664330421)) (lf 112161125400620)) (node (node (lf 59926403964941) (lf 9372062981116543303732) (lf 59926403964941) (lf 59926403964941)) (node (lf 1827033) (lf 9445615748240659480588) (lf 1827033) (lf 1827033)) (lf 139104127525053) (lf 14228676692))) (node (node (node (lf 13356032135) (lf 12886196268) (lf 13356032135) (lf 13356032135)) (node (lf 1107989974220161190) (lf 1004407179904008204) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7852630117) (lf 8707709969688055742500) (lf 7852630117) (lf 7852630117)) (lf 3408183)) (node (node (lf 99516071190661) (lf 136350717116456) (lf 99516071190661) (lf 99516071190661)) (node (lf 1613893) (lf 130856849883192) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 9445588743135569625130) (lf 1941613) (lf 1941613)) (lf 3424633)) (node (node (lf 88858040197222780681601030) (lf 116553870164014) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 61028331806735) (lf 9002947931467330224136) (lf 61028331806735) (lf 61028331806735)) (node (lf 17114783987) (lf 9003074071839315427408) (lf 17114783987) (lf 17114783987)) (lf 109962102112302)) (node (node (lf 1581225) (lf 136352327729210) (lf 1581225) (lf 1581225)) (node (lf 8120901717) (lf 7010609502809062080526) (lf 8120901717) (lf 8120901717)) (lf 140204578824383) (lf 10604445754)))) (node (node (node (node (lf 1106053) (lf 1245230) (lf 1106053) (lf 1106053)) (node (lf 29140480991253) (lf 17047224446) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728715) (lf 6936777493816350752788) (lf 1728715) (lf 1728715)) (lf 3162371)) (node (node (lf 13624254603) (lf 100066161803318) (lf 13624254603) (lf 13624254603)) (node (lf 94905178124558541550665754) (lf 950352990869733412) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7986798631) (lf 8560090982201348735014) (lf 7986798631) (lf 7986798631)) (lf 3375433)) (node (node (lf 972861642219094152) (lf 918834384642424876) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1646665) (lf 1153051261945249900) (lf 1646665) (lf 1646665)) (node (lf 139654017630414) (lf 9445588747533616136242) (lf 139654017630414) (lf 139654017630414)) (lf 13087801496)) (node (node (lf 57728185999397) (lf 1135043453861691438) (lf 57728185999397) (lf 57728185999397)) (node (lf 14027432137) (lf 6936723446222775697420) (lf 14027432137) (lf 14027432137)) (lf 1153058410315284696) (lf 1144013272338382900))) (node (node (node (lf 872488965) (lf 1144014371111813174) (lf 872488965) (lf 872488965)) (node (lf 103915996995733) (lf 138552693194836) (lf 103915996995733) (lf 103915996995733)) (node (lf 843877) (lf 8707610890496253411364) (lf 843877) (lf 843877)) (lf 3178773)) (node (node (lf 13892706443) (lf 139650862923902) (lf 13892706443) (lf 13892706443)) (node (lf 138551351550132) (lf 1004407181648838694) (lf 138551351550132) (lf 138551351550132)) (node (lf 13282128667113555558440) (lf 8560226090190170095654) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3391835)) (node (node (lf 999903581552459926) (lf 1135020364117164076) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1663051) (lf 9445471630853560107016) (lf 1663051) (lf 1663051)) (node (lf 112434676543674628493180980) (lf 1098982770468175928) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 92369915854888)) (node (node (lf 90068884532266470469812234) (lf 1135006070465839156) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 134705007206549) (lf 846753699786588172) (lf 134705007206549) (lf 134705007206549)) (lf 70926889558125) (lf 138549404860474))) (node (node (node (lf 13221666949) (lf 92369580310568) (lf 13221666949) (lf 13221666949)) (node (lf 31339772796967) (lf 1062972116733624328) (lf 31339772796967) (lf 31339772796967)) (node (lf 1892515) (lf 8707664933691781955620) (lf 1892515) (lf 1892515)) (lf 3260711)) (node (node (lf 3422740499) (lf 954855485616799784) (lf 3422740499) (lf 3422740499)) (node (lf 1144019871287656606) (lf 1044957720505810986) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7315742795) (lf 1071950177184972842) (lf 7315742795) (lf 7315742795)) (lf 3195245)) (node (node (lf 88255274378863047984037892) (lf 12080021550) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130306155323589) (lf 7231970428395444469768) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298276040563618382004) (lf 8707908141265799938108) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 136350381572140)) (node (node (lf 59927477723149) (lf 12886392886) (lf 59927477723149) (lf 59927477723149)) (node (lf 1728711) (lf 9445777877827245113356) (lf 1728711) (lf 1728711)) (lf 9445872513899808129212) (lf 16644595832))) (node (node (node (lf 9740205152082650513412) (lf 139648580960300) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 9076653868811560468630) (lf 1071979316256817164) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852564517) (lf 8707718976887310499876) (lf 7852564517) (lf 7852564517)) (lf 3277113)) (node (node (lf 810731505810817156) (lf 9372062974519473537064) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 97926681115943859833552900) (lf 1004417078730031164) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 110016824868412175078228012) (lf 846774590507515954) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3375485)) (node (node (lf 100616656707719) (lf 1572910) (lf 100616656707719) (lf 100616656707719)) (node (lf 12322920481182758518798) (lf 6936615359831718608908) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16577781943) (lf 9445804950002544263272) (lf 16577781943) (lf 16577781943)) (lf 1335342)) (node (node (lf 92484965266054652776169490) (lf 13825065018) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14564368585) (lf 8707709957593427836942) (lf 14564368585) (lf 14564368585)) (lf 9445881521099197104318) (lf 138549069545596)))) (node (node (node (node (lf 1597573) (lf 98966247522356) (lf 1597573) (lf 1597573)) (node (lf 33538930286613) (lf 116561655005256) (lf 33538930286613) (lf 33538930286613)) (node (lf 1663131) (lf 1098959680723943444) (lf 1663131) (lf 1663131)) (lf 3252619)) (node (node (lf 13624500363) (lf 1116992773750194230) (lf 13624500363) (lf 13624500363)) (node (lf 4094124085) (lf 122606552809508) (lf 4094124085) (lf 4094124085)) (node (lf 15638257863) (lf 1062940778772758566) (lf 15638257863) (lf 15638257863)) (lf 3457359)) (node (node (lf 118757524668552) (lf 1135007169977434156) (lf 118757524668552) (lf 118757524668552)) (node (lf 57729796874249) (lf 6272523563778688778248) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443662515) (lf 9003074055346641010738) (lf 16443662515) (lf 16443662515)) (lf 13087522862)) (node (node (lf 11342766217) (lf 864791196093300788) (lf 11342766217) (lf 11342766217)) (node (lf 1745107) (lf 765688906225369100) (lf 1745107) (lf 1745107)) (lf 2056315) (lf 954863187500105782))) (node (node (node (lf 1409392645) (lf 138548666662970) (lf 1409392645) (lf 1409392645)) (node (lf 134702322573461) (lf 139654889193596) (lf 134702322573461) (lf 134702322573461)) (node (lf 942183) (lf 6936741473815424745508) (lf 942183) (lf 942183)) (lf 3391773)) (node (node (lf 927828394254614662) (lf 1117004868378099788) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1564735) (lf 1099000915765919782) (lf 1564735) (lf 1564735)) (node (lf 136904835915977) (lf 6936777505910978658346) (lf 136904835915977) (lf 136904835915977)) (lf 3375457)) (node (node (lf 303139) (lf 16912449580) (lf 303139) (lf 303139)) (node (lf 13758980235) (lf 8707610875103090622472) (lf 13758980235) (lf 13758980235)) (node (lf 139104933028069) (lf 1153055653616320568) (lf 139104933028069) (lf 139104933028069)) (lf 10939121708)) (node (node (lf 128654337392778) (lf 1116998272784728116) (lf 128654337392778) (lf 128654337392778)) (node (lf 9003002018649834406036) (lf 7010609501709550452748) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 14020102025499227619388) (lf 138551351337084))) (node (node (node (lf 1006706695) (lf 105564391850024) (lf 1006706695) (lf 1006706695)) (node (lf 93694038668630720082395158) (lf 1004384090159480844) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1990851) (lf 855774093315080228) (lf 1990851) (lf 1990851)) (lf 3195179)) (node (node (lf 12013756563) (lf 100066832859176) (lf 12013756563) (lf 12013756563)) (node (lf 17248559295) (lf 1071979318270083114) (lf 17248559295) (lf 17248559295)) (node (lf 16846266603) (lf 7231970447087142141994) (lf 16846266603) (lf 16846266603)) (lf 3342703)) (node (node (lf 125906229436549) (lf 105565330522158) (lf 125906229436549) (lf 125906229436549)) (node (lf 8707854109071898132676) (lf 8781496930589865377800) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523817079) (lf 8781713131959281877052) (lf 8523817079) (lf 8523817079)) (lf 98966985670702)) (node (node (lf 34637770743823) (lf 109963377180726) (lf 34637770743823) (lf 34637770743823)) (node (lf 2023647) (lf 6125057700878335901710) (lf 2023647) (lf 2023647)) (lf 14093889002893577470062) (lf 17047249022))) (node (node (node (lf 10268778631) (lf 12886196270) (lf 10268778631) (lf 10268778631)) (node (lf 66524279119913) (lf 950352989393338382) (lf 66524279119913) (lf 66524279119913)) (node (lf 15638241477) (lf 8707908128071660404772) (lf 15638241477) (lf 15638241477)) (lf 3440955)) (node (node (lf 954862087250813060) (lf 112155286683692) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 125908377247941) (lf 1062972120223285308) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307833233612) (lf 1044932977064607794) (lf 130307833233612) (lf 130307833233612)) (lf 3506557)) (node (node (lf 1035927981128999074) (lf 1117002666804314158) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8781650092566125297862) (lf 6272631652368769122316) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 70926621122665) (lf 139648916504622)) (node (node (lf 819754100241744018) (lf 17046683706) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14564270233) (lf 6272631656766815633428) (lf 14564270233) (lf 14564270233)) (lf 70927023841401) (lf 954855490180513832)))) (node (node (node (node (lf 1597575) (lf 1116991673835913268) (lf 1597575) (lf 1597575)) (node (lf 64325255864341) (lf 136353133035596) (lf 64325255864341) (lf 64325255864341)) (node (lf 16980353237) (lf 9002857866071852417044) (lf 16980353237) (lf 16980353237)) (lf 3178761)) (node (node (lf 9887797121270128132100) (lf 1294394) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8389107771) (lf 1044957720103157796) (lf 8389107771) (lf 8389107771)) (node (lf 16040911015) (lf 7231970444888118886438) (lf 16040911015) (lf 16040911015)) (lf 3473749)) (node (node (lf 10671579275) (lf 138546787074092) (lf 10671579275) (lf 10671579275)) (node (lf 114912455598217) (lf 9445363544462503018504) (lf 114912455598217) (lf 114912455598217)) (node (lf 2007157) (lf 882808885621522488) (lf 2007157) (lf 2007157)) (lf 12886237342)) (node (node (lf 15637749925) (lf 9297978767246163886132) (lf 15637749925) (lf 15637749925)) (node (lf 1744981) (lf 7674611223571009454092) (lf 1744981) (lf 1744981)) (lf 8523833403) (lf 1116992774085738550))) (node (node (node (lf 4630814725) (lf 13423018056) (lf 4630814725) (lf 4630814725)) (node (lf 134702322458773) (lf 950352988990685192) (lf 134702322458773) (lf 134702322458773)) (node (lf 1892581) (lf 8707628904894762926116) (lf 1892581) (lf 1892581)) (lf 3195173)) (node (node (lf 1171593) (lf 16912728188) (lf 1171593) (lf 1171593)) (node (lf 69823216672815) (lf 122606955462698) (lf 69823216672815) (lf 69823216672815)) (node (lf 136904835670185) (lf 8707664936990316838954) (lf 136904835670185) (lf 136904835670185)) (lf 3514795)) (node (node (lf 1351843) (lf 1144052852273938476) (lf 1351843) (lf 1351843)) (node (lf 42336231399437) (lf 7674611221371986198536) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905641205941) (lf 7674728343549600366652) (lf 136905641205941) (lf 136905641205941)) (lf 107214597963820)) (node (node (lf 24741897609229) (lf 116560312827956) (lf 24741897609229) (lf 24741897609229)) (node (lf 974919) (lf 8707709956493916209164) (lf 974919) (lf 974919)) (lf 141304224719037) (lf 13423370312))) (node (node (node (lf 11208302727) (lf 10603577388) (lf 11208302727) (lf 11208302727)) (node (lf 100617327796375) (lf 122604942196748) (lf 100617327796375) (lf 100617327796375)) (node (lf 7315726437) (lf 1153011673150717988) (lf 7315726437) (lf 7315726437)) (lf 3195187)) (node (node (lf 10182981059645083369476) (lf 9150485872852442087464) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 614467) (lf 122608163455032) (lf 614467) (lf 614467)) (node (lf 16040943787) (lf 8781496949281563050026) (lf 16040943787) (lf 16040943787)) (lf 3277173)) (node (node (lf 8412526037914533249156) (lf 1116992771199516718) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8707854107422429315212) (lf 9002893888271801679880) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16712130803) (lf 9445804926912800079934) (lf 16712130803) (lf 16712130803)) (lf 10939220014)) (node (node (lf 61027123585063) (lf 136351656640566) (lf 61027123585063) (lf 61027123585063)) (node (lf 2023575) (lf 6936741461720796839950) (lf 2023575) (lf 2023575)) (lf 141304358985967) (lf 10604445740))) (node (node (node (lf 13490135177) (lf 139648580960302) (lf 13490135177) (lf 13490135177)) (node (lf 11511308765289750364200) (lf 1004406080526581774) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 15906676901) (lf 9445795905419894161444) (lf 15906676901) (lf 15906676901)) (lf 3211583)) (node (node (lf 10268893319) (lf 98959939239980) (lf 10268893319) (lf 10268893319)) (node (lf 8412670170696942895236) (lf 1153044112770859068) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826438094895) (lf 7010609522600271380530) (lf 69826438094895) (lf 69826438094895)) (lf 3408255)) (node (node (lf 1384489) (lf 13825065006) (lf 1384489) (lf 1384489)) (node (lf 8781650092016033906830) (lf 7010501415318493364236) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 70926621024313) (lf 107214463778868)) (node (node (lf 1089971177395601554) (lf 13691781196) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1558312546783019034) (lf 8707601874500905631764) (lf 1558312546783019034) (lf 1558312546783019034)) (lf 141304359002361) (lf 100065759117356))))) (node (node (node (node (node (lf 90117) (lf 98966247473198) (lf 90117) (lf 90117)) (node (lf 64325255864371) (lf 1135023667215827028) (lf 64325255864371) (lf 64325255864371)) (node (lf 1810587) (lf 6936741465019331723284) (lf 1810587) (lf 1810587)) (lf 141304291885248)) (node (node (lf 9597722763) (lf 1116991674238566452) (lf 9597722763) (lf 9597722763)) (node (lf 34638576115755) (lf 1153044109683851278) (lf 34638576115755) (lf 34638576115755)) (node (lf 7449944167) (lf 8781415882289246978086) (lf 7449944167) (lf 7449944167)) (lf 3227973)) (node (node (lf 12282224791) (lf 1116991671687872556) (lf 12282224791) (lf 12282224791)) (node (lf 15503843527) (lf 1153049062921994344) (lf 15503843527) (lf 15503843527)) (node (lf 139654017663206) (lf 9445579740334361378866) (lf 139654017663206) (lf 139654017663206)) (lf 13087473708)) (node (node (lf 57728185999399) (lf 16643981358) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912858317001) (lf 9002749775282748817420) (lf 114912858317001) (lf 114912858317001)) (lf 136905641238745) (lf 13087703092))) (node (node (node (lf 1597587) (lf 12215058486) (lf 1597587) (lf 1597587)) (node (lf 93091568025198314593337364) (lf 138552290541646) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1826975) (lf 747687701855387684) (lf 1826975) (lf 1826975)) (lf 3244301)) (node (node (lf 1215997189164187654) (lf 1573022) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 139101174472885) (lf 1004396186532397094) (lf 139101174472885) (lf 139101174472885)) (node (lf 66527500509225) (lf 9002857875967457067046) (lf 66527500509225) (lf 66527500509225)) (lf 3473751)) (node (node (lf 4093812749) (lf 1117004865827602476) (lf 4093812749) (lf 4093812749)) (node (lf 8560262138234951729288) (lf 6936714436824497684488) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68727329169461) (lf 1098981670956531768) (lf 68727329169461) (lf 68727329169461)) (lf 1597598)) (node (node (lf 90067113590792198824411146) (lf 954862082686664756) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12544308436063486623764) (lf 6936777489418304241676) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 17114816747) (lf 1597498))) (node (node (node (lf 11074117765) (lf 16912679036) (lf 11074117765) (lf 11074117765)) (node (lf 1098981675319459988) (lf 950373879711924232) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1925351) (lf 6936777502612443775012) (lf 1925351) (lf 1925351)) (lf 3162407)) (node (node (lf 1712265) (lf 918826688060948520) (lf 1712265) (lf 1712265)) (node (lf 140200551833759) (lf 950367284923760682) (lf 140200551833759) (lf 140200551833759)) (node (lf 1117020815994978472) (lf 855777391849963562) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3309929)) (node (node (lf 29140078370853) (lf 918833285130780718) (lf 29140078370853) (lf 29140078370853)) (node (lf 12248998395249496195084) (lf 1044909887320424456) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 134705544077493) (lf 8707800054874742849596) (lf 134705544077493) (lf 134705544077493)) (lf 116559171977260)) (node (node (lf 33538124849165) (lf 105565330554934) (lf 33538124849165) (lf 33538124849165)) (node (lf 1777863) (lf 8707800028486463782924) (lf 1777863) (lf 1777863)) (lf 9445872513900345131228) (lf 1144030864524427348))) (node (node (node (lf 7305658333200028598407) (lf 1294380) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1107989974220161174) (lf 1004417075508805644) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7315693637) (lf 8781496945983028166692) (lf 7315693637) (lf 7315693637)) (lf 3424567)) (node (node (lf 117108257235077) (lf 138549740404776) (lf 117108257235077) (lf 117108257235077)) (node (lf 46734412161093) (lf 140752454680632) (lf 46734412161093) (lf 46734412161093)) (node (lf 68726792233005) (lf 9445669807928862441514) (lf 68726792233005) (lf 68726792233005)) (lf 3449251)) (node (node (lf 88859811120685952419553314) (lf 475182) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12322920481182758551622) (lf 9445669789237164769288) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16577880247) (lf 9445795929609149972560) (lf 16577880247) (lf 16577880247)) (lf 109964249595950)) (node (node (lf 1573032) (lf 138551351017530) (lf 1573032) (lf 1573032)) (node (lf 729161) (lf 7231970431693979353102) (lf 729161) (lf 729161)) (lf 140204310388927) (lf 12886196376)))) (node (node (node (node (lf 1138821) (lf 136349643374638) (lf 1138821) (lf 1138821)) (node (lf 64324987412517) (lf 1135043458425127032) (lf 64324987412517) (lf 64324987412517)) (node (lf 2056403) (lf 9002812830075578630164) (lf 2056403) (lf 2056403)) (lf 3187075)) (node (node (lf 10403045515) (lf 105565331374134) (lf 10403045515) (lf 10403045515)) (node (lf 94905178124558541550600218) (lf 1004396186398179364) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6912794663) (lf 846767993437749286) (lf 6912794663) (lf 6912794663)) (lf 3457353)) (node (node (lf 118757524684948) (lf 954863182198259756) (lf 118757524684948) (lf 118757524684948)) (node (lf 57729796874309) (lf 1153052361456877678) (lf 57729796874309) (lf 57729796874309)) (node (lf 1144045712696983758) (lf 8707908135768241799218) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 1335448)) (node (node (lf 57727112224777) (lf 1144050653250650158) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912791199944) (lf 7674593209172499939340) (lf 114912791199944) (lf 114912791199944)) (lf 1121531563521933528) (lf 100066497347638))) (node (node (node (lf 1409359877) (lf 12886147130) (lf 1409359877) (lf 1409359877)) (node (lf 134702859460787) (lf 139652204838996) (lf 134702859460787) (lf 134702859460787)) (node (lf 876645) (lf 9445480653445977653284) (lf 876645) (lf 876645)) (lf 3195157)) (node (node (lf 10671480967) (lf 13423067208) (lf 10671480967) (lf 10671480967)) (node (lf 16913006781) (lf 1044957720237375526) (lf 16913006781) (lf 16913006781)) (node (lf 108807751456828358694338600) (lf 9445669805729839185958) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3440987)) (node (node (lf 999903581552459918) (lf 14227767340) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 5302231115) (lf 6936723444023752441864) (lf 5302231115) (lf 5302231115)) (node (lf 112434676557187076642734132) (lf 1153025966801928248) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 92369915953192)) (node (node (lf 90068884532267569981440010) (lf 1144013269854797876) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 134704470204565) (lf 1044912086343680012) (lf 134704470204565) (lf 134704470204565)) (lf 70926889558077) (lf 1573027))) (node (node (node (lf 13221798021) (lf 810740302507049000) (lf 13221798021) (lf 13221798021)) (node (lf 31339772796951) (lf 1071979315988381704) (lf 31339772796951) (lf 31339772796951)) (node (lf 1990891) (lf 9002812838871671652388) (lf 1990891) (lf 1990891)) (lf 3309863)) (node (node (lf 3422773267) (lf 11274666024) (lf 3422773267) (lf 3422773267)) (node (lf 139650796011678) (lf 1062965521945559082) (lf 139650796011678) (lf 139650796011678)) (node (lf 7315742763) (lf 1098971775351849002) (lf 7315742763) (lf 7315742763)) (lf 3244397)) (node (node (lf 88255274414891845003001860) (lf 1116991671687872558) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912724033677) (lf 7674692286165279014920) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150688575524852891828) (lf 8781695117560772362300) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 136352529055788)) (node (node (lf 34637770743847) (lf 1116998272918945846) (lf 34637770743847) (lf 34637770743847)) (node (lf 2023635) (lf 8781713105571002810380) (lf 2023635) (lf 2023635)) (lf 9335178535360133824700) (lf 16912769148))) (node (node (node (lf 9740205152082650513412) (lf 98966650126382) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 31339772813353) (lf 1153044109549633548) (lf 31339772813353) (lf 31339772813353)) (node (lf 6778560549) (lf 9445588739837034741796) (lf 6778560549) (lf 6778560549)) (lf 3309881)) (node (node (lf 954846693886673028) (lf 9372080988917983051816) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 117111747322053) (lf 1044951124644003900) (lf 117111747322053) (lf 117111747322053)) (node (lf 139104127639757) (lf 855781789896474674) (lf 139104127639757) (lf 139104127639757)) (lf 3391869)) (node (node (lf 127005875314855) (lf 138551351017518) (lf 127005875314855) (lf 127005875314855)) (node (lf 131405666967695) (lf 6051198665889813790732) (lf 131405666967695) (lf 131405666967695)) (node (lf 9372063017957968363702) (lf 9445831973799331790956) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 1597486)) (node (node (lf 92487031319406406334308386) (lf 14227767354) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 16711885013) (lf 8781496933888400261134) (lf 16711885013) (lf 16711885013)) (lf 9445881518900173848766) (lf 139648581173374)))) (node (node (node (node (lf 1138823) (lf 105565197107252) (lf 1138823) (lf 1138823)) (node (lf 64325524332597) (lf 136352864600136) (lf 64325524332597) (lf 64325524332597)) (node (lf 2056347) (lf 1153002877057695764) (lf 2056347) (lf 2056347)) (lf 3285391)) (node (node (lf 7453250302387237781643) (lf 1135007172259708982) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 68723570860085) (lf 950362886474530852) (lf 68723570860085) (lf 68723570860085)) (node (lf 15638257831) (lf 1098969576328593446) (lf 15638257831) (lf 15638257831)) (lf 3375445)) (node (node (lf 1269787) (lf 12885377068) (lf 1269787) (lf 1269787)) (node (lf 99135754527527676485877828) (lf 6936606350433440595976) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577880243) (lf 9445795913116475555890) (lf 16577880243) (lf 16577880243)) (lf 98966986539060)) (node (node (lf 15637749927) (lf 7527091336166825705524) (lf 15637749927) (lf 15637749927)) (node (lf 1728707) (lf 6936741460621285212172) (lf 1728707) (lf 1728707)) (lf 8523849851) (lf 954870335600754742))) (node (node (node (lf 2483134469) (lf 1573016) (lf 2483134469) (lf 2483134469)) (node (lf 103915996881045) (lf 1004379691844468744) (lf 103915996881045) (lf 103915996881045)) (node (lf 942187) (lf 7010528450110397169700) (lf 942187) (lf 942187)) (lf 3490077)) (node (node (lf 9597722761) (lf 13825720398) (lf 9597722761) (lf 9597722761)) (node (lf 34638576148527) (lf 1153044111294464038) (lf 34638576148527) (lf 34638576148527)) (node (lf 136904835915945) (lf 7010564482205951082538) (lf 136904835915945) (lf 136904835915945)) (lf 3408225)) (node (node (lf 319523) (lf 17046683692) (lf 319523) (lf 319523)) (node (lf 15772278987) (lf 9445480638052814864392) (lf 15772278987) (lf 15772278987)) (node (lf 139104933028053) (lf 8707718990081450033212) (lf 139104933028053) (lf 139104933028053)) (lf 98966985670700)) (node (node (lf 128654337392778) (lf 1135012671294242868) (lf 128654337392778) (lf 128654337392778)) (node (lf 9002984002601856041108) (lf 7231970430594467725324) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 14020102025499227553852) (lf 138551552901244))) (node (node (node (lf 2617319431) (lf 11275583528) (lf 2617319431) (lf 2617319431)) (node (lf 93696104730989123407855654) (lf 1004392886252634124) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1990819) (lf 1044925280483213348) (lf 1990819) (lf 1990819)) (lf 3244331)) (node (node (lf 7748434236364146507923) (lf 11274764328) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17248559293) (lf 1098994318964588586) (lf 17248559293) (lf 17248559293)) (node (lf 15906726091) (lf 7674692304856976687146) (lf 15906726091) (lf 15906726091)) (lf 3482023)) (node (node (lf 810740302977712260) (lf 918834384642424878) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8117504253868195217548) (lf 9445579717244617195528) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8121147447) (lf 9445795918614033694780) (lf 8121147447) (lf 8121147447)) (lf 107214463729710)) (node (node (lf 61027123585067) (lf 113261912113206) (lf 61027123585067) (lf 61027123585067)) (node (lf 1826967) (lf 6272631653468280750094) (lf 1826967) (lf 1826967)) (lf 14093889002893577470014) (lf 1144052854756982908))) (node (node (node (lf 10268778629) (lf 1294382) (lf 10268778629) (lf 10268778629)) (node (lf 1405154423445291048) (lf 1004396184921784334) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 15638241445) (lf 9445777891021384646692) (lf 15638241445) (lf 15638241445)) (lf 3506491)) (node (node (lf 1237015) (lf 376876) (lf 1237015) (lf 1237015)) (node (lf 8412670172896167502018) (lf 1071979319478042684) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 138554371817676) (lf 1062947375842525234) (lf 138554371817676) (lf 138554371817676)) (lf 3539325)) (node (node (lf 1035920284480454790) (lf 1144024264971190318) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8191291231262545068174) (lf 6567779557548658819084) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 70926621122617) (lf 139651063988270)) (node (node (lf 1089971177462849698) (lf 954873085050912840) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 16711884953) (lf 6567779561946705330196) (lf 16711884953) (lf 16711884953)) (lf 8658083965) (lf 11275534376)))) (node (node (node (node (lf 1204363) (lf 1135006072345428020) (lf 1204363) (lf 1204363)) (node (lf 33538661720085) (lf 138552156323916) (lf 33538661720085) (lf 33538661720085)) (node (lf 16980353229) (lf 9445579723841686962196) (lf 16980353229) (lf 16980353229)) (lf 3211529)) (node (node (lf 13758472331) (lf 136350046027834) (lf 13758472331) (lf 13758472331)) (node (lf 4094074925) (lf 1062972118612672548) (lf 4094074925) (lf 4094074925)) (node (lf 16577781927) (lf 7674692302657953431590) (lf 16577781927) (lf 16577781927)) (lf 3490133)) (node (node (lf 86871821664394) (lf 1572908) (lf 86871821664394) (lf 86871821664394)) (node (lf 128106595131529) (lf 6936615357632695353352) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727329415253) (lf 936852081955274808) (lf 68727329415253) (lf 68727329415253)) (lf 13087801502)) (node (node (lf 128104447385737) (lf 105565196337204) (lf 128104447385737) (lf 128104447385737)) (node (lf 64327403610181) (lf 8560054939110678544396) (lf 64327403610181) (lf 64327403610181)) (lf 17114833147) (lf 1116999922186387510))) (node (node (node (lf 10000343173) (lf 13691453516) (lf 10000343173) (lf 10000343173)) (node (lf 846776247694688404) (lf 1004396184519131144) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1925349) (lf 8781415881189735350308) (lf 1925349) (lf 1925349)) (lf 3227941)) (node (node (lf 14026924169) (lf 17046945918) (lf 14026924169) (lf 14026924169)) (node (lf 1432179320012849198) (lf 950362886877184042) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1117020816129425608) (lf 8781451913285289263146) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3162467)) (node (node (lf 1368227) (lf 819754091852234798) (lf 1368227) (lf 1368227)) (node (lf 59928820162629) (lf 8560054936911655288840) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905641074869) (lf 8707746011679214305340) (lf 136905641074869) (lf 136905641074869)) (lf 10939220012)) (node (node (lf 59926403964965) (lf 136351522422836) (lf 59926403964965) (lf 59926403964965)) (node (lf 974871) (lf 8781496932788888633356) (lf 974871) (lf 974871)) (lf 141304224653501) (lf 1135017070347386952))) (node (node (node (lf 11208351879) (lf 98966650126380) (lf 11208351879) (lf 11208351879)) (node (lf 135801968418983) (lf 950362884863918092) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852597349) (lf 7010609514903689986084) (lf 7852597349) (lf 7852597349)) (lf 3227955)) (node (node (lf 99516071190675) (lf 112161460944936) (lf 99516071190675) (lf 99516071190675)) (node (lf 1614019) (lf 122608297689144) (lf 1614019) (lf 1614019)) (node (lf 16846250155) (lf 9002857878166480322602) (lf 16846250155) (lf 16846250155)) (lf 3252619)) (node (node (lf 1026919682161262724) (lf 1144014369366392878) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8707854109071898083468) (lf 8560226073697495678984) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114800375) (lf 8707800059272789360708) (lf 17114800375) (lf 17114800375)) (lf 13086703662)) (node (node (lf 61026049777679) (lf 138550679928886) (lf 61026049777679) (lf 61026049777679)) (node (lf 9076798002143725928598) (lf 801718802756026382) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 141304358985919) (lf 10604445742))) (node (node (node (lf 1138699) (lf 819754098831573044) (lf 1138699) (lf 1138699)) (node (lf 1405189058262892584) (lf 1004407180038225934) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 16443547845) (lf 9445831934216913190948) (lf 16443547845) (lf 16443547845)) (lf 3350935)) (node (node (lf 12282175639) (lf 105565196288044) (lf 12282175639) (lf 12282175639)) (node (lf 8412670172895966150788) (lf 1062972120357503038) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13503584176538450182190) (lf 7674692309255023198258) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3441023)) (node (node (lf 31338833174565) (lf 14227767342) (lf 31338833174565) (lf 31338833174565)) (node (lf 1712209) (lf 7674584201973245181964) (lf 1712209) (lf 1712209)) (lf 113643749955258445950943320) (lf 105565197197364)) (node (node (lf 1482805) (lf 1117004870659801164) (lf 1482805) (lf 1482805)) (node (lf 1827037) (lf 9002749779680795328532) (lf 1827037) (lf 1827037)) (lf 141304359002305) (lf 10201022508))))) (node (node (node (node (node (lf 155655) (lf 100065759117358) (lf 155655) (lf 155655)) (node (lf 33538661834789) (lf 16644571256) (lf 33538661834789) (lf 33538661834789)) (node (lf 1827019) (lf 9002776801278559600660) (lf 1827019) (lf 1827019)) (lf 141304291852480)) (node (node (lf 10403029131) (lf 1135006072748081204) (lf 10403029131) (lf 10403029131)) (node (lf 94902964506261946789871642) (lf 950349691261059092) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7047274535) (lf 801731996895559718) (lf 7047274535) (lf 7047274535)) (lf 3293509)) (node (node (lf 12282159239) (lf 1135006070465789996) (lf 12282159239) (lf 12282159239)) (node (lf 13893165191) (lf 1071986468652433516) (lf 13893165191) (lf 13893165191)) (node (lf 131407344877774) (lf 7674701316454277955634) (lf 131407344877774) (lf 131407344877774)) (lf 13087473710)) (node (node (lf 57727112241161) (lf 16912449582) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027448525) (lf 9445471633052583362572) (lf 14027448525) (lf 14027448525)) (lf 9445854497302812360920) (lf 1116991674574110772))) (node (node (node (lf 7158066364012550996100) (lf 1116992773347541046) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 93091568025198314593222676) (lf 139651802185806) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1056849) (lf 6936723459416915230756) (lf 1056849) (lf 1056849)) (lf 3162383)) (node (node (lf 9961593105863866925062) (lf 136352328040568) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12886450356) (lf 950362886608748582) (lf 12886450356) (lf 12886450356)) (node (lf 13282196222757368004680) (lf 9445579733737291612198) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3490135)) (node (node (lf 1279055281267048460) (lf 13825065004) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 8560262142083443769480) (lf 7674584199774221926408) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 112434676557187077582389300) (lf 1153024867290284088) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 138549405139068)) (node (node (lf 90068884532267570048622626) (lf 12080070708) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 134704738771093) (lf 7010564465713276665868) (lf 134704738771093) (lf 134704738771093)) (lf 1144052860663513322) (lf 136350381572154))) (node (node (node (lf 13221601413) (lf 17046896766) (lf 13221601413) (lf 13221601413)) (node (lf 1499191) (lf 1004417075240370184) (lf 1499191) (lf 1499191)) (node (lf 1990887) (lf 7010564478907416199204) (lf 1990887) (lf 1990887)) (lf 3211559)) (node (node (lf 114358739894408) (lf 11274649640) (lf 114358739894408) (lf 114358739894408)) (node (lf 139650863194294) (lf 950373881993625642) (lf 139650863194294) (lf 139650863194294)) (node (lf 1925227) (lf 1044928579018096682) (lf 1925227) (lf 1925227)) (lf 3342697)) (node (node (lf 88253503491431971867082756) (lf 927840484519739438) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 130306155323595) (lf 1062924286098341896) (lf 130306155323595) (lf 130306155323595)) (node (lf 9298276040563618513108) (lf 8781587031169715273788) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 1335340)) (node (node (lf 59927477723173) (lf 12214288438) (lf 59927477723173) (lf 59927477723173)) (node (lf 2023641) (lf 9445669791436188024844) (lf 2023641) (lf 2023641)) (lf 9445872513900345131196) (lf 1144030866671910996))) (node (node (node (lf 1122313) (lf 136350046027820) (lf 1122313) (lf 1122313)) (node (lf 1107986125593821334) (lf 1044957718492545036) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7315693605) (lf 9002857874867945439268) (lf 7315693605) (lf 7315693605)) (lf 3178809)) (node (node (lf 117110136316053) (lf 139649252048936) (lf 117110136316053) (lf 117110136316053)) (node (lf 97926681079912863791333380) (lf 1004407183125233724) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13429788191944845590604) (lf 9445777894319919530026) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3187075)) (node (node (lf 88859811084653856798556166) (lf 136347495383086) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12322785372643846045710) (lf 8707908112678497615880) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 17114783975) (lf 9445804936808404729936) (lf 17114783975) (lf 17114783975)) (lf 116559171977262)) (node (node (lf 1466419) (lf 139650862661690) (lf 1466419) (lf 1466419)) (node (lf 991321) (lf 7674692289463813898254) (lf 991321) (lf 991321)) (lf 9445881521099734106334) (lf 1294488)))) (node (node (node (node (lf 1204357) (lf 138548666662958) (lf 1204357) (lf 1204357)) (node (lf 64324987412501) (lf 112163608428616) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728667) (lf 9445534687845413175316) (lf 1728667) (lf 1728667)) (lf 3195139)) (node (node (lf 11476787339) (lf 954863187164561462) (lf 11476787339) (lf 11476787339)) (node (lf 1548349) (lf 950357388916310052) (lf 1548349) (lf 1548349)) (node (lf 16040927463) (lf 855775192826708006) (lf 16040927463) (lf 16040927463)) (lf 3457357)) (node (node (lf 972861642219094152) (lf 12214255660) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 44535120437257) (lf 1153055659991761012) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990771) (lf 9003056040948131495986) (lf 1990771) (lf 1990771)) (lf 1597592)) (node (node (lf 57728185999369) (lf 1144052852273938478) (lf 57728185999369) (lf 57728185999369)) (node (lf 1728595) (lf 8560036924712169029644) (lf 1728595) (lf 1728595)) (lf 1153058410315186392) (lf 105565331415094))) (node (node (node (lf 2483101701) (lf 1245242) (lf 2483101701) (lf 2483101701)) (node (lf 99517816152213) (lf 138555109113976) (lf 99517816152213) (lf 99517816152213)) (node (lf 827459) (lf 6567806592340562624548) (lf 827459) (lf 827459)) (lf 3293461)) (node (node (lf 13892706439) (lf 1117002669354844232) (lf 13892706439) (lf 13892706439)) (node (lf 16912982196) (lf 1062972118746890278) (lf 16912982196) (lf 16912982196)) (node (lf 13282196222757367775272) (lf 9445777892120896274470) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3490139)) (node (node (lf 999903581552427150) (lf 1135023662652096556) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 13893214411) (lf 7674593206973476683784) (lf 13893214411) (lf 13893214411)) (node (lf 139104933028083) (lf 1062977062656868408) (lf 139104933028083) (lf 139104933028083)) (lf 105564391890984)) (node (node (lf 11476942986) (lf 954868686199095348) (lf 11476942986) (lf 11476942986)) (node (lf 9003002018649834406084) (lf 1062926485121597452) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 70926889492541) (lf 1597632))) (node (node (node (lf 7231862348606289805445) (lf 819747501761806376) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 34638441930791) (lf 1153044109281198088) (lf 34638441930791) (lf 34638441930791)) (node (lf 1925315) (lf 9445534696641506197540) (lf 1925315) (lf 1925315)) (lf 3326247)) (node (node (lf 10403094675) (lf 864790095776350248) (lf 10403094675) (lf 10403094675)) (node (lf 12953575613) (lf 1062972119015325738) (lf 12953575613) (lf 12953575613)) (node (lf 7449960491) (lf 1153014971685601322) (lf 7449960491) (lf 7449960491)) (lf 3342701)) (node (node (lf 88255274414894044026257412) (lf 1144013269854748718) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 130306155323533) (lf 8560136001704948105224) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298262528114529304756) (lf 9003056046445689634876) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 138549404860460)) (node (node (lf 25841409253391) (lf 1135012671428460598) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728663) (lf 9445795892225754628108) (lf 1728663) (lf 1728663)) (lf 9445872510601273245884) (lf 16913031292))) (node (node (node (lf 1188989886728839174) (lf 100066161770542) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 66524279136309) (lf 1004392886386851854) (lf 66524279136309) (lf 66524279136309)) (node (lf 15906709733) (lf 8560226089090658467876) (lf 15906709733) (lf 15906709733)) (lf 3359035)) (node (node (lf 954862087250813074) (lf 98959536537644) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 112713432342661) (lf 1044957721713770556) (lf 112713432342661) (lf 112713432342661)) (node (lf 139104127590605) (lf 882803388063350834) (lf 139104127590605) (lf 139104127590605)) (lf 3416479)) (node (node (lf 127005875298439) (lf 954873077803057198) (lf 127005875298439) (lf 127005875298439)) (node (lf 131405532717199) (lf 9002677717688710758412) (lf 131405532717199) (lf 131405532717199)) (lf 2039929) (lf 136350381572142)) (node (node (lf 92487031301390908245950482) (lf 16643981370) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14564368537) (lf 9445579720543152078862) (lf 14564368537) (lf 14564368537)) (lf 9408965512754617893054) (lf 92369177657384)))) (node (node (node (node (lf 1204359) (lf 900818891721736244) (lf 1204359) (lf 1204359)) (node (lf 31339638464533) (lf 113263388508236) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956932425629850) (lf 7010609506107596963860) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3318163)) (node (node (lf 1155085) (lf 1144014371514466358) (lf 1155085) (lf 1155085)) (node (lf 4094124077) (lf 1004406082002976804) (lf 4094124077) (lf 4094124077)) (node (lf 16577847527) (lf 1153012772662345766) (lf 16577847527) (lf 16577847527)) (lf 3391829)) (node (node (lf 483355) (lf 475180) (lf 483355) (lf 483355)) (node (lf 99135754527527676485877768) (lf 7674476113383164837896) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846315699) (lf 9445831941913494585394) (lf 16846315699) (lf 16846315699)) (lf 100066498166838)) (node (node (lf 128104447402121) (lf 100067638165556) (lf 128104447402121) (lf 128104447402121)) (node (lf 1990867) (lf 7010528436916257636364) (lf 1990867) (lf 1990867)) (lf 8389615723) (lf 12215148598))) (node (node (node (lf 2483200005) (lf 136352327991416) (lf 2483200005) (lf 2483200005)) (node (lf 134702859460773) (lf 1004380791356112904) (lf 134702859460773) (lf 134702859460773)) (node (lf 942147) (lf 7674611236765148987428) (lf 942147) (lf 942147)) (lf 3522845)) (node (node (lf 1171597) (lf 14228373588) (lf 1171597) (lf 1171597)) (node (lf 69823216705591) (lf 950357389318963242) (lf 69823216705591) (lf 69823216705591)) (node (lf 136904835899593) (lf 7674647268860702900266) (lf 136904835899593) (lf 136904835899593)) (lf 3440993)) (node (node (lf 352291) (lf 1135043453861691436) (lf 352291) (lf 352291)) (node (lf 13893197963) (lf 765686707202113544) (lf 13893197963) (lf 13893197963)) (node (lf 139104933028021) (lf 9002866895261339729980) (lf 139104933028021) (lf 139104933028021)) (lf 107214463729708)) (node (node (lf 128654337392778) (lf 109963242962996) (lf 128654337392778) (lf 128654337392778)) (node (lf 9003002017000365523092) (lf 7674692288364302270476) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139105067245757) (lf 139650862964862))) (node (node (node (lf 2617368583) (lf 1134999475678314536) (lf 2617368583) (lf 2617368583)) (node (lf 93696104730989123407855638) (lf 950352989259120652) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8929278100447367282850) (lf 1062939679261130788) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457327)) (node (node (lf 1220629) (lf 1116985074618155048) (lf 1220629) (lf 1220629)) (node (lf 140750441922748) (lf 1153037514493132842) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906726059) (lf 8560136020396645777450) (lf 15906726059) (lf 15906726059)) (lf 3178869)) (node (node (lf 1026919682362613922) (lf 954863182198259758) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 8707800064226900869260) (lf 7674701293364533772296) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523800679) (lf 9445804925813288452156) (lf 8523800679) (lf 8523800679)) (lf 100066497314862)) (node (node (lf 61026049810447) (lf 116560447045686) (lf 61026049810447) (lf 61026049810447)) (node (lf 2023623) (lf 6936714440123032567822) (lf 2023623) (lf 2023623)) (lf 14093889002893577404478) (lf 1144052856904466556))) (node (node (node (lf 92919001325701) (lf 136350046027822) (lf 92919001325701) (lf 92919001325701)) (node (lf 11511308765289750364200) (lf 122605076414478) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 16443613413) (lf 8781713118765142343716) (lf 16443613413) (lf 16443613413)) (lf 3522875)) (node (node (lf 10268893331) (lf 136347495284780) (lf 10268893331) (lf 10268893331)) (node (lf 7822338331541218279556) (lf 1099000917242314812) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 138554371768524) (lf 1098976173398360114) (lf 138554371768524) (lf 138554371768524)) (lf 3359103)) (node (node (lf 8486322021408760414342) (lf 13690830894) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8781650092566125297806) (lf 738667308461096972) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 66528306077753) (lf 819754099167117364)) (node (node (lf 8929043885775664726162) (lf 13423345736) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1007691) (lf 738671706507608084) (lf 1007691) (lf 1007691)) (lf 8658083961) (lf 10200924204)))) (node (node (node (node (lf 1335435) (lf 100065759150134) (lf 1335435) (lf 1335435)) (node (lf 64325524299813) (lf 139651667968076) (lf 64325524299813) (lf 64325524299813)) (node (lf 138553297895628) (lf 8707800032884510294036) (lf 138553297895628) (lf 138553297895628)) (lf 3260681)) (node (node (lf 13758472325) (lf 138549069316154) (lf 13758472325) (lf 13758472325)) (node (lf 8389107765) (lf 1071979317867429924) (lf 8389107765) (lf 8389107765)) (node (lf 15503777959) (lf 8560136018197622521894) (lf 15503777959) (lf 15503777959)) (lf 3539285)) (node (node (lf 172045) (lf 13422362668) (lf 172045) (lf 172045)) (node (lf 128107132035209) (lf 7674485120582419595272) (lf 128107132035209) (lf 128107132035209)) (node (lf 68727597867093) (lf 1044938474622779448) (lf 68727597867093) (lf 68727597867093)) (lf 109964250300488)) (node (node (lf 15637749897) (lf 900818886352912436) (lf 15637749897) (lf 15637749897)) (node (lf 64327135043605) (lf 8707628891700623392780) (lf 64327135043605) (lf 64327135043605)) (lf 16980599027) (lf 1135007172595253302))) (node (node (node (lf 11074084997) (lf 13825671246) (lf 11074084997) (lf 11074084997)) (node (lf 1098981675319574692) (lf 122604673761288) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1990885) (lf 9002776810074652622884) (lf 1990885) (lf 1990885)) (lf 3260709)) (node (node (lf 1712271) (lf 1144052854421438588) (lf 1712271) (lf 1712271)) (node (lf 106115691372703) (lf 1004406082405629994) (lf 106115691372703) (lf 106115691372703)) (node (lf 1117020816129425576) (lf 9002812842170206535722) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3178857)) (node (node (lf 1400995) (lf 98959939239982) (lf 1400995) (lf 1400995)) (node (lf 44535388872717) (lf 7674647250169005228040) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104664461525) (lf 8781532987974186729532) (lf 139104664461525) (lf 139104664461525)) (lf 13086703660)) (node (node (lf 33538124898317) (lf 138550545711156) (lf 33538124898317) (lf 33538124898317)) (node (lf 12618104419557378146326) (lf 9445579719443640451084) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 139104664527037) (lf 13691805772))) (node (node (node (lf 13355835527) (lf 100066161770540) (lf 13355835527) (lf 13355835527)) (node (lf 105015642742935) (lf 1004406080392364044) (lf 105015642742935) (lf 105015642742935)) (node (lf 7047258181) (lf 7674692301558441803812) (lf 7047258181) (lf 7047258181)) (lf 3424565)) (node (node (lf 117108257235091) (lf 113260972589096) (lf 117108257235091) (lf 117108257235091)) (node (lf 1630403) (lf 127558314950712) (lf 1630403) (lf 1630403)) (node (lf 15772246187) (lf 9445579735936314867754) (lf 15772246187) (lf 15772246187)) (lf 3375481)) (node (node (lf 1368103) (lf 109955995090990) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 8707800026287440527368) (lf 1695823) (lf 1695823)) (node (lf 16712130791) (lf 9445669822222513602628) (lf 16712130791) (lf 16712130791)) (lf 12886237230)) (node (node (lf 61027123585039) (lf 139650191573046) (lf 61027123585039) (lf 61027123585039)) (node (lf 729173) (lf 6936777490517815869454) (lf 729173) (lf 729173)) (lf 141304358887615) (lf 98966650945588))) (node (node (node (lf 1006739467) (lf 98966650175540) (lf 1006739467) (lf 1006739467)) (node (lf 34638710399027) (lf 1004417075643023374) (lf 34638710399027) (lf 34638710399027)) (node (lf 16443547813) (lf 765703199876530214) (lf 16443547813) (lf 16443547813)) (lf 3547567)) (node (node (lf 10671546515) (lf 918833285130780716) (lf 10671546515) (lf 10671546515)) (node (lf 5302198343) (lf 1071979319612260414) (lf 5302198343) (lf 5302198343)) (node (lf 13503516619794991923246) (lf 8707709977384637136946) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3473791)) (node (node (lf 22542605918217) (lf 1117009263874179118) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465229) (lf 8560027917512914272268) (lf 5436465229) (lf 5436465229)) (lf 113643749955258445950812216) (lf 107215270084660)) (node (node (lf 33538930286643) (lf 13825998926) (lf 33538930286643) (lf 33538930286643)) (node (lf 1810643) (lf 9445471637450629873684) (lf 1810643) (lf 1810643)) (lf 141304358969537) (lf 12886147116))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 12886147118) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64325524299827) (lf 16913006716) (lf 64325524299827) (lf 64325524299827)) (node (lf 2056415) (lf 801722101290909716) (lf 2056415) (lf 2056415)) (lf 141304157634752)) (node (node (lf 11476770955) (lf 1144013272002838580) (lf 11476770955) (lf 11476770955)) (node (lf 94905178124558541550665770) (lf 950352989795991572) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7449927719) (lf 6936777503711955402790) (lf 7449927719) (lf 7449927719)) (lf 3342661)) (node (node (lf 84122707067016) (lf 100059450884140) (lf 84122707067016) (lf 84122707067016)) (node (lf 8486430125394151096454) (lf 1099008066416705644) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139654017663182) (lf 8707718984583891894322) (lf 139654017663182) (lf 139654017663182)) (lf 107214598766646)) (node (node (lf 31338833158153) (lf 17046683694) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027448521) (lf 747674507715854348) (lf 14027448521) (lf 14027448521)) (lf 1153058410315284712) (lf 1116999922052169780))) (node (node (node (lf 1089541) (lf 1135007171857055798) (lf 1089541) (lf 1089541)) (node (lf 103915996995749) (lf 136353669906516) (lf 103915996995749) (lf 103915996995749)) (node (lf 193522637144144) (lf 7674593222366639472676) (lf 193522637144144) (lf 193522637144144)) (lf 3293455)) (node (node (lf 10671480971) (lf 138551351296124) (lf 10671480971) (lf 10671480971)) (node (lf 138551351550132) (lf 1004406082137194534) (lf 138551351550132) (lf 138551351550132)) (node (lf 13282196222757368004648) (lf 8560145025396877279270) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3359067)) (node (node (lf 999886538786652302) (lf 1117005965339246636) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8560262142083443753096) (lf 8707601867903835865096) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 112434528969722038816768052) (lf 1044939574134423608) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 138551552622716)) (node (node (lf 90068884478223274941366282) (lf 1116991671687921716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510330671253) (lf 8707664920497642422284) (lf 121510330671253) (lf 121510330671253)) (lf 2072701) (lf 136352529055802))) (node (node (node (lf 11074183301) (lf 1135043455740772472) (lf 11074183301) (lf 11074183301)) (node (lf 34638441930803) (lf 1044957718224109576) (lf 34638441930803) (lf 34638441930803)) (node (lf 1892547) (lf 8560090981101837107236) (lf 1892547) (lf 1892547)) (lf 3227943)) (node (node (lf 3422724115) (lf 92362869424168) (lf 3422724115) (lf 3422724115)) (node (lf 139650863194270) (lf 1044951123436044330) (lf 139650863194270) (lf 139650863194270)) (node (lf 7449976939) (lf 1062942977796014122) (lf 7449976939) (lf 7449976939)) (lf 3178861)) (node (node (lf 88255274414894044227608610) (lf 954862082686615598) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 130305886871693) (lf 1152996279987929096) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298276040563618513076) (lf 9445669817824467091516) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 1597484)) (node (node (lf 59926403915789) (lf 1116992771199549494) (lf 59926403915789) (lf 59926403915789)) (node (lf 1777815) (lf 8707908114877520871436) (lf 1777815) (lf 1777815)) (lf 9445872513900345000124) (lf 16644333688))) (node (node (node (lf 1188972292462395396) (lf 138549069316140) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1107989974220062870) (lf 1062972117002059788) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7852564549) (lf 9445579732637779984420) (lf 7852564549) (lf 7852564549)) (lf 3211577)) (node (node (lf 117110136283269) (lf 9298275998224501112872) (lf 117110136283269) (lf 117110136283269)) (node (lf 97926681115941660810297348) (lf 950367286131720252) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13429720636300764741676) (lf 8781713122063677227050) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3219847)) (node (node (lf 88859811120682653817520134) (lf 139646432919598) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12322920481182758551566) (lf 9445777875628221857800) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 17114783927) (lf 9445795942803289505896) (lf 17114783927) (lf 17114783927)) (lf 116561319460910)) (node (node (lf 32439284441139) (lf 13422362682) (lf 32439284441139) (lf 32439284441139)) (node (lf 8120901705) (lf 8560136005003482988558) (lf 8120901705) (lf 8120901705)) (lf 9445881521099733975230) (lf 136350046290040)))) (node (node (node (node (lf 1335429) (lf 819754098428919860) (lf 1335429) (lf 1335429)) (node (lf 33538930286629) (lf 113263120072776) (lf 33538930286629) (lf 33538930286629)) (node (lf 2056395) (lf 846758097833099284) (lf 2056395) (lf 2056395)) (lf 3219847)) (node (node (lf 11476885643) (lf 12215107638) (lf 11476885643) (lf 11476885643)) (node (lf 33539064504365) (lf 116009483042852) (lf 33539064504365) (lf 33539064504365)) (node (lf 16577798375) (lf 1044926379994841126) (lf 16577798375) (lf 16577798375)) (lf 3359055)) (node (node (lf 118757524684936) (lf 1116992771199516716) (lf 118757524684936) (lf 118757524684936)) (node (lf 57729259970569) (lf 6051162634893771505672) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852679219) (lf 9445777898717966041138) (lf 7852679219) (lf 7852679219)) (lf 139651064201342)) (node (node (lf 11342766245) (lf 819754092120686644) (lf 11342766245) (lf 11342766245)) (node (lf 696403) (lf 6567806579146423091212) (lf 696403) (lf 696403)) (lf 1153058410180968664) (lf 107215270101046))) (node (node (node (lf 4630585349) (lf 136349643374650) (lf 4630585349) (lf 4630585349)) (node (lf 134702322573477) (lf 139654620758136) (lf 134702322573477) (lf 134702322573477)) (node (lf 876647) (lf 765702100364902436) (lf 876647) (lf 876647)) (lf 3375389)) (node (node (lf 13892837519) (lf 13691502668) (lf 13892837519) (lf 13892837519)) (node (lf 138551351550132) (lf 1071979318001647654) (lf 138551351550132) (lf 138551351550132)) (node (lf 13282196222757233557544) (lf 801734195918815274) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3318163)) (node (node (lf 8191210140077751713934) (lf 16643981356) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15772262603) (lf 8560036922513145774088) (lf 15772262603) (lf 15772262603)) (node (lf 139104664576181) (lf 1153049056546455608) (lf 139104664576181) (lf 139104664576181)) (lf 13087604776)) (node (node (lf 15704875170) (lf 12886376500) (lf 15704875170) (lf 15704875170)) (node (lf 8117540287063797563540) (lf 1152998479011184652) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 68727329366077) (lf 136352328081528))) (node (node (node (lf 1105927) (lf 92369580408872) (lf 1105927) (lf 1105927)) (node (lf 34638307680295) (lf 1004380791624548364) (lf 34638307680295) (lf 34638307680295)) (node (lf 1925283) (lf 846766893926121508) (lf 1925283) (lf 1925283)) (lf 3162411)) (node (node (lf 12013707411) (lf 98967321215016) (lf 12013707411) (lf 12013707411)) (node (lf 141300197744829) (lf 1071972721200316458) (lf 141300197744829) (lf 141300197744829)) (node (lf 16040960235) (lf 7010609518202224869418) (lf 16040960235) (lf 16040960235)) (lf 3285391)) (node (node (lf 125906229469349) (lf 100059450884142) (lf 125906229469349) (lf 125906229469349)) (node (lf 130305886822541) (lf 8707709954294892953608) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298276040562678857908) (lf 9445777904215524180028) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 138551552344108)) (node (node (lf 61026049810471) (lf 1144019870683217974) (lf 61026049810471) (lf 61026049810471)) (node (lf 1827015) (lf 9445831921022773657612) (lf 1827015) (lf 1827015)) (lf 2089087) (lf 17046986878))) (node (node (node (lf 1188989886728839172) (lf 10603675694) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 66524279136297) (lf 1004393985898496014) (lf 66524279136297) (lf 66524279136297)) (node (lf 16443580645) (lf 8707800041680603316260) (lf 16443580645) (lf 16443580645)) (lf 3391803)) (node (node (lf 954862087049461892) (lf 3892690988) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 117111478853765) (lf 1062965523153518652) (lf 117111478853765) (lf 117111478853765)) (node (lf 138554371817700) (lf 936846584397103154) (lf 138554371817700) (lf 138554371817700)) (lf 3441021)) (node (node (lf 819747502366670982) (lf 13422362670) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 131405532684431) (lf 6125057699778824273932) (lf 131405532684431) (lf 131405532684431)) (lf 66528440393785) (lf 138551552344110)) (node (node (lf 133602945179827) (lf 16912449594) (lf 133602945179827) (lf 133602945179827)) (node (lf 16711885001) (lf 9445777878926756741134) (lf 16711885001) (lf 16711885001)) (lf 2105473) (lf 810740302104395816)))) (node (node (node (node (lf 1335431) (lf 12080840756) (lf 1335431) (lf 1335431)) (node (lf 64325255864357) (lf 116561923440716) (lf 64325255864357) (lf 64325255864357)) (node (lf 14832804045) (lf 8560136008302017871892) (lf 14832804045) (lf 14832804045)) (lf 3350935)) (node (node (lf 5167751181) (lf 12886196282) (lf 5167751181) (lf 5167751181)) (node (lf 68723570860077) (lf 1004407181514620964) (lf 68723570860077) (lf 68723570860077)) (node (lf 16040911047) (lf 7010609516003201613862) (lf 16040911047) (lf 16040911047)) (lf 3424597)) (node (node (lf 10671579283) (lf 136347495383084) (lf 10671579283) (lf 10671579283)) (node (lf 128106595147913) (lf 8707493781512778776584) (lf 128106595147913) (lf 128106595147913)) (node (lf 9224480056519836713138) (lf 855787287454646328) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 10940039226)) (node (node (lf 11342749833) (lf 9150404814656219037748) (lf 11342749833) (lf 11342749833)) (node (lf 1728659) (lf 7231889365801174908940) (lf 1728659) (lf 1728659)) (lf 8389615675) (lf 13087719478))) (node (node (node (lf 4630683653) (lf 138551351246972) (lf 4630683653) (lf 4630683653)) (node (lf 134702859460757) (lf 1004392885984198664) (lf 134702859460757) (lf 134702859460757)) (node (lf 106994141370981130044981282) (lf 8560054952304818077732) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178789)) (node (node (lf 14026924173) (lf 16644292728) (lf 14026924173) (lf 14026924173)) (node (lf 69823216705583) (lf 116009885696042) (lf 69823216705583) (lf 69823216705583)) (node (lf 136904835899561) (lf 8560090984400371990570) (lf 136904835899561) (lf 136904835899561)) (lf 3490145)) (node (node (lf 417827) (lf 1144050653250650156) (lf 417827) (lf 417827)) (node (lf 1679437) (lf 6936741458422261956616) (lf 1679437) (lf 1679437)) (node (lf 136905641205973) (lf 9445588753031174275132) (lf 136905641205973) (lf 136905641205973)) (lf 100066497314860)) (node (node (lf 33538124898341) (lf 9150503893848021368884) (lf 33538124898341) (lf 33538124898341)) (node (lf 729159) (lf 8560136003903971360780) (lf 729159) (lf 729159)) (lf 141304224719085) (lf 954873085252239432))) (node (node (node (lf 9597689991) (lf 1144006674933071912) (lf 9597689991) (lf 9597689991)) (node (lf 105015642841255) (lf 1004396184787566604) (lf 105015642841255) (lf 105015642841255)) (node (lf 1876069) (lf 1098968476816965668) (lf 1876069) (lf 1876069)) (lf 3162419)) (node (node (lf 5704687637) (lf 12886278184) (lf 5704687637) (lf 5704687637)) (node (lf 565315) (lf 1153044111562899498) (lf 565315) (lf 565315)) (node (lf 16846282987) (lf 8707709972986590625834) (lf 16846282987) (lf 16846282987)) (lf 3195253)) (node (node (lf 1026913085091496068) (lf 12214255662) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8707854109071898132620) (lf 7674728314962298044424) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523800631) (lf 9445831947411052724284) (lf 8523800631) (lf 8523800631)) (lf 107214597963822)) (node (node (lf 34637770711055) (lf 9298113876334496874550) (lf 34637770711055) (lf 34637770711055)) (node (lf 1630359) (lf 6936723447322287325198) (lf 1630359) (lf 1630359)) (lf 14093884496544902529086) (lf 92369581178920))) (node (node (node (lf 11342651529) (lf 138549069316142) (lf 11342651529) (lf 11342651529)) (node (lf 1405189058262908980) (lf 950362884998135822) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 15906676933) (lf 9003074047650059616292) (lf 15906676933) (lf 15906676933)) (lf 3178813)) (node (node (lf 10671562903) (lf 138546786975788) (lf 10671562903) (lf 10671562903)) (node (lf 8412634141899923931268) (lf 1153037515701092412) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1957999) (lf 1153019369732112434) (lf 1957999) (lf 1957999)) (lf 3383707)) (node (node (lf 1035927981061849222) (lf 1144026463994478638) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8781650092566125265038) (lf 6936714439023520940044) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 66528305946681) (lf 98966985719860)) (node (node (lf 1089970077883973778) (lf 1117002671636545608) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1007643) (lf 6936714443421567451156) (lf 1007643) (lf 1007643)) (lf 8658067577) (lf 98966247473196)))) (node (node (node (node (lf 1597579) (lf 105565331324982) (lf 1597579) (lf 1597579)) (node (lf 64325524299797) (lf 116562057658446) (lf 64325524299797) (lf 64325524299797)) (node (lf 1827023) (lf 9445831925420820168724) (lf 1827023) (lf 1827023)) (lf 3293449)) (node (node (lf 112159649513604) (lf 139648580960314) (lf 112159649513604) (lf 112159649513604)) (node (lf 8389107757) (lf 1153044111160246308) (lf 8389107757) (lf 8389107757)) (node (lf 9076870068535266164902) (lf 8707709970787567370278) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359063)) (node (node (lf 499733) (lf 1135017065582231596) (lf 499733) (lf 499733)) (node (lf 7969930299079227113608) (lf 7674512142180183867400) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68727597867061) (lf 1062952873400696888) (lf 68727597867061) (lf 68727597867061)) (lf 1294371)) (node (node (lf 1044928033423917192) (lf 918833285130829876) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12544308436063486623812) (lf 8781415867995595816972) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 16980599019) (lf 12886237242))) (node (node (node (lf 13221568645) (lf 14228324436) (lf 13221568645) (lf 13221568645)) (node (lf 1098981675319574676) (lf 950362884595482632) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1876163) (lf 9445498667844487168036) (lf 1876163) (lf 1876163)) (lf 3309861)) (node (node (lf 1155209) (lf 92362064101416) (lf 1155209) (lf 1155209)) (node (lf 140200686117047) (lf 950363986388828202) (lf 140200686117047) (lf 140200686117047)) (node (lf 1049465172316979368) (lf 9445534699940041080874) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3211625)) (node (node (lf 1466531) (lf 105565196288046) (lf 1466531) (lf 1466531)) (node (lf 59928820162573) (lf 846751500763332616) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104664461493) (lf 9445615774628938547260) (lf 139104664461493) (lf 139104664461493)) (lf 13087801388)) (node (node (lf 59927477723179) (lf 139650057355316) (lf 59927477723179) (lf 59927477723179)) (node (lf 1777875) (lf 8707718963693170966540) (lf 1777875) (lf 1777875)) (lf 139104664395965) (lf 13826023502))) (node (node (node (lf 11208417415) (lf 10603675692) (lf 11208417415) (lf 11208417415)) (node (lf 855784546461073558) (lf 950363984375562252) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7047258149) (lf 8560136017098110894116) (lf 7047258149) (lf 7047258149)) (lf 3506485)) (node (node (lf 117110136283283) (lf 9150539916047970631720) (lf 117110136283283) (lf 117110136283283)) (node (lf 1663171) (lf 129757338239032) (lf 1663171) (lf 1663171)) (node (lf 9224444023324234301610) (lf 8707718980185845383210) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408249)) (node (node (lf 30239724216359) (lf 112155286781998) (lf 30239724216359) (lf 30239724216359)) (node (lf 61028331806795) (lf 8781587002582412951560) (lf 61028331806795) (lf 61028331806795)) (node (lf 16712130743) (lf 9445795923012080205892) (lf 16712130743) (lf 16712130743)) (lf 13087801390)) (node (node (lf 91277957943849737030778894) (lf 1572922) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5973385289) (lf 846754799298215950) (lf 5973385289) (lf 5973385289)) (lf 140204578889919) (lf 100066162573366))) (node (node (node (lf 2885787659) (lf 105565197156404) (lf 2885787659) (lf 2885787659)) (node (lf 34638710399019) (lf 1044957718626762766) (lf 34638710399019) (lf 34638710399019)) (node (lf 15369543845) (lf 6936741474914936373286) (lf 15369543845) (lf 15369543845)) (lf 3178821)) (node (node (lf 12282159251) (lf 954862082686615596) (lf 12282159251) (lf 12282159251)) (node (lf 13893181639) (lf 1153044112905076798) (lf 13893181639) (lf 13893181639)) (node (lf 140203773485263) (lf 8781496953679609561138) (lf 140203773485263) (lf 140203773485263)) (lf 3506559)) (node (node (lf 57727112241189) (lf 1135023662652096558) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465225) (lf 8707601870102859120652) (lf 5436465225) (lf 5436465225)) (lf 113643749955258445145505848) (lf 900827139937992756)) (node (node (lf 31339638579237) (lf 14228652116) (lf 31339638579237) (lf 31339638579237)) (node (lf 1810635) (lf 747678905762365460) (lf 1810635) (lf 1810635)) (lf 141304224751809) (lf 1245228))))))
set_option maxRecDepth 524288 in
private def p22802 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11f45968133029e2c7c5a0813902b608bc59e80c704920a040f4865b0c22194c6d481a8806306ac5b0827909ea2d2c23e8b2d0266053c58f8b41027219fc0ab815b02f206641178b5b167a031c12481ad00f602340438b1d162a015401883270c8a183c3068659000e10d40f6467f96ba04e40058043009606c458a8b5706b613641a081c90e822d7a27acb5d08fa04e411a815b0016010c0258b1516ae0d6c1a088fd03820abe0d68b3884f306ac5b08279169608d42de82cd055d09e60d58b6108fa04e413c8433167206f458a804302ae05e40d58b61027211f40de8b150086056c1178b3d05022cb40998b410492053c58f80c703d21964307864502ae06645ad848509ea15e45b182d10ffa366227ac1ab16c211f45968133029e2c7c5a08139037a2c54021815b045e2cf40638249050207a413a86570dca199213cc13904f22ce4219c4d5035d09e60d58b61029e041c3fb822f167a0a043fd41ab965a053c09c867f167a09e412284f5169606ac5ad819908e6055c0218682835719fc59e8245168209345aa84f5169604cc0a78485030610cc2d385af0b562d745b1847905a213bc26284cf09aa2d7c59c81cf0ffa2c740408d950c8a183c32881ab052e069a3fec0b5162a041c0de87fc89eb04e411384f488672d042ba845b0306121421984a68cd70b6c025847f05ed18ae1cc839d16ae185616d804b08fe0be2219cb410aea116c33f8b3d029e2c7c09c86bf0c1e1b2436b852b0a4a0e641ce843316ae0b6c025847f05f6056c19b82270c2a13945ae461596960d3c309c123162909e6596814f163e2d0430a817903322d6c22d8575090a18ac1cc839d16ae0b6c025847f05f20c2425586c10c2619a413c462b965a18540cc8b5b168215d40bc8133029e2c7c13a86650cce182c30786430c560c9c000800501b109e613c8b408c2b053c58f8b411b562d5c2338037073a26dc5ad8575090a060c30a862d8c86182c35e84a68c2b2d040c18133064e001458f8b4104ea19ac06c86150c5926de0a78b1f0cfe2cf409c847302ae055402182270ced1a0e3418b1492471b94327467f8266053c58f8b41018e143c12481ed0cae182c33f86d5124636ac5ab82d708ce00dc1ce852705ce15b42ba830909822d6a491cb41049204cc287814f163e031c0f686570c1619940bc819916b624262ba8278829f2d0409c8047029e2d7423c815702b605e40c7819903f608cc1168239165a2d6c5a58b3d16c204cc242824908b6143c49185a709de133c26a8b5f1672073c140816303d6230e32286e70cb1053e0238b410272053c58a88c303f608cc116823916962cf45b085af026e143c230892302ae10e421d847316b615d429286d50c16190c32b8909165a264c0f5828105422ce24c9c24502e1242609b818304922422491c50f026e248c5a048c3829e2c540238b410272056c0a9843d08fa063c5b08b2d11862ce44c98203167a033c6b780ef01d203ec1f6810e9327078405a8b1d039a24fa461c1391ae2053c58a82a1810e06c20a7c4e1008e04e404a814f02b6054c6cf843d08e611fc23e818f16ae0d6c1a08d9b16c22d045ad8575136e2cb459e82491186264a0a7c2a11672011c5a081fb046608b411c8b4b167a2d840e485af026e143c230814f1b56248e0bc818f03322cb45ad82490aea149436a860b0c86195c484c327000a07b20a7cb61167a02542708b4102722d5c1ad8341029e055c0c78199165a2d6c12485751212248c461c55f04ca0f1c2c5414f968204e421c843b08e6053c5ad88c303062cb40b98d9d802606c2150c07f0382367415082331695367604a84e1008e2d0409c815b087a11fc23e8b5716c20d041ad8d9d11f90d6e1ad83ff06a919de58a812316950a860fd84cb026a08b411c8b3d16c20a042d781a90c9e182c33b82a08d07048c58f4151808e2c7c0218b15004e002c16b81390876115c23c847d02a22d745b08341073a0ba434186110d9606c459c84cb038213a409185a7055a2d2a6d5c139009611fc0ab4da981022c7403f80b516291d064788741039e076c59c8b1d011a06b226ec6db0c7506ce23280350299024626e80910365369e28881f69b3f367c58f8b411b4b080410c8b3d16c2368e23e8da18a2207dc006815a9b3f011c0ad843d08fa2d045b08d9d84062cf46cdc0cf03ed36666ca8b1c9b2f2c745af808d0a1113d60f881f3001a10f40ad44f389e610ec27a4d95826a01540e681649b2711dc2e14d9188220d4a6c6c5711b19363e029848502c92d6616b803905d20b945ac830b073a2c7a5accb6106162d626c6c5a91459362e1888a129b1302340dac4d50369130e26188aa8d171b4c34544c390a6128c45b44c1898610e42604d7b883e35ea6c3c4d90a09297e52f8a6107b535ce6b9812f1b0b04640124327890a059a190c32707860c826c1c2db075611ec17d4d8187e2043a34ac6b3095f1bb434a44ad895e10a4256434386560d0a6bfc1390276067a6bec42107b6177c20a4383883e0bfc196838306e535ee17f83769af314540fb450989b206d2283c5090886141a6bbc3f3021d044608a82910511041e08883c7020d35d60f08157001606c26b9c0fd022e04ba12ac4eb09da1152044c1e704a902160428089082935c6227843b008e056a0d2c13503a609fc0d24d6f819e07d26b6c1310291) (ReplayFast.packedGroup 6 0x11b424984bf027e041c6c080cf045203ec0f846d7968224245b18d97027e00c45928b570cce1b9c36b8107019e08a46d781f716c210f4225850d08d215cc29285a709dd370e2368493032612f2484c2d312112d5e5a0827b0ada15e42b98b5b16c211b411585110b7a151a484c5bb054e08a408346659b2e2d0409f8031164a05ec1d3c24d03b209cc09886650cd21b9436786430c7a058c0b084290002052a0d9cd9716aa04fc0188b25026211944848b5b029a370c33486cf0c7a372c0a3414d80622c9423284e11b2e2d0409f813102f205ec59684931b6a2c746e58dcf1672132c04081d1034e194c36d863b029a06cc0138039163e2d5c06782291b5e07dc07782a5055a14541d382d30b85373e0d6801302e5372e0188dcb1649370e4848b5b1b2e2d545a0813f04e609141268dc3165937366cb8b41027e06b40d7801b089636e40fc4909827e00c459289091b9706ec0e38b39162a372604381ac92132d040188b25031211946cb8131028e18e437386671212041a6e3cb410af215d45b18b61045616e41534909968200c459281891b2e04fc06782291b5e07c45b082451211365e5a080311b2e2c926e2c13f04ae370e249819302e136be09f8dae9b8311ec2a34dbf8aea09ea6dec5730a4936ee26681d50102069a6dcc24504e536de09f81f89b6b124c0c984f485f700c4592813105f5365e0fd8215042e2c7c5b0867f8a221b1a215c055039a04c42158165085210bc0a38d971b5110ae09886430c8a1b9437386370ca2051c2158da885f7051c33f814508ca2d8417d8b5c9b67033c09f8031164a07e40f8850d0a2208a45b08b4b08d219fc2d5863d0c1614926d8c48d0a0536be06782311b4d36b6098845f0af2051c13a86390dce199a6d4c081039a069a6d2c11f163d368e05a8b1c9b4313140188b25026206a413f8b5504ae1d026cfcb1d09ea2cb26cdc11d163d366604681b096b32d645ab4d97924618da6c1c6af0d0935c613c8636936f05fc5964993838606dc0e28b1516722d74461c0870369191e1ce864686030c040124741827e110c22581770dab00540fc41a5899a0692366c013003605dc22281f88d8f033c341c13f03ed0bee23a8031164a009c01c803500662d5c58f8b1505b60eac17d467f826211a410e81468c8f2d5c02286468cef11bc25f465b80920eac077465980c205d22c7c0491b05161e2c383c50b1d182620d85c68357194c0d58d94800f18240034657826609240f5464787320e745ab862b85b60bee1a782fa8c5304e4023823302b5185e37286568c27177416245cd881e0d5a2e2c5c508021732308c2db05f5183e03083da8c1b123425f460b8d9e1b62295c1390086054a27ac05b02e50abe0b7817100260aba268c49916bd119e09c8da2864f185c36642798dca190a113c6c709cd06ae308864682db0b7402e836f092e0c1a0a8c4d109a610520a7c455004a05b422a80250ad2041413340d9827211f4288815b001a07d2018c1391682053c58f803103f6369201bc6450dce1942018c14f163e2d0409c8031031e36ac5ab815108ce10d459c81ab16aa00dc0ab800902e605bc249824504ae2d6c59e845d018e03641408b4b046a2d841ce85750a1e14ac0f640d9806210d459c818f03562d5409c803702ae00240b9849916be13340b78257167a010c58a807f048a119c0a88dab16ae053c58f80d9064e08d432d8b4b0c2206f432981a8835700c4233818f02a209e40d54037829e2c7c23e8b610062063c6d58473064218ac5a08b5b0aea115c21c84351672119c0a88b57006e0b5c09c817102e6013c02d8b1d0102182c1138b5504ae2cf4063850f000e149c27a86088c1709140a78b1f08fa2d84018818f1b5611cc190862b16822d6c2ba845708ce05440d58b5504ae182a21ac18f027210d2233c18f027204d459c8435886a055c21d81ae886b00240058173055f110c0d84279831e054409c8227167206bc0d6843b0016055a113c27f0506089a0a8cdab16ae04e40aa815102a5089e59e8227169506ae0a78b1f0062063c6d58b5703562d841ce8467168204e413c804302ae11cc23c8b5b16ba15d415784351696089c305cb3d0a1e0c9c295c5270cae13d637286d4886b2c7c1ce8467168216bc29586d70c1e199c13b42af887200c40c78139132509e60a78b41055e091c13c8b3c855f053c018818f1b562d5c0d580d904f3089c3418b4a81b32c7c5b0839d006e2cf406383270cae182c31480d8835700c40c7814f163e04e423e815702aa010c11a86768063053c58f8b4102722cb409981ab16c211f40188b55049a09e45a5823502aa056c0bc8199001600345ad8485055e07640b186450c1e19641938da716790c9e06381e883b3072c0ec8b38855f369c59e8283055d09e60188b5503562d8423e813904f209f459e822f1b4109e613c8b39029e2c7c193861283b307640eb8d96864f2cb45a0803116aa09340d58b6108fa04cc0a78b1f0272010c043815702b605e40cc822f16b62cf424280c703d21964307864502c607640d884d916bd09e65a0803116aa2cb412681ab16c211f4099814f163e04e40e5827f02462c54021815702b605e40cc822f16b62cf424280c702c6230c0f4403183562d840a78b1f04f213d45a580310086184a018c1ab16c209e427a8b4b16ba00c459c81bf0996)) (q (ReplayFast.packedGroup 6 0xe3c1d0491d8946247258ac3eb1629376e09c823c9bb3163424883da9ba717e45acc55b0b1108fe11e8dd3047d15062a08b5887630e4420c83b09baf06345944dd5871e03541d14dd3808e055a6e8c3d702111a6e35c869a8d1f1bdc3474dcf8a6a171a0dac13d03692c561c88b149b9b0e3c1f080d70a420e8a1d6c3910759126e1c8849a9b970f1c1ec85889b8f106c2e14dc5884217e42ad85e6962b14cc58a4dbf993e0cfc5c44b59872210645ac4dbb81ee108c093810f0216029c06d8d968cab1b4c32a4d9b87222d62375c57d04c3098437540e79b3615f206fc0e701be0092130c6ed0dbd097e12f83d904c136ce2cb851f1b5b0a4c2d84da58ace2d7a6d1c0fb1b430fb40854b5f884217ec5af4d9f871e14741d146cd88060fec3664d9d80f236026cdc4af0dbd365e0398071004935ce376866e96c71a1436e469f85fa1bdc34f83bc96c315842b2845487630fb41d846918da61a425afc59b0bcd02262a9826d01112d760f3811096b303941d84b57892612fa5a0c08500492c7e2af8588963b11cc0aa4355871e0f7421383a106f60b841aa4b1588320ec2522c0db0049290e03c84be8cc71b8c33149938aba156422a491388420b042f38413025124262d185a108a9241e02080e90036027a47dc3950b42145a47cc0af06e523b61c88417076123061c883b0875b0bac1d648bf870a0cb41a9486188da13ba3fec39107591ade35c86b68367133c0d9473f819e07c236dc48d08da12fa36cc5fd05820b5236bc3f302151b5621182bd0d9b040c09446cb87e6190a34bc119014e049a342c6f70de919e617f83248ccf1bb437546658dde194c1d146598d2e16c437186ee8c9f0fcc32746538dc61a5a328c6ed0df1193e07b810a8c8f12342f2464381f6042a31dc52d0a621152318c6ed0c6116ee07d856704c514362c985b089d3156c29d84d187d6162224ec1190251052601c81488937105c17583ae885701a432186e50c310e9e24e849b07b50bee26c85028577159c2f341f78276127432c40d18896113c06881f6854f113c221805902e50a86020809e84b311ec1d5854e83f311b425e41d988de12f20d9c46d09e101ee09e82a0804f01ec58a802702422d2a0a3c4990a05009e01382cd028e08a4152414780f6366c58a407b854e009c5a0813f00622c946cb8dc9167201ec33281bb16962d7416682a5045606cc5b086390dce199c3288b630ae609ec5a0407b80f607645af407b827e372459c8d97054e00c4592807b165a10ac6d1407b804e04fc6e48b3900f62d2c1668d97054e00c4592813104ae371424c82c516b605dc2ee845f1b8e00545b181471b6607e431e8b1f087a143428886cf16c21b6429285270b52191c5ae41d9827e372459c807b1696365c1538031164a04c405a8b1d1b76075432988ed0db618ec0d9407b816a01ec5ae82a71b2e0bec31b86e50c9e009c09f8031164a04c45228b1d010210ac59682571b4236ec5af849902ee141400a806103f20dcc21e834709e106a609f86cc80f70a9c6cb82fb0c6e1b943278027027e00c45928131099606a4009807b010609640d341a983b2132c0188b2508ca0a9c6cb82fb0c761b6c36586370dca193c0138131066e13a42d685af16c62d841688daf0ffa2c74040829903510a9e0138b4100622c940bd8189165a37145ad4259963a07540e68b5f165a126412b817683b3027c0208da4834b0fbc1ed41a387e604320a6c49909b236740bb402796aa04fc0188a45029a06940cf8027169619940f089130e7e09fc59c81af035a1d04009800b011a09646b98860804f00c45928b55029a06945ad81790346365c5a081d9004e23b447c82b31b5a134447d402796822d6c1158b611b2e00c4592845f004e096e31c86e70cce36fa0eccd97034605340bc8031164a2d540d28b5b08be009c31f86af0d0a04fc6e58b5d08662ce40dc8b1504b616ec0ec84f3045608a419b834f16b1096e09f8dcb16ba2d545b18d97029a06945ad8179034600c4592845f004e18e4373866716ad009e0188b25026206cc0a58027006a2c7c06780e8834b05e46cb8b41027e00c45928193074e2cb20a6c1a316aa04fc0d282bb167205345a5866504fe1fea0a6cb4100622c940bd8b2d03122d6c249825b029a2d746e1846d097e0fbc153822b0b12194616985bb0555096e09f851304b61b540ba42a7827e076415685bd0b12144c12d81f283b30b4c2dd82a6834b068c5aa81a503b22ce2268c2d316c5076609f87ed03b2074c32884d1165919460ec81d11b3d06965aa813f00622c940d281ad035e021c26a8b15038e2d720d9c031164a04c4115822916c22c7c23480350295069609f88bf035a06bc0ec8013088605cc59641a39b2e2d5409f81b3169619940d281a31672242415dcb41027e00c436b8b24834704fc3328b4100622c940988a43148a09fc460817b03122cb45ad84931b6a2c740e88081034619443738679120e091415d4907918204fc483817504de0054030805f122e07e41f9851307b5069609f81b3169619945a08b551b2e05e417d86370c721b94373864f0cce09cc6e68245049a2ce4596827f034a23bc5af81d109322c7402d817692130bec31c86e70cce373236bc17b035e2cb42218dce8ccb00c44c98b2483672d545a08031164a06cc5ae8665165a1b5c0bc818916b6) (q (ReplayFast.packedGroup 6 0x3a6623a85469d2b1ff474a88c09d2f07cc28a85130bcd3a5602480e89d270cd4012449b87d2126a748c3e906493a3e0208045075d37de07e8df69d1b37b42e44df79bee361607e812d025604046c24e8b8086397a744c5970b613a1e35586409d0b103c1a84e83878e0f5c19140ad860a02b41b94e618aa2398207ec11701fa04a244dc1e71135034e08b80d28447373406b829103ce088a740c4a91cff01a473ec61f0d8539ee6f086510cdd39e608b84149cef0f141e389129ceb0b042f3431585fa0c52375c44b09e1197e2fb86ea8c470acc0d08ce08447197c11144dd89ba188a739c4e30b6539c615981a119651bae28f86ea9cdf17d44b34e6d808e39ae23e815a9cd321bc436c86d056e2222437ce67056a21ba733c2b30572227a4a4c949134a06844804e658aae2092248c491091e0f6a731ce5b1375395e2378e569cc317d407340f181e2109a72fc47902b5397605781269cb717d44df4e59884610841654b0d961216bc586499985c60e82414c5510aa620a232fc69b0cbd1bd64cb851d13311bae3758db281e31bd435840ed81e20034076457d8a3a15f272bc46d0b8939562c986649ca7166415b85d29ca30b7c20a4e4f8abe17f472482bf0b1a179c2f585391c9b12344844e4b92121792724c5fd16b136b62cb8dac9c8f0afc48485e68a031a1c32044ff8a0213fc22a468d88ee0bda183c30707b50e7e06b8c1a86870d0c346839e9c8b11142a34e4388f60bca379c2890ceb19d43794e4184da15f271fc0fb021d38f634b86b89c7709546f685c29c7301e40834e3786561a9a71ac47b05f1363e1ee838105c6363a719c0ad004938c617c847706ad38be02d8176886f128c3444227886e089a264c4c90d4d38b603b81069c5717e42cd8e298ab61792713c077021d37461e18dd0896f12dc22a4e2588fe1842711c3d9021d388607b810e9c3f0b0c09440e781ce0e8a70ec04505ed386e20783589bab159c16185ec8d1714646ea45d186460fd61ea858c877b0fd42e84315877a1a2c18a4e198df2385e33386e09c2b11142a24e138aa217d42e94e0185fe0dca6ffcded0b8d36a619883528d3300fc17a410588ea13ba07fc10501fd1a5634a839e8d1b1a3434c46e58a421b926c7c3a10def12bc35984268ddb0334093454f8aa2164c2e945498a9e10f42a446e78bee1474372c4270d2a0e8a069c0fd01a51b8e2b385e68dc3165c14c85b08da7012c23f815a8da3166c2f246cf80920bda364c32d06e51b1601d803f075d1aee17887fc81ff03fc01246b987da37fa33ec4cf09e1087e10f8e00829311ac0a44433827610ca157c13d055d0b9609e843283db04cc6d4414d827a05320f5c1851b1d06be09d81ae82c304cc0b04137826e07b20f4c13703d5069e09b81e882cb04cc0b241638266058a09ac135034d0b5e16b82e485cf0b5c17342e985ae0ba21d1c38f07450e7e1c7839e829704c40a541458262051233ac67d0ce91aa635c86a88d4b1ae435246338d7218ca340c6e70d0118e637386388d5f1b9c364468d8da61a32350c6e30d411ab637186e08cbb1b8c32e46a38dda1a8a353c6f70d4d19b637b866c8cf719ec36846ab8cf61b12343c67b0d0d189e35786268c3f1abc30f46698d9e19a221bc6e5086d001e37280068c4b1b9431244378d7610da1fcc6ab07f11aa635683f88d4f1a9c1fc46a38d520fe21dec6a307791a8635083bc8d4b1a941de4e11890a059e09981669c1f2c9422581ad00361a0a1d6c3e9082e0eb26f4c0f70251191e21086469bc70fcc6f14da787e237a224ec42309391cfe09f873e9b3304f46cc44f5827613d26c4c13d1b1135e609f8da688cf08bc23340d9845e036259ec13f1af1142609e850882b704e40ad415982720562179c2db05e50be616d82f88a2f0e5428b40d3872e034a0aac13902a9055e09c815682a704e40a94175827605d20bbc13b02ed06b609e81ac82e704ec0b94171827605c20b7c13b02dd0ed61c883b4875f0e441d743b387220eca17ac2db05e90bde16d82f686e7107c1b9430785ba0c1a592c13d035d06c609e81b086eb107c1ba4371883e0dc21bbc41f06ed0de620f83788bdb10842f645e5884217922f4c4210bd100c60188b24804f009c59e41f5827e07d20f8c13f03e107ce09f81f29adf04fc6b74e0d81f635da096c4230259049e21181268253108c09445e78842179a2f5c4210bd537162cd8dc49b4b0afc6d248fb8ac223ea461c13d118536d609d8db4812304f4048412f884604ba705c32d06ad382634b80248257108c0954e07888a12f2323c5650c8d38161ec810a9c072c4c5c48185176d380610c8221189d37fe085810f01ba365a34bc4230d2d199629186649bfb01e46fdc0f71b0119961c7829d0cc937e634d86f08ccb16c406b86649bef029c05580249beb0f5c1924df187ca17dc6f84df384de154c2be4df18dd616c22bdc6df0af537be0728da2963b04e458e4ded8b3e167422a4deb870a0d4231ac67d0c6937a607b807902111b762bf86dd0deb1bdc37a85d29bcf157c6f2c5350b1119be2cc82b50aae174a328c6510cdd378e2af858c9bc3166415a8b5c9bbf14d42c348f988460bfc1c388f88d1309bc2a9857e8a83365c087436587da150215dc42305860aea189c32b06fa0f9425182e305fa0c4c1b2868f0d11377604e80248743) (ReplayFast.packedGroup 6 0x5c40b7849300b2291a526c05902dd292652485ad14992bd602c85ab892605ca2d4c5ab15ea2be42d48af095bf2b7c2d68ae28b572c342d685ab160d2a9e5538ab30b5a2ab242ac42310a9342e211885299e717cc2fa88e699e301440334c89991210842118857056e213a540ca8114e607745684a8183a607445404ced8b161802675cd71194d27ce1f189f28a4b11a42878524999705cc00c84549987108c4384c4980a63122454c2b7115132f60c88059093205ca65bc05302cd32be203842107f6180c30285350b95329e02a81db189132362108423058d322621188489903107c210850698a317cc5034c49890e0592623c421084639a261cc6ab0c9930d621187d6985b126427a4c0b806605121ddc3f30b190846108821518c9094e15b885e84a3094c1dd8250980f2434137892e980300b46b64bdb80c2016c1b94ba7806635b2343c0690c431a1c3104a158bfe37922eac4f90ba9284e1f283e3142509761ec85e50bce126412e8176941f283c506837f1429283e1be8381141d2e761f584190a661ff22a7c5f10a9d2e6618d8471007e0be25c7c46d08ea16125bfc3e306fe109a045c0cd011600925b9c3e3084d1a4608182bd02590ede37e86ff0d221adc1b183b7084d2d861f6807301c604225afc50f0cad2d0e01f847106360bda597c043013d265e0af82b9191925264a4817b030e2cba4a4cb4302fa323a48ec4d900f5243e159815f194d23fe462891d125d23d61b9850491ab235447a8cb103862e3a47ac1b703722e8a46acc2d188606f45b948d191a231740dc8bb491a306f40db8b7a9137334c5cc81c3186921d6121885b819e36da3c3c85b0f0e2e4c0dd8b768f0f07043c3485b977231840dc8cd6905f20bc0de81c3187120be5ce81b716fd20960e08d42903b02d40608372900b33940db8c728ff711e475181568fef11e40ab44e588b213923d3cba90af22ef23d2c47d02a91e6672b84bc82b717ec0ad82d48f0f071c618473382be0acc0d08c808bd30acc435454b984632447458b868a7b106429e8d930ff9076609c813d187d056e15187991b4a26540f087990e661e1c0ec8b5f054617ec2cd85e91b4a15c4468814304e227143d38283185e152c0aa847d02b61e9466547a798a20554628854b08fa056c69487a58a42275239acccd03fe30fa0adc419078a04e474e815b087610fc39a479983c21e623cdc24f048e32523ccc79903b22d7c15185650bf6166c2f48da502e215c43cd824f048e252463e479b8bf6166c2f485711b4a2d7c2b281710f320764151879b0492330c15189488f3715c44a48c808f331ccc3c381d905462d7c6d281e10aca09b40f3817111a620b44b181430a96057c61147358832166c5b0853d1d56170a399cb5f078a0f64399873d0e76217c2a087fa8e6707645af83c505460f646d287330e721cdc42e85410ff11cce1ec83c503ce1ccc39a885b0fee150607e849d0a811e1e6d28dc5054607645af83c507b2201407e849d0f0e1e943d38541105d1e1e3cc81e70f0a1e1c24e80fd0a8220623ccc49d01fa1e643cd8541104920166d28dc5054620140ec480b832e054a402c883113622420ecc5fb0b3617a40ec857189b22c920eccda5054617ec74b859b0bd237140ec81e10ae22314481890f04d633ac657881d11e915c61518da50bf623540f081d90ae22d7a401c803100a06ec0dc8ba6900b31240e08b728ae33a5c1ec83c51b8a20142a58570900b20140878570900b02e405f812d10ea200e65c8c2d038e2e3a2b8c80b104a39c44174561803603ba0eccb5f0aca36940f0817103b1152e1ec83c502a600f4023810883b3152c0f088d516be0f146d282a30bf63a5c2b283d91b8a043c0858bdb0076054c2b085711a2615e42b98d0b03b234422b8c03b02a615c440181bb118a06240bd8c88900731342bc8c468ae301e4260456199e633dc6428c41037623140bf8cf109820c742128cee8a97078446a8da5054617ec74b8b5f0aca15846e2899701da2f6c4018cf3180e152c402857119ea11cc2388bf3188233b40dd839d11fd201623e8c4103761ffa401cda50bf6166c2f482a31d2e2014401454b8a9612f42b84bdb997e32bc2bc8573196e076465e49978bf60a8c0f08dc51b4a235474b8b5f0aca166c2f484190b8614f44cb8805197e32bc2bc84bd196d2016402881d19d5265e15181e10b3623542fd84190b8614f40aa8da51d2e265c5ed8cf3188206ec3fa4bdb854636944014997900632ba40ec1cb03a232147178bda900b201413687f903422072402c7f703422042401c80504da200a46acda5054617ec74b8dc50b7a235465f8cbd132e15cc65749979d2e32f46578997042e08646168c01138f11e431449979206265c4d38e71129523562de85fb0b3617a42678b5f1b4a0a8c74b856507b237140f08ea703f215c4756887590ca21d44d389c711aa050c1358c4090eb068443a4bf39a1a302c625821917e5302e10b82151815343667a8c07044231022b8c57119ee34542ba8d0e8ae315c4686857319e115c62bc857119e93aae1e28e950ffa11dc7554ead9d5204b2755c02100462d82754c0af0a093a9e23c81549d4b01040774ea3801e00445b04e65812e0492717c4991c5d20a62e788291cc93a862f485eb0aca242274fc2c11bed3a76023804b075d3a6e223844d0a09)))) (q (q (ReplayFast.packedGroup 6 0x169420a4a3787e6392251ac7f50f7128ce5f98c1103fe2fea49bc50306f1249e0cb815691d7104c2e448d187e20c8a454ce831b01226e468889a912f0674223843f148521de0a08787038a20ba31ac6350249137e210839305ba159c26f47f585b60b7403c83f1063d1b9e1f98de68c5708f40cc823e8b5b06646b845a987e60e4c16e855f09bf03ec1ed44b78206099a259c53507e6374a203c1bb038e330403d8ba887ef02a419a837287570f74213428787560be2142c28707ee0a121fdc4b3096d0f061f286e6869b02342844253808a11dc31541ef8372297208fc34d112e07841a6811f0562225c43c8b070b5a04ec1e883d304c607bc1298c89078228d41fd8ab91516061c26f818914762b24153846d19950fee64481d107f601640b98493080e06dc0de80bf14a5101e56c8aed03122a521fdc3fb036e29040c38ad887f72a5413f896287830d34203811f0562322444b8879160e16b41e883d304c6094c21083fb078223ac536822f0b162a0443b815708f2172c3fa86010b5121de021803d10ee22a4493818d15b206f452c4927946606f452048a994ca06f4576487794762b240c68ab88b5b02e40f08c890b5a13d46da843902ae28da2d6c41f0846002400580b0869b0d342d68a7510ee02d454180b50182109453e487790ee04845278a6b017a1094531487794f22be405e842515d116b65728a7b016a0484530434d90ee028408f83cf07a20f0449388a9190224dc0ea8a6f15722b5c55e8ac1191a16b45668a691516070c52b8a5f0b1a28545c78193092613bc27984bf054e0d3c1a6831e94bf07ec6e18ac9090615e40c4845f094e1afc31c814b005a297a534cad715720f441e98423078211e40c78a6d02ae163456480470af2042c3f345ad8142047c49b8a6f03aa2af456b8ab9080e0fec27081c9038a16b42e48a571516063c53688e31592063452fc0bf147524de5688af3039a06f40db81bf155e29a454e8b05031e1fda454c11f14ea22a45604927924e21dc08f83cf07a20f4c1e0896903c20b445608ae5037a2a5c52f4927823e21dc49b8aff15f22b5c5848c8d037a06dc5358927153d24de203842107f624dc2e385351497261c524c5f5130524de4c284211531249e021847903c2055a43bc11f123621dc16888f30142107c1e884210782320452481d514de2ae456b8a4b0b1a2b242bc892709f224da525c493032629b40b988c5151601640c38a3a94932b440e68aaf149229b40c98a9d14962312536c493031e11cc0ab800902e529265708b0b07a2108c1e08b010b1a15e443248eb883e108424c88ea90ef047c43b8ac091d705cc28580091b8922a620f842103aa141c57e4877990223cc0ea8afc823f0b9408f42c98332055a08fc11f14920b2416a47f5884621da129c42310b21084211825310d1047e16483d30782364c454810b14da29cc08f87f510aa23aa08fc11f15c929ce0f08a4890f3108421188791cce311c44a4a6d94920b2458381ad164a004c2218a6783c205ca454c2c9080e0f4421083d307f60f044548b0704c606b459282310026110c2e58173032633b2454ca4903c2364c164885511d623144548421084621a442c82b910b91fd621084230ff21fd415c88689493364c164891b112e2c945308ae509aa072457d4855835a2c940058dc485930b9416482d1195d0b2642a84350592101c1fd85c914ce2c3453688c515be061c52482a7164929b642a8435027a29b2533c855086a04f45338a6d9b9223aa533c42310cd215642a8a3d811a06b24c4c43b164921566c98a75191a0b2442a82e5083e1084283840707f617246858d0f11d623cc6888aa7126123ae51e8a5d14a60714533485587f6101c1e883d3078235d42e48a730216043c1168239033609942c485a914da23ac5598ae31606060c42a48eb931223ac0af8ab1155a363455548eb884233cc4754a7387f6101c2e48a7f186a2b7c55385a9030211f45398a489aeb04f423c84d51ae929d6210842305a20b1a164c421084629d40f082c89c5f28b42f98a2e94eb07841e983c10322043c53a44df89be2af40dd8af089bf06dc0e28acc83d7137c22a4133826607aa584caf915ae06fc5844a979c5e2bec4618ac1036e2a5c3fbc0430fed38be0df81c515822a5c04381b10086371621d81569b27021c0d64d7188e62a6e021815694a32a5c523c3cf07a20f4c1e08a5114bd0b2652382c89523124c0b8419b88e6066c539c03d02ad06560ca8a72947b2a6c0e381c315e128de51b8a3d152134a62538e870295330e31f8add8c3e019a51eca3d03162b7256dc61f0c7d2a8e22184f095372a540e48a9a94a3071c57d411f8242047c5284a7f88461fa253ac4230fc529ce249805902e929b62118892948f0f441e98c8d04cd22a60bc8adb152e05ec0c48187148d225e2108423112e22a4661498d893205c24c4c421131a17d44c44a4b82f22b840c4818716022bd45254a3582f229d45368189030e29fc57a8a3494df29bc0ed81cf14e529be53781d5154534460ed8a7502f629b2687caaf15c205ec54e4b0787a20f4c1334aa980b605ba44bc423112d2a662f9898690f310842118c4710f1291e5838aa8946f28dc0c68187153128de5238189146d332e2498cca961b2c3454f4a4994922902686c05902e52b7e56f8ad8961b2a542d68a9a960f) (q (ReplayFast.packedGroup 6 0x26f612489bc9c8f05ec0a5412f882604ba722c04906a536a6160815a817703dc0878a5d01760c0608b812680af0af40818de9022e015c2b183c509ea098c222868285df03e4055812685d701e41f8841705d6126c1c482ef063e0374180809b1b5130366068215041233da606cc1303fe3032720cb53061e34fa118c2311add0cce19983788d3b17d450446358c6a1a7263ec8e10bee238a56dcadb029126f613c8617196e10c409b462188ba0c3c036862105ad05b63c0816d078a244c07b82c10252100c07e815b00ae2a2c0088a3b01dd05b6160815b137a39040b682c101ee04a420985ed122626ec63e849d01fa02bc74d8d971c8a14744dc4e4587ca0a642cb86e10de21adc0838dfb084e035432c8a109c830b0407b8129082617b42248e4082db03dc1608129082617b42068403093a03f421183ed02120f6c0b68497060239062278ea8922703dc2fe855b1225150e48983c500ad022e1f98057821e042c02b803b0115056609c854302b138f6239815898fb31f42fb8e5b02b626f263ec2c11cb5152e6458c7d037e06dc0de854a936b0e5c1c880ee8947233c25189b49c6707840b74e3181ee38f2084c3ed01c60422570c51103e508e611c8ae09c4b01446cdc02900d133d622c8485062212a2322c45d02660b5c340864498cb0fb46cd4c4b98ca312c680820f19e931967128c6503fe348a712c1fd040a315a711c72f0ed61e8c135815f03ce321270fc1a1051e079c6584e05851e079c0a18c4286cf1a3c34283669c030af416a4de78a12004c0b94dc987e616225facbf5041a315a183c3a7060d136e26d8b24983f307c698821518f5033606680e887730e441ca854c86cf0da41b383b90779371601484590682304618782d6981f303c608821d17e937060ce8d9d097d36ee1f980fb1c1a1b2c2af8de3163e36bc0ce8af504c91e366dd811714b9197e1f2865e8d771e3425ac0fb0abe2a02258c4b50962242229bc53707d61aea4ccc3dd07451d061ef89988353095c0d487410361367e2b38e469aeb0fac2ff8533163d0fd61e183f49ac312c42c64c518b2616ca0fac397072a07d2512cc51141126fe4df85f31379288e51285f31445322664489f49ab70fac47643f7870e0fda696c3931ca1344661f8c7903822e12556c13f1559343e1c28d0b865a0dd2558c5211561341e056802499e70e5c1ca8db699531a0435f4c6d8ace0afc2f54b5b96b631b40be8ca8995f32bc37c4b41879a03e45a04ced8536399236ec5990db9332e14a891a9973003c01080e887d323041da83e90cd532be6b9828a99130dfc4fe4aed95da35fa640c02d08ca052a143c049050d19ee1e28e228c9b19ec32646dd8aa21b72623c04702a50bbe1f880e305dd09a609f813b04d130d607d8d9c8d930e143644c1d8946235a50fc44309dd27a64f3837f13d12846508837f143d0906220813908a609025c7c44f09dd15f61f0857c886f01cc08343e787ce10da120c54504812d7e016814a965f38c41a9407580ea2c3607081068a8710fc01242f18a860bc41da46c5865a0e141ab42ef85de1b147478e9d0099283650684a311b50ebe1d78dc111812c2e23b82f28a5f14fc2978454961334e41a08bb4960f10e4282430185ba0c02582c5670bc912ee23684ba885704cc029842a960714742d842978b2e0a5a580c3871af52bfe21c8e448437348c10d8c5695fb1bcc6d64afb887e11442a34af3874e05d22b5c44708a215ac55345a588a2113416f85a495db110422484ba926f111c16e844d05be24da073c3e101cd158e133825f0ac61a0a574c04b1c492b9635083f88f33191c3cc4ae38876110c25e4ae1808e056218ec31d09812b7e0238e5e90eb21d411e4ad98882113c2784ad782de05c402f83a68dd710f43754ad187c2367a410c7f104de20820b4c3c7078a099454081688dc70afc3714ab98aa62ae254dc47d15352b366968c5503162d12308c47b008a1842564c5670bd52b061be8426815302a47194695834233020b4c169004919d61f285210d290a5e5608297034219d2560c597158119d633a828a95830a5c7394ab98aa22772559c2c1015e04aa1fbc2ff07ed2ac62a98e408d2b0e041718695084d2abe23e8546955b04e411d4aab83420a2a084c6c50211280e6b08c1d073a356a043c087004926b6501851f0a3a26b2501c9b30a42280a13fc27f19be341c1408d3284ff09fc66b827d197109fe141827f19f92a9e16e839307b52a7e21083910832166c0424a9d83f211b45514a97877e0f340854a8b878a3812541c0f900c52a0609f813b04c929fe1e583950d06099253ec6f91ae60a22037c0e51c5901b6036800100dd29ee07d8e2694f3090c11d85111b6d1c9e3928727004929d61c38e0094e70f9473046e587ca1b92537c4d509e129ae1018b5e84230864108486d90da21be2e7886e94a70a8c529428788f60a1a534c48d03f1097602f825c94cb021c597480b807a202a531c1031c3d0526098814894c3144c22584450a0a14542f64a5f847239b22e9c5510ba50c161bb8375060a3a4a1b1c37f05fa0d8a52ec0f7021e1a5c6cb4a599a3e2ea41a08d1894af0de41c54a538bfe14d42e24a4f80ee12fa32cc3dd0a3a17dc32c83a294871be4333850c9483156c2fe83ba8feb0e243fa4a3b85b6114421f83ed075e1ff407285468b4b) (ReplayFast.packedGroup 6 0x244c49a819506fe0bf45bf86b10d661a3c25783691b9a13dc48285ed01c22a2a37dc91b123203dc34b874f0e9a065447b8df9015e2444093866f0806104420981170df21bec37f88f9126235cc35686b7123e24d46f083e307ce241421388c500ea0dec68348f7923203dc47b82b70b32065449485d50dfe1adc5bf88ef9b3a247a447c0e5111d21a61618ac88d33369c34c81068f4b0f142f24543899e2c1c33e45119d3a39aa183c60f060d081672b84be832b2d5c3ff85ef040a37242ac855f1b96161c1f989971c4e1b5c08788c51ade066c0ca8543021209ac288815f11e5150e4cb8900840b1d143a388ef16ae1ffc1f985430bde081431d855d0f4a308c43480f70d2e3b1c08742058886081461c4931884627441cb8e788f4b1ffc48d88ef16ae14cc28c89971256240448a80d713321a4c431866d13a203f415e8de1021108163ff891b11de2d5c29989970bde24ac4808dbb03c2035c08488f302e223143d2826b040a057c4988bfe98732d5c3ff83f30a8621a4376864e9847108c4344b578a8630e24cbc91b11de150c4cb85351871265e2a18c390bde23bc15185c50ffe377c6e48dcb1d0615746e0867a8ca3155c2cc8de10ca2175a498c6c7046215646e445119926308c1058c8484631444118420582be09ac4cb8c23190a0b341028c8a91df150c4774235846a1e92477c9310be624ca066c41907222e742998b150b0e134416d8471009232e41e8855d0ab2033422a8ded16ad0b2615c82b511dd090e42d8db70486003416446098b3a18243754ecd888a15a434182629aef0a8c70042238a4209b4111454392363b346bb88670e9a1d3c2f7854310013b3648d8da910c53b2e166815a885f00bc2174d779aee17bc2ad891b1d96218c73a82c10bd612343a28747121211bc73b8b589d97246c2ad85ef0b1a39dc4314ec983c2231273fc2bf04cd12c62ad83ef09621632730cc0f165537ee122815f04d6079c6fd8c8499df079c1358cee9c9b0e241ab4e498ab617ac72685e69bf710844c68ad7081638a26d3c04905e915960b8898d0aca1b426bbc5f7125d356e0b88aa902de111c0048d849a5b007c011811b1a5932a675387a50b8930e649785f512652d5e0a885c295a3014418780691cfa12b2530c2031cc1028e0e680551b2a028c313864a93bb00ac03549db890a12a461c8d948ffb0fb43fe49bd818e26f24ecc19316ad18b6242862c924f00f449344ab9cfe12aa2e8cca90959140603b8d7685cf0fbc2e8414988d60b9c280814893ab36d42c349d384c6298434149c594c6104c6ea49578abe0fcc6f186770b110ef62b3826686cf0d9c1d5436396fe13e4358868f0d0a0ef41b1490d856e2aaa411c109104523061f5853b1c91223e29d8d5a8f2f12e460840df81be23023cac41908291a6e1f9878c821304244ee87950f2e1a6c44780f7024e04b44e28957022e0ac42cc89d113b217d42e986f91ae62aac48649d187e6297234dc10913ba1a6c4e889d907ca17d455c84270d621a1408489dd138a394c4ab49d18f2a1e5c1f9888f132b03dc376810a8d371a6c4e8837f13a602bc447469b80f237ec44741098f2a1e5c44780f713920b046d48913025204b44e289db13b2100c2fb89950de21adc34d8e9f015e04244e989d516fe2b446d389d09d8f0fcc03c80771b2e16342c4839708de124425f49958dc236cc28c851d132a31944ea432b86fa0caa762c2d119b90bb6208840307120bb47624da781aa369c4114ec5813a0d4a761c2b709f216642eb40b3865a0e0c17f835301660c7a608c3ef0649248e1b58506847311f411c445d827e04ec12f442f88ba30421e7c43102cd07b613c89231b2a10bc0f64317879e0f0c1eb83c90922067418b84be9d83335464e81cd17cd309e7608c27030a2d6a760c14103162d6a316c62d02c93afe6aa8cdd039e3292073c52101cd3af607a80db0dad3aee50285f7140d287e440889903ce223a506ca0d143126b621c8a1e8a4726b45058a010a4626c275cc46916bd3ade14181cb049e253a5a0c0f516813ad645d84f91165249627c89249d67136c2b885e4834b12fc25e855f03493ac605a8126891f0fac20c848e9bf302bc3484d4d8a3a1b846fc8ad098833494633817b19491bb607b810f14ba02e43764573988215e42b98d4c9883355c2ba8d4e981f061c0c08c248f33326c0bd8c5c843f166c3cc421b981e087c10d421d843a3102103c20718953abe7578203042e310a757cc4f041633a258ec19916392cf615f85670b762cf42f34ead877611bc51b46c18cd21b02755c02b08b60c3c1ce82e7195212aa5d3c465038e2e9a751c55f04c53a6e2ff8dde9d271b2c706803b01dd3a3e21c84930a9a162a2a1c2c101ee37a42a1812c8117022c0964a7d83ce29f43374aab822a0a5455542898b2e0a6408a8288876f0b341698d2a865713e419583b70ba93a1e15d841314c52bf603081728cbf154c32f46f38b2e1bcc2d842938b2e079c1498afc86cf0d9c358448f8b8e161c2c4848f1bd93a0e29c8e7388da161a36ec2b70db938de1be84271c6e1ac20d5c1ab03d917ae2ad85ea9cdb177428341eb87260e54204840b03d539a623882f89ccf0cec18682d69ccb0d3c5374ceb8d3a2812417cceb02951e1e3c3882f039206fc5b84e618a1e04da56dc02f15b601a2728c45f0295))) (q (ReplayFast.packedGroup 6 0x3ab232fc26d0cbd19561cb86548a9f061c2a746fd899e2182349c937003114de20b85368d1b13d42218d98829f11740a74407838a101a32ac3cd14fd183e72c817700be183a2f5c0f716c237da2ebc2a31cb516c61f9860689bb0114129834f1d221a3204cc09909ba2e9a04cc033067e0262026c0b5017201322d2c423082a0f34094457b88360ab2046c13d0016007c0468d84823328f408c450b88ca300221fc43f11c104660958119035913a60818562894310f4703445187e638821dac0ef004a03e435c435f95f603a41da40198f4600641af87c883bf10840ef435f8f7e1eb422883e506be1c3425086ff0d6e109c5bf837b146912863918da90fa21544761876a86bf1efc3d6845100321f3425087bd06be1f4438687cd07f21f0416482b70ed512862cb811507ca0b6c5608e370d660e3c33387c11b661b843c1851907661c321afc70d0f9a0a642cb872300320d7c1fc88230f8212842a986591be203541378e2d0e5d114622885f50fa236a439141df9b52077a25cc2c11bd112863e0851d0f9911462fb87cc887f17d4472441d8a3a04ba1fcc41714750f8e28e857d04c21b821afc44d088e14144e241df8b3634b2097c5b10cce15ea078c2c30576040c097401981e2006438780f103be1c042fe844d088e0b0428285ea841308245f9820304162fd20efc0f10e1100660788709003203c438240198b9e03c43df844d088e13e4285835f003202843a684f9056e11440118db70e0e155c76186fd0caa0f8c226801f0362077c1fc8cba8033113400f81b108a2008c22380190d2236dc383817707c632ec64183f9849233221f1c1a10e050d7e0788700862b21dc3c3421d98960c5410e8eae862b312c1098eae847f17f42f540f187e603c4411868f0e4503c6078823f0df61c8a11fc245088e00640ba844d003e1cbc0d8876b0e661d1a078c7ad047e03c40118451048a36dc22380190f821f4421f85fd148213a425c81771c461e0a078c23f07e603c418a807907f103c63df82b1047e155c2cc83e306fe03c42f98760862b0b6c3db87690d261d6c3bf423f822a0f7415887bf0f5a0d7c2cc8557083a01e411f85f301e20dfc3dc423f848a01942ab83dd07320044011876301e217bc18a80ef047e1f3218ac3dd071e1efc36b8a8b01e60eec25083150ecd10762ab85cf07ba0e6412283f30f7e00441c98023003e3884087810702360f4c077823f0b4a10743fa80110046007c00c871d0e4e0dfc3b2435f86be0fcc1fcce210e450d7e3d6889714821f4218ac55705fa0c5435286a10dfe0fe41af85d68ed30b6c3db8b9d0f751d9e083864f00f21c7221fc447087e29040f084be8ecb17cc07847638f7e0dec1bf8a348ec30b6c3e08b9d0f991d6e29d83b387da0eca3abc0d70cb108265f98a330402082462b4753888e0064533474f857e0b523a6c4470032157c08182bd14ce099a3a2c5ff1aee08fa347c55f0d1d1a4e2f98e7a8d1f108c0818aa68c572dd45c881bb175915ae20188ea8467011c11981528a9f085c75c4521862201b21f0cd8107e237d21efc04702ad0b262f8854f0a3a3862140c0e51b4108fe151823e84870a04404423f8bfe14d45298e830b0e18240f082431bb608fa140c2bd05820ac42b5828105920f7c4a7895b12b216642a883e10e890f7e164828101ee36742b582c105620f741ef862b0a42259473783ab0d6a1ab41f381e1118d18ae16089868a43155c2cc874c87bf25cc4ae89710aae16643a242c98ed203dc36b8521050236742b582bd05820ac434d84510eae1d6c3b9876310b6155c2cc83df01e217cc164876e8a4315ac1cc80f70c5614841f986d7021e01cc376802301dd14862b582bd05821a3c4a7896712ca24f4290826d01ae29ca347c56b057a0b04158868f12b6256449d85991b9a1a4c3428e128d1f15ac16082b10d1e262c2ab859907ba0a043a6ca4901e11a3e2b5868f058225342cc855307c20ac42fa828101e11a3e111856a8c5715ac15e82c10ee21d543ac87510d1e1db41f0862a8d1f0084007856b073203dc07786d68c5717d43378b63156115ae07b8697057a0b0415882810c560f8c2b58955130225842ab85990d1e0fcc4be87458bea03c2347c56b0eca1d9c4b082bd12aa0a0407b8e2702161e3405d88c90e7e33bc4a3456b850203dc34b82bd05820ac421183ed1c4e042c08780e50e7e15ac35c87550eb21ca43a880c319dd15ae16d87570eb61dcc2b58753173a1a3c2f9876e8c5736743b087630d7225b21d1c6710ca60e8a140c28101ee36744b7837f12f10a061bd80f7058202bc0938411022e0dcc1ba83c305ba0c0c52e844f0a05076609c813f189a04e4633828103b10b262ff853514a60a8c2c38e830c5508163ff82050b4e03dc34b81ad0592367426088ff11e623140ca824502be1d34647874504de245a3a6c13b1ab62aa44c682c10c0233946b481d517dd1d160af8195121e0b4465646dd84de09ac48142c981ee1b5c1f987470e8a1bb2102c0f706d236a449982c90dba36743a683f30bfe0a8c50a8e9b0aba081236ec8c5032a09146ce88ff11e624544978c0714261b723a6c19512021a3c48a46fb81ee1402347c1150b320a4453e436986d220021d9c0e507650da643380f711de03dc48d86fb12720b0409680af12521d3c3a68e9f16c224b40508de90826) (q (ReplayFast.packedGroup 6 0x32f451c8187005a001455d80c90e3a051431e8669008a064c6dc8a90808b00140008aa1006a2b3c65e8a39005a061c55d871d01920514098863d0c1619a456580c7072a0e5c56380b71586011456985750b5e149413a8ab482632aec0908a54808b0e441df8611008a0d2c33c8e34816f00045508035159e32f451c802d0192061c0028abb0e3a051431f8d8315960c3c6e2846314aa2b1405b8a7100a22b6a075c4cf0a09031e0008aa1006a2b3c65e8a39030e12640028abb0a0a133c38e8ec9123500d601a80eb026228e40c388e5026228e40c380eb09ee0004550840b018e2b1c5488dd510a5031e0988a39030e031a098c03501d604c427b80011542102c1e58d0d149a124c563818911ca17b46ea82d110a104c627b80011542102c1e583bf15aa17940988d0d09262b1c2c681890af223a2098c4f708160f2c2f28a39030e2392075c0011542064c56381790322031e24180c9147200b472886410d56117c0028abb07220f341df84a7095215d41848311061e2b4c5628ac31c860a1c1a4810d0e3a1ffa01ac4f708120f2401a80c7019725a427c89fc818f13dc0648001154210241e483cb077e031c55f82d115aa032c1bc8db5158e163422f81890af2120c25388e10d7e064431c8b5f1471032e0638abf05a22b540008aa1081a0f2c1e683bf0196049c1218db509f22b1c2c685791441032e2e78eb510e5031e20683cd056204a444c82b710e500d61bc80bd06e10016002803500820e441cb80eb079a0efc05f810e806b001420683cd152e02fc51c8187006a3ac43f14035881a0f341668129000f07843eb40058192295401980351472061c0028ac71ca218fc30f8ac714721c245388521017a2b12002c0351472061c52a8033000a03240008aa11b6a29c4028807d0e1204c430c861b0c72052c75c842d15a6001c1158237156a031c543403580022a8402c8191006a000455080050322016409d840d08120e4c1cb80cb046e00ec01281371b6a024a09bcad307960efc563858b0aea2382065c0cb14a9020e18788d8800b057454b80011542001451c8059019206443f78035831216ac563400582ba03240008aa1079a0efc0328187021a1fbc002819315a60f2c1df8ac70b1615d440c400581920efc0ae83cd00ca04345438187006a000455080051596320431f861f026e29540418cf114e1020e032813b07260e5c1e483bf00b6020c0128045158636d45638323061e205209bc0c9000a2b2c04a81c7026d05761c880ed079a0efc1cb80ef0076043a09bc0051596295420483fd032a2b542dc83b908f62b0c1ac834111f903261ca81fb042a07fc54386c7156900e602089b4800b16f410e400182ba00040fd865502c100060bd8391026e18fc30f800108d6119422f8ac315962b1c1298b9914aa28e401980668003000452a813702c62b0c01c863f0c3e05ec05f8a3900a60304034830d158900060bd8001026e18dc13c86170c7e058c561803903ea18f430581211b062aec0028ad30192032e08e8a86819300ec11b89b4800b2aec158815d071a0f2c1e6811d150e09cc1328ab5049229842878a6b019200140658167090e122c13e8489159e0e6c35286730516165c6de8ad5059e184a13ec2e9067214a429385970ade15dc5724273872a0e5c114868283eb04dc0b18ac3007218fc30f817b00ce28e20f4c40907220ff40f441a78b5e0da20b1c63f0c3e058c52a81f50c821aac0bd8391034e09cc51c8b9906322b1c71a848515a615d42534273806605ec033c05300cd069e0b18a55006605ec0d381f5807e012451c8a8700a61c420d3c6410d5618fc30f840907220ff40d38ac7090a12a418481e9965e0bd20d3c391173239a451c8309034d058e32086ab0c7e187c0bd8391008a058c5638b991cd228e4184802d034f014c03541638722011424284a9094e0c242ba8e3515a504de09b8e47005a00cc51c80bf14a904de0bd815d07220f2c1e6845708d611942348ac315962b4c1298a551816070c55d85bd077208ac1328ab50492208a000c0010c9219a41e583cd02ba099c0b08abf049a05ec139400187960f340ae826702c22afc126817b072204dc30b8637000238440b38ac70852391c01c802d15862e6451c400182f60e4400080531c8e394451c846b158e2e64561416183f607fc0fa8ab4826f2afc126817b026e058c65b81d7147202e45384137834e2aec55f824d07960f340ae826702f61034205840907fa10c40f48ab5026e195c0028161056e09f416985e70b4a225213ec40d079a04a444541e987960f340ae826719e5069e55f824d07960f340ae826702f60e541cb820f1b6e2ad413e81a703d200141e7472784921dd238ec1c5036e2b2a388c17d005a08546618e4689fb121c653864d09f91c3e4de8618843b11d41dc421b887210ec281421387aa178c1b8421184222f046ae833f1abd08461088d63067a2f32108c33b06822f1209ac21b026a08445fb82171831081e1038eaf1895081e103821c826b086c108820f04262fea01bc4cd039e312401b81348e1b2eec63181c71aa113fe27f8e2a8e0b1d7c3888019015e090c09680f70e0909d613a82451b6d191601786448c4300bc3104709805233c2328c2b50ca1052601c8148877b03ec1de47078ace3aca231c4631ccd149610585248e0717dc6d947018ab6) (ReplayFast.packedGroup 6 0x43623981990979040618a885881b3106c1a94083810612340758e6d016a0d6c1088974818f0fbc18f4083816a12346c380eb0a0a10ec4b482cd03c212f425f819507de0c5405c82431b56055c18f800900160bfc058404581061c2c022408985061cd202ec3b718d607fc684404d826a1b1c1034045808a020c3f240458106017404481f5053216842d1859b08260b0408685d90bfa0b4c07e8a6302561a0c6cc804515fe031c07681e11ab6013406c8cf919fe321c6748cb11812074c12682190dea20844be40d982020a0c60a8d1701b2325a080cc0318fe330406cc20d0492203a026cd01194634d475b8cda808b07d4044829900ba0b0408682d30b4203f42d18413025636640948101078e298c2fe80830b3610040bb8045073203641d780c7121203a428c8aaf08de11d401d8041062a067c09887f90dba2312022c05d021a0b042fe808301da0784209812b014204a41eb83c7017202f405780b5003237dc4848045024611e423b804c8247103c20083570245011602284c082470c9441c88410fe620fc41d83131079044610287f8821b044402e40b79a6e02dc68140d98046004416d835e816f0a0c66e4083816e104c02e84b903ea02242d085a30e421c8c06c88b70bfa29041f9808307f6052c41188531bf621ca06cc4130972164432f83e50bee208c33280d907da22d2079cc5904023132071c5e910f502de02e84130972220202ec08903ea16842cd82a91066038c05b805d048a07cc2ed829903ce33e415984131bd221c202ec05d016e176c419810d082637a444540b780ba20cc05b86bb0106272205bc0e300ba20cc1f9855b0b360aa404481f5053216842d1840b084209140f381f3114603dc09185e119fe052464380b712d1020e21085a9010501ae0358b2a81c7017441983f30b360aa404481f50532168c209840b084221fc07b8a631bd20bbc34b86fb024e26442ed85e103622334579893f1d7e057c212821c80bb017440980e300ba168420980f303e5038e02e859b055202240fa82990826038c0f38ce904da20d2071c7e314c6207a02ec22b0802166c2d0813701c6037406a83ed14760514154808903ea0174452851f05321c0c32f86ef1116197453d885104e208940a1891a80bb0a642d18413081e102c200842101ee298c6f481270bb617842ef8d7d0292366402e822f0f5e3822117c5f70cbe3afc4a8422b828a166c154808903ea0a642d084130b22148c2a4822f14c637a40f985db1a02355c2fb822a845f22943ab88a0828b166c4d8822f0a4615242cd82a9011207d414c841310fe37a42fb8144845f1dec3be85a10b36104c200813701ba038c43f80f705de3822115c9b103ce272a0fac1f513bd087605e8c9a83eb104c44c84b9105904462cd811082cf0b3411f416182ce31b206cc5a1057e03620a5c5a1010607ca088c2c102b903ce53187e2818f104c200812901fa0f1c74a40898826022407984b9011203cc07b8413018e052c2cd89e305220aa404480f301ee05842d085a30b22102c210886903e627340f38cff03ea0ac42ef811112d602dc3388c870cc6052412883f304da282a0fac0f302460222079c59b117102260b0814b0b36104c41888370fd20b0411f884703ea209c1158661025203cc10e80888457166c41885911ae62d7410ec2b3101907d62cd841314c61fa20d3c4b50f3905862cd85e102c217640ae4167877a2cf42dd80cf02c732f408341618bc2166c20988371bd2229a0a5c59b0826052c4428de91035057615682d48297166c4d982c1110905261d3860e828b176c6ab406b80d6327209bc3ed075d04c659f8d2304b2151c557846f08ea34646278d1d1a3e0c3c0c584070291048e2098de8821b16841f980d981f616ec363810a819307340ea8ca0818f176c09440b783b6073c5ee8d991961020e2d085a30816108407d83f31bc612c41fd849112ad01ae0c58c24806b03b41cf402b86821882000c0011512020c52f8a87005608d454d80b6805700d451c80011512020c52f8a87005605e40c7819915422adc5638053090a031c561830f00d6186413c8167048a092406c8ab4818f014c0008a8914be2a1c01583910c2a1b4c18481fb045e01ac3878ab4810700d40008a8908160e441e483fd077e2b4c063808302f2063c0cc8aa1156e2b1c22d857501922ba430a847f064a18a41a4834b15762b2c2e58a550392069a064cac7090a28e40298ac3005e0c3c255408380022a240238ad314720f241e583bf1b56055c5618ab708e62b1c2c583230aea063404140c7956e00d451c8a87005600045448391079a0efc08680c702f2063c0cc8aa1158e014c242845b0aea3aac5618615061212aa063c0351472000454483911b562b0c1ce87f1030206345508a6d158d00d655b80011512065c20583cb07fa0efc01a823915a6249c0cd8233087211e4563858b1576172c56585750b5e239c0c18d0d154102de52a8123157500d65438ab700022a2401e819707220f2c1df8927033636ac23e8ac715862b4c2c5839d0aea237c0c180351541016614a83688003000455b404588e20c7a01ac393072e04ec02c8025081a102405f80b9012500161878644800303240008aa102760e541c98035159e126465e8a39005a061c00284cf08aa115c236847502962b1c12d8ad2800b00045508035159e))))) (q (q (q (ReplayFast.packedGroup 6 0x377c0a28e830213137c33d40bb84b21be201fc83f116a27ac01f8da9095627ac45a803f1b5228ac2cc883f017625ec25882b70df235cc555892a807f22d441f824d13d628a408a883f116a00fc50b815d12f604241598297125509362308913091105860398b0c82bb03dc15e8df9073203f422e8019086e022c070815d049a1802056c0fb0ace0afc73f85bb1592058405682d487ff0ffc23fc40f0b8d11be02286e2807f0cdc01f43678b0e15642a642bb8ae209a626d8e28849b159c15f89d282c70b0c07b856704d2058c126812c82d7108c25a85a90d35058e1618df714c601cc2098e0d0c0e0aea01fc03f13fd03462ab82ec807f20fc4f5803f116a03dc16084b902c6159c2dd8e7f138a0bfc0b580f7025a0e64754807501a1058e07b82c1025a36a448984c9015e028451383e502c6165c1b38dfd1422109c358866d021211fc4bd436781ee0b0409680af0032242c3a182050cbe3a7c03a816c82c7275c1b4897f052a0acc0d0862305a6333a056c22902c500fe50b89eb107e13241b388b5015a00fc51540ad88de02f4348403f81ee289c1f284e90dfe1adc213837b007e37f4508403f8d2e0cb405780ad0d26049c1b98d0b022e00fc24b8503089e0092274c66f09622552237c2bd0daa0e643668411086e0274722436787e60d9c25a8e0d00e622d4347845486cf132445a845100e2193c01d86fb01ee1a5c1f9811506ce3af4287846f040a0a54274450f8f8a1f0c01244e98aae0bb44bd436781de008401186ec817712f42ff83f301ee193c22887451bfa1bec050803b149a0d9c07782430042008c08b80bb024e02bc2838a111aca338c0e78caa897b17fc1f986e7163e14b425e44c9899213a42308da9116913a626489131169137e03c8a4e88f70fcc25a84df08f5132645a84ab8956193c228803b0912116c41180f707e625ec2f784250e8a26e412880ef032a02840f380210046068405d8cb4897b157c6f180fb07e629ec36b83130d8e0992258ce530aa2289a0f2c1e5051112ae51585f5144d122e20d859b0546373a244ca2b0be628a223fc2b3155511ee15f83f30bfa393c12d446f8f261e4434d888c88d711cc23e858a88d30de400c446381363772230ca290bee289a22dc103057a157c1338ea30daa045c09685ff1aee35e44ea445788ae116c62f81c916f9116e0e281c7176d115e5e38c710386352222ac2bd1bed10c60ff8726885b1e7c14c87b0885705fc645440793360a644d943fd96a6319c0c58d4e87f733040e68bde843b0874663862b037231521e7c3b71d49080e1018cf7189a085c68a420b909e079c4264203840631641058d30879b397c73585c4813f0024009809e8793014c2428e80878f00bc56843bf87fe100c04943bd85ba0b7c1b88018822304443ec43b985ca136c2e443b78036003404f43af87221e521cfc00f004203ba02bc057054622021cec1ad164a004c00d8443089605cc341825e8737035c31a8dcc873311746fc8395803237da1bfc56304ce033c545437d87e6264c2c440578546205c02b82cd06cf114407b80b90259015e151805706ce17d44dd43679b520a8c2eb89c080af0b3402b4363822a15441764129822a0bb2050c1ad147a023c093405781ee36a405082a3051a04a40968113049a015c3c487850aa21d44176c59903420adc6578e52849b02bc00c405786c603dc094812d1b520284151894d00ae19bc37f86b706ce09146fb80af128a0dfc1be894105da09321b3c94b07ca109a02bc36301ee04b4151893b03c2015a1b1c0a1034203dc24e81ad0252104409680fd054637dc2f580af1bfa10dc7528049017a0b4c06c8a0f19c5028615187770ef221f46d489ab102203dc49e8395134e15442fa82cd025204b46fb85eb014202bc4d189a106c613e44ce836705da0df44cf4395854621f440887790eee0b3404543938abe372c133438d899e36c2079cc0d01e62ff21b6c00b0ac1088660f8221042e08645fe42219826088462c403d807a054a1afc3f3163d0d6621c8e148627124c686831286730afc1de43258f4a2b5a18cc10b01ea29e2189c0fb1c1a360426043078ace040c13382ff938a30b409642e981ca041a163c5931486174a13ecd1718b609f410b82151a6a36bc60a427d9a2e316c0ff8cf884eb03f4081812d09d23b3427a42738ab6179a12dc55b008a179a113c461044d022e07b808b1bd109666b9828884a307cc57085131b9109364af897712a639ec4a1403f8822100c04e8385015e0d4c01f80c4846b0cb46f542338b2a13242d9422f860e0992101c1ff040631ea04cc1c7013108ae1ec83c50186043a112c225045630cc0e08b788457071c0dd8b94844b2efc63481b919bd087631581c1038e30ba106c4ed06b107d61f98de48297117c0c58d6c829306e40de8a92828b10e4551403780fe05f40dc8036826f14b428b412b88360d5a080c0290855020e05e8969010611c4246810103c212f2080c0b50201048e20b8e0a82031234041847104860b3438281e1097e36ac1a683ef0202133c37e85031b4a374c31d853515c21d6439487510e6238143aa41019b560402041c48d01060db41b780b9103a02bc0958969059a07841a68137018e04c425f846d06b60c540914137859a123408681f9020104c62398199097d04ae16885dd058d048e0ca821111e1) (ReplayFast.packedGroup 6 0x2d3c19f8b128ed311f42c34767817a1d0a322cc7f1982060459b42bf8b8a14d465441d79b2602d405f81d71aa6329466e8bed16a60afc63385ad1b56353c22c81851c82276a15fc1bb0c89075e06080b503c6065436e85ad00862a6c0a985c502961d9c1168c7d03ae057c15f88228ecf327c64e8d8d19451d962128c9b1a36060c6a047639aa6337463381bb12351d0e21287428ec3017c0d2475f8ae21d323adc4991bcd1d5e50e85f314350c9e52c832703022e223aaccfd1746071c62147518cca1cd40618b43067a1d1a3a6ca3d0ca90c96636832489af1264616898d02e60afc2b380610bce103c26b88f48e8f1e6468d47318e622d2a24bc49706e51d0e64d8cd3039e351239ac7351cc2322a39ac73502fa303c6274735964605ec59f4701865a2f6a36ec4250e0116161fa879686170c2c2c246658cca1b7468e817b18bd1cce627817d19151cc662e817d19350bd669e8c9903b62f8a179c2f505e6002421c81728e17352466a81c1176d16161888b48867b161469d85850679075e0eb870a86170c2c1868b4c87f70fec645472f96ee05fc5db445f88b2117c63047279a8231740c58b4a8e3b000453b81cd15491c4658d81cd166d075e0eb8bd703962f620ebc1d703a231fa387c1ff042a3022385cbe1192e07346674703986230940e68bd48dbb1b74332470189f6350a37ac6f50df7317c591818d189d1bd637a818703122d3237acd1d03162cfa373cd4b19aa07545f346dd830605fc62746418c822e2236bcbbb172607545b446ab82e205bc21c800902ad198e2c28d430cc62ee219ec33d177119de69d8bb303823342035c67700d51a966a581db17cd1a3e5f48b69038e2f52345cc5b1a66071c5d846558c8219540e38d5103b62fa2343c64d193d19de33b817f030a2c8a33fc9930b1919e659b8b5103aa2c6a33bcc5f169a05f464e4665993a30940c48c8a8cc70cf469d465598c6076c5ea464d9712071c61246419776076c5b445e59a86172e62e81c717691616584833f06762eca29cc539194231fc0ea8bd68a7314e406481cf17d514e666c81db17b113ee66981bb18b9139e6a281db17c9132e24684950b19054e6b8815302ae14e42c3414d8e0e0532132ca190bee286a07fc0ff04c9121e24384fa8817106c74643cb8796102c2f2434b95322612027c04f11c50d061e183c5093e392a193cb13169e0d045a4422d930617dc4c2414b9c5e17dc2fa8a3080cb0f0c2c2404f8be62392001c003014900be017865516a632f4331402f8cca052c6338337005e32940328d47009e34920d5cdab1a7d019648e8cdd066e0d2c69f8005039a1932027c053090a172c18886bd0d7e1b0c13c86810c3e32dc21789dd049234fc60d8d03045a1b4a017c0650932063c0b98dab009e34fc720842f005e1a1a0a5c91d19ba132c0dd814b16a632f4652817f197a3294242891d19ba06ec26581ab0c99052e22c83370296190419384e6836313640d84665817e2d4a331c65d1949198641781fb1a4a085c0ff82151aae340c33f8c1a8cbb060c69244fd81722fb2266c4790cfa355453287f70182337405a8179031e351c2668bed194a032427e46579a9e19560c68d2489fb0d8427e464d816a2fb2324c479124d01fe0c08d2480fb01fc03e8cdd1b122fb2322c17d118918f60dc8bbc8b270b9466e444b887a112c277441d8aa2164c20e408d811a06d205dc66f056a02ea31acba9189e06e4660462b9752313c0e38d1e8c53015c1564617807a054c02381068a230fb436985110ff9184e42184e3107518460678ea48c1f27d417189f88c17318c5dd81b919b1182629b848e8bdb026c35c80f501f2118a2b1c5631d9a05ca2f4c2d11a49178e6468ecc8bc30d5c06283311b2d177e2cb866484db0adc15c89c2806b00d401f40e784da039a2edc5af021d176600c80af0d2513ee0b2864d09f5175e21182dd05be006455380af06f2178c09645d3882e3192245c00b06622cba073c0d701cd0c161de8304860f17fc24542c385860c1a106c41b0419026603e80988b97061467a414b805a052a09bc559026d16ee2fe87008b731114747448f8a66123a2d7c3d31681028e04080a28b4b18242e2438780ca309a059c387016516866438bdd03b633fa2cacc17023a2eda2c8c0f7050111a616e82df08d115de6908cc103aa2f7a2bacecd1a1915361f9853b01ca223c3ad8107151615322aac53b1b9615522b7c66d1bc115865ef81db1a41037e1f5853b01bd155629d80e50eb6223c0d18b430b0d15365a1858a8a8f12d42d486b88a7f0c540ca452986e600620a8c15109dd0e9e1d3823c8a4f1dc438280248a4b0fcc264406d895a39f4036422f81ee108c1f98a5d045e045c72e4523872e0992290c41b1c75147e06b88168a2f39ec411451381f201c4087450f883622fa113c555044d0e9e345823a872f0f6c1d38afc845f03dc1f9855f02d61b2c7498dfd072e033c11744e98b1219dc2c644c98172388217fc0fb0ace2a0416184b1025a0bfc057801902d112de29f84ed1b8d0e560578394836306c400581568963159c16184b6895721ac0af887a849f33a4645824f1a2d12261d384f488c31034093429781860d6a12cc0af0d91093601f89fe82d329ec1e18e2d00ee03ec34b807501b637dc0b4802504ae018e055806282bb0fcc2ff8a53142a)) (q (ReplayFast.packedGroup 6 0x115c241845f00aa1a3c0ee868b03521d540338c611a3e2d3c01681ff0af234a2033c01f006610d408681950326078403d805508ae117c386848304721464048819102f2075c03384c70af22814253826907ea1afc51286af0b4e14cc272815513fd015605e805482ab0f74386868f06f20f1c4fe8361012e0d0a03dc10d03c2007c019813b00f610ec221844d02aa09a43838ebb02ee102c04f4155803e04340c981e10182142c05a803301220dd403d844d088610ec04a82390a3206440bc813b144a33ac34e89fd0a66102c1fa8c1113fe27e450783dd06862d2c091c3c717c9047e24985ab00c21d82086c01f0066043400f811f006504360868172823f110c0d7410d802606b2019c01f006614fc0c78155032a00cc00f853f031e36ac33b8123021a352466b8d510d56078c63681eb169e0c3c08f81d503422fa405e832113cd047e1a582bf149504360918aef15e2007c019853f031e124c086813107de047c4c685ab0abe017c1cb41ed88e60692091c01f006614fc0c7812302ab12640b98009131a055c0f1874f0435048e00f80330a7e047c0f6818f0276065438586ab03c631b40aa875302e600240ab843b08fa048c2c3814a83db007c019853f032a07ac27d4155848a065429f8dab0cee0c3c22c8439090205540fd8497098a09dc36084a483d7063c49384391a19047e09d849308e607ac0c785ab15220024030805f1c7a047c0d2403380660cfa0cbc5670ac900ce00f8033032e12640f080c102e6027c24c817309ae1c042834197803e00cc0f080c1032a0d3454d80430d5617140a98c6d029500ce00f81e3031e03042434029884a1c9a00fc01f03c200ca00fc01f1aa600cc19e8bbd0052065c17a4029803e0cf45de8ca503da353c6a98033079a2d4c014845902f20f241848e410c2a1b4c0378832879b007c19e8bbd1aa60bd617a8c66867b007c0f68d53006602fc6a78459194a05e405a8bed067a12144ed84a919ba1af448e8279194e355219ecb53062203046a341ed803e354c019819918ce07b418ecbbd05eb071c48d41ed803e329401980b50332319c0ce8b53005a354c232817917da07b466e891d0cc235520f6c1bb03d9048e2e2852f0799007e01981e1003d00ae18785d1085d007e091801f193a327c019817905ea2e240ca864d032e2cac11c8c8b0af22814015806d19320c24369853b0c290bd600f833c847317142c38eba803f0c7451e801e80ab10942f2401f80660c7427381e112d204f409181790472065c02a8d4917d22d3c68f81db0af2354450283c709b214242c38d3b003e11f43b6867e80ab00cc09181e1063a139c11c81970ae225a401981790d4a19042b0805508b200a42bc83c9140a0c2418782690b0e0bd451285330c2908e60ca817908ae08e431544e783c225a405a80c1123a1094273431d806606540f0812302f225a418e853f032e172405e842519a620945da45c9832a1c2c29f871107f615e4502858708fa01b4184830f0cee1b4c025853b05f10c760f08969016a030418e450b884a350202acb4d16362cfc5a8845900aa15e40ed862c84730654347805508be15e411c862c892f125c5d444fb9626070459b44c58af21e9c24bc1c11981121e0ca834d884a13ea091c0330332048c0ca8687067b03042128c9a824706540198199069a06740918179090e02f419e44878a7e2d3c347857117721c341dccca70c96187c384434d82460cfe060833d884a350a091c123032907b60f686370a150c76212819b97ca073466941238066048c0cc853f0ae2066a0ebcc4f038e2ea20cdc1990336109405e85ca8337066432a80988247030405a80330332048c48e86dc824700cc6c98539013307844b440679646071c589403383ae048c6a98ca5177a066c0198c67118a070442a8cdc806700cc5d3863f0c3e019c5a980b901862fb404c8d468637071c462419b8246329403f8b53063a066c18d431d8246310218dc65d1a9d099608e8c1a8247099419f812303ae02e4061831b1b560d6c33188da863706542e7853f0d1e1a1c592857100aa1d7c26284870e19099619f812303ae099415d83270a7d099619f80c30246075c18d8dab124e0d6c331847d0b8a099218dc665063a087c260874706360cf41ad8264867f172409181e303ae0cfc46581951b560d342ad82bb11a606845c9809711b61dac73a8852869b125c63e433f8b92075c1a6833f077206522e4c1d70a7e1cd409181e3092e0aec63e44979b52214a193c92703361da2091c12301860654193804f03ae1cd41a6833f0773070442a8644867f327c5a781811a3d0c9e19f81d71b560c9c20d876b0b910c9e2e2833f195214d423e89271b5606540eb8326869b2e245d4818116250c9e3a6843f012e0c9a19fc1d70a7e0cfc20d83b8867f075c29f8195024602f43438497047315c432a41238472013c0eb81231b560d6c3318756824714fc1a68195067e0d6c38687350e8e1cc405c81230d1e0d84511433f8d0e1d5c33180970e5e0cfa3a6ca190bea287211cc5c503ae1d346d5847d04720d6c3318927020e20ea3a6c1d7032a14fc343809102560d343a6849791961d444ba434d8122141c17d834d092d1cc639886648edb0fac1f786148b9b10042e6476b8802386a397cb430e5d1cc65cc8734867f1cc46df876b02fa318419f8b768ed7) (q (ReplayFast.packedGroup 6 0x64c0c7813b0c6a06bc2bc8a0508d200cc1fa84d30666012c03dca0f113501560ca80110322064c0c7801f099e12642828503029a18d40d7857900aa0e141c1832d11360dcc1fa8d8b02622c4a02ac011031e06540c98499003e133c281814d035e18d42bc850503c213cc33e859b08ee11d411c85c707fe106453a89fb140227dc17180971765012e17383f514ad00ce31d85868023004403d81e2805f0efc6cb401180f600bc008801f1d76133c02a402f806602d401980bf003e004401980c1123a012c19b834f005e109464d8d4101662d2c0028d38805f00bc2cd80330096106c2e3801f068e13b400880c100ca066424680eb0706207425d83d707aa091427f85351502109409f8c9b18ba346c2188cfa8097007c008807b0182247433e81b308ee25a47608149016500ce07680b9017a00cc017859b02f201ec008801f033e35fc23c867d066e106c2e38a5f1c5a1f8c05580a7015e119c00c80d3004a012c08d81490b29046e6a08b4b0c4234e2076c01f00220654076811b0c9215c4021414986420c2c4fa411b818a03b6019802f0b3601ec00f8011018603b42a1841b0b8e046c4b482e51d82067c1fd8a5f0af238b441a411b803e0b9401980c30022007c0768543005e166c20d85c70a6a133c2828495032a01ec017819f077639ac3f1800d096207c44038813103e387c41540ed818600cc008801f070a19f423c819e8067007c008848d01d600cc1b58d890332068a019c01f00221234075802f0b36123423684cf0366106c1968383070a171c25d80650a6600cc0078b2e8167066c64d407b803e004405984cf09de1bf4017807b03c2199411c8c7c8167007c008802f00f607842678b25023602d405f8735016629a4465814907f502ce00f807b017e1cd405a84cf164a36946d4859b03c2091411c867d08360c1c1a785c703e62e740598a4101da21241fd87030e1e212a059c48d0db6160c05980ea823700bc00f8011099e2c9408d807b03450526760857911c1046e00f8011099e046c27984ef070a2c1a08dc0c1018602f400f8011005e01ec0ca81e1099e2c9431a8735023629a447088cb0af23b0208dc07b01861cd406084cf164a18d46d280bd03c2091411c867d07120c1c36d81f3148223543f6870303fe1fba03dc1e10842133c23c86490fee06c47538dab02ae19f427783070a1e0024005800d066e166c6d4841b14d2046c05880c5068a10545528ae715d61c740028a3e80d7133c24686db0a0a0dbc063402f80d600bc00f8011099e05241c685070a06086c24a80b9016a13bc0a2850f0b1a1db40cf406b99d60784017c06b003e0044267807b0292362449180b5005e068e02181948293007c00884cf0a0e140c18186c9028904c659b81b9164500be23c802f09dd043666a81b918bd01ee00f838d002101ae00f8011087e052c53484cf0a0e140c1818145070a0cb41b9881d0172143c6d5806a80cb0b7416f852880ab08e42774011803e0b940a4801f0c92015400f814900f60434032801103c2013c1a58539017a1d92086c065003e052423c8199032a055c277804f008e110c32281311c720d2c0d0882c80cb00440f080550292007c017801f02921fdc008805508f22c740ab8dab0a6a011c6e581a300ca02f429c880880cb2c7429a810d028a04c41f780c707aa2852017cddf1d4d004602a8149003e01ec512814900aa06a4008858714be38b44194011803e052402a81a903da09140ca864908f204e40ab8ea711ae004429a8e0300ca00ba0f6cddf1d1506a60a4819903c5043620d847f01b101ee23c8421079638ac71484010826054202ac01f029211e409c810d017a0ef402a81e102ae0024005807b1d420b0405881a909a60cb4278405580aa043600f81490c9211e409c84690a7225a40f087f71b5608b40868a4b0da20d041ea87fb064603142758333071506a61b882130606392a0a4c1a903c225a40f6819480cb13ac27682551326019424f40018002052452d42458a5a169211cc4751ce506a60d48195119607b629c81d7816a02f402141af98be2edc0dc8cd48353065439a8153817e030c021410d88da07e45258443043e13ba03dc7431495019e42085f5108901563b389688087109444d40338c7637fa017c09713f1007e00f802f086a00cc633802f003e010c03381e10066354c017831d1aaa024405a80c117da351c1ba836113f9010e00f802f0eb6007c017803318ce354c6aa807b00aa010c46588e509f22374086831b17790436346809101820dd204cc1c7177901ee46b80438066319c04c801e805f00bc0f0807a805f04340198cdd1aa62be457b801f008612640b981a91a9e054c0e08bbd005e027a021c01f00660434021815382a623120d4c47302ab047c54841539a4a29b46a7818d16a6249c193847d0ae624ba021cd551aa633740e08bbd0b5a010c54d80b502a62fb40ea8d250ae6260a086c03319ba319c0198d530376007c46280999a4a061c0c48b5315ea353a03dc01f0132063c03d409980f600cc00f810d093232f40b9817100c2017c6928b5315f22bdc46b81ed013104360198cdd0066355400f8d2511ae25a40ea8bed017236d45a98099831a353a03dc0330ec501563ad8c6d055d00ce00f803300aa019e24c814d05f5015600f810d0322064c0bc8033086a02640ca807b0e1a) (ReplayFast.packedGroup 6 0x90202dc3e50bee165c028828d00b6018401f80e507da01bc71c88530986208c2a98689025e1b7c28c866711da00a42d9406187ca17dc146851d0cb22c0c06a86ef1c5a1ab44298df31045016e028805585a602b2028c0510fb20b4c743805383c20442028c84305a6210441685f70fca20241608e870232188c411404b882e0bc201bc55301cd00ce28e857d04c23a22016c5f1058d00a627188ae803f166414540118abe190c07d801e800b0014008401f8452098a002c005037606e45e5401199ce2e7c0e38c3a800b31d40e08b80800700ac0f1802b0002007c0018d8919ba00140c78028800b000c0008b53194a014c0028d470022319c0cc802c8023000400f80031b1233740158010805b353c1888001003e362466e817900562d4c05a8011177a319c6cd811d0c3a306c692866914be2b7c2b981fb04f500a66338011816a18f448d4005817a000e015800116a62fb40018ca50326353c0088d55000a351c188836113ea35ec4fe40058002000c65281931a9e063c6338b5302f200ac00f80c1000a2ef466e891b012e188469f8477069229ba008c001000632940c98d4f031e319c5a9802d1a4a2fb40288179003e133c24c80290a0a0d740a68cdd010200146a3831100d2186430d86250c720294728854f03a208540ff8d571a6e306c68182570461001600080c1177a00ac019400380022d4c5f6805102f200dc6a780051aaa329c05381db0c96351c30f862706220d840018068800b00045f68b530022351c0028cdd123a0312002c311090a0144000801f039a365408080050c962ef4266861f18ce00b40344011800200445f6403780022d4c5f6805102f20664633802d006e35540368ca6806f00045f6801f0b26000401b8d4716a60664633802d003e11b40288179005607340198bbd0cfa0d3c69f830d00aa01a201bc0010332319c00f802b01822ef42c980338372246a015c0330002007c0f082e519ba00dc6da802b18ce0ff405a8bbd0372231201bc001003e0b9466e803700022d4c32b81e10066000457c8af7003e11b40aa403780022fb401b8d5503aa0784465403783c200cc025801e8067000465281e1006e353c0008b53030a014c00f805b1b12337405e8d470622231401980b50c362ef434081b9012e10bc0d58c6680b700045a98185090a014c00f8bed00b6351c18880330c3209e46ca8cdd1186031202dc0010023007c0608bbd00fa00440008b53030a014c00f81330202192c1848e410c4e0d24052835d071500de0f0800116a6329400f846d00ca362466e805b1aaa02d45de803718ce055c023826480b7000400f8d8919ba11b45a984cf14d21b6c2468061071a0fbc02d836b00d60b6c03f8b59118a1bf431d81a10e5501fe04187291c91019600f846d03c200046528b5317da01946aa80b31a8e01fc1b081db00a6000400f8c490c96187c3138033014a0c34040807d1a7e33747328bbc8167000403f80a7800203041dc8bbc80db2b743254065803e11b40f086db00c20e0c33e4061891a03aa02dc00100fd015600f86190c3609e4340816508520b5c19b867c8067000400f8d9b00d22ef401687f718cd001619b831100a6000400f8133000a192c69f861f069e366c5de4011839a164a000c0110002007c6c481d7032900460088001003e00ac0c781e28057063c27a844308f213bc0c78ea70d5613d423c815700161fdc6d5805b028a143c6bb80b08053133c0a34001803e00440198001018202fc03280550fee078c025806d00521bd421f4029803e0044019800103c6012c06080bf00ca01543fb80291bc603b2014c56d11861fdc0fb817109ba051419b802911961b9c015867880ab04ec249846d0b5612fc6e18061018e094c1a7848f09e5000602a80330022007c00081e300db0f2c2108c6d064a029c0b88401082610e40a8405f80be318a000c0550066004400f81950002370c21f8a4b08661b9c2bb818d031219e40f5860b00bf2f540ea8c30800301540198011003e08e4219806d00020d2c02784ef0aee110c15381730cf20024030805f030e06340ab8a93152a069462f4001802200cc059801f04720654036800101a6047c6f1815301db1bd43f940d3952a07bc55e40b394da377c654406d832a01540198011003e05c45488a4d0d56051437a806d1195029e0cb86d080ab004400f803303c6012e24c84cf0a0626340758da509ae0e1427940338022007c0bc81930322078402588c300aa25a433c86e70aee15e40198337069e00ae01580a6806700440c9804b0182015400f88c303c225a437385770af2064409d84f3028a2814373867900ca05e400f823907ea16140198e1d0666029c5078122814f029c69e4055809603040f080110322007c26784990a0a140c02a83470e0220740bb83c301e229ec3f140558022007c279867d0b3611d412e83ff0b8e207420183c31d62043c3f1404b832a078400881910326063c0bc801f00aa25a402582e500db0cdc33c86350c1606bc2bc802b014e0d2444d831100d9029e5f181d519a1012e0f0805512d2065400881910326063c0bc801f086619e431a81af0dae15e40258309095a1b0c30f8e2517b206e45ea404b803e00440f0805508d210cc0a284f30276012c23b82f70d9e2c2c6f68009162a05dc5828cea8097007c0a284f303c201540ca80110322)))) (q (q (ReplayFast.packedGroup 6 0x2fc027816f0202069c0af8b8a82530fcc07b84230c9e114401d89b50bfe01d405c81270826045c07785330a7a137c2c341118222014c22880f70a4a049c08b87810065048e50a8a530a6a156432480ec8223014c01680f7050200fc1ee80f705023af43278451007637f40198745027e11042248139089e114c17c809701da140c25786b307560dec05c8127080610441ba8a0f020a0d42016c053057a00b4088411d832a03c607380f082370fbc4ec40cd8a321342029c8330236047402980cd0582044c6d488231082210c32f882c823b014c40b41138bfa096a066c8330226048c0298817108a208c404882d1bc2194408e867109ee13e42f780670ca620f40578b011072033401f851f0e82343c41d41138daa044c091845b00a6019c40b8845101220b442082910aa20bb43ff41238236014c4228823108617cc08e411b80a6046a08fcad702e20e44036411d902e211473d882c82370af4088c1e104e9040e4f082991415014e029883281e30a54000405380a60b040ad80f110850406000829f032903c60f080530582004441687f3053203c436c88230ffe2104137880902321a52078c1e1058503b6008887481d7166448640e98bfa0aea073c0110c51037e008857a81a7004411e40d1802208ea065c0110559031e00882a48167004415440ad8b3a04da01cc011007102ae0088aac814f0ed407440a58c860c6204bc011074d020e07d8546810312d4117407f86262a4203ac55d1bb101b62ae85b880cb27c42fa89ec80a70194029874500cd014e0368809108a01940088e010e8a20b4414806b00a501b603288450bfe21042a88809108a1ffc416806b822a0a54176406580ca1ffa029c0111c02014a032c1e100ca208c008882d052a01ac000c5ef000101ae14a81151012034442240658bb2108c0088e01057a1b541cc86911bf2040c366860108ba127408c840d0822002405e80b50abe037c133803f09ea12244d683ef0b020d5c18a82f3141e011c3098a0280c31574290405586f63224057832d018a01cc59740518f5a1eac34d401180220a8c45180110546277c028805500c201b400882a3123606841b280f7014201ac34b8dfd049a01942f787ad0f56078c716807501b60094055807f13f2183c34c82a1012e2e5a03fc0f70d2e049c08b8d970022166c25b878d07860f14368810701c208dc114802511f62a0c24c852080cb00441b2824d00da0a8c07b80a11bfa281403289f500fb03dc34b87ad015e049c08b87ab1b2e1e3408383c301aa09646c789f880cb0e3c00882a3123606841b28dfd00ca0a3464483ab0d621acc35a866d095e1ab403e807f10460acc2a983e7050a1a7c46b824b1c5a01dc2bf8b3501aa0c3c1d0407f80220a8c4fe407d9bfa004415189f480db0044151896880d733ac30282c5025a02bc283896900d6279431189ce80d7032c1368d5880c3014417f805500a201ac00882a319d6246c146806d00fa176400882a30f6a018203ec1290aa22812036c0110546277a035c01105461d74382806182d2078a02ac05101ee004425982a302d60b14292812c80a30044151883280530b1407b8540803f1f6c1b187e68023007c0088a06803f007c00888b8803f007c008805100521f4c3ea8161059a37da014c0510052052c0088369051a27bc51681150aa20bb44c24029803e0fcc00887cd0f961e3200fc8430023018402a8029003e00445028def12d2277c15b82c913fd018602a8029003e0a34008802d1bde00fc1ee85f3113222dc034841d186a38b42614055906620b4028801f0fca37e428381030142202415e80290be60adc1698d5919c2068449240338d2e17646cb401187e601443658011046e0d7c1678602805b0af40b083988053014450487d10f9e007c422816108aa22ea00fc029003e22643d087a30d3620b200fc029005a00cc2f9801f1046218c437866f0df235cc2cb8aab10e5007e2f9828d104619bc15a86f90dfe18c46b984af0cce1adc62880550c9e153406a803f07ba0eac1d0837b05c20cec2708115003e049404a81c106b6248202ac28d0be619bc37c8d73056a045400f87ff03422022019c051117601443e787d10d362112016c8a300521eac3d6869b106500a60168899005a01440a5828d006622ec45b88230cde1be433387e50a1a3144030802910c500ce451802d80a20a3401982ab13e227b4411882d01ee0a0401f851d005a0ae44b140339046165c028814b051a0aac0f080330aae19bc37c866700aa2c0c01f8557051a08142c881291011015602a8982806721144728a2f01ee2ae41378281006600fa02ac129125d014602882ab00aa28dc11b85bb148238b471c860d02cd01961ee89f280b703d424840518fca0aac02882c1047e156c2fe8e750b46104c73b858d091a2acc282404b81ca012a02ac05100b601541b440618a321474030405580aa1d2c3a4806510c901560ca816100aa01ac03680690e7a1cec74f885e80db38b4102886280d7217439b87391d3d01a606a80e51a9a00fa032c1611d3d016e028816100b61f2c3e68e9f1171016e02d805102c21f1c3e48e9f116d01862e9803e80b701440b0805b00ca0b0407b812d1bfa0a04057803f003227a46fb80610781019644c805b80a20584146859700b60b0407b812d050202bc01f80190cb237dc030c0d5027e) (q (ReplayFast.packedGroup 6 0x494676832905c2146404a88af1b9208340304053801a01460fd811c801b0034027401980521f9a006c0291176003400c4023805222da00cc029116e1544439806b10c50036011800d003200fc1ee802910fa227c72a889d097a22242ff84bd04a221b41658d2b1a120784135820a8047003401487e0801b00f400c803f07ba00a400688870bbe22f42ff84bd04a222540f38cf704d6078442b400d8052003425e85171101003601f83dd005200340118e5510f6287c05d4023910a39ec449400d87e6144c53d84b51d26157c365801b001a008c06780ff00da05ca00cc019009f00a444c4019807a004400c85ff1d3607d472b855d0211006600c8047805222ea00cc03d07e600fc75e80190b32045401f838f0052011c35886b30cda1a1435386670cde0b6445c871f10460a6437086cb186a08cc2d9851b01aa22ac4398d8f01d6089c729404787e6144c0b08ebd007e0f74014842706f61c8439180a9004a0c141fb833511560e044578463165e15c41df40198032166408a83dd071e00a40b08513008e1be437f84af0cce1a8c35b832911661c8445c8e3716fe009414c88af1156026c2d98e3909c203541aa40478b3200a44598873056e175201ec0290fc900ee223844d0a060ef2014c029002a277a016c38116e500a600a8029018e332c000402980a637f400a805301ee1a5c01e89af05221eb43d58029022a00b435c801513ea014c12686750736035c4fc80950dca106c02a402d8ada02cc0168607000601dc260803b1a9d00f60298dfd005215b4029804701ca09341c780e100220f9400a80f70d2e00f403b8aed009e27d43d6882300fa37dc2a98c8913fa25a4158842705fa246c66581ad0d621ad435081a10cda0a141258cc0809f0bfc2ec8168808f014c716803d802a078a01dcc1d13e900b61488406805300a400a8a04805300b4014859b00a617e407b85010ab60fcc6fe858d0c8e13a2014c02d002a014c014813908a61ed43d784b50d7639ec3bd853501d900a600a8a05005a014c00a805100760fcc07b8e21021601cc014802305b62e74077403b81ee1a5c21180830b520202016c053002a02cc01d802d00a603dc00a860302c6181c28085b1008e02cc01e813d0e5a1aec3ae82b302be325c63f85dd019213245eb403d80a603dc00a86030b62175c4ca80528077040c216829905220fcc4d987b30f1900b60018a050f560fcc03c807100ee2bdc07b84230216349403a84e912ae05d42ac8ca510b6340c124878f0dd9005601e8053002a244c6d4802d006727b42fb89ee805b00f402980f7002a0b0409689131b5202bc00c802d009e00ec0198037007e1e842f540338eee00cc4d2404f80a6005401e891313d900b60168822807703dc01d403d80a6005425c8117005a00f40f880f7058204b40b689131b52032c05c81e1021e185c1f68549040d00f602980f7002a0b044898da900770a04069803381ee04b40b08394804f0a6402c401583c200b44118053007a00ec07b8015004e29340508205017204b40938243059a045c0af80330a9609bc3e3402780a600ec01e802d104600542ec80f70d2e37f4087810709820fb4623839f001205bc01382cd05a2013a013c39f01ee02846f480fd025a37dc20184111d4a02bc05e804906a6283c1c38b3916aa009c75b8b2c802b10fc46788e51cf6234a004c009002a029a027c02b007a014c0838c47005a1cfc07b810f07da00ec6fe84c1009e208c73180651c0a0652027c04f01de045c758811e809f010408f403d80a603dc1408011007a05846fe804f00c602e406180bf024e100c20881170ad62cbc56c803280c7014c01d81fb014607840b085d9005a025c09c86ab00c5028e08e8064812f014c07b810f0786013c008802b03c237f40b085d9050200fc1ee803b0146018c09f8449089e025c28184af0d66109c09080b5118a0a5439540b586f6130408880b506ee27a40ec829511fe2522051c053020e036c07b810f0786004401581e11bfa0a0401f83dd005a26340b78aa902e20bbc22284111b6e0de404b84af0d66109c4f48295040a208a027c05301ee0a0401f81610bb2013c09c82d11bed013e2f785d905a237f40b083dd01ee0a046f4812d1bee100c20880af017a02d409f8b2f012e283c37b404788462aa42308ad6807b013c01d8601029600b402980f7008e01c403b807902de1304065803d0142048c66e8ca518ce353c242817f014613f2091c123053e0a6c14a89a882470da4102829d0532263a023c053005a03dc6fe810f020e0fb402381170a921cfc300814b019607847588c470406048a023c5490e7e18040a580ef1d4a011c10180cb024718040a5802b03c21304467811f82420442027c03b005a013c029411196322ebc0c68bc8809f03dc14080d303c217640b0804f00c602e4180803280c71e341e180f70d2e041c0318a4481a704fc220813908a61514069404f8d5605c4222835901d900ee01d8053009e07ec094405f859a000201dc04f005a014c32781fb0e7e114401d83f301ee108c28086970a26047c088812d024e090c08b803302b2112409e844f0a06048c16685a100be07fc1fd4123853a0a443d441118a4a014a027c053005a0444212804f023a2692027c45107e600440008121024617bc00882d504863af422883f301ee140428980330186) (ReplayFast.packedGroup 6 0xec169803b012a020402b813d027204fc01a800f040616f4166805d002e313465f81bb1a25005e09e8139027602243cd878a801f00d400780290e29003e01d80950f42020402b82cd1d9604f4010800f003a04fc00b81e71ce2026c15a852681370b34040813d027204fc6228cb3084a06e468280c11749025e0738080812b032c01dc081012a028409e813f00760a6c22781390882028c04b809b188606ec277827e8147008c09f8453089e04e4010800f003a04ec22080a304fa053c3c58247049d0286050803b812a04f409c813f05a2029400c803b041e07f462640a5827204fc0008c671a0607fc2f440a181421e82051c13d027e04ec67c8cb1190e072c3ac40a1812a020409e8139027e0a3c04b809b188606ec13f8001016e16dc103409b812e0254040828f02720a0c13e4097812a0204147813d027204fc6588c3103fe330204ac0290e2501c62008e848013005c0388009020d011e01a800d07da0784023851302dd011e0408057006a00a402384ab1095011e014887d01020a5407880e3008e325a009c029110900260118013001100ee0408c590bd206dc6664023812e008c20c809503be00ea011c0230f59025e0068094807700ec05e8692812b00a438d408382f63272040c02910c501f60118365001901de01488a2807b0fb453d80351b460d9407d839107da037401e4075964a0c5201ec4450d8e00f2035c06b184207545e8406b83b6073c5e9403d8ad2178c2914031870e2d6c4db8030806b007c0118da5007a12f4014805080572dc45c881891735007e0f0801500561f640158023001a35d46d287e10fd60a5400f402b8046003420c8d7500d60d942888c3500ea0ac416888810982130c01a802b041e31ca03ac0fb1b460fb406e85130ac501ae00680231aea369403587d9051a1f8400f87ea80d70b3400683ed1c7e368c06e80fb002215d4035406f935a11b426f406d98f635ac0e38bce80d703ec1bf825e80d314cc0064065992a2ccc0c38c2a80c7018c138826b1121018e43d826f11050186103873f0269017e1b3858c80b31ccc59f40558aba0fbc6b0405382f62ca2025cc731a5e061c5b3404785a23292016c37306ea0c0c17d4027894626ea011c04b004e013c0238023007a17dc0148045110236cc32f86f110461adc61a802d1155011601488ae804701140114047809e0a640228027001a00a40238053007a039400888231c7238b42608853098609bc68e4053801a00a46f787e4808f0a640088001001a00a445887e707da039471c80a5115a19ac01683b30d66146470b4045805222e400680470bfa230412d804f0532017c00688c1008a17f412d86e3007a28dc28c8060808f013c02c80470bde003402a855500a50166023829901960002023c047009700a445c4047804e011c0258029006e208c73d88ba8097157c2cb800d07d60e44014803d01f622ec457887314f630d415b88ab065600b445986b1083e19b40f28522808f0034014854d0fc9009e0238053001a01641f6804b01ca009a029c0cb0032014a02cc055008e032c0804047809e00a445c803d008e016400682990ada0fe401480631102197c411406387da0044072828100de144c24d80ab01ea130c26084630b29016601e8047053200341f6856d072200a453d8c350982018c30080cb0055011e02380590045018e21080fb0672159c53d839680b3003401485fd1182011471480591482019429b871700c5019600688c1022617f402286e300b2290451b8e290a32003429b802900c21c94031c2eb03c21832030c115056200a414c8a1f0de5016601487e100aa045400688c102260ac42fe80450dc6156c01487dd0fbe033414940478046011c01488990052218c01488b900b2220401e82950196003403080dd00c614646d686e90cda03ac4394063882e144429b83eb075a081c0f886830abe3834222858b033a12fa030c4170a22032c0148da3059621b413e803680b30034447803c80a3014445d401980320002029c0cb032a040407889a880a317d445b40378052220201ac4c3098234bc1688d26801b0034027401985360652006c0190bde003401b80450dc600fc0148823006a220411188b6806b00f40068a370a3200dc08982b1003217bc02286e3007e0f740148881143e00d406b83a3051100d601e800d006e044c00c85ef148216ec01a811d0522014a01bc0291132014400cc019009d009e00881611c5a055c052401980320034013803f07ba00a444085df052222e42fd8da5104600dc45b85bb1482014e022864709be3b2c0014035801a01143238029110a137c14882cd00050066013800d006a00fc014801900a601546d287dd006e1f7a01ac5fd007e00a402980551d9600d414887dc806b00a401a87dc80ab00a43f4405387ba00a42ef87dc804f003401f803d004e004401488b700a601542fd81e110c6087c14a802a80ab208c2a98029117201a41f18e2d04de214a029c029116e00446d28339186a078445c807f09860a64029402b8056353c03c84c280a701a408380bf0b29009e23d85bb09660fcc2fe80110052058428981e102de214c0ab8027188100360148899001a00fc02981150bde0f741c7802911021c8439188bb01ae0a442cc85f30bea22e445b8195007a12f41288823015a378433886730ca618cc35483a11332))) (q (ReplayFast.packedGroup 6 0x2e3200dcd1d0106317a00ac081002306f40e182e5186d002e0398079018602fc002808100160c54048801100d20d5c20b898905f100460408005017e030c0058011062a024405c8079141e15c41ba401180221792005c07d1015001e03c80c3017e00140bc8081000e002c00a8dab124e01a423e85c510aa006c00082950065006e2608211141a33945e481bd1a9d005600e8001084a0042005c2e5000a02fc06182d50c9202040218020800f030c05c807300f202fc0028081064e001c11c800b09e219f453784d306ea01ea005c023000a01e403980c3000e08e41f980bf001601bc26f841b08921824597848b0812101402d8d968017001403c80730186001c1f982d5017202fc0bc85870b1a29041ec8a8b050e002c5ce8281082e364401d400b9bc60fcc2c683d90016104409382ca8017008c2c3807907e616345458287047203641a984ef00be113c26a8ebd005d001e19380b9018602fc040801d062a000404880e9005a0044507806906ae001c20b800a802300540e281c916f5001e06180bf00d20d5c20b8b98800b008c0bc8011000e0b4c00b8617000a009405f80c300f201cc05c801b07e600c401c806903d22e642388417062e137c1ab85e10aba101407a83da80730b4c00880810196015c2de84bd04a2080a018c2d302f2004430b8005004a006c1f98079000e161c2c68a8b050e01a42de80ca804b05e401c807f009600940c4818b168d00966eb8c588037008c00281790022185c00b82d3059a020403c8073098237dc06580570286130c63940058046004400b82d3000e0b340298005004a02fc061807900e602e403485cd0062012400d86b91c6a371c06540498046004400b80df0bc100c601183d901ea015420b85e0804b001402981790022185c1698007059a19ec083803100c203d407b80f9004a179c02840258046004400b840f082617343b580bd0092009426d809280c3043c1f6800c80ab17341ad85e71c6a0182018c023020e19ec00b8179018217b475280090c2203d41318d9d02de13042128030800b008c0088017000e0fcc2898005017e118c07a810e800b001c06f8004801738d42c3400580a60b4c0038005081e17343b58e4d018608ac08382871b9100160118179000e0b4c02980650d8a01541f98513059a004400b808b0c2e0204139834b0016141c0a1806706ae02441988225000a02c40ee81d317a5019e28981790022185c04080c3017a38fc0b78b2500d60012032c3f308860cbc726806d06ad01561f98011002e0b4c0038179083601942da805508860cbc0338e4d025601b611584e880cf008c05f809d0bb50156011800705a6004400b80650a6614c41f98513097a38cc04080570286106c166815b011605e430b863b164a264c26580550776019c11a8069020e043c1b680f50162118c10e8225000a09ac436806b12b501a605f829680cf39a4143843680cb008c20d83f30b86161c2c4859f0456264c238807080a7008c008801705a6001c06585bd09d613b41be800d00460b340658011002e38c402940619b8e052a02ec1790536009a029c15b00a1013e0e281c916e901160fd8060807f0fcc2c5403b872226b422584751d320e940a883d109d100e603280390302014a01ccb4702fa3162010c2d1059a02040108035806a06dc31e403598ce06f45c2401d803a319c5c281c918f1007600e80991aa500760e2801c80430b441668081174230fc0e18ec4803b070c5e6401598de070c5e140078022001c00a81e10c2d005600a87e4800f001c04b400b802226fa003c00b000e008400880cb076e027c16986831af207c428a846f0b8610641e782cd017e078411081070ac6372c033400b800e004470780070042002c00e808100420b4c68882cd002200d40f88e9701fa014200ec081043a0b341698011042e085401c8023002e02046d7873f0d8e01b421e84450a2a367c0a580510d9a170a005c0210102087416682d3000e00440058217042a00ec6d7801c807700440408039807200d45704039980a06e45b6400b81020b4c16680110072002c06580d5162a035c01f40398102087428c8219003a00e45f8401d8b0e1cfc3638393163e10f408d400b803a00e46d7800a80732fe40e08b6a803b2fc46d78c3c801731dc0e08b82800f020401080070016200c10e82cd044a091c00e400b80720824166800b0196056c05f810700d2019a01cc023001617bc0088017120e0f3c1508041019638c41f68a9f083202fc087867b0b5e16d46e480508017008c0088017059a0b4c02e820301e6241c01c83cf0542010406e80cb013e0ea42da81e1010a16bc2b18878800f00ec00385b50195001e04882cd001602046c98045028600ec00881ad0232023c06585bf075e10541b68a97000d01161e983d104c600840408879148d002e166803b012200840088081019616fc2da8d9303c206b41ce800b011e013c0228414809f26d45478a8504022a32022c87914a100ee01080cb05a600ec20c84db0b8500ee104801106da06b2010c035104613cc2de804500221bac01a81f30b82003401080290102015c146803b0562082406a88990052020408a81e719da18bc3368285034221ca01dc029001a02040ad804f007603541d887e4807700a408a8ced0c5e15bc45d4021938e0fa200ec0351045005e0148719001f) (q (ReplayFast.packedGroup 5 0x4e400780e501a100060408179000a001c00083f31c1a144c087867b020e05bc07a800b0e6a002400880030286004c50a80468027008c0408735038606dc00b8463005a00ac43084d51622061c5c8400380460044040800700020fcc28981071c1a05e40b7810f01ea19ec00580050e6a0024009801708c6000c0de801509aa0414430803e802f11045c74015964230840c08c2e8027008c0088081000e00041f98513020e38340bc816f021e03d433d800b000a1cd400485ff048a28546b78017008e0b9423188d5000607f40de8c2e80230204003800107e6144c0838e0d02f205bc08780f50cf6002c0028735001213cc2ff815d008e00640124009802600440208009039231546148181164d004e0e28013168a05ec5984013830e05f464840118046004c00a818118aa013c0df8011185d00560118c29039206fc00180111841004e0118b27039206fc0018b21002304f4043400b88d60f7a004c003038a2c5c0c38bac80072c3c5b7818116e900060048003000a000400c80468003000c00280008007000c004c00705d20032001c0030016001c00281790102185c01280130df6050c0048d1d030e2d32004c1790c2e006c01340038016008c00b80030bda0032001c023000a001c0018009020e005c16880411bee05e429583cf07da38fc0b7806300b1002e008800b000e020400a805d0037001c0838005186a22a41f083890b1e011401b401582f202046d58c471ba2234402e4011800e00140bc8081163a13045718011002600d400e8a9d10c20e2402380c50286362461f401382f2130461a8ae3163a00140408075163a001443085b7008a011a008c17909820fc42508b1d000e001404080c1020e36741eb80f5063e196c026829f008e004a005c00502f202040058011002a14ac63940158282071440288c31acd004600381790102185c00881b7038a00540c38acd1186331200acb6511862cea008c023002e0b440038107008237dc0bc86170cf6314c03180fb1c7e098c1f68610801705e4040861708ae004401540018102000414d81010025001e00280bf018601e4003800b0036005432482d10bde05e40178021003e2932010c081004200c40e1802c806305e4040803103062dbc0de84c3011a3082018c12116e900be0bc85ff135a34340108121005a2dd40c18b6e805b06240bf8b86804300840c4842a804330940c18c4e802b192400a80208037002c003807902f213042ff806e802b19240bc808100560054090801a802b02045268d0d135a106c01e848b036a0054086402b976e2df40db82e5005500860bc84f3028a17fc0fc8d0d003600545be8bab02f6) (ReplayFast.packedGroup 0 0x1dc01487e503c200340118001000638c44294003827e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22802 : (runProg 6 (evenMask 217) (s22802,get4 s22802 0) p22802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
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
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h48 h56 h72 h78 h86 h87 h88 h92 h93 h112 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u80 := (R u16 Z777 16)
  have u15 := (R u48 (R u16 (R u14 Z781 14) 16) 48)
  have u12 := (R u48 (R u16 (R u14 Z790 14) 16) 48)
  have u32 := (R u48 (R u16 (R u14 Z793 14) 16) 48)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u48 (R u45 (R u14 Z2333 14) 45) 48)
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s22802 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4964 u12 12) u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1310,(R Z5776 u32 32),Z1310,Z1310⟩,⟨(R u109 Z2316 109),Z7216,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3311 u112 112) u120 120)⟩,⟨⟨(R u1 Z206 1),(R (R (R Z5243 u15 15) u56 56) u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1471,Z6160,Z1471,Z1471⟩,⟨Z2575,Z7493,Z2575,Z2575⟩,Z3633⟩,⟨⟨(R u107 Z556 107),(R (R (R Z5439 u56 56) u86 86) u120 120),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u107 Z1819 107),Z6680,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2830,Z7703,Z2830,Z2830⟩,(R (R Z4056 u12 12) u15 15)⟩,⟨⟨Z997,(R Z5576 u87 87),Z997,Z997⟩,⟨(R u48 Z2060 48),Z6943,(R u48 Z2060 48),(R u48 Z2060 48)⟩,Z3090,(R (R Z4454 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4996 u12 12),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1327,(R (R Z5847 u56 56) u120 120),Z1327,Z1327⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7398,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3359⟩,⟨⟨Z300,(R (R Z5271 u15 15) u32 32),Z300,Z300⟩,⟨(R Z1541 u32 32),Z6350,(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨Z2628,Z7536,Z2628,Z2628⟩,Z3719⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R (R (R Z5484 u56 56) u86 86) u120 120),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨Z1886,Z6780,Z1886,Z1886⟩,⟨Z2962,(R Z7738 u92 92),Z2962,Z2962⟩,(R (R (R Z4238 u15 15) u56 56) u120 120)⟩,⟨⟨Z1044,(R Z5601 u93 93),Z1044,Z1044⟩,⟨(R Z2177 u46 46),Z6970,(R Z2177 u46 46),(R Z2177 u46 46)⟩,(R u109 Z3143 109),(R (R (R Z4538 u56 56) u93 93) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5051 u12 12) u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1357 u92 92),Z5996,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u113 Z2510 113),(R Z7434 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3496⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R (R Z5316 u86 86) u93 93),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1608,Z6420,Z1608,Z1608⟩,⟨(R Z2679 u120 120),(R Z7588 u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3797⟩,⟨⟨Z883,(R Z5512 u87 87),Z883,Z883⟩,⟨Z1962,(R Z6842 u92 92),Z1962,Z1962⟩,⟨Z2991,Z7782,Z2991,Z2991⟩,(R Z4338 u86 86)⟩,⟨⟨Z1105,Z5651,Z1105,Z1105⟩,⟨(R u107 Z2227 107),Z7021,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3204,(R (R Z4680 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5212 u15 15) u32 32) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1408 u92 92),Z6072,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2527 49),Z7457,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3574⟩,⟨⟨Z499,(R (R Z5412 u56 56) u120 120),Z499,Z499⟩,⟨Z1731,(R Z6560 u92 92),Z1731,Z1731⟩,⟨Z2734,Z7611,Z2734,Z2734⟩,Z3860⟩,⟨⟨Z957,(R (R Z5536 u87 87) u93 93),Z957,Z957⟩,⟨Z2006,Z6872,Z2006,Z2006⟩,⟨(R u107 Z3037 107),Z7838,(R u107 Z3037 107),(R u107 Z3037 107)⟩,(R Z4386 u87 87)⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),(R (R Z5714 u32 32) u93 93),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u43 Z2245 43),Z7137,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3252,(R (R (R Z4926 u12 12) u15 15) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z4975 u12 12) u56 56) u87 87) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1315,(R (R (R Z5785 u32 32) u56 56) u120 120),Z1315,Z1315⟩,⟨(R u109 Z2322 109),Z7239,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3317⟩,⟨⟨(R u65 Z227 65),(R (R Z5247 u15 15) u93 93),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1489,Z6298,Z1489,Z1489⟩,⟨(R u49 Z2590 49),Z7517,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3652⟩,⟨⟨(R Z613 u80 80),(R Z5446 u86 86),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1837,Z6700,Z1837,Z1837⟩,⟨(R (R Z2838 u87 87) u120 120),Z7711,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩,(R (R Z4084 u12 12) u32 32)⟩,⟨⟨Z1004,(R Z5584 u87 87),Z1004,Z1004⟩,⟨(R u72 Z2088 72),Z6950,(R u72 Z2088 72),(R u72 Z2088 72)⟩,(R Z3101 u92 92),Z4466⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5001 u12 12),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1339,(R (R Z5858 u56 56) u120 120),Z1339,Z1339⟩,⟨(R u49 Z2490 49),Z7407,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3412⟩,⟨⟨(R u72 Z330 72),(R (R Z5276 u15 15) u32 32),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R (R Z1568 u78 78) u93 93),Z6372,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R Z2651 u56 56),Z7552,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3735⟩,⟨⟨(R Z773 u80 80),(R Z5492 u86 86),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1890,Z6792,Z1890,Z1890⟩,⟨Z2971,(R Z7746 u92 92),Z2971,Z2971⟩,(R Z4258 u87 87)⟩,⟨⟨Z1067,(R Z5606 u93 93),Z1067,Z1067⟩,⟨Z2200,(R Z6992 u92 92),Z2200,Z2200⟩,Z3169,(R Z4546 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5194 u15 15) u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1362,Z6016,Z1362,Z1362⟩,⟨(R u113 Z2514 113),Z7440,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3503⟩,⟨⟨(R u1 Z420 1),(R Z5334 u87 87),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1623 u87 87),Z6432,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2687 49),(R Z7594 u92 92),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3811⟩,⟨⟨Z906,(R (R (R Z5517 u56 56) u87 87) u120 120),Z906,Z906⟩,⟨Z1981,Z6849,Z1981,Z1981⟩,⟨Z2995,Z7787,Z2995,Z2995⟩,(R Z4358 u86 86)⟩,⟨⟨Z1115,(R (R (R Z5668 u32 32) u56 56) u120 120),Z1115,Z1115⟩,⟨(R u107 Z2232 107),Z7030,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3208,(R (R Z4712 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z5221 u15 15) u86 86),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1412,Z6092,Z1412,Z1412⟩,⟨(R u49 Z2531 49),Z7464,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3585⟩,⟨⟨(R Z506 u78 78),Z5416,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1756,Z6580,Z1756,Z1756⟩,⟨Z2759,(R Z7688 u92 92),Z2759,Z2759⟩,Z3873⟩,⟨⟨Z970,(R (R (R (R Z5547 u32 32) u56 56) u87 87) u120 120),Z970,Z970⟩,⟨(R Z2021 u47 47),Z6892,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u107 Z3045 107),Z7847,(R u107 Z3045 107),(R u107 Z3045 107)⟩,(R (R (R Z4406 u56 56) u87 87) u120 120)⟩,⟨⟨Z1275,(R (R (R Z5734 u56 56) u93 93) u120 120),Z1275,Z1275⟩,⟨(R u107 Z2270 107),Z7141,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3261,(R (R Z4935 u12 12) u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4980 u12 12) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1319,(R (R Z5803 u56 56) u120 120),Z1319,Z1319⟩,⟨(R u109 Z2326 109),(R Z7255 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3322⟩,⟨⟨(R u65 Z239 65),(R Z5255 u15 15),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u14 Z1525 14),(R Z6312 u92 92),(R u14 Z1525 14),(R u14 Z1525 14)⟩,⟨(R u113 Z2604 113),(R Z7527 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3684⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z5452 u86 86),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1856,Z6718,Z1856,Z1856⟩,⟨(R u113 Z2928 113),Z7728,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R (R Z4200 u15 15) u87 87)⟩,⟨⟨(R u88 Z1021 88),(R Z5588 u32 32),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6961 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3105,Z4490⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5010 u12 12) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1343,(R (R Z5871 u56 56) u120 120),Z1343,Z1343⟩,⟨(R u49 Z2496 49),Z7414,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3452⟩,⟨⟨(R Z352 u87 87),(R Z5289 u15 15),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1572,Z6396,Z1572,Z1572⟩,⟨Z2662,Z7579,Z2662,Z2662⟩,Z3758⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5504 u56 56) u86 86) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1925 109),Z6802,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2983,(R Z7768 u92 92),Z2983,Z2983⟩,(R (R Z4314 u86 86) u87 87)⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R Z5614 u32 32),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2204,Z7001,Z2204,Z2204⟩,(R Z3181 u46 46),(R Z4582 u32 32)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5198 u15 15) u32 32),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1381,Z6036,Z1381,Z1381⟩,⟨(R u113 Z2518 113),(R Z7445 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3519⟩,⟨⟨(R u65 Z449 65),(R (R Z5359 u56 56) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u88 Z1660 88),Z6440,(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R u113 Z2712 113),Z7598,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3825⟩,⟨⟨Z929,(R (R Z5522 u32 32) u87 87),Z929,Z929⟩,⟨Z1990,Z6853,Z1990,Z1990⟩,⟨(R u43 Z3005 43),Z7791,(R u43 Z3005 43),(R u43 Z3005 43)⟩,(R Z4370 u87 87)⟩,⟨⟨Z1162,(R (R Z5676 u56 56) u120 120),Z1162,Z1162⟩,⟨(R u107 Z2236 107),Z7068,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3232 u47 47),(R (R Z4720 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R (R Z5225 u15 15) u32 32) u87 87),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1428,Z6118,Z1428,Z1428⟩,⟨(R u113 Z2551 113),Z7479,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3593⟩,⟨⟨(R Z511 u78 78),(R (R Z5423 u86 86) u87 87),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1774,Z6588,Z1774,Z1774⟩,⟨(R (R Z2783 u86 86) u120 120),(R Z7692 u92 92),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩,Z3878⟩,⟨⟨(R Z984 u87 87),(R Z5556 u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z2043,Z6933,Z2043,Z2043⟩,Z3063,(R Z4418 u87 87)⟩,⟨⟨(R Z1301 u93 93),(R (R (R Z5749 u56 56) u93 93) u120 120),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u107 Z2277 107),Z7189,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3265,(R Z4946 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4988 u12 12),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1323,(R (R Z5832 u56 56) u120 120),Z1323,Z1323⟩,⟨(R u109 Z2361 109),Z7263,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3351⟩,⟨⟨(R Z270 u8 8),(R (R (R (R Z5264 u15 15) u56 56) u93 93) u120 120),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u14 Z1529 14),Z6332,(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨(R u113 Z2614 113),Z7532,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3712⟩,⟨⟨(R u109 Z659 109),(R (R Z5462 u86 86) u93 93),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1876,Z6730,Z1876,Z1876⟩,⟨Z2946,(R Z7734 u92 92),Z2946,Z2946⟩,(R (R Z4214 u15 15) u32 32)⟩,⟨⟨(R u88 Z1028 88),Z5596,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2155,Z6965,Z2155,Z2155⟩,(R u45 Z3121 45),Z4502⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5025 u12 12) u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1353,Z5978,Z1353,Z1353⟩,⟨(R u113 Z2506 113),Z7419,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3489⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R (R (R Z5308 u15 15) u56 56) u120 120),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1590,(R Z6412 u92 92),Z1590,Z1590⟩,⟨Z2674,Z7584,Z2674,Z2674⟩,Z3763⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5508 u86 86),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1950,Z6812,Z1950,Z1950⟩,⟨Z2987,Z7776,Z2987,Z2987⟩,(R Z4324 u86 86)⟩,⟨⟨Z1101,(R (R Z5639 u56 56) u120 120),Z1101,Z1101⟩,⟨(R u43 Z2222 43),Z7005,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3197,(R (R Z4608 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5208 u15 15) u86 86) u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1400,(R Z6064 u92 92),Z1400,Z1400⟩,⟨(R u49 Z2523 49),(R Z7452 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3555⟩,⟨⟨(R Z483 u12 12),Z5387,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6536 u92 92),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2720 113),Z7602,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3847⟩,⟨⟨Z933,(R Z5529 u87 87),Z933,Z933⟩,⟨Z1994,Z6867,Z1994,Z1994⟩,⟨(R u107 Z3028 107),Z7816,(R u107 Z3028 107),(R u107 Z3028 107)⟩,(R (R Z4378 u87 87) u93 93)⟩,⟨⟨Z1166,(R (R Z5702 u56 56) u120 120),Z1166,Z1166⟩,⟨(R u107 Z2240 107),Z7098,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3239,(R (R (R Z4922 u12 12) u15 15) u86 86)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R Z5234 u15 15) u87 87),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1437 u12 12),Z6136,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u113 Z2555 113),Z7485,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3608⟩,⟨⟨(R u107 Z547 107),(R (R Z5432 u86 86) u93 93),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1781,Z6600,Z1781,Z1781⟩,⟨Z2807,Z7697,Z2807,Z2807⟩,Z3882⟩,⟨⟨Z989,(R (R (R Z5568 u56 56) u87 87) u120 120),Z989,Z989⟩,⟨Z2048,Z6938,Z2048,Z2048⟩,Z3070,(R Z4428 u93 93)⟩,⟨⟨(R Z1306 u93 93),(R (R (R Z5764 u32 32) u56 56) u120 120),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u47 47),Z7198,(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (R u45 Z2312 45) u46 46) u47 47)⟩,Z3291,(R (R Z4954 u12 12) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4966 u12 12) u87 87),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1311,(R Z5777 u32 32),Z1311,Z1311⟩,⟨(R u109 Z2317 109),Z7218,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3314 u112 112) u120 120)⟩,⟨⟨(R u65 Z221 65),(R Z5244 u15 15),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1477,Z6168,Z1477,Z1477⟩,⟨(R u49 Z2576 49),Z7498,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3635⟩,⟨⟨(R u107 Z557 107),(R Z5440 u86 86),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u107 Z1827 107),Z6688,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R (R Z2835 u87 87) u120 120),Z7704,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩,(R (R Z4064 u12 12) u86 86)⟩,⟨⟨Z998,(R (R (R Z5581 u56 56) u87 87) u120 120),Z998,Z998⟩,⟨Z2076,Z6944,Z2076,Z2076⟩,Z3092,(R (R Z4456 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4998 u12 12) u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1330,(R (R Z5848 u56 56) u120 120),Z1330,Z1330⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7401 u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3375⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R (R (R (R Z5273 u15 15) u32 32) u56 56) u120 120),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1558,Z6352,Z1558,Z1558⟩,⟨Z2648,Z7537,Z2648,Z2648⟩,Z3721⟩,⟨⟨(R u14 Z688 14),(R Z5485 u86 86),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1887,Z6784,Z1887,Z1887⟩,⟨Z2965,(R Z7739 u92 92),Z2965,Z2965⟩,(R (R (R Z4240 u15 15) u56 56) u120 120)⟩,⟨⟨Z1063,(R Z5602 u93 93),Z1063,Z1063⟩,⟨(R Z2178 u46 46),Z6983,(R Z2178 u46 46),(R Z2178 u46 46)⟩,(R u109 Z3145 109),(R (R (R Z4540 u56 56) u93 93) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5052 u12 12) u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1359 u92 92),Z6006,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u113 Z2511 113),Z7435,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3498⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R Z5319 u86 86),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1617,Z6422,Z1617,Z1617⟩,⟨(R Z2680 u120 120),(R Z7589 u92 92),(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3799⟩,⟨⟨Z894,(R Z5513 u87 87),Z894,Z894⟩,⟨(R Z1965 u46 46),(R Z6843 u92 92),(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨Z2992,Z7783,Z2992,Z2992⟩,(R Z4346 u86 86)⟩,⟨⟨Z1112,(R (R Z5653 u32 32) u93 93),Z1112,Z1112⟩,⟨(R u107 Z2228 107),Z7023,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3205,Z4690⟩⟩,⟨⟨⟨Z139,(R (R (R (R Z5218 u15 15) u56 56) u86 86) u120 120),Z139,Z139⟩,⟨(R Z1409 u92 92),Z6080,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2528 49),Z7458,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3575⟩,⟨⟨Z500,(R (R Z5413 u56 56) u120 120),Z500,Z500⟩,⟨Z1742,(R Z6568 u92 92),Z1742,Z1742⟩,⟨Z2754,Z7622,Z2754,Z2754⟩,Z3861⟩,⟨⟨Z958,(R (R (R (R Z5538 u56 56) u87 87) u93 93) u120 120),Z958,Z958⟩,⟨(R Z2017 u47 47),Z6873,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u107 Z3041 107),Z7839,(R u107 Z3041 107),(R u107 Z3041 107)⟩,(R Z4388 u87 87)⟩,⟨⟨(R (R u88 (R (R Z1249 u86 86) u87 87) 88) u120 120),(R (R Z5715 u32 32) u93 93),(R (R u88 (R (R Z1249 u86 86) u87 87) 88) u120 120),(R (R u88 (R (R Z1249 u86 86) u87 87) 88) u120 120)⟩,⟨(R u48 (R u43 Z2247 43) 48),Z7138,(R u48 (R u43 Z2247 43) 48),(R u48 (R u43 Z2247 43) 48)⟩,Z3255,(R (R (R Z4927 u12 12) u15 15) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4976 u12 12) u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1316,(R Z5786 u32 32),Z1316,Z1316⟩,⟨(R u109 Z2323 109),Z7246,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3318⟩,⟨⟨(R u65 Z231 65),(R (R Z5248 u15 15) u32 32),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1490,Z6300,Z1490,Z1490⟩,⟨(R u49 Z2591 49),(R Z7522 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3656⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z5448 u86 86),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1849,Z6708,Z1849,Z1849⟩,⟨(R Z2839 u87 87),Z7723,(R Z2839 u87 87),(R Z2839 u87 87)⟩,(R (R (R Z4106 u12 12) u56 56) u120 120)⟩,⟨⟨Z1005,(R Z5585 u87 87),Z1005,Z1005⟩,⟨(R (R Z2096 u112 112) u120 120),Z6953,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,(R Z3102 u92 92),(R Z4470 u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5002 u12 12) u32 32) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1340,(R (R Z5859 u56 56) u120 120),Z1340,Z1340⟩,⟨(R u49 Z2491 49),Z7410,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3413⟩,⟨⟨(R u72 Z331 72),(R (R (R Z5281 u15 15) u56 56) u120 120),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),Z6384,(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨Z2652,Z7556,Z2652,Z2652⟩,Z3737⟩,⟨⟨(R Z774 u80 80),(R (R (R Z5495 u56 56) u86 86) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u45 Z1892 45),Z6797,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2972,(R Z7747 u92 92),Z2972,Z2972⟩,(R Z4270 u93 93)⟩,⟨⟨Z1068,(R Z5607 u93 93),Z1068,Z1068⟩,⟨Z2201,(R Z6996 u92 92),Z2201,Z2201⟩,Z3171,(R (R (R Z4574 u32 32) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5195 u15 15),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1363,Z6020,Z1363,Z1363⟩,⟨(R u113 Z2515 113),Z7442,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3505⟩,⟨⟨(R u1 Z423 1),(R (R (R Z5336 u56 56) u87 87) u120 120),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1624 u87 87) u93 93),Z6434,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u49 Z2688 49),(R Z7595 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3813⟩,⟨⟨Z907,(R Z5518 u87 87),Z907,Z907⟩,⟨Z1982,Z6850,Z1982,Z1982⟩,⟨Z2996,Z7788,Z2996,Z2996⟩,(R Z4360 u86 86)⟩,⟨⟨Z1159,(R Z5669 u32 32),Z1159,Z1159⟩,⟨(R u107 Z2233 107),Z7031,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3209,(R (R Z4714 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5222 u15 15) u87 87),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1415,Z6100,Z1415,Z1415⟩,⟨(R u49 Z2532 49),Z7467,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3586⟩,⟨⟨(R Z507 u78 78),Z5417,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1768,Z6582,Z1768,Z1768⟩,⟨Z2768,(R Z7689 u92 92),Z2768,Z2768⟩,Z3874⟩,⟨⟨Z971,(R (R Z5549 u32 32) u87 87),Z971,Z971⟩,⟨Z2032,Z6902,Z2032,Z2032⟩,⟨Z3047,Z7851,Z3047,Z3047⟩,(R (R (R Z4408 u56 56) u87 87) u120 120)⟩,⟨⟨Z1276,(R (R (R Z5739 u56 56) u93 93) u120 120),Z1276,Z1276⟩,⟨(R u107 Z2271 107),Z7142,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3262,(R (R Z4936 u12 12) u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4981 u12 12) u32 32),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1320,(R (R Z5811 u56 56) u120 120),Z1320,Z1320⟩,⟨(R u109 Z2327 109),(R Z7256 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3324⟩,⟨⟨Z244,(R Z5256 u15 15),Z244,Z244⟩,⟨Z1526,Z6314,Z1526,Z1526⟩,⟨(R u113 Z2605 113),(R Z7529 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3707⟩,⟨⟨Z618,(R (R (R Z5454 u32 32) u86 86) u93 93),Z618,Z618⟩,⟨Z1858,Z6722,Z1858,Z1858⟩,⟨(R u113 Z2934 113),Z7729,(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4202 u15 15)⟩,⟨⟨(R u88 Z1022 88),Z5590,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6962,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u45 Z3108 45),Z4492⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z5017 u12 12) u32 32) u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1350,Z5956,Z1350,Z1350⟩,⟨(R u49 Z2499 49),Z7415,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3456⟩,⟨⟨(R u72 Z380 72),(R (R (R Z5294 u15 15) u56 56) u120 120),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1583,Z6400,Z1583,Z1583⟩,⟨Z2663,Z7580,Z2663,Z2663⟩,Z3759⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5505 u56 56) u86 86) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1930 109),Z6805,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2984,Z7772,Z2984,Z2984⟩,(R Z4318 u86 86)⟩,⟨⟨(R (R Z1093 u86 86) u93 93),(R Z5615 u32 32),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2205,Z7002,Z2205,Z2205⟩,(R Z3182 u46 46),(R Z4584 u32 32)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5204 u15 15) u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1382,Z6044,Z1382,Z1382⟩,⟨(R u113 Z2519 113),(R Z7448 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3521⟩,⟨⟨Z455,(R (R (R Z5369 u56 56) u93 93) u120 120),Z455,Z455⟩,⟨(R u88 Z1666 88),Z6442,(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨(R u113 Z2713 113),Z7599,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3830⟩,⟨⟨(R Z930 u86 86),(R Z5524 u87 87),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1991,Z6855,Z1991,Z1991⟩,⟨(R u43 Z3009 43),Z7793,(R u43 Z3009 43),(R u43 Z3009 43)⟩,(R Z4372 u87 87)⟩,⟨⟨Z1163,(R (R Z5689 u56 56) u120 120),Z1163,Z1163⟩,⟨(R u107 Z2237 107),Z7069,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3234 u47 47),Z4730⟩⟩,⟨⟨⟨(R u72 Z178 72),(R (R (R (R Z5231 u15 15) u56 56) u87 87) u120 120),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R (R Z1434 u12 12) u32 32),Z6120,(R (R Z1434 u12 12) u32 32),(R (R Z1434 u12 12) u32 32)⟩,⟨(R u113 Z2552 113),Z7482,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3595⟩,⟨⟨Z512,(R (R (R (R Z5427 u56 56) u86 86) u87 87) u120 120),Z512,Z512⟩,⟨Z1778,Z6592,Z1778,Z1778⟩,⟨(R (R Z2784 u86 86) u120 120),(R Z7693 u92 92),(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩,Z3879⟩,⟨⟨(R Z985 u87 87),(R Z5558 u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2044,Z6935,Z2044,Z2044⟩,Z3065,(R Z4420 u87 87)⟩,⟨⟨(R Z1302 u93 93),(R Z5755 u32 32),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u107 Z2278 107),Z7191,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u48 Z3267 48),(R (R (R Z4948 u12 12) u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4989 u12 12),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1324,(R (R Z5833 u56 56) u120 120),Z1324,Z1324⟩,⟨(R u109 Z2363 109),Z7264,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3352⟩,⟨⟨(R u72 Z277 72),(R (R Z5265 u15 15) u93 93),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u14 Z1536 14),Z6336,(R u14 Z1536 14),(R u14 Z1536 14)⟩,⟨(R u113 Z2616 113),Z7533,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3713⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (R (R Z5469 u32 32) u56 56) u86 86) u120 120),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1879,Z6739,Z1879,Z1879⟩,⟨Z2952,(R Z7735 u92 92),Z2952,Z2952⟩,(R (R Z4216 u15 15) u32 32)⟩,⟨⟨Z1031,(R (R Z5598 u32 32) u93 93),Z1031,Z1031⟩,⟨Z2169,Z6966,Z2169,Z2169⟩,(R u109 Z3134 109),Z4504⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5032 u12 12) u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1354 u92 92),Z5980,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u113 Z2507 113),Z7420,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3491⟩,⟨⟨(R u72 Z386 72),(R (R (R Z5309 u15 15) u56 56) u120 120),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R (R Z1593 u15 15) u32 32),Z6414,(R (R Z1593 u15 15) u32 32),(R (R Z1593 u15 15) u32 32)⟩,⟨(R Z2675 u120 120),Z7585,(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3765⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5509 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1955,Z6813,Z1955,Z1955⟩,⟨Z2988,Z7778,Z2988,Z2988⟩,(R (R Z4326 u86 86) u93 93)⟩,⟨⟨Z1102,(R (R Z5647 u56 56) u120 120),Z1102,Z1102⟩,⟨(R u43 Z2224 43),Z7006,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3199,Z4616⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5209 u15 15) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1401,Z6066,Z1401,Z1401⟩,⟨(R u49 Z2524 49),Z7453,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3557⟩,⟨⟨Z488,(R (R Z5393 u56 56) u120 120),Z488,Z488⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6540 u92 92),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2725 113),Z7603,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3854⟩,⟨⟨(R Z934 u86 86),(R Z5531 u87 87),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1995,Z6869,Z1995,Z1995⟩,⟨(R u107 Z3031 107),Z7819,(R u107 Z3031 107),(R u107 Z3031 107)⟩,(R (R Z4380 u87 87) u93 93)⟩,⟨⟨Z1167,(R (R Z5703 u56 56) u120 120),Z1167,Z1167⟩,⟨(R u107 Z2241 107),(R Z7118 u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3241,(R (R (R Z4923 u12 12) u15 15) u87 87)⟩⟩,⟨⟨⟨Z194,(R Z5235 u15 15),Z194,Z194⟩,⟨(R (R Z1439 u12 12) u32 32),Z6140,(R (R Z1439 u12 12) u32 32),(R (R Z1439 u12 12) u32 32)⟩,⟨(R u113 Z2556 113),Z7488,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3613⟩,⟨⟨(R u107 Z548 107),(R (R Z5433 u32 32) u86 86),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1782,Z6616,Z1782,Z1782⟩,⟨(R Z2809 u56 56),Z7699,(R Z2809 u56 56),(R Z2809 u56 56)⟩,Z3883⟩,⟨⟨Z991,(R (R (R Z5573 u56 56) u87 87) u120 120),Z991,Z991⟩,⟨Z2049,Z6940,Z2049,Z2049⟩,Z3073,(R Z4430 u32 32)⟩,⟨⟨Z1307,(R Z5765 u32 32),Z1307,Z1307⟩,⟨(R u109 Z2313 109),Z7200,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3294,(R (R (R Z4955 u12 12) u86 86) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4967 u12 12) u87 87),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1312,(R (R (R Z5783 u32 32) u56 56) u120 120),Z1312,Z1312⟩,⟨(R u109 Z2319 109),Z7225,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R Z3315 u112 112) u120 120)⟩,⟨⟨(R u65 Z225 65),(R Z5245 u15 15),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1487,Z6174,Z1487,Z1487⟩,⟨(R u49 Z2579 49),(R Z7512 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3639⟩,⟨⟨(R u107 Z558 107),(R Z5441 u86 86),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u107 Z1828 107),Z6692,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R (R Z2836 u87 87) u120 120),Z7706,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩,(R (R Z4068 u12 12) u87 87)⟩,⟨⟨Z999,(R (R (R Z5582 u56 56) u87 87) u120 120),Z999,Z999⟩,⟨(R u72 Z2079 72),Z6945,(R u72 Z2079 72),(R u72 Z2079 72)⟩,Z3099,Z4458⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4999 u12 12),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1333,(R (R Z5849 u56 56) u120 120),Z1333,Z1333⟩,⟨(R u48 (R u16 Z2455 16) 48),Z7402,(R u48 (R u16 Z2455 16) 48),(R u48 (R u16 Z2455 16) 48)⟩,Z3382⟩,⟨⟨(R Z323 u8 8),(R (R Z5274 u15 15) u32 32),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),Z6366,(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨(R Z2649 u56 56),Z7538,(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3722⟩,⟨⟨(R (R u14 Z696 14) u46 46),(R (R (R Z5490 u56 56) u86 86) u120 120),(R (R u14 Z696 14) u46 46),(R (R u14 Z696 14) u46 46)⟩,⟨Z1888,Z6787,Z1888,Z1888⟩,⟨Z2968,(R Z7740 u92 92),Z2968,Z2968⟩,(R Z4246 u15 15)⟩,⟨⟨Z1064,(R (R (R Z5604 u56 56) u93 93) u120 120),Z1064,Z1064⟩,⟨Z2197,Z6984,Z2197,Z2197⟩,(R Z3153 u93 93),(R Z4542 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5053 u12 12) u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1360,Z6008,Z1360,Z1360⟩,⟨(R u113 Z2512 113),Z7436,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3500⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R (R (R Z5323 u56 56) u86 86) u120 120),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R (R Z1620 u87 87) u93 93),Z6426,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨Z2681,(R Z7592 u92 92),Z2681,Z2681⟩,Z3800⟩,⟨⟨Z904,(R Z5514 u87 87),Z904,Z904⟩,⟨Z1972,(R Z6844 u92 92),Z1972,Z1972⟩,⟨Z2993,Z7784,Z2993,Z2993⟩,(R (R (R Z4354 u56 56) u86 86) u120 120)⟩,⟨⟨Z1113,(R (R (R Z5659 u56 56) u93 93) u120 120),Z1113,Z1113⟩,⟨(R u107 Z2229 107),Z7026,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3206,Z4692⟩⟩,⟨⟨⟨Z141,(R (R Z5219 u15 15) u86 86),Z141,Z141⟩,⟨(R Z1410 u92 92),Z6084,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u49 Z2529 49),Z7459,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3581⟩,⟨⟨Z501,(R (R Z5414 u56 56) u120 120),Z501,Z501⟩,⟨Z1754,Z6572,Z1754,Z1754⟩,⟨(R Z2755 u56 56),Z7626,(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z3866⟩,⟨⟨Z959,(R (R Z5539 u87 87) u93 93),Z959,Z959⟩,⟨(R Z2018 u47 47),Z6874,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u107 Z3042 107),Z7841,(R u107 Z3042 107),(R u107 Z3042 107)⟩,(R Z4398 u87 87)⟩,⟨⟨Z1254,(R (R Z5716 u32 32) u93 93),Z1254,Z1254⟩,⟨(R u48 (R u43 Z2248 43) 48),Z7139,(R u48 (R u43 Z2248 43) 48),(R u48 (R u43 Z2248 43) 48)⟩,Z3258,(R (R (R (R Z4933 u12 12) u15 15) u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4977 u12 12) u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1317,(R (R Z5792 u56 56) u120 120),Z1317,Z1317⟩,⟨(R u109 Z2324 109),Z7247,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3319⟩,⟨⟨(R u65 Z232 65),(R Z5252 u15 15),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1519,Z6306,Z1519,Z1519⟩,⟨(R u113 Z2602 113),(R Z7523 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3675⟩,⟨⟨(R Z615 u92 92),(R (R (R Z5450 u56 56) u86 86) u120 120),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1850,Z6712,Z1850,Z1850⟩,⟨Z2893,Z7725,Z2893,Z2893⟩,(R (R (R Z4108 u12 12) u56 56) u120 120)⟩,⟨⟨Z1009,(R Z5586 u87 87),Z1009,Z1009⟩,⟨Z2102,Z6954,Z2102,Z2102⟩,(R Z3103 u92 92),(R Z4474 u32 32)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z5008 u12 12) u56 56) u93 93) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1341,(R (R Z5869 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u49 Z2493 49),Z7412,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3418⟩,⟨⟨(R u72 Z333 72),(R Z5282 u15 15),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),Z6388,(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨(R Z2653 u56 56),Z7560,(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3739⟩,⟨⟨(R Z775 u80 80),(R Z5497 u86 86),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u109 Z1918 109),Z6800,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2973,(R Z7759 u92 92),Z2973,Z2973⟩,(R Z4274 u32 32)⟩,⟨⟨(R (R (R Z1089 u86 86) u87 87) u93 93),(R Z5611 u32 32),(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨Z2202,(R Z6997 u92 92),Z2202,Z2202⟩,Z3173,(R (R (R Z4576 u32 32) u56 56) u120 120)⟩⟩,⟨⟨⟨Z87,(R Z5196 u15 15),Z87,Z87⟩,⟨Z1365,Z6028,Z1365,Z1365⟩,⟨(R u113 Z2516 113),Z7443,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3506⟩,⟨⟨(R u65 Z437 65),(R Z5342 u32 32),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u88 Z1653 88),Z6436,(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u49 Z2694 49),(R Z7596 u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3817⟩,⟨⟨Z908,(R Z5520 u87 87),Z908,Z908⟩,⟨Z1985,Z6851,Z1985,Z1985⟩,⟨Z2997,Z7789,Z2997,Z2997⟩,(R Z4362 u86 86)⟩,⟨⟨Z1160,(R Z5670 u32 32),Z1160,Z1160⟩,⟨(R u107 Z2234 107),Z7033,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3210,(R (R Z4716 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R (R Z5223 u15 15) u87 87),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1417,Z6112,Z1417,Z1417⟩,⟨(R u113 Z2549 113),Z7474,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3589⟩,⟨⟨(R Z508 u78 78),(R (R Z5418 u86 86) u87 87),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1770,Z6584,Z1770,Z1770⟩,⟨Z2777,(R Z7690 u92 92),Z2777,Z2777⟩,Z3875⟩,⟨⟨Z982,(R Z5553 u87 87),Z982,Z982⟩,⟨Z2038,Z6915,Z2038,Z2038⟩,Z3052,(R Z4410 u87 87)⟩,⟨⟨Z1278,(R (R (R Z5747 u56 56) u93 93) u120 120),Z1278,Z1278⟩,⟨(R u107 Z2272 107),Z7144,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3263,(R (R Z4938 u12 12) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4982 u12 12),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1321,(R (R Z5819 u56 56) u120 120),Z1321,Z1321⟩,⟨(R u109 Z2328 109),Z7257,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3326⟩,⟨⟨Z247,(R Z5257 u15 15),Z247,Z247⟩,⟨(R u14 Z1527 14),Z6316,(R u14 Z1527 14),(R u14 Z1527 14)⟩,⟨(R u113 Z2612 113),(R Z7530 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3708⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R (R (R (R Z5460 u56 56) u86 86) u93 93) u120 120),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1862,Z6725,Z1862,Z1862⟩,⟨(R u113 Z2937 113),Z7732,(R u113 Z2937 113),(R u113 Z2937 113)⟩,(R Z4206 u15 15)⟩,⟨⟨Z1025,(R (R Z5594 u56 56) u120 120),Z1025,Z1025⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6963,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u45 Z3113 45),(R (R Z4498 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5018 u12 12) u32 32),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1351,Z5960,Z1351,Z1351⟩,⟨(R u49 Z2502 49),Z7417,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3458⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R (R (R Z5299 u15 15) u56 56) u120 120),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1585,Z6406,Z1585,Z1585⟩,⟨Z2668,Z7582,Z2668,Z2668⟩,Z3760⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5506 u86 86),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 Z1931 109),(R Z6808 u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2985,Z7774,Z2985,Z2985⟩,(R Z4320 u86 86)⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R (R Z5621 u56 56) u120 120),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2206,Z7003,Z2206,Z2206⟩,Z3191,(R Z4586 u32 32)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5206 u15 15),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1383,Z6050,Z1383,Z1383⟩,⟨(R u113 Z2521 113),(R Z7449 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3540⟩,⟨⟨Z459,(R Z5370 u93 93),Z459,Z459⟩,⟨(R (R Z1674 u80 80) u92 92),Z6446,(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u113 Z2714 113),Z7600,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3842⟩,⟨⟨(R Z931 u86 86),(R Z5526 u87 87),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1992,Z6857,Z1992,Z1992⟩,⟨(R u43 Z3016 43),Z7795,(R u43 Z3016 43),(R u43 Z3016 43)⟩,(R Z4374 u87 87)⟩,⟨⟨Z1164,(R (R Z5694 u56 56) u120 120),Z1164,Z1164⟩,⟨(R u107 Z2238 107),Z7073,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3235 u47 47),Z4732⟩⟩,⟨⟨⟨Z181,(R (R Z5232 u15 15) u87 87),Z181,Z181⟩,⟨(R Z1435 u32 32),(R Z6132 u92 92),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u113 Z2553 113),Z7483,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3596⟩,⟨⟨(R u107 Z542 107),(R (R Z5428 u86 86) u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1779,Z6596,Z1779,Z1779⟩,⟨(R (R Z2786 u86 86) u120 120),(R Z7695 u92 92),(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩,Z3880⟩,⟨⟨Z986,(R (R (R Z5562 u56 56) u87 87) u120 120),Z986,Z986⟩,⟨Z2046,(R Z6936 u92 92),Z2046,Z2046⟩,Z3067,Z4422⟩,⟨⟨Z1304,(R (R (R Z5757 u32 32) u56 56) u120 120),Z1304,Z1304⟩,⟨(R u45 Z2309 45),(R Z7192 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u48 Z3270 48),(R (R (R Z4952 u12 12) u86 86) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4991 u12 12) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1325,(R (R Z5834 u56 56) u120 120),Z1325,Z1325⟩,⟨(R (R Z2381 u78 78) u112 112),Z7279,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3355⟩,⟨⟨(R u72 Z286 72),(R (R Z5266 u15 15) u93 93),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u14 Z1538 14),Z6340,(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨(R u113 Z2617 113),Z7534,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3715⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R (R (R Z5477 u56 56) u86 86) u120 120),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1882,Z6742,Z1882,Z1882⟩,⟨Z2958,(R Z7736 u92 92),Z2958,Z2958⟩,(R Z4220 u15 15)⟩,⟨⟨(R u88 Z1034 88),(R Z5599 u93 93),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2175,Z6967,Z2175,Z2175⟩,(R u109 Z3137 109),Z4506⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5038 u12 12) u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1355 u92 92),(R Z5992 u92 92),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u113 Z2508 113),Z7421,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3493⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R Z5312 u15 15),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1604,Z6416,Z1604,Z1604⟩,⟨(R Z2676 u120 120),Z7586,(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3793⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5510 u87 87) u93 93),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1956,Z6833,Z1956,Z1956⟩,⟨Z2989,Z7779,Z2989,Z2989⟩,(R (R Z4328 u86 86) u93 93)⟩,⟨⟨Z1103,(R (R Z5648 u56 56) u120 120),Z1103,Z1103⟩,⟨(R (R u43 Z2225 43) u47 47),Z7008,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,Z3202,(R (R Z4636 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5210 u15 15) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1403,Z6068,Z1403,Z1403⟩,⟨(R u49 Z2525 49),Z7455,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3566⟩,⟨⟨Z489,(R (R Z5399 u56 56) u120 120),Z489,Z489⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6552 u92 92),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2726 113),Z7604,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3858⟩,⟨⟨Z936,(R (R Z5533 u87 87) u93 93),Z936,Z936⟩,⟨Z1996,Z6870,Z1996,Z1996⟩,⟨(R u107 Z3033 107),Z7822,(R u107 Z3033 107),(R u107 Z3033 107)⟩,(R (R Z4382 u32 32) u87 87)⟩,⟨⟨Z1168,(R (R Z5704 u56 56) u120 120),Z1168,Z1168⟩,⟨(R u48 (R u43 Z2243 43) 48),Z7119,(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩,Z3246,(R (R Z4924 u12 12) u15 15)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5236 u15 15) u93 93),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1467,Z6148,Z1467,Z1467⟩,⟨(R u113 Z2557 113),(R Z7491 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3620⟩,⟨⟨(R u107 Z551 107),(R Z5435 u86 86),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u43 Z1789 43),Z6620,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2810 u56 56),Z7701,(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z3884⟩,⟨⟨Z992,(R Z5574 u87 87),Z992,Z992⟩,⟨(R u48 Z2051 48),Z6941,(R u48 Z2051 48),(R u48 Z2051 48)⟩,Z3075,(R Z4432 u32 32)⟩,⟨⟨Z1308,(R (R (R Z5770 u32 32) u56 56) u120 120),Z1308,Z1308⟩,⟨(R u109 Z2314 109),Z7201,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3297,(R (R (R Z4956 u12 12) u32 32) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4969 u12 12) u32 32) u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1314,(R (R (R Z5784 u32 32) u56 56) u120 120),Z1314,Z1314⟩,⟨(R u109 Z2320 109),(R Z7238 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R (R Z3316 u112 112) u120 120)⟩,⟨⟨(R u65 Z226 65),(R Z5246 u15 15),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1488,Z6182,Z1488,Z1488⟩,⟨(R u49 Z2588 49),Z7513,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3641⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z5443 u86 86) u93 93),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1833,Z6696,Z1833,Z1833⟩,⟨(R (R Z2837 u87 87) u120 120),Z7708,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩,(R Z4076 u12 12)⟩,⟨⟨Z1003,(R (R (R Z5583 u56 56) u87 87) u120 120),Z1003,Z1003⟩,⟨(R u72 Z2082 72),(R Z6949 u92 92),(R u72 Z2082 72),(R u72 Z2082 72)⟩,(R Z3100 u92 92),Z4460⟩⟩,⟨⟨⟨Z35,(R Z5000 u12 12),Z35,Z35⟩,⟨Z1338,(R (R Z5857 u56 56) u120 120),Z1338,Z1338⟩,⟨(R u48 (R (R Z2456 u46 46) u47 47) 48),Z7405,(R u48 (R (R Z2456 u46 46) u47 47) 48),(R u48 (R (R Z2456 u46 46) u47 47) 48)⟩,Z3388⟩,⟨⟨(R u72 Z328 72),(R (R Z5275 u15 15) u32 32),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R (R Z1567 u86 86) u93 93),Z6368,(R (R Z1567 u86 86) u93 93),(R (R Z1567 u86 86) u93 93)⟩,⟨(R Z2650 u56 56),Z7541,(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3733⟩,⟨⟨(R Z772 u80 80),(R Z5491 u86 86),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1889,Z6789,Z1889,Z1889⟩,⟨Z2970,(R Z7743 u92 92),Z2970,Z2970⟩,(R Z4248 u15 15)⟩,⟨⟨Z1065,(R Z5605 u93 93),Z1065,Z1065⟩,⟨Z2199,Z6988,Z2199,Z2199⟩,Z3158,(R Z4544 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5054 u12 12),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1361,Z6012,Z1361,Z1361⟩,⟨(R u113 Z2513 113),Z7439,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3501⟩,⟨⟨(R u1 Z414 1),(R (R Z5329 u87 87) u93 93),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1622 u87 87) u93 93),Z6430,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u49 Z2682 49),(R Z7593 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3810⟩,⟨⟨Z905,(R Z5515 u87 87),Z905,Z905⟩,⟨Z1979,(R Z6847 u92 92),Z1979,Z1979⟩,⟨Z2994,Z7786,Z2994,Z2994⟩,(R (R (R Z4356 u56 56) u86 86) u120 120)⟩,⟨⟨Z1114,(R Z5660 u93 93),Z1114,Z1114⟩,⟨(R u107 Z2230 107),Z7027,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3207,(R (R Z4710 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R (R Z5220 u15 15) u86 86),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R Z1411 u92 92),Z6088,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u49 Z2530 49),Z7460,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3582⟩,⟨⟨Z505,Z5415,Z505,Z505⟩,⟨Z1755,Z6574,Z1755,Z1755⟩,⟨(R Z2757 u56 56),Z7627,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3868⟩,⟨⟨Z960,(R (R Z5541 u87 87) u93 93),Z960,Z960⟩,⟨(R Z2020 u47 47),Z6877,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u107 Z3044 107),Z7845,(R u107 Z3044 107),(R u107 Z3044 107)⟩,(R Z4400 u87 87)⟩,⟨⟨Z1255,(R (R (R Z5721 u56 56) u93 93) u120 120),Z1255,Z1255⟩,⟨(R u43 Z2250 43),Z7140,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3260,(R (R Z4934 u12 12) u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4979 u12 12),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1318,(R (R Z5798 u56 56) u120 120),Z1318,Z1318⟩,⟨(R u109 Z2325 109),(R Z7248 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3320⟩,⟨⟨(R u65 Z237 65),(R (R (R Z5254 u15 15) u56 56) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1524,(R Z6310 u92 92),Z1524,Z1524⟩,⟨(R u113 Z2603 113),(R Z7526 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3680⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z5451 u86 86),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1853,Z6716,Z1853,Z1853⟩,⟨(R u49 Z2902 49),Z7726,(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R Z4120 u12 12)⟩,⟨⟨(R u88 Z1016 88),(R Z5587 u93 93),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6960,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z3104 u92 92),(R Z4476 u32 32)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5009 u12 12) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1342,(R (R Z5870 u56 56) u120 120),Z1342,Z1342⟩,⟨(R u49 Z2495 49),(R Z7413 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3451⟩,⟨⟨(R u72 Z335 72),(R (R (R Z5288 u15 15) u56 56) u120 120),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R (R Z1571 u78 78) u86 86),Z6392,(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R Z2654 u56 56),(R Z7578 u92 92),(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3756⟩,⟨⟨Z776,(R (R (R Z5503 u56 56) u86 86) u120 120),Z776,Z776⟩,⟨(R u109 Z1924 109),Z6801,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2979,(R Z7762 u92 92),Z2979,Z2979⟩,(R (R Z4300 u56 56) u120 120)⟩,⟨⟨(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z5613 u32 32) u56 56) u120 120),(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨Z2203,(R Z7000 u92 92),Z2203,Z2203⟩,Z3176,(R Z4578 u32 32)⟩⟩,⟨⟨⟨Z88,(R (R Z5197 u15 15) u93 93),Z88,Z88⟩,⟨Z1371,Z6032,Z1371,Z1371⟩,⟨(R u113 Z2517 113),(R Z7444 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3517⟩,⟨⟨(R u65 Z440 65),(R (R Z5348 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1655,Z6438,Z1655,Z1655⟩,⟨(R u113 Z2708 113),Z7597,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3823⟩,⟨⟨Z924,(R (R Z5521 u87 87) u93 93),Z924,Z924⟩,⟨Z1988,Z6852,Z1988,Z1988⟩,⟨Z2998,Z7790,Z2998,Z2998⟩,(R Z4364 u86 86)⟩,⟨⟨Z1161,(R Z5671 u32 32),Z1161,Z1161⟩,⟨(R u107 Z2235 107),Z7036,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3211,(R (R Z4718 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R (R (R Z5224 u15 15) u87 87) u93 93),(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨Z1422,Z6116,Z1422,Z1422⟩,⟨(R u113 Z2550 113),Z7475,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3591⟩,⟨⟨(R Z510 u78 78),(R (R (R Z5420 u86 86) u87 87) u93 93),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1772,Z6586,Z1772,Z1772⟩,⟨(R (R Z2782 u86 86) u120 120),(R Z7691 u92 92),(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩,Z3876⟩,⟨⟨(R Z983 u87 87),(R (R (R Z5555 u56 56) u87 87) u120 120),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z2041,Z6932,Z2041,Z2041⟩,Z3056,(R Z4416 u87 87)⟩,⟨⟨Z1284,(R (R (R Z5748 u56 56) u93 93) u120 120),Z1284,Z1284⟩,⟨(R u107 Z2276 107),Z7166,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3264,(R Z4939 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4987 u12 12) u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1322,(R (R Z5824 u56 56) u120 120),Z1322,Z1322⟩,⟨(R u109 Z2360 109),Z7260,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3328⟩,⟨⟨(R u14 Z267 14),(R (R (R Z5258 u15 15) u32 32) u93 93),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1528,Z6320,Z1528,Z1528⟩,⟨(R u113 Z2613 113),Z7531,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3710⟩,⟨⟨(R u109 Z657 109),(R (R Z5461 u86 86) u93 93),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1873,Z6727,Z1873,Z1873⟩,⟨Z2942,(R Z7733 u92 92),Z2942,Z2942⟩,(R (R Z4210 u15 15) u93 93)⟩,⟨⟨(R u88 Z1027 88),Z5595,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6964,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u45 Z3115 45),(R (R Z4500 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5019 u12 12) u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1352,Z5972,Z1352,Z1352⟩,⟨(R u49 Z2505 49),Z7418,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3488⟩,⟨⟨(R u72 Z383 72),(R (R (R Z5307 u15 15) u56 56) u120 120),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1587,(R Z6410 u92 92),Z1587,Z1587⟩,⟨Z2669,Z7583,Z2669,Z2669⟩,Z3762⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5507 u86 86),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1943,Z6809,Z1943,Z1943⟩,⟨Z2986,Z7775,Z2986,Z2986⟩,(R Z4322 u86 86)⟩,⟨⟨Z1100,Z5629,Z1100,Z1100⟩,⟨(R u43 Z2212 43),Z7004,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3195,Z4600⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5207 u15 15),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1397,Z6052,Z1397,Z1397⟩,⟨Z2522,(R Z7451 u92 92),Z2522,Z2522⟩,Z3553⟩,⟨⟨(R u14 Z478 14),(R (R (R Z5378 u32 32) u56 56) u120 120),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6448,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2718 113),Z7601,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3843⟩,⟨⟨(R Z932 u86 86),(R (R (R Z5528 u56 56) u87 87) u120 120),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1993,Z6863,Z1993,Z1993⟩,⟨(R u43 Z3018 43),Z7796,(R u43 Z3018 43),(R u43 Z3018 43)⟩,(R Z4376 u87 87)⟩,⟨⟨Z1165,Z5696,Z1165,Z1165⟩,⟨(R u107 Z2239 107),Z7086,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3237 u47 47),(R (R Z4921 u12 12) u15 15)⟩⟩,⟨⟨⟨(R u72 Z184 72),(R (R Z5233 u15 15) u87 87),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R (R Z1436 u12 12) u32 32),Z6134,(R (R Z1436 u12 12) u32 32),(R (R Z1436 u12 12) u32 32)⟩,⟨(R u113 Z2554 113),Z7484,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3598⟩,⟨⟨(R u107 Z545 107),(R (R Z5429 u86 86) u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1780,Z6598,Z1780,Z1780⟩,⟨Z2787,(R Z7696 u92 92),Z2787,Z2787⟩,Z3881⟩,⟨⟨(R Z988 u87 87),(R Z5565 u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2047,Z6937,Z2047,Z2047⟩,Z3068,(R Z4426 u93 93)⟩,⟨⟨(R Z1305 u93 93),(R Z5758 u32 32),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u45 Z2311 45),Z7193,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u48 Z3276 48),(R (R Z4953 u12 12) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4992 u12 12) u32 32),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1326,(R (R Z5839 u56 56) u120 120),Z1326,Z1326⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7292,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3357⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z5267 u15 15) u93 93),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u14 Z1539 14),Z6348,(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨Z2626,Z7535,Z2626,Z2626⟩,Z3716⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(R Z5479 u86 86),(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨Z1885,Z6758,Z1885,Z1885⟩,⟨Z2959,(R Z7737 u92 92),Z2959,Z2959⟩,(R (R (R Z4237 u15 15) u56 56) u120 120)⟩,⟨⟨(R Z1039 u92 92),(R Z5600 u93 93),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z2176 u46 46),Z6968,(R Z2176 u46 46),(R Z2176 u46 46)⟩,(R u109 Z3139 109),(R (R Z4514 u32 32) u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5043 u12 12) u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1356 u92 92),Z5994,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u113 Z2509 113),Z7422,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3495⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R (R Z5313 u86 86) u87 87),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1605,Z6418,Z1605,Z1605⟩,⟨(R Z2677 u120 120),Z7587,(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3794⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5511 u32 32) u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1959,(R Z6839 u92 92),Z1959,Z1959⟩,⟨Z2990,Z7781,Z2990,Z2990⟩,(R (R Z4332 u32 32) u86 86)⟩,⟨⟨Z1104,(R (R Z5649 u56 56) u120 120),Z1104,Z1104⟩,⟨(R u107 Z2226 107),Z7012,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3203,(R (R Z4660 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5211 u15 15) u86 86) u93 93),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1407 u92 92),Z6070,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u49 Z2526 49),Z7456,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3569⟩,⟨⟨Z495,Z5405,Z495,Z495⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6556 u92 92),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2731,Z7608,Z2731,Z2731⟩,Z3859⟩,⟨⟨Z941,(R (R Z5534 u87 87) u93 93),Z941,Z941⟩,⟨Z1999,Z6871,Z1999,Z1999⟩,⟨(R u107 Z3035 107),Z7829,(R u107 Z3035 107),(R u107 Z3035 107)⟩,(R (R Z4384 u32 32) u87 87)⟩,⟨⟨Z1174,(R (R (R (R Z5713 u32 32) u56 56) u93 93) u120 120),Z1174,Z1174⟩,⟨(R u43 Z2244 43),(R Z7128 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3250,(R (R Z4925 u12 12) u15 15)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5237 u15 15) u32 32),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1468,Z6152,Z1468,Z1468⟩,⟨(R u113 Z2558 113),Z7492,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3632⟩,⟨⟨(R u107 Z554 107),(R Z5437 u86 86),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u107 Z1815 107),Z6628,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2827,Z7702,Z2827,Z2827⟩,Z3885⟩,⟨⟨Z993,(R Z5575 u87 87),Z993,Z993⟩,⟨(R u48 Z2054 48),Z6942,(R u48 Z2054 48),(R u48 Z2054 48)⟩,Z3077,Z4436⟩,⟨⟨Z1309,(R (R (R Z5775 u32 32) u56 56) u120 120),Z1309,Z1309⟩,⟨(R u109 Z2315 109),(R Z7205 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3303,(R (R (R (R Z4962 u12 12) u56 56) u86 86) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22802 ok22802)
