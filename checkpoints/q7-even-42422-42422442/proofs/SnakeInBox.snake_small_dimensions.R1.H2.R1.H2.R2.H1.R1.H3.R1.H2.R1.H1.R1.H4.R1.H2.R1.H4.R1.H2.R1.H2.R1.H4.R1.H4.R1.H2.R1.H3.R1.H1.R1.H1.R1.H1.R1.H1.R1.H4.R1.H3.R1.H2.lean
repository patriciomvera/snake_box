import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s36452 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162383) (lf 792724797640802342) (lf 57349)) (node (lf 88521357615247) (lf 138551552819324) (lf 88521357615247) (lf 88521357615247)) (node (lf 99135754527527676485861384) (lf 954863187164561438) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547813) (lf 720657313366704136) (lf 16443547813) (lf 16443547813))) (node (node (lf 79791760605864921497911300) (lf 3522881) (lf 1044942878306795588) (lf 79791760605864921497911300)) (node (lf 31338833158153) (lf 7379454313390888255504) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535523123217) (lf 113262583201856) (lf 44535523123217) (lf 44535523123217)) (node (lf 8389501035) (lf 87970325921804) (lf 8389501035) (lf 8389501035))) (node (node (lf 927828394321764490) (lf 3252619) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16308953267) (lf 9150341748868272947224) (lf 16308953267) (lf 16308953267)) (node (lf 1777815) (lf 9298086860234290741312) (lf 1777815) (lf 1777815)) (node (lf 8255348851) (lf 1062952875682791438) (lf 8255348851) (lf 8255348851))) (node (node (lf 10268876933) (lf 105564055535644) (lf 10268876933) (lf 10268876933)) (node (lf 140200686117047) (lf 15033171996) (lf 140200686117047) (lf 140200686117047)) (node (lf 8389369885) (lf 1004393987374891044) (lf 8389369885) (lf 8389369885)) (node (lf 1121531563521933528) (lf 801737501433020464) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1597587) (lf 3326229) (lf 936852087995236394) (lf 1597587)) (node (lf 106113677861009) (lf 954873085252239432) (lf 106113677861009) (lf 106113677861009)) (node (lf 12175328513094792527882) (lf 9150539910550412492830) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1908841) (lf 738665109437841416) (lf 1908841) (lf 1908841))) (node (node (lf 110512261243017) (lf 3457359) (lf 130855037943876) (lf 110512261243017)) (node (lf 128104984289417) (lf 864791193677463568) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912858284177) (lf 139651802185806) (lf 114912858284177) (lf 114912858284177)) (node (lf 69826438291535) (lf 846770197829599244) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10035389090457605750796) (lf 3506557) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 134153036513444) (lf 1008906382290452504) (lf 134153036513444) (lf 134153036513444)) (node (lf 6510288969) (lf 9298086864632337252424) (lf 6510288969) (lf 6510288969)) (node (lf 68727329300565) (lf 103364831641620) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12282159251) (lf 13087522846) (lf 12282159251) (lf 12282159251)) (node (lf 869299194305052832) (lf 1080969471201902620) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 12986944728738600517712) (lf 1004399485335765034) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17114816755) (lf 107764757299268) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 13221568645) (lf 3490079) (lf 1044938479454978096) (lf 13221568645)) (node (lf 1400995) (lf 1144052856904466556) (lf 1400995) (lf 1400995)) (node (lf 15906611397) (lf 139649252048936) (lf 15906611397) (lf 15906611397)) (node (lf 136904835915945) (lf 7674638242969750470664) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11476787339) (lf 3408225) (lf 11476787339) (lf 11476787339)) (node (lf 3288637453) (lf 9371846788543219826704) (lf 3288637453) (lf 3288637453)) (node (lf 679955) (lf 900825490804768832) (lf 679955) (lf 679955)) (node (lf 1974385) (lf 12617613324) (lf 1974385) (lf 1974385))) (node (node (lf 114909770817677) (lf 13087408144) (lf 114909770817677) (lf 114909770817677)) (node (lf 1405189058262794264) (lf 9371846792941266337816) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 9150593986187708924056) (lf 9372063014101892137072) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 139104664461525) (lf 114359142055956) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88520954912905) (lf 1597622) (lf 88520954912905) (lf 88520954912905)) (node (lf 97926681115941660810297348) (lf 1144027563506122780) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 1728568) (lf 1892581) (lf 1892581)) (node (lf 1139548161054572732) (lf 15839002732) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 10134610055) (lf 3162419) (lf 8781713125362212110384) (lf 10134610055)) (node (lf 8486322021408760414342) (lf 9663905808) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100949364644900102929465358) (lf 9150539916047970631720) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9150666052578913616040) (lf 129751499767816) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 17043571204103) (lf 3342697) (lf 17043571204103) (lf 17043571204103)) (node (lf 132504104607913) (lf 1008889885857382424) (lf 132504104607913) (lf 132504104607913)) (node (lf 9003002018649834406036) (lf 1135030263614505056) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107241) (lf 103364831592462) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013707411) (lf 10939990040) (lf 12013707411) (lf 12013707411)) (node (lf 1126004373065187498) (lf 954849988058529820) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1827019) (lf 116009215311886) (lf 1827019) (lf 1827019)) (node (lf 17114783987) (lf 801732003874881574) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671579275) (lf 16643981379) (lf 10671579275) (lf 10671579275)) (node (lf 15503843527) (lf 7822176178857304195102) (lf 15503843527) (lf 15503843527)) (node (lf 7047258181) (lf 1071986467847127148) (lf 7047258181) (lf 7047258181)) (node (lf 3187075) (lf 96768029491236) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 3326223) (lf 1044926379994841126) (lf 1138821)) (node (lf 105014166282383) (lf 139651064447102) (lf 105014166282383) (lf 105014166282383)) (node (lf 114912455598217) (lf 7379562407478526738462) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986864231) (lf 765699906710355976) (lf 7986864231) (lf 7986864231))) (node (node (lf 84122371432583) (lf 3227973) (lf 1062963873886077008) (lf 84122371432583)) (node (lf 57728186064937) (lf 9297915697060171284496) (lf 57728186064937) (lf 57728186064937)) (node (lf 62128917192777) (lf 136352327729216) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104396091627) (lf 1062937482385784844) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9346855575561) (lf 3424633) (lf 9346855575561) (lf 9346855575561)) (node (lf 16308953267) (lf 109961363914776) (lf 16308953267) (lf 16308953267)) (node (lf 1827015) (lf 9298113881832055013440) (lf 1827015) (lf 1827015)) (node (lf 16846332147) (lf 114358739402766) (lf 16846332147) (lf 16846332147))) (node (node (lf 954846693886673028) (lf 116561319460892) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 17114325151) (lf 17046683676) (lf 17114325151) (lf 17114325151)) (node (lf 1810645) (lf 122606552809508) (lf 1810645) (lf 1810645)) (node (lf 136905708339416) (lf 1098975076840013872) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 1409359877) (lf 3473689) (lf 12617859114) (lf 1409359877)) (node (lf 864779649745617040) (lf 1008922877850550356) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 15772278987) (lf 9371954882630858309662) (lf 15772278987) (lf 15772278987)) (node (lf 62129453998121) (lf 8781388844198808289288) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7379454317793297612932) (lf 3375445) (lf 8781713142954398154832) (lf 7379454317793297612932)) (node (lf 1044928033423917192) (lf 1144014370574942224) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15101206729) (lf 138552693194836) (lf 15101206729) (lf 15101206729)) (node (lf 132507192090831) (lf 7674638245168773726220) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 88520417992845) (lf 3408255) (lf 88520417992845) (lf 88520417992845)) (node (lf 134153036398740) (lf 7379562404179991855128) (lf 134153036398740) (lf 134153036398740)) (node (lf 5973286937) (lf 8855446071655795523656) (lf 5973286937) (lf 5973286937)) (node (lf 139104933028083) (lf 1071944682177413140) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 6715326495144419672198) (lf 107214598815774) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115624206496) (lf 927851479636181020) (lf 106115624206496) (lf 106115624206496)) (node (lf 1585320401457315920) (lf 122607358115888) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2056427) (lf 134153036365940) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074183301) (lf 3309861) (lf 12617908272) (lf 11074183301)) (node (lf 11342749829) (lf 83572547584016) (lf 11342749829) (lf 11342749829)) (node (lf 1062970472298791108) (lf 1116992774421282856) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 132506789388457) (lf 103363220275208) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7453250302387237781643) (lf 3514795) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1450033) (lf 9371954874934276915216) (lf 1450033) (lf 1450033)) (node (lf 1728659) (lf 1135012671428460608) (lf 1728659) (lf 1728659)) (node (lf 62129856913489) (lf 129751768203276) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 114910844559497) (lf 878307490117713936) (lf 114910844559497) (lf 114910844559497)) (node (lf 16845889725) (lf 8855392002071987912728) (lf 16845889725) (lf 16845889725)) (node (lf 680011) (lf 116007603994632) (lf 680011) (lf 680011)) (node (lf 9298276040563618513108) (lf 747687708834709540) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7969714099905612644488) (lf 13826023502) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 13490495621) (lf 1135023662652096540) (lf 13490495621) (lf 13490495621)) (node (lf 1925351) (lf 122609506680912) (lf 1925351) (lf 1925351)) (node (lf 2089087) (lf 747687701855387684) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13356032135) (lf 3309875) (lf 11945836594) (lf 13356032135)) (node (lf 31338833174565) (lf 1116971880478375952) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912858267791) (lf 9298239969427482083368) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449960491) (lf 6493893502061884063756) (lf 7449960491) (lf 7449960491))) (node (node (lf 9961593089371192508422) (lf 3244399) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 131954281685160) (lf 1143997876691763224) (lf 131954281685160) (lf 131954281685160)) (node (lf 974937) (lf 1144052856032051324) (lf 974937) (lf 974937)) (node (lf 132507192074417) (lf 1071944681774759950) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 46731190509587) (lf 864780748853870616) (lf 46731190509587) (lf 46731190509587)) (node (lf 1126004372394033306) (lf 11274616860) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 2056403) (lf 14966439950) (lf 2056403) (lf 2056403)) (node (lf 16577781943) (lf 1098969579281874982) (lf 16577781943) (lf 16577781943))) (node (node (lf 1279038238836817932) (lf 16912449603) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 40136939708425) (lf 12215107614) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693605) (lf 16376389748) (lf 7315693605) (lf 7315693605)) (node (lf 3293443) (lf 11006312484) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138823) (lf 3457297) (lf 12617826342) (lf 1138823)) (node (lf 8191210140627843072142) (lf 954868685058244672) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8560262142083443769540) (lf 9150449838557864919070) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257863) (lf 103364831543304) (lf 15638257863) (lf 15638257863))) (node (node (lf 110512261111943) (lf 3375433) (lf 1071984267280367720) (lf 110512261111943)) (node (lf 92919941079177) (lf 109960827043856) (lf 92919941079177) (lf 92919941079177)) (node (lf 12396644407632502259728) (lf 131954818023496) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16175177957) (lf 6493992581253686394892) (lf 16175177957) (lf 16175177957))) (node (node (lf 44531361898505) (lf 3539321) (lf 44531361898505) (lf 44531361898505)) (node (lf 12013838485) (lf 131951596797976) (lf 12013838485) (lf 12013838485)) (node (lf 1630359) (lf 9371954901322555981888) (lf 1630359) (lf 1630359)) (node (lf 9224480056519836713138) (lf 130851414065166) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1677910023) (lf 136352529055772) (lf 1677910023) (lf 1677910023)) (node (lf 35738356228145) (lf 116560447045660) (lf 35738356228145) (lf 35738356228145)) (node (lf 778319) (lf 1044957720103157796) (lf 778319) (lf 778319)) (node (lf 8389615731) (lf 936846589766008882) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 2483134469) (lf 3440925) (lf 134151828045866) (lf 2483134469)) (node (lf 8265006124671624741008) (lf 1144030866671910996) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13624713357) (lf 12215189544) (lf 13624713357) (lf 13624713357)) (node (lf 108807456308923179341512744) (lf 846767998537875464) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1006739467) (lf 3490133) (lf 129757942218856) (lf 1006739467)) (node (lf 15771984011) (lf 9150449830861283524624) (lf 15771984011) (lf 15771984011)) (node (lf 15101206673) (lf 138553498501216) (lf 15101206673) (lf 15101206673)) (node (lf 140203773485263) (lf 846774595876175884) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 114908697059465) (lf 3539327) (lf 114908697059465) (lf 114908697059465)) (node (lf 1107986125593821334) (lf 8855301930079440338968) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16711885013) (lf 9372081006510169096264) (lf 16711885013) (lf 16711885013)) (node (lf 16980549875) (lf 846770198366470164) (lf 16980549875) (lf 16980549875))) (node (node (lf 10330428896601853558792) (lf 954870333990141982) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 581699) (lf 1117002666804314140) (lf 581699) (lf 581699)) (node (lf 8302034753247350751392) (lf 14161412144) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 1711436586065756252) (lf 13154648132) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 1105927) (lf 3260711) (lf 107763951239216) (lf 1105927)) (node (lf 1324114368224616482) (lf 7600743184681767469072) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 1062970471896088716) (lf 7600923341861002149928) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 136905372803241) (lf 936852085713534984) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 15944059559941) (lf 3228003) (lf 15944059559941) (lf 15944059559941)) (node (lf 4362477585) (lf 9372080975723843518480) (lf 4362477585) (lf 4362477585)) (node (lf 102762089264516544363790356) (lf 1135017069474971720) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129722695729) (lf 846758103335731214) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7674638247921714299016) (lf 1135014318145765392) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12819259563) (lf 9372026936926361485336) (lf 12819259563) (lf 12819259563)) (node (lf 614427) (lf 14966390792) (lf 614427) (lf 614427)) (node (lf 8121147495) (lf 103365100175396) (lf 8121147495) (lf 8121147495))) (node (node (lf 972865490711117960) (lf 14228676692) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 14295801989) (lf 1135039055815114780) (lf 14295801989) (lf 14295801989)) (node (lf 1990891) (lf 1728700) (lf 1990891) (lf 1990891)) (node (lf 14093884494345342271550) (lf 91270471270436) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 13745036271621) (lf 3211583) (lf 1540152) (lf 13745036271621)) (node (lf 26940786663433) (lf 86871082516496) (lf 26940786663433) (lf 26940786663433)) (node (lf 8781650092566125297862) (lf 13825917006) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906726059) (lf 720657313635139596) (lf 15906726059) (lf 15906726059))) (node (node (lf 87420906365063) (lf 3408241) (lf 87420906365063) (lf 87420906365063)) (node (lf 1080969475564830864) (lf 7379409281792660979736) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 974919) (lf 8855337980866691924032) (lf 974919) (lf 974919)) (node (lf 132507057660081) (lf 846767998940528654) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 46731190509573) (lf 1080971123154092056) (lf 46731190509573) (lf 46731190509573)) (node (lf 16980123837) (lf 927833887449874460) (lf 16980123837) (lf 16980123837)) (node (lf 2056347) (lf 14161510560) (lf 2056347) (lf 2056347)) (node (lf 66528306077753) (lf 93469226237994) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10478164980977407000588) (lf 109964250497096) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57730333745221) (lf 123155906297886) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906709733) (lf 846753704886501384) (lf 15906709733) (lf 15906709733)) (node (lf 3178761) (lf 1062952877159186468) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204363) (lf 3178773) (lf 846774597889441834) (lf 1204363)) (node (lf 123705863954585) (lf 1080971125838446656) (lf 123705863954585) (lf 123705863954585)) (node (lf 8560262142083443769480) (lf 9150485867354883948574) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911015) (lf 1098966279136378888) (lf 16040911015) (lf 16040911015))) (node (node (lf 110511187370117) (lf 3539273) (lf 15839232108) (lf 110511187370117)) (node (lf 128104447402121) (lf 131951059927056) (lf 128104447402121) (lf 128104447402121)) (node (lf 16174948559) (lf 116562057658446) (lf 16174948559) (lf 16174948559)) (node (lf 1957999) (lf 90169349013516) (lf 1957999) (lf 1957999))) (node (node (lf 44533509398541) (lf 3391869) (lf 44533509398541) (lf 44533509398541)) (node (lf 16443220133) (lf 864791194214334488) (lf 16443220133) (lf 16443220133)) (node (lf 6510288981) (lf 9298276011418640646208) (lf 6510288981) (lf 6510288981)) (node (lf 68727329415253) (lf 765699907515662356) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10671562903) (lf 139651063988252) (lf 10671562903) (lf 10671562903)) (node (lf 175926222979120) (lf 139650191573020) (lf 175926222979120) (lf 175926222979120)) (node (lf 1827023) (lf 1004399485067329574) (lf 1827023) (lf 1827023)) (node (lf 17114833147) (lf 114359947362360) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 4630814725) (lf 3359007) (lf 1044931877552980016) (lf 4630814725)) (node (lf 352291) (lf 1144037463741677664) (lf 352291) (lf 352291)) (node (lf 14027366541) (lf 123156577386536) (lf 14027366541) (lf 14027366541)) (node (lf 136905372803303) (lf 846770197561163784) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10403029131) (lf 3359067) (lf 134156391448686) (lf 10403029131)) (node (lf 7315267627) (lf 8265042144118633463824) (lf 7315267627) (lf 7315267627)) (node (lf 132505178546321) (lf 139654083887216) (lf 132505178546321) (lf 132505178546321)) (node (lf 1080995317913796814) (lf 1044938477039058956) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 88520417976457) (lf 107212047613968) (lf 88520417976457) (lf 88520417976457)) (node (lf 66524816023593) (lf 7600959361861928157208) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101272217) (lf 9372026969911710318676) (lf 15101272217) (lf 15101272217)) (node (lf 16980582645) (lf 9932570644) (lf 16980582645) (lf 16980582645))) (node (node (lf 10330573028832560988168) (lf 13087604776) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1663171) (lf 1008919572671741980) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 116011630624824) (lf 843877) (lf 843877)) (node (lf 139104664527069) (lf 13959954512) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 9597689991) (lf 3195179) (lf 114361021104176) (lf 9597689991)) (node (lf 127005875314855) (lf 9150269686876188377104) (lf 127005875314855) (lf 127005875314855)) (node (lf 61028197556295) (lf 9150485872852442087464) (lf 61028197556295) (lf 61028197556295)) (node (lf 9150666052579048063144) (lf 107761266884616) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9731940485) (lf 3178857) (lf 9731940485) (lf 9731940485)) (node (lf 62126769446953) (lf 864774695634042904) (lf 62126769446953) (lf 62126769446953)) (node (lf 134705007206549) (lf 1008922876978135124) (lf 134705007206549) (lf 134705007206549)) (node (lf 13577312605488510992432) (lf 747685508603494414) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3422724115) (lf 711652306357305368) (lf 3422724115) (lf 3422724115)) (node (lf 16845889707) (lf 100066161573916) (lf 16845889707) (lf 16845889707)) (node (lf 1810643) (lf 116011094343692) (lf 1810643) (lf 1810643)) (node (lf 16712130803) (lf 1098968479770247204) (lf 16712130803) (lf 16712130803))) (node (node (lf 1946378251) (lf 16107044931) (lf 1946378251) (lf 1946378251)) (node (lf 6912860231) (lf 1144052852273938460) (lf 6912860231) (lf 6912860231)) (node (lf 8929278100447367282850) (lf 1062965523690389572) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1148555359906676926) (lf 792723698129174564) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 40134926016521) (lf 3408193) (lf 15972810808) (lf 40134926016521)) (node (lf 57727112241161) (lf 9371657637358869921808) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092016033906830) (lf 16644489336) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846250155) (lf 747685508469276684) (lf 16846250155) (lf 16846250155))) (node (node (lf 113810124955783) (lf 3506545) (lf 113810124955783) (lf 113810124955783)) (node (lf 1378164161560985618) (lf 9297870665461944008728) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 1777875) (lf 7822347334334842257472) (lf 1777875) (lf 1777875)) (node (lf 8892402629997261095088) (lf 96766553096206) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10182981046450943836164) (lf 1335324) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953575607) (lf 12885426204) (lf 12953575607) (lf 12953575607)) (node (lf 8389402717) (lf 130856850292846) (lf 8389402717) (lf 8389402717)) (node (lf 113643491687329514818043960) (lf 1044928582776586282) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10551960982613777399830) (lf 123158390030432) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 99135754527527676485877828) (lf 139648580960286) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443613413) (lf 6493893499862860808200) (lf 16443613413) (lf 16443613413)) (node (lf 3326217) (lf 127554355527716) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 155655) (lf 3211535) (lf 846773498109362214) (lf 155655)) (node (lf 105014166282395) (lf 139650191573027) (lf 105014166282395) (lf 105014166282395)) (node (lf 128107132035271) (lf 1008906382693105694) (lf 128107132035271) (lf 128107132035271)) (node (lf 15369543845) (lf 81372987424776) (lf 15369543845) (lf 15369543845))) (node (node (lf 79791760605869319544422404) (lf 3547567) (lf 1062957276816310340) (lf 79791760605869319544422404)) (node (lf 57728185999397) (lf 7600815242275805528080) (lf 57728185999397) (lf 57728185999397)) (node (lf 62128917192783) (lf 116561118134336) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389533805) (lf 103364831576076) (lf 8389533805) (lf 8389533805))) (node (node (lf 927828394321764486) (lf 3277175) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1466515) (lf 9297915701458217795608) (lf 1466515) (lf 1466515)) (node (lf 1728711) (lf 9371873836529263165504) (lf 1728711) (lf 1728711)) (node (lf 7852679219) (lf 1098981672701820942) (lf 7852679219) (lf 7852679219))) (node (node (lf 117108257235077) (lf 107215269134364) (lf 117108257235077) (lf 117108257235077)) (node (lf 140200686117023) (lf 16107044892) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305045) (lf 1004396186398179364) (lf 15101305045) (lf 15101305045)) (node (lf 136905708437736) (lf 96767761121328) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 7158066364012550996100) (lf 3375385) (lf 1044938479052324906) (lf 7158066364012550996100)) (node (lf 123705863905425) (lf 1080973874818842696) (lf 123705863905425) (lf 123705863905425)) (node (lf 1695947) (lf 8855446048566051340318) (lf 1695947) (lf 1695947)) (node (lf 66527500738633) (lf 846766899026231304) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 6198790635083801870468) (lf 3539279) (lf 8707908152260916215888) (lf 6198790635083801870468)) (node (lf 792726454291169416) (lf 1008906381753581584) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 132506252353743) (lf 123159530176596) (lf 132506252353743) (lf 132506252353743)) (node (lf 13503584177088541573222) (lf 8707628891700623392780) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10035389090457605750792) (lf 3539325) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 134153036513428) (lf 1080963976328511512) (lf 134153036513428) (lf 134153036513428)) (node (lf 8120967257) (lf 8855392028460266979400) (lf 8120967257) (lf 8120967257)) (node (lf 13724936103172250681444) (lf 855771900063236116) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10671546503) (lf 100066161614878) (lf 10671546503) (lf 10671546503)) (node (lf 106115624304816) (lf 1116998268757737500) (lf 106115624304816) (lf 106115624304816)) (node (lf 12986944728738600517712) (lf 122608164356138) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17114816747) (lf 114361827065936) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 10000375941) (lf 3522847) (lf 1062952877964492848) (lf 10000375941)) (node (lf 1466531) (lf 684626310076760080) (lf 1466531) (lf 1466531)) (node (lf 14832672909) (lf 864791195288076328) (lf 14832672909) (lf 14832672909)) (node (lf 128108608430249) (lf 8560081958509419560968) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13624270987) (lf 3440993) (lf 13624270987) (lf 13624270987)) (node (lf 7315267621) (lf 9298086833846011674640) (lf 7315267621) (lf 7315267621)) (node (lf 1745107) (lf 954868686333313088) (lf 1745107) (lf 1745107)) (node (lf 62129856946281) (lf 107761535320076) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 114910844559501) (lf 107214598701072) (lf 114910844559501) (lf 114910844559501)) (node (lf 12819341491) (lf 7822347312344609701912) (lf 12819341491) (lf 12819341491)) (node (lf 761931) (lf 9372081028500401651824) (lf 761931) (lf 761931)) (node (lf 16980549861) (lf 127553281785876) (lf 16980549861) (lf 16980549861))) (node (node (lf 119307817394325) (lf 12886237248) (lf 119307817394325) (lf 119307817394325)) (node (lf 11953940565910645915652) (lf 1008922871206674460) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925349) (lf 1826872) (lf 1925349) (lf 1925349)) (node (lf 1139548160517701820) (lf 15973220462) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 11208351879) (lf 3195187) (lf 129754184122416) (lf 11208351879)) (node (lf 1035927981061849222) (lf 100065222033424) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100949364644900102929432590) (lf 9298167911833444024360) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449976939) (lf 130851011411976) (lf 7449976939) (lf 7449976939))) (node (node (lf 43432789811215) (lf 3178861) (lf 43432789811215) (lf 43432789811215)) (node (lf 132503030800529) (lf 1080947480969052184) (lf 132503030800529) (lf 132503030800529)) (node (lf 9002984002601856041108) (lf 1144037462869262432) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192107217) (lf 936836692953399310) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7748434236364146507923) (lf 10201096216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126004373065187482) (lf 1080950779503951900) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 2056415) (lf 116011094360078) (lf 2056415) (lf 2056415)) (node (lf 16577880247) (lf 91270202982438) (lf 16577880247) (lf 16577880247))) (node (node (lf 1302683) (lf 16644595832) (lf 1302683) (lf 1302683)) (node (lf 13893165191) (lf 8264898036627138740254) (lf 13893165191) (lf 13893165191)) (node (lf 7047258149) (lf 1099008065611399276) (lf 7047258149) (lf 7047258149)) (node (lf 3227907) (lf 846774597486788644) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204357) (lf 3375377) (lf 11140530214) (lf 1204357)) (node (lf 8191075032088930599054) (lf 900825489529700416) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 128106595131529) (lf 7600923336363444011038) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927719) (lf 792721504474628104) (lf 7449927719) (lf 7449927719))) (node (node (lf 92918464454791) (lf 3260741) (lf 1071971073140834384) (lf 92918464454791)) (node (lf 57727649128457) (lf 9371702673355143708688) (lf 57727649128457) (lf 57727649128457)) (node (lf 53331750363153) (lf 138551351017536) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175177963) (lf 1098966279404814348) (lf 16175177963) (lf 16175177963))) (node (node (lf 26939175854093) (lf 3449251) (lf 26939175854093) (lf 26939175854093)) (node (lf 12685041829) (lf 113259898847256) (lf 12685041829) (lf 12685041829)) (node (lf 2023647) (lf 9371900858127027437632) (lf 2023647) (lf 2023647)) (node (lf 16443662515) (lf 9003056021156922195982) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 123158389325852) (lf 1237015) (lf 1237015)) (node (lf 140200551833759) (lf 105565330604060) (lf 140200551833759) (lf 140200551833759)) (node (lf 16980353237) (lf 116011094540324) (lf 16980353237) (lf 16980353237)) (node (lf 136905574121688) (lf 11812470832) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 2483101701) (lf 3490073) (lf 107763548586026) (lf 2483101701)) (node (lf 1008894837821472912) (lf 1080980471888609364) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13893197963) (lf 9298239963929923944478) (lf 13893197963) (lf 13893197963)) (node (lf 66527500509225) (lf 90169080578056) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7379454317793767399558) (lf 3391829) (lf 129756331606096) (lf 7379454317793767399558)) (node (lf 1044931881915957384) (lf 7379562399781945344016) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 16174948553) (lf 139652204838996) (lf 16174948553) (lf 16174948553)) (node (lf 140203907735783) (lf 8707655913298387664908) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 97316511015053) (lf 3441023) (lf 97316511015053) (lf 97316511015053)) (node (lf 855784546461073558) (lf 7600923333064909127704) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8120901657) (lf 9150593976835685220424) (lf 8120901657) (lf 8120901657)) (node (lf 136905641320661) (lf 1098966279941685268) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1253401) (lf 864780749256523806) (lf 1253401) (lf 1253401)) (node (lf 106115489988768) (lf 954873077803057180) (lf 106115489988768) (lf 106115489988768)) (node (lf 123709890896033) (lf 116011094638640) (lf 123709890896033) (lf 123709890896033)) (node (lf 2072701) (lf 1540256) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221666949) (lf 3162407) (lf 7674701315354766327856) (lf 13221666949)) (node (lf 15369314469) (lf 819738704729014288) (lf 15369314469) (lf 15369314469)) (node (lf 990906280788394124) (lf 1135007172930797608) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 136904835899561) (lf 1044909887320424456) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1155085) (lf 3539297) (lf 1155085) (lf 1155085)) (node (lf 4362477609) (lf 9298239956233342550032) (lf 4362477609) (lf 4362477609)) (node (lf 1744981) (lf 1144019870683217984) (lf 1744981) (lf 1744981)) (node (lf 62129856913457) (lf 130851279847436) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 114910844690577) (lf 900827137522073616) (lf 114910844690577) (lf 114910844690577)) (node (lf 12685041835) (lf 9371900836136794882072) (lf 12685041835) (lf 12685041835)) (node (lf 1007699) (lf 122604673761288) (lf 1007699) (lf 1007699)) (node (lf 2023543) (lf 765702107344224292) (lf 2023543) (lf 2023543))) (node (node (lf 972865490711134356) (lf 14227767331) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 125908377215173) (lf 1144030862041055260) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990887) (lf 127557510332520) (lf 1990887) (lf 1990887)) (node (lf 14093884496544902529118) (lf 846768000416923684) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 7305658333200028598407) (lf 3178809) (lf 12617924658) (lf 7305658333200028598407)) (node (lf 22542605918217) (lf 1134986279256293392) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405666967695) (lf 9372026945722454507560) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040960235) (lf 846754804666581004) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961593097067841052678) (lf 3285391) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 131953274978448) (lf 86871619387416) (lf 131953274978448) (lf 131953274978448)) (node (lf 729111) (lf 7600959383852160712768) (lf 729111) (lf 729111)) (node (lf 132507191877809) (lf 1098966279539032078) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 15944596496389) (lf 878307490654584856) (lf 15944596496389) (lf 15944596496389)) (node (lf 1581245) (lf 100066832744476) (lf 1581245) (lf 1581245)) (node (lf 1728667) (lf 122606285127700) (lf 1728667) (lf 1728667)) (node (lf 9372063017957968363702) (lf 11141382182) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10478164980977407000588) (lf 16913031292) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57729259986953) (lf 105563719991326) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564549) (lf 5239505895649074839560) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 882808892064038948) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3490065) (lf 8781695105466144456742) (lf 1204359)) (node (lf 8191210140077751713934) (lf 954870336271843392) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7969930299079227113608) (lf 9298023791147809767454) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257831) (lf 936836692550746120) (lf 15638257831) (lf 15638257831))) (node (node (lf 84122371432581) (lf 3424585) (lf 15570796648) (lf 84122371432581)) (node (lf 128104447402149) (lf 113259361976336) (lf 128104447402149) (lf 128104447402149)) (node (lf 12396716465226540187664) (lf 136352864600136) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16980517101) (lf 846766899294666764) (lf 16980517101) (lf 16980517101))) (node (node (lf 44533509398543) (lf 3187075) (lf 44533509398543) (lf 44533509398543)) (node (lf 16443138213) (lf 136349643374616) (lf 16443138213) (lf 16443138213)) (node (lf 2023575) (lf 9150666030031676768320) (lf 2023575) (lf 2023575)) (node (lf 2007157) (lf 134149948997646) (lf 2007157) (lf 2007157))) (node (node (lf 2080563219) (lf 138549404860444) (lf 2080563219) (lf 2080563219)) (node (lf 175926223028280) (lf 123157516910620) (lf 175926223028280) (lf 175926223028280)) (node (lf 1040479) (lf 1062965521542905892) (lf 1040479) (lf 1040479)) (node (lf 8389615723) (lf 1044932980823097394) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 4630618117) (lf 3473693) (lf 7674647272159237783600) (lf 4630618117)) (node (lf 1008911880453030032) (lf 1080987068958376032) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 15906463885) (lf 105564391079976) (lf 15906463885) (lf 15906463885)) (node (lf 108807751456828358694338600) (lf 8560036922513145774088) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 2885787659) (lf 3539285) (lf 130857453863016) (lf 2885787659)) (node (lf 128654337392778) (lf 9298023783451228373008) (lf 128654337392778) (lf 128654337392778)) (node (lf 16174948497) (lf 139653010145376) (lf 16174948497) (lf 16174948497)) (node (lf 140203773452495) (lf 9395699724) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 97317584773263) (lf 13087719459) (lf 97317584773263) (lf 97317584773263)) (node (lf 1107989974220062870) (lf 9150449835259330035736) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14564368537) (lf 9298239990318203011150) (lf 14564368537) (lf 14564368537)) (node (lf 16443662549) (lf 93468420816916) (lf 16443662549) (lf 16443662549))) (node (node (lf 10330573011789929414664) (lf 1080971123556745246) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 614467) (lf 1135017065582231580) (lf 614467) (lf 614467)) (node (lf 1013431976714764448) (lf 14966718512) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1711436586065690716) (lf 1044949473497514064) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 1006706695) (lf 3309863) (lf 8560226095687728234544) (lf 1006706695)) (node (lf 10847144904496058220550) (lf 7822104113566684741648) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1062970472298741900) (lf 8265006128515753967656) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 132506789159081) (lf 1044938476770623496) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1946296333) (lf 3260771) (lf 1946296333) (lf 1946296333)) (node (lf 7583834161) (lf 711652306021744664) (lf 7583834161) (lf 7583834161)) (node (lf 102762974726248130400632852) (lf 1144024268729729096) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722499121) (lf 8781316789903305113614) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7674638256168252850316) (lf 1144003925214478352) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819259547) (lf 9298275989428408090648) (lf 12819259547) (lf 12819259547)) (node (lf 1007643) (lf 1004392886252634124) (lf 1007643) (lf 1007643)) (node (lf 8523800691) (lf 855774099891798052) (lf 8523800691) (lf 8523800691))) (node (node (lf 1269787) (lf 15033720928) (lf 1269787) (lf 1269787)) (node (lf 8412670170696942895236) (lf 1144046255204073500) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 1827004) (lf 1925315) (lf 1925315)) (node (lf 115457101795695841518534718) (lf 6494019616045590200356) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 40133315338245) (lf 3244351) (lf 13153894456) (lf 40133315338245)) (node (lf 57727649128487) (lf 819742003263946768) (lf 57727649128487) (lf 57727649128487)) (node (lf 8191291231262545068174) (lf 14228570196) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846282987) (lf 846758103201513484) (lf 16846282987) (lf 16846282987))) (node (node (lf 113809185431687) (lf 3441009) (lf 113809185431687) (lf 113809185431687)) (node (lf 1466419) (lf 7600770210677578252312) (lf 1466419) (lf 1466419)) (node (lf 581655) (lf 9150485886046581620800) (lf 581655) (lf 581655)) (node (lf 132506789224625) (lf 846770197963816974) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10182728842672787832836) (lf 1135014318682636312) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1564735) (lf 954855485616750620) (lf 1564735) (lf 1564735)) (node (lf 9224371956932425629850) (lf 116011228725310) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 13872496543863466164312) (lf 103365502828586) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1279072873654419468) (lf 116561320263764) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 48933166948361) (lf 131951999451166) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443580645) (lf 7231754255613330292744) (lf 16443580645) (lf 16443580645)) (node (lf 3211529) (lf 12617809956) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335435) (lf 3195157) (lf 103365501976618) (lf 1335435)) (node (lf 106113677910161) (lf 1135012670153392192) (lf 106113677910161) (lf 106113677910161)) (node (lf 8560262142083443753096) (lf 9298059819944828796958) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577781927) (lf 10738532360) (lf 16577781927) (lf 16577781927))) (node (node (lf 92919001391241) (lf 3293515) (lf 15973449838) (lf 92919001391241)) (node (lf 97318121808009) (lf 136349106503696) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027448465) (lf 131955220676686) (lf 14027448465) (lf 14027448465)) (node (lf 69826572574823) (lf 846767998806310924) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 44533509398537) (lf 3416479) (lf 44533509398537) (lf 44533509398537)) (node (lf 16443220117) (lf 900819991233363992) (lf 16443220117) (lf 16443220117)) (node (lf 5973385289) (lf 9372062987713613070400) (lf 5973385289) (lf 5973385289)) (node (lf 68727597867109) (lf 792721505279934484) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10268893319) (lf 756694358199435294) (lf 10268893319) (lf 10268893319)) (node (lf 106115691421873) (lf 900825483422728220) (lf 106115691421873) (lf 106115691421873)) (node (lf 2089183) (lf 122606687027238) (lf 2089183) (lf 2089183)) (node (lf 16980599027) (lf 127554087092280) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 9463472261) (lf 3408159) (lf 11811618864) (lf 9463472261)) (node (lf 417827) (lf 1135039060579942512) (lf 417827) (lf 417827)) (node (lf 15906611409) (lf 131952670539816) (lf 15906611409) (lf 15906611409)) (node (lf 132506789404873) (lf 792708304966385672) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11476770955) (lf 3391835) (lf 11476770955) (lf 11476770955)) (node (lf 2885984269) (lf 8855337954478412857360) (lf 2885984269) (lf 2885984269)) (node (lf 132506252353681) (lf 138555109113976) (lf 132506252353681) (lf 132506252353681)) (node (lf 1144046262788374734) (lf 1062952875548573708) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 97316510998665) (lf 9663963152) (lf 97316510998665) (lf 97316510998665)) (node (lf 66524816023577) (lf 7822320290746845429784) (lf 66524816023577) (lf 66524816023577)) (node (lf 16711885001) (lf 9150666047623862812768) (lf 16711885001) (lf 16711885001)) (node (lf 136905641205973) (lf 1062952876085444628) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10330573028832560971784) (lf 1490979) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1613893) (lf 1080977167783411740) (lf 1613893) (lf 1613893)) (node (lf 876645) (lf 127557509644344) (lf 876645) (lf 876645)) (node (lf 139104664527037) (lf 1071984265401319528) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 10134560903) (lf 3178801) (lf 8707908134668730171440) (lf 10134560903)) (node (lf 819747502366670982) (lf 9297843639466133225488) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 61028197523471) (lf 9298059825442386935848) (lf 61028197523471) (lf 61028197523471)) (node (lf 8855486620552901755048) (lf 114358336749576) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 79174300680324) (lf 3211625) (lf 79174300680324) (lf 79174300680324)) (node (lf 62126769446929) (lf 900803493189877784) (lf 62126769446929) (lf 62126769446929)) (node (lf 134704470204565) (lf 1117009268035223636) (lf 134704470204565) (lf 134704470204565)) (node (lf 13577312605488510795824) (lf 765699907113009166) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3422740499) (lf 711652308504789016) (lf 3422740499) (lf 3422740499)) (node (lf 12013887643) (lf 864777994168942620) (lf 12013887643) (lf 12013887643)) (node (lf 1810635) (lf 122608164110348) (lf 1810635) (lf 1810635)) (node (lf 17114800375) (lf 11007164452) (lf 17114800375) (lf 17114800375))) (node (node (lf 2080595987) (lf 16107724912) (lf 2080595987) (lf 2080595987)) (node (lf 13893181639) (lf 92369580261406) (lf 13893181639) (lf 13893181639)) (node (lf 1876069) (lf 1062977069569114216) (lf 1876069) (lf 1876069)) (node (lf 1148553160883421374) (lf 846773497975144484) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 40134926082057) (lf 3440961) (lf 16375513144) (lf 40134926082057)) (node (lf 31339370061861) (lf 92368640737296) (lf 31339370061861) (lf 31339370061861)) (node (lf 1712209) (lf 16912924796) (lf 1712209) (lf 1712209)) (node (lf 15772246187) (lf 765699906978791436) (lf 15772246187) (lf 15772246187))) (node (node (lf 711647915559436422) (lf 3178869) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1378164161560985618) (lf 9371657641756916432920) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 1827033) (lf 8265069192104676802624) (lf 1827033) (lf 1827033)) (node (lf 1085498367919390896) (lf 882808890587643918) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10268876947) (lf 1597468) (lf 10268876947) (lf 10268876947)) (node (lf 12953575583) (lf 13422362652) (lf 12953575583) (lf 12953575583)) (node (lf 6510321693) (lf 1310803) (lf 6510321693) (lf 6510321693)) (node (lf 13872496543862660726840) (lf 1062942981286101034) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10551960982613777399822) (lf 131954483052656) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 99135164195684672269221896) (lf 864791194616987678) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676933) (lf 846754804398145544) (lf 15906676933) (lf 15906676933)) (node (lf 3178765) (lf 129753378816036) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3244303) (lf 8560081975002093977638) (lf 77978150488493595035746308)) (node (lf 88521357582479) (lf 139650191876222) (lf 88521357582479) (lf 88521357582479)) (node (lf 128106595147913) (lf 1135007172259708958) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449944167) (lf 738678308946083848) (lf 7449944167) (lf 7449944167))) (node (node (lf 79791760605869320014209030) (lf 3178821) (lf 13154877508) (lf 79791760605869320014209030)) (node (lf 57727112224777) (lf 8855193839290336739344) (lf 57727112224777) (lf 57727112224777)) (node (lf 53331750412305) (lf 123158187999296) (lf 53331750412305) (lf 53331750412305)) (node (lf 8389501029) (lf 855771899526365196) (lf 8389501029) (lf 8389501029))) (node (node (lf 927828394254614662) (lf 3375481) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1990835) (lf 12215058456) (lf 1990835) (lf 1990835)) (node (lf 2023635) (lf 8265096213702441074752) (lf 2023635) (lf 2023635)) (node (lf 8255332403) (lf 12617629710) (lf 8255332403) (lf 8255332403))) (node (node (lf 14295441557) (lf 109964249595932) (lf 14295441557) (lf 14295441557)) (node (lf 12819292319) (lf 16643981340) (lf 12819292319) (lf 12819292319)) (node (lf 1843421) (lf 1004399484933111844) (lf 1843421) (lf 1843421)) (node (lf 136905708437720) (lf 103365905481776) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 1089541) (lf 3408153) (lf 1062952877561839658) (lf 1089541)) (node (lf 123708011454617) (lf 1135017070347386952) (lf 123708011454617) (lf 123708011454617)) (node (lf 1925323) (lf 9150593953745941037086) (lf 1925323) (lf 1925323)) (node (lf 66528037642313) (lf 7231862342004387381256) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7379382255801213173892) (lf 3293521) (lf 8781695128555888640080) (lf 7379382255801213173892)) (node (lf 1044931881915957412) (lf 1116992772810670096) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 123709085573265) (lf 131955623329876) (lf 123709085573265) (lf 123709085573265)) (node (lf 13503521126143666995278) (lf 93467883945996) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10035389090457605734408) (lf 3359103) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 134152365310100) (lf 1135007171857055768) (lf 134152365310100) (lf 134152365310100)) (node (lf 6510288921) (lf 9298113886230101524552) (lf 6510288921) (lf 6510288921)) (node (lf 13724918087124272316500) (lf 936836693356052500) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12282224791) (lf 100066498166814) (lf 12282224791) (lf 12282224791)) (node (lf 106115624304800) (lf 1135012667535654940) (lf 106115624304800) (lf 106115624304800)) (node (lf 1585320401457348696) (lf 14161362986) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2089211) (lf 127555966599272) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11074117765) (lf 3178789) (lf 1071960077219250224) (lf 11074117765)) (node (lf 1351717) (lf 5829855753602429288464) (lf 1351717) (lf 1351717)) (node (lf 15906414733) (lf 900819992307105832) (lf 15906414733) (lf 15906414733)) (node (lf 136905372803301) (lf 96766150443016) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11476885643) (lf 3473761) (lf 11476885643) (lf 11476885643)) (node (lf 7315267597) (lf 9150593946049359642640) (lf 7315267597) (lf 7315267597)) (node (lf 1728707) (lf 1008911881861857344) (lf 1728707) (lf 1728707)) (node (lf 62129856946257) (lf 114358605185036) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 97317584773257) (lf 864780748316999696) (lf 97317584773257) (lf 97317584773257)) (node (lf 12819341483) (lf 8855364980474223640600) (lf 12819341483) (lf 12819341483)) (node (lf 1007709) (lf 1004392885984198664) (lf 1007709) (lf 1007709)) (node (lf 16980549845) (lf 129752305074196) (lf 16980549845) (lf 16980549845))) (node (node (lf 119307817394313) (lf 13087801408) (lf 119307817394313) (lf 119307817394313)) (node (lf 14295834821) (lf 1080980466318344220) (lf 14295834821) (lf 14295834821)) (node (lf 1876163) (lf 116011631607876) (lf 1876163) (lf 1876163)) (node (lf 9335178535360133824700) (lf 16375873652) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13355835527) (lf 3227955) (lf 130853695766576) (lf 13355835527)) (node (lf 1384489) (lf 864770297587531792) (lf 1384489) (lf 1384489)) (node (lf 100949364644899552838074382) (lf 9371954888128416448552) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315742795) (lf 134149546344456) (lf 7315742795) (lf 7315742795))) (node (node (lf 43432789794827) (lf 3195245) (lf 43432789794827) (lf 43432789794827)) (node (lf 132504104607889) (lf 1116976278524887064) (lf 132504104607889) (lf 132504104607889)) (node (lf 9003002017000365523092) (lf 1135043457754038392) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107185) (lf 1044923084010487822) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1220629) (lf 13087473688) (lf 1220629) (lf 1220629)) (node (lf 1126004373065121946) (lf 1134993975837704220) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1826971) (lf 1062965520066510862) (lf 1826971) (lf 1826971)) (node (lf 17114783975) (lf 103365234393126) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269907) (lf 16912449571) (lf 1269907) (lf 1269907)) (node (lf 8486430125394151096454) (lf 9297915704756752678942) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852630117) (lf 15839518828) (lf 7852630117) (lf 7852630117)) (node (lf 3252619) (lf 103365099323428) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 3408145) (lf 882808892198256678) (lf 1335429)) (node (lf 8191210140627843104918) (lf 900827140743299136) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128107668971721) (lf 7822284265248361283614) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040927463) (lf 801728703729385480) (lf 16040927463) (lf 16040927463))) (node (node (lf 92919001325703) (lf 3293509) (lf 13960183888) (lf 92919001325703)) (node (lf 57728185999369) (lf 12214992912) (lf 57728185999369) (lf 57728185999369)) (node (lf 62127843385361) (lf 139650862661696) (lf 62127843385361) (lf 62127843385361)) (node (lf 16980484331) (lf 10738565132) (lf 16980484331) (lf 16980484331))) (node (node (lf 44531361898509) (lf 3473785) (lf 44531361898509) (lf 44531361898509)) (node (lf 12685041813) (lf 116558433779736) (lf 12685041813) (lf 12685041813)) (node (lf 1826967) (lf 8855446067257749012544) (lf 1826967) (lf 1826967)) (node (lf 16846348531) (lf 127552879132686) (lf 16846348531) (lf 16846348531))) (node (node (lf 1677910035) (lf 131952334995484) (lf 1677910035) (lf 1677910035)) (node (lf 1144019871287656606) (lf 109963377180700) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 2072797) (lf 122608164306980) (lf 2072797) (lf 2072797)) (node (lf 2056315) (lf 97867272749106) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630585349) (lf 3375389) (lf 127554758180906) (lf 4630585349)) (node (lf 1008911880453079192) (lf 1117009268907638868) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 14027415693) (lf 9372026940224896368670) (lf 14027415693) (lf 14027415693)) (node (lf 108807751488355205487820872) (lf 6494001586253917896712) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 7379454317793767399556) (lf 3424597) (lf 130855843250256) (lf 7379454317793767399556)) (node (lf 1044931881915941000) (lf 7600923328666862616592) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 14027399313) (lf 131956428636256) (lf 14027399313) (lf 14027399313)) (node (lf 132507192058063) (lf 8781442889593360089100) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 88520417992841) (lf 3473791) (lf 88520417992841) (lf 88520417992841)) (node (lf 1107989974220161190) (lf 7822284261949826400280) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101272277) (lf 9298239987019668127816) (lf 15101272277) (lf 15101272277)) (node (lf 16712114419) (lf 10738630676) (lf 16712114419) (lf 16712114419))) (node (node (lf 31337759301641) (lf 878307491057238046) (lf 31337759301641) (lf 31337759301641)) (node (lf 1597507) (lf 1008916274136809500) (lf 1597507) (lf 1597507)) (node (lf 123709622460577) (lf 122608164405296) (lf 123709622460577) (lf 123709622460577)) (node (lf 14020088513050675347548) (lf 882809991307231294) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13221798021) (lf 3211559) (lf 7674728336952530599984) (lf 13221798021)) (node (lf 1026913085091496068) (lf 7084234350616960499728) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1062963874826322060) (lf 1144014372185554984) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 128108474212521) (lf 9127264264) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 15944059559947) (lf 3162467) (lf 15944059559947) (lf 15944059559947)) (node (lf 3288670225) (lf 9372026932528314974224) (lf 3288670225) (lf 3288670225)) (node (lf 64327135043605) (lf 927851486615552072) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856716849) (lf 134149814779916) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6493974569610265067656) (lf 1080971122617221136) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12684976283) (lf 8855446045267516456984) (lf 12684976283) (lf 12684976283)) (node (lf 679963) (lf 950367282642059272) (lf 679963) (lf 679963)) (node (lf 8121147507) (lf 792723705108496420) (lf 8121147507) (lf 8121147507))) (node (node (lf 972861642219094152) (lf 14228414548) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 117111478853765) (lf 1080987063388209180) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892547) (lf 129756533588076) (lf 1892547) (lf 1892547)) (node (lf 14093884496544902398014) (lf 8560036937906308562980) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1122313) (lf 3277113) (lf 127555966140472) (lf 1122313)) (node (lf 57727112241189) (lf 1143993478645252112) (lf 57727112241189) (lf 57727112241189)) (node (lf 113813078204559) (lf 12886392896) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846266603) (lf 7674485122781442850828) (lf 16846266603) (lf 16846266603))) (node (node (lf 87420906365067) (lf 3342703) (lf 87420906365067) (lf 87420906365067)) (node (lf 131954281685136) (lf 819742003800817688) (lf 131954281685136) (lf 131954281685136)) (node (lf 680007) (lf 7822320312737077985344) (lf 680007) (lf 680007)) (node (lf 132507057856721) (lf 10738581518) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 46731190542357) (lf 900827138058944536) (lf 46731190542357) (lf 46731190542357)) (node (lf 16980123837) (lf 864783491727163420) (lf 16980123837) (lf 16980123837)) (node (lf 2056395) (lf 116011094409236) (lf 2056395) (lf 2056395)) (node (lf 2039929) (lf 792727003643379754) (lf 2039929) (lf 2039929))) (node (node (lf 1279072873654468628) (lf 17047249022) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 57729796874309) (lf 109961766567966) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564517) (lf 720652915320127496) (lf 7852564517) (lf 7852564517)) (node (lf 3326211) (lf 936852087592583204) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335431) (lf 3522833) (lf 846773498377797674) (lf 1335431)) (node (lf 88521357598865) (lf 1008913531800387648) (lf 88521357598865) (lf 88521357598865)) (node (lf 8560226109437932765320) (lf 9371810767442782191646) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577847527) (lf 1044923083607834632) (lf 16577847527) (lf 16577847527))) (node (node (lf 92918464454789) (lf 3457353) (lf 1071986466303623276) (lf 92918464454789)) (node (lf 97318121824393) (lf 116557896908816) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027448521) (lf 138551887888456) (lf 14027448521) (lf 14027448521)) (node (lf 16980484325) (lf 7231862344203410636812) (lf 16980484325) (lf 16980484325))) (node (node (lf 26939175837705) (lf 3219847) (lf 26939175837705) (lf 26939175837705)) (node (lf 16443138197) (lf 138548666662936) (lf 16443138197) (lf 16443138197)) (node (lf 9076798002143725928598) (lf 9298239982621621616704) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727597867123) (lf 738678309751390228) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 2080563207) (lf 138551552344092) (lf 2080563207) (lf 2080563207)) (node (lf 175926223028272) (lf 136351656640540) (lf 175926223028272) (lf 175926223028272)) (node (lf 778271) (lf 14161313828) (lf 778271) (lf 778271)) (node (lf 8523833459) (lf 11946688562) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 2483200005) (lf 3490077) (lf 97868346441776) (lf 2483200005)) (node (lf 303139) (lf 1135030264486920288) (lf 303139) (lf 303139)) (node (lf 14832771269) (lf 113260972589096) (lf 14832771269) (lf 14832771269)) (node (lf 108807751488355205487591464) (lf 8781397851398063046664) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 2885804043) (lf 3359063) (lf 134155988795496) (lf 2885804043)) (node (lf 3288686629) (lf 9371810759746200797200) (lf 3288686629) (lf 3288686629)) (node (lf 132506252353737) (lf 136355548954736) (lf 132506252353737) (lf 132506252353737)) (node (lf 9372026984762366017742) (lf 882808890453426188) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 114909770817679) (lf 139651063988259) (lf 114909770817679) (lf 114909770817679)) (node (lf 9076653868811560468630) (lf 9298023787849274884120) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272265) (lf 9372026966613175435342) (lf 15101272265) (lf 15101272265)) (node (lf 139104933028069) (lf 846773496901402644) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10330573028832560988180) (lf 1144021518340046878) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1614019) (lf 1144024264971190300) (lf 1614019) (lf 1614019)) (node (lf 1013431976714698912) (lf 116011094655026) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1711436585663037532) (lf 1062963872007028816) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 2617319431) (lf 3326247) (lf 8707800048277673082928) (lf 2617319431)) (node (lf 10847144904496058220550) (lf 8264825971336519286800) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1695823) (lf 8855301938875533361192) (lf 1695823) (lf 1695823)) (node (lf 136904835670185) (lf 1071960074534895624) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9887580933094851559428) (lf 3309923) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7583703057) (lf 10200776728) (lf 7583703057) (lf 7583703057)) (node (lf 134704738771141) (lf 954876382914707534) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129454063665) (lf 81373390077966) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7674638256168252850312) (lf 1144021517400522768) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16845889715) (lf 9372080980121890029592) (lf 16845889715) (lf 16845889715)) (node (lf 104576584825608356753915930) (lf 1004396184787566604) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523800679) (lf 1044925284241702948) (lf 8523800679) (lf 8523800679))) (node (node (lf 2080612379) (lf 15033983072) (lf 2080612379) (lf 2080612379)) (node (lf 1630279) (lf 1135043453861691420) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 14161526846) (lf 1925283) (lf 1925283)) (node (lf 1148555360443678942) (lf 846770199440212004) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 22541666230281) (lf 3350935) (lf 13959299128) (lf 22541666230281)) (node (lf 31338833174537) (lf 7084261372214724771856) (lf 31338833174537) (lf 31338833174537)) (node (lf 8781650092566125297806) (lf 15033876576) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943819) (lf 81373255860236) (lf 16040943819) (lf 16040943819))) (node (node (lf 113810124972175) (lf 3457393) (lf 113810124972175) (lf 113810124972175)) (node (lf 168228701880338) (lf 8264852997332330070040) (lf 168228701880338) (lf 168228701880338)) (node (lf 974871) (lf 9298059838636526469184) (lf 974871) (lf 974871)) (node (lf 1085498367919587536) (lf 846773496498749454) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10182981046451145187346) (lf 1144021517937393688) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 69823350956063) (lf 1080956277062172700) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810525) (lf 116012436684880) (lf 1810525) (lf 1810525)) (node (lf 13872496543863466164280) (lf 882798996190953514) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1302559) (lf 123157516910627) (lf 1302559) (lf 1302559)) (node (lf 57729259970569) (lf 136350046027806) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 76974940848136) (lf 15638241477) (lf 15638241477)) (node (lf 3227913) (lf 114360215797796) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597579) (lf 3277077) (lf 11408965674) (lf 1597579)) (node (lf 123705863954577) (lf 1135014321366990912) (lf 123705863954577) (lf 123705863954577)) (node (lf 1663051) (lf 9150512888952648220702) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 6125057697579801018376) (lf 15503777959) (lf 15503777959))) (node (node (lf 110511187435657) (lf 3359055) (lf 16376103028) (lf 110511187435657)) (node (lf 128104984289445) (lf 138548129792016) (lf 128104984289445) (lf 128104984289445)) (node (lf 123709085573321) (lf 136353267253326) (lf 123709085573321) (lf 123709085573321)) (node (lf 69826572574799) (lf 91268860657676) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10035244958226898321416) (lf 3441021) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 16443023509) (lf 927841588997636120) (lf 16443023509) (lf 16443023509)) (node (lf 8120901717) (lf 9372081002112122585152) (lf 8120901717) (lf 8120901717)) (node (lf 68727597867093) (lf 801728704534691860) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282175639) (lf 878294296917508126) (lf 12282175639) (lf 12282175639)) (node (lf 106115691323553) (lf 927847081589604380) (lf 106115691323553) (lf 106115691323553)) (node (lf 1826975) (lf 116011094556710) (lf 1826975) (lf 1826975)) (node (lf 16980599019) (lf 1310776) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 10000343173) (lf 3440927) (lf 882808892869345328) (lf 10000343173)) (node (lf 1351843) (lf 1144046257687216240) (lf 1351843) (lf 1351843)) (node (lf 14832771213) (lf 136350717116456) (lf 14832771213) (lf 14832771213)) (node (lf 132506789404841) (lf 846773496096096264) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13624254603) (lf 3318163) (lf 13624254603) (lf 13624254603)) (node (lf 7315218469) (lf 9150485859658302554128) (lf 7315218469) (lf 7315218469)) (node (lf 8855446076609906933904) (lf 139654620758136) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1144046262788341966) (lf 1071960074803331084) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 114908697043081) (lf 10939924496) (lf 114908697043081) (lf 114908697043081)) (node (lf 66524279021593) (lf 8855337958876459368472) (lf 66524279021593) (lf 66524279021593)) (node (lf 14564270233) (lf 9298276029010826690656) (lf 14564270233) (lf 14564270233)) (node (lf 16712114405) (lf 12617678868) (lf 16712114405) (lf 16712114405))) (node (node (lf 88520954929301) (lf 1491107) (lf 88520954929301) (lf 88520954929301)) (node (lf 11953868501719538221060) (lf 1117005965339246620) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 942183) (lf 127558314950712) (lf 942183) (lf 942183)) (node (lf 1139548161054703836) (lf 1099005863165591656) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11208302727) (lf 3244337) (lf 8781695110963702595632) (lf 11208302727)) (node (lf 1035927981128999074) (lf 9371630615761105649680) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 100949364644900102929465414) (lf 8855364989270316662824) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9150634525732254580904) (lf 8781695088973470040072) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1171471) (lf 3228009) (lf 1171471) (lf 1171471)) (node (lf 11216124835161333628944) (lf 927825091356753944) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 9003002018649834406084) (lf 1135023666544738388) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13577312605488242360368) (lf 792721504877281294) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 82814444134824463330082835) (lf 878288798956634136) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16845791403) (lf 900806791724777500) (lf 16845791403) (lf 16845791403)) (node (lf 2056413) (lf 14161117196) (lf 2056413) (lf 2056413)) (node (lf 16712130791) (lf 765703206855852070) (lf 16712130791) (lf 16712130791))) (node (node (lf 2080595979) (lf 16643981347) (lf 2080595979) (lf 2080595979)) (node (lf 15503794375) (lf 819747501761691678) (lf 15503794375) (lf 15503794375)) (node (lf 7315726437) (lf 15570985064) (lf 7315726437) (lf 7315726437)) (node (lf 9408965512754617893054) (lf 8560081973902582349860) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 79790579942186610048679940) (lf 3473729) (lf 12752224318) (lf 79790579942186610048679940)) (node (lf 26940786647049) (lf 819747500822167568) (lf 26940786647049) (lf 26940786647049)) (node (lf 53331750412361) (lf 17047142526) (lf 53331750412361) (lf 53331750412361)) (node (lf 9224444023324234301610) (lf 792721504743063564) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7600770206283894702214) (lf 3277173) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1499315) (lf 92369177608216) (lf 1499315) (lf 1499315)) (node (lf 1777863) (lf 8855365002464456196160) (lf 1777863) (lf 1777863)) (node (lf 1085498367650955440) (lf 936852086116188174) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 117108257235091) (lf 12215148572) (lf 117108257235091) (lf 117108257235091)) (node (lf 17114341567) (lf 13825064988) (lf 17114341567) (lf 17114341567)) (node (lf 8389369941) (lf 1728672) (lf 8389369941) (lf 8389369941)) (node (lf 13872496542763149099064) (lf 1098971778305130538) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10551960982613777367054) (lf 138550679928867) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 99135754527523827993837576) (lf 900819991636017182) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15906676901) (lf 8781289765007005958152) (lf 15906676901) (lf 15906676901)) (node (lf 3195149) (lf 130852890460196) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 1106053) (lf 3293455) (lf 103365233541158) (lf 1106053)) (node (lf 105014166282391) (lf 139650191573059) (lf 105014166282391) (lf 105014166282391)) (node (lf 128107132035269) (lf 1144014371514466334) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274535) (lf 747685508200841224) (lf 7047274535) (lf 7047274535))) (node (node (lf 79791760605869320014209028) (lf 3195205) (lf 1044949475376562256) (lf 79791760605869320014209028)) (node (lf 31339370061833) (lf 9150341744470226436112) (lf 31339370061833) (lf 31339370061833)) (node (lf 62127843434513) (lf 131954281152576) (lf 62127843434513) (lf 62127843434513)) (node (lf 13429788193594314408036) (lf 1044923083876270092) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1187857) (lf 3408249) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 105563317338136) (lf 12282388627) (lf 12282388627)) (node (lf 1728663) (lf 8855392024062220468288) (lf 1728663) (lf 1728663)) (node (lf 16577896691) (lf 8560226076996030562318) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295408773) (lf 116559171977244) (lf 14295408773) (lf 14295408773)) (node (lf 17114325175) (lf 16912449564) (lf 17114325175) (lf 17114325175)) (node (lf 16980386013) (lf 116009483042852) (lf 16980386013) (lf 16980386013)) (node (lf 1121531563521933528) (lf 1062946279820984368) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 872488965) (lf 3424537) (lf 1098981674580869162) (lf 872488965)) (node (lf 123708011454609) (lf 1144024269602144328) (lf 123708011454609) (lf 123708011454609)) (node (lf 1663115) (lf 9298167906335885885470) (lf 1663115) (lf 1663115)) (node (lf 66528037642281) (lf 8560027915313891016712) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7379454313395251101828) (lf 3342673) (lf 127557308317776) (lf 7379454313395251101828)) (node (lf 8560081976655523119240) (lf 1135007171320184848) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 132505178595473) (lf 136353669906516) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203907735787) (lf 846773496364531724) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 79724190736521) (lf 3383707) (lf 79724190736521) (lf 79724190736521)) (node (lf 1098981675118133396) (lf 1144014371111813144) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 8120901705) (lf 9371900862525073948744) (lf 8120901705) (lf 8120901705)) (node (lf 13724936103172250566740) (lf 1044923084413141012) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12282159239) (lf 100066161877022) (lf 12282159239) (lf 12282159239)) (node (lf 869299194305052832) (lf 1144019866924613660) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1585320401457348688) (lf 14966669354) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2056435) (lf 129754989854828) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221601413) (lf 3195173) (lf 1098981674983522352) (lf 13221601413)) (node (lf 10773348921001831055364) (lf 6198790635077291409424) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15906611341) (lf 1008906383364194344) (lf 15906611341) (lf 15906611341)) (node (lf 132506789388489) (lf 846774595607740424) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624500363) (lf 3490145) (lf 13624500363) (lf 13624500363)) (node (lf 7315169293) (lf 9298167898639304491024) (lf 7315169293) (lf 7315169293)) (node (lf 1990867) (lf 1116998272918945856) (lf 1990867) (lf 1990867)) (node (lf 62129856946225) (lf 127552744914956) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 114909770817673) (lf 864770297789153296) (lf 114909770817673) (lf 114909770817673)) (node (lf 12819341467) (lf 9371873814539030609944) (lf 12819341467) (lf 12819341467)) (node (lf 761883) (lf 1004399483054063624) (lf 761883) (lf 761883)) (node (lf 16443547861) (lf 130851816718356) (lf 16443547861) (lf 16443547861))) (node (node (lf 720660063086346376) (lf 13423370312) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 15369576645) (lf 1117009263874179100) (lf 15369576645) (lf 15369576645)) (node (lf 1876131) (lf 114361826435152) (lf 1876131) (lf 1876131)) (node (lf 1139544861982818492) (lf 6494001601647080685604) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 11208417415) (lf 3277107) (lf 134152230699056) (lf 11208417415)) (node (lf 26940786663461) (lf 1080943082922541072) (lf 26940786663461) (lf 26940786663461)) (node (lf 131405666967751) (lf 9150666016837537234984) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315742763) (lf 720654015100207116) (lf 7315742763) (lf 7315742763))) (node (node (lf 43432789794823) (lf 3162479) (lf 43432789794823) (lf 43432789794823)) (node (lf 105564995911824) (lf 1134990677302804504) (lf 105564995911824) (lf 105564995911824)) (node (lf 729159) (lf 1144050657008795768) (lf 729159) (lf 729159)) (node (lf 132507192074449) (lf 1062937482520002574) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 15944596496403) (lf 107214598766616) (lf 15944596496403) (lf 15944596496403)) (node (lf 1126003272882405530) (lf 1144001175226662940) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1728715) (lf 14161133582) (lf 1728715) (lf 1728715)) (node (lf 17114783927) (lf 1044926383753330726) (lf 17114783927) (lf 17114783927))) (node (node (lf 1269899) (lf 16912769148) (lf 1269899) (lf 1269899)) (node (lf 1646665) (lf 9371702681051725103134) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 16376291444) (lf 7315693637) (lf 7315693637)) (node (lf 3285391) (lf 1044925280483213348) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3440913) (lf 1044938478783889446) (lf 1597573)) (node (lf 8191210140627843104910) (lf 927847087293972544) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128107132035209) (lf 8855301933377975222302) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577798375) (lf 87970057486344) (lf 16577798375) (lf 16577798375))) (node (node (lf 110511187370119) (lf 3342661) (lf 1062977068025610344) (lf 110511187370119)) (node (lf 97318121824421) (lf 105562780467216) (lf 97318121824421) (lf 97318121824421)) (node (lf 62128917192721) (lf 116561655005256) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104396091621) (lf 6272631652368769122316) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 26939175854089) (lf 3506553) (lf 26939175854089) (lf 26939175854089)) (node (lf 16443220147) (lf 123155503644696) (lf 16443220147) (lf 16443220147)) (node (lf 2023623) (lf 9298167925027583557696) (lf 2023623) (lf 2023623)) (node (lf 16846315699) (lf 129751902421006) (lf 16846315699) (lf 16846315699))) (node (node (lf 2080579607) (lf 131954482479132) (lf 2080579607) (lf 2080579607)) (node (lf 1581121) (lf 113261912113180) (lf 1581121) (lf 1581121)) (node (lf 794719) (lf 1044951123033391140) (lf 794719) (lf 794719)) (node (lf 8523849851) (lf 855781796473192498) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1409392645) (lf 3391773) (lf 130853293113386) (lf 1409392645)) (node (lf 1008911880453079184) (lf 1135023667417153620) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15906463941) (lf 9372080983420424912926) (lf 15906463941) (lf 15906463941)) (node (lf 108807751488355205487820840) (lf 747672308692598792) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1138699) (lf 3473749) (lf 8781713156148537688168) (lf 1138699)) (node (lf 1342130965958639626) (lf 8855301925681393827856) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 16175079633) (lf 136354475212896) (lf 16175079633) (lf 16175079633)) (node (lf 140203907735759) (lf 96766418878476) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 97316511015049) (lf 3506559) (lf 97316511015049) (lf 97316511015049)) (node (lf 1107989974220161174) (lf 8265006119719660945432) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14564368585) (lf 9372062992111659581512) (lf 14564368585) (lf 14564368585)) (node (lf 139104664576213) (lf 846766899831537684) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 31337759285257) (lf 900827138461597726) (lf 31337759285257) (lf 31337759285257)) (node (lf 565315) (lf 1080973869248479260) (lf 565315) (lf 565315)) (node (lf 1013431976714764496) (lf 1044957720908464176) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1711436586065756268) (lf 12751994942) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 7231862348606289805445) (lf 3227943) (lf 8560172052492199690288) (lf 7231862348606289805445)) (node (lf 1324080283297005574) (lf 7379382255796850196496) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 1062970472298791052) (lf 7379562412976084877352) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 136905372803273) (lf 882808890184990728) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1946263563) (lf 3195235) (lf 1946263563) (lf 1946263563)) (node (lf 7583703081) (lf 9372062961325334003728) (lf 7583703081) (lf 7583703081)) (node (lf 102762974726248130400632900) (lf 954873084379824200) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722695761) (lf 720657313769357326) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7674566190327676371080) (lf 1116999919636250640) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16845873323) (lf 9371954879332323426328) (lf 16845873323) (lf 16845873323)) (node (lf 1007691) (lf 1044951121154342920) (lf 1007691) (lf 1007691)) (node (lf 8523817079) (lf 90170691354660) (lf 8523817079) (lf 8523817079))) (node (node (lf 972865490711134344) (lf 14227767363) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 15369674949) (lf 1117024657037197340) (lf 15369674949) (lf 15369674949)) (node (lf 1892515) (lf 130856045215854) (lf 1892515) (lf 1892515)) (node (lf 14093884496544365527102) (lf 8781397866791225835556) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13745036271623) (lf 3309881) (lf 129754989428792) (lf 13745036271623)) (node (lf 31339370061863) (lf 6198817656675055681552) (lf 31339370061863) (lf 31339370061863)) (node (lf 131405532684431) (lf 13423263816) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906726091) (lf 78074720927756) (lf 15906726091) (lf 15906726091))) (node (node (lf 113809185431691) (lf 3375473) (lf 113809185431691) (lf 113809185431691)) (node (lf 1080969475564830864) (lf 7084261376612771282968) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 778263) (lf 8265042170506912530496) (lf 778263) (lf 778263)) (node (lf 132507057856689) (lf 846766899428884494) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 46730922074117) (lf 954870333587488792) (lf 46730922074117) (lf 46730922074117)) (node (lf 2072765) (lf 900812289282998300) (lf 2072765) (lf 2072765)) (node (lf 1663131) (lf 1062965520469164052) (lf 1663131) (lf 1663131)) (node (lf 66528440295481) (lf 801734202898137130) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1279072873654468620) (lf 107215270101056) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 44535120437257) (lf 116558836432926) (lf 44535120437257) (lf 44535120437257)) (node (lf 6778560549) (lf 6493884492663606050824) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 1044938478649671716) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3391763) (lf 8707655929791062081578) (lf 1597575)) (node (lf 106113677910169) (lf 1080969474624847936) (lf 106113677910169) (lf 106113677910169)) (node (lf 8560262138234951729288) (lf 8265042151815214858270) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911047) (lf 1062937482117349384) (lf 16040911047) (lf 16040911047))) (node (node (lf 92919001325701) (lf 3490121) (lf 1099008064067895404) (lf 92919001325701)) (node (lf 128104984289447) (lf 123154966773776) (lf 128104984289447) (lf 128104984289447)) (node (lf 15101206735) (lf 139651399532616) (lf 15101206735) (lf 15101206735)) (node (lf 1135039063399416036) (lf 8707601870102859120652) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 44531361882121) (lf 3375485) (lf 44531361882121) (lf 44531361882121)) (node (lf 12684927125) (lf 139648178307096) (lf 12684927125) (lf 12684927125)) (node (lf 1777753) (lf 9372026958916594040896) (lf 1777753) (lf 1777753)) (node (lf 66528306159701) (lf 747685509006147604) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10268893331) (lf 139648916504604) (lf 10268893331) (lf 10268893331)) (node (lf 1441187619047669808) (lf 138550679928860) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1843423) (lf 14966620196) (lf 1843423) (lf 1843423)) (node (lf 8523833451) (lf 12617777208) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 4630683653) (lf 3522845) (lf 103365904629808) (lf 4630683653)) (node (lf 319523) (lf 1144037461594194016) (lf 319523) (lf 319523)) (node (lf 15906513093) (lf 116559507521576) (lf 15906513093) (lf 15906513093)) (node (lf 108807751488355205353373736) (lf 91268592222216) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 9597722763) (lf 3424599) (lf 130857722298476) (lf 9597722763)) (node (lf 3288686605) (lf 7600959357463881646096) (lf 3288686605) (lf 3288686605)) (node (lf 123709085524113) (lf 138554572243056) (lf 123709085524113) (lf 123709085524113)) (node (lf 1144046262788374758) (lf 936852085981970444) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 114910844559503) (lf 878285499884830736) (lf 114910844559503) (lf 114910844559503)) (node (lf 35737953443865) (lf 9371810764144247308312) (lf 35737953443865) (lf 35737953443865)) (node (lf 16711950553) (lf 9372081009808703979598) (lf 16711950553) (lf 16711950553)) (node (lf 139104933028053) (lf 96766955749396) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 84628054252196339615170568) (lf 11275624488) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1630403) (lf 954876376337989660) (lf 1630403) (lf 1630403)) (node (lf 1013431976446263456) (lf 1062965522482430002) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 139105067245805) (lf 1098992669026058320) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 2617368583) (lf 3162411) (lf 8781587024572645507120) (lf 2617368583)) (node (lf 100616656707719) (lf 8855121781696298680336) (lf 100616656707719) (lf 100616656707719)) (node (lf 61028331806735) (lf 9371810772940340330536) (lf 61028331806735) (lf 61028331806735)) (node (lf 9150666052579048063176) (lf 12617580552) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9731940491) (lf 3342691) (lf 9731940491) (lf 9731940491)) (node (lf 35737416572945) (lf 100065758904344) (lf 35737416572945) (lf 35737416572945)) (node (lf 119311307415701) (lf 1144027567264612430) (lf 119311307415701) (lf 119311307415701)) (node (lf 13577312605488510992464) (lf 738678309348737038) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7674638256168252833928) (lf 107212584484888) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819194011) (lf 10603446300) (lf 12819194011) (lf 12819194011)) (node (lf 1827037) (lf 1004399483322499084) (lf 1827037) (lf 1827037)) (node (lf 13798732086666477846630) (lf 1062939682751217700) (lf 13798732086666477846630) (lf 13798732086666477846630))) (node (node (lf 1946378259) (lf 16107044899) (lf 1946378259) (lf 1946378259)) (node (lf 5302198343) (lf 1144050653250650140) (lf 5302198343) (lf 5302198343)) (node (lf 1990851) (lf 14966833214) (lf 1990851) (lf 1990851)) (node (lf 1148555360443547838) (lf 8707628904894762926116) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 40133852274697) (lf 3375425) (lf 15570108472) (lf 40133852274697)) (node (lf 57728185999399) (lf 9150296708473952649232) (lf 57728185999399) (lf 57728185999399)) (node (lf 8781650092566125265038) (lf 16107618416) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943787) (lf 738678309214519308) (lf 16040943787) (lf 16040943787))) (node (node (lf 113810124955787) (lf 3482023) (lf 113810124955787) (lf 113810124955787)) (node (lf 168232929878050) (lf 8855148807692109463576) (lf 168232929878050) (lf 168232929878050)) (node (lf 103367511432038938879508502) (lf 9371846814931498893376) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1085498367919587504) (lf 7674638246268285353998) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10182981044251920580612) (lf 107212987154460) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 174826644299806) (lf 1490972) (lf 174826644299806) (lf 174826644299806)) (node (lf 6510321749) (lf 122609506451536) (lf 6510321749) (lf 6510321749)) (node (lf 13872496543863466033208) (lf 936842191719497770) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10551960965571011592206) (lf 123157516910659) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57729796874249) (lf 138549069316126) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241445) (lf 720654014831771656) (lf 15638241445) (lf 15638241445)) (node (lf 3293449) (lf 8781695104366632828964) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335443) (lf 3293461) (lf 882808892466692138) (lf 1335443)) (node (lf 123708011454623) (lf 1144021520621748288) (lf 123708011454623) (lf 123708011454623)) (node (lf 7181295691) (lf 9298086841542593069086) (lf 7181295691) (lf 7181295691)) (node (lf 9076870068535266164902) (lf 6493992579054663139336) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110512261177481) (lf 3440975) (lf 130854635290686) (lf 110512261177481)) (node (lf 128104447385737) (lf 139647641436176) (lf 128104447385737) (lf 128104447385737)) (node (lf 132505178595529) (lf 138552290541646) (lf 132505178595529) (lf 132505178595529)) (node (lf 69826438324303) (lf 6494019602851450667020) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10035389073414974177288) (lf 3473789) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 103366039732372) (lf 954863186761908248) (lf 103366039732372) (lf 103366039732372)) (node (lf 5973385241) (lf 7822347338732888768584) (lf 5973385241) (lf 5973385241)) (node (lf 66528306045013) (lf 87970862792724) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10671546515) (lf 10940039198) (lf 10671546515) (lf 10671546515)) (node (lf 106115557105825) (lf 954868679756480540) (lf 106115557105825) (lf 106115557105825)) (node (lf 1843297) (lf 14161330214) (lf 1843297) (lf 1843297)) (node (lf 2072827) (lf 104466222415934) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11074084997) (lf 3473695) (lf 936852088397889584) (lf 11074084997)) (node (lf 1368227) (lf 1144046259834699888) (lf 1368227) (lf 1368227)) (node (lf 15906513037) (lf 138549740404776) (lf 15906513037) (lf 15906513037)) (node (lf 136904835915977) (lf 7231916385199915925512) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403045515) (lf 3375457) (lf 10403045515) (lf 10403045515)) (node (lf 7315218445) (lf 9298059812248247402512) (lf 7315218445) (lf 7315218445)) (node (lf 696403) (lf 139654889193596) (lf 696403) (lf 696403)) (node (lf 1144045712696983758) (lf 1098981672567603212) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 97317584773261) (lf 9664225296) (lf 97317584773261) (lf 97317584773261)) (node (lf 1405189058732695592) (lf 9150485864056349065240) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 16711884953) (lf 9372081019704308629600) (lf 16711884953) (lf 16711884953)) (node (lf 16712114389) (lf 8560226080294565445652) (lf 16712114389) (lf 16712114389))) (node (node (lf 88520954929289) (lf 1491011) (lf 88520954929289) (lf 88520954929289)) (node (lf 11953940559313576148996) (lf 1135020364117164060) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 106994141370981130044981282) (lf 129756532932664) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1139548161054703804) (lf 15570567272) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 13355786375) (lf 3309873) (lf 127555160834096) (lf 13355786375)) (node (lf 1035920284480454790) (lf 711647907975233552) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100948774286038799349235726) (lf 8855392010868080934952) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9150666052579047833768) (lf 127552476479496) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 17043571204107) (lf 3309929) (lf 17043571204107) (lf 17043571204107)) (node (lf 106114751733905) (lf 954846689523630104) (lf 106114751733905) (lf 106114751733905)) (node (lf 8117540287063797563540) (lf 1144030865799495764) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13577312604388730732592) (lf 87970460139534) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10403094675) (lf 10200834072) (lf 10403094675) (lf 10403094675)) (node (lf 855787295240175770) (lf 927828389891653660) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810587) (lf 14966423564) (lf 1810587) (lf 1810587)) (node (lf 16712130743) (lf 792724804620124198) (lf 16712130743) (lf 16712130743))) (node (node (lf 10671579283) (lf 16644333688) (lf 10671579283) (lf 10671579283)) (node (lf 13490512007) (lf 7379454321087469649950) (lf 13490512007) (lf 13490512007)) (node (lf 7852597349) (lf 15571083368) (lf 7852597349) (lf 7852597349)) (node (lf 3162371) (lf 8707655926492527198244) (lf 3162371) (lf 3162371)))) (node (node (node (lf 79791760533807327459983364) (lf 3506497) (lf 936856487249707076) (lf 79791760533807327459983364)) (node (lf 57727649128485) (lf 7084306408210998558736) (lf 57727649128485) (lf 57727649128485)) (node (lf 62127843434569) (lf 109964048269376) (lf 62127843434569) (lf 62127843434569)) (node (lf 1941613) (lf 801728703997820940) (lf 1941613) (lf 1941613))) (node (node (lf 927820697673220230) (lf 3342709) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12282388627) (lf 7379454317788934766616) (lf 12282388627) (lf 12282388627)) (node (lf 2023641) (lf 9150512907644345892928) (lf 2023641) (lf 2023641)) (node (lf 1085497268139327664) (lf 1044938477173276686) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14295408787) (lf 13087719452) (lf 14295408787) (lf 14295408787)) (node (lf 106115691372703) (lf 14227767324) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241820701) (lf 1826976) (lf 6241820701) (lf 6241820701)) (node (lf 136905641238745) (lf 11409817642) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 86441664369572064459407374) (lf 138550679928899) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 99135754527527676485877768) (lf 927841589400289310) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547845) (lf 78074452492296) (lf 16443547845) (lf 16443547845)) (node (lf 3244301) (lf 846770199574429734) (lf 3244301) (lf 3244301)))))))
set_option maxRecDepth 524288 in
private def p36452 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x234a8d6c077036545fe0f6917f235948de2ce9236a473148424585a2a46f0dec85e52358b1613828ffc57b239d20e643b887f124e232441c88c723fe07e28abc4c322ad48ce8e7818f119607e4421c883108548c62c284b10b6148be2bd8525239e06d4916c8c32457242c41352298eba1d642ec5227924e46b28c6d18d03f148963cf87c0a44721dc43f8927119220e446381f90a8e16928c4d189124948862cd8383041a15c43eb51efa3de20e290fc46b0d7148763d187a10bb1486e26387a10e21478e2f8865a908321048f18394a433166c3d283890fb9485e07a8472a42b130c2c484e0a427130c2705211878a1372907c49b0846112a906c5f10d2d482e06581eea413130c26e52079192231a902c1ed240720bc412520183aa063c8c181f8a197432c0da40ad87be1452055c0ab000e02b28cec64523391fbe30685f10fdd47fe27585a4a3fb18843c451fb8e5a1cf42ec51f982da468e25f91a2a3ef0bf41af51f585fa0d8a8f9c6a70d5617628f8c53f039547b62c991eca3df249c45f51ad8b2646b28f6c5a5117e249c8d6c839124a46b28f5c53f2335471e2c991c6a35f16048d751e983c203b410551b38a3e12fc8d951e79d2a47961c988c723c7232443f51e18a76193c3c451df917e47764938924a3b704240f551d98b1a1a4c3e151d78ebe06948eac2fd065d474e45f8e94a3a30e140d290bca35f0dd48d751cf8a4a16928e6c7cd124a249c8e5c877072547261ba8595238f15e48c291b5123213a448d88c10b4946962cb91a4a38b0f6c20c51c3a1ba1ec28e0c91b123146fe4608e94a37b437474a48ad921622b28ddc57f237312fc28c84d3236f439c74a51b58b261e3c8c287cd1232246c49451b389a606d48d8c8ab123620928d7c5930f1e461448c891b107624a48d6c1f909ea1f328d5c7a50eb646a62cd837d0fad469e455891b1075469629b9190a347134c456890b106207b28d0c60d0fa9467e3d885a521bb437448c519d8eb6166c31c85d90f461a9c3ea519b833a072a8ccc7130f611cd639487350bb1465e4648840a32b0dcc0fc5193a1be07b2417c91b105d46462c385b2a31f231c464890ea31b0e4c8c5c8392313249c43b5187833a1d9c19751858f1e1ec28c1c1ed230320e48bfc927105945f60cc90bca227165c889517b8e7e45e62988784a2ef16241e284dea2eb0cec29581b8a2e702ec88a484b8102212c48987f0a2e3187430d8514a2df19dc35b516d8f4a45ae3b387d6a2d3243c8b3c8c9105545962f88658a2c704ac06d513f8c2644fa8b0c6190d6d457e29d851488a7186433b845304c5457637785f10c260a5c32c515b8c260a5c894510789fa13fc88351598c1a1ada8abc58309c145563af91538a7619543c3515181820aca8a7c58b0f810f0e1d783c2911b22f4446514d909e21128a5c433088e15ca8a4c4430ae5451e30785d8a28b0f7c01143c1875e13341e048ff8be6196a3f7c6e10cb51e2e3f788fe8f071e0c27f878a91bb240446e51438cd61a5a8a0c1e703ca008a89fc06304c51ff648a87fca27b16343e0513b924e241289cc5d10d6d1f7e3ef8004a26f018c15985c904c544d62fe8696a2671b2c3175125a24a0b72898c3af0bd613341e1512f888210bc2b9512d9032218648988608f8f15b422747bf8f7e15743e3512b80d2145247ec88b0fc323ac47e42f982b21c0c11d88850fc2218417c512980c6097a427c91310951f963f2884e91af16fc3f788d6a24f0edc032846f0c2e0f92337c66d0cde15ca892c84b1226216a42cc91510b14476147823d224609342e085c32239448e003800904be172415951218ce20aca433c15905e91eee3dd86968fcf1f9c433511f90c2244c4354863876a013430183d2903f05dc3f5c7eb103d215e4898856883724544314003847609dc20d800305f1447612f845380220aca226c4530ab6113288dc427089d44663ff88899202222288bc23d009a180c12648d18fca23442df51158cee0aca889c5830a5a16c2129c23900ae094a634c9271071040e2fa865682030404008810298cf015420d4c5f98d2319c38e8c5ea2230aac15185f70cad443e0638572a21b186433586bea2171d3c3bd839722132424485887aa20f165c2d687d50ada11c2882c90d220723dc44a46618b2e14d425b85b08cbf19842e0865ea203165c261852d0a2943fe13982671c4d43f62cb85370b6543ee2cb8497084611ca86ac59921a943e605d80daa1ef19dc35c46798cf20aca87ac6750d6943ce1b390f18f521e9c2ec50efa186084c876c1e10045106e3038254882b106c27e84148ceb19d43398572a1d714f40e650e98a7a073a873c8c10c6f246c45546358c6e16e431a50e583c20322871c57f09a207ac870c8ad121620c286fc82f21bb246c46050db885611e286cc185039913be27a84ef0f99435e2cc83db0846125423950d587b611da869c3db0b2e127423950d18f4a1f62867c597095216142d750cd8f3e1f1235ec42308911aee35e85c90d75432e41c89271045432629f81cea18f1f341b0c841119224ba0e8c67b0ae5071e0e88501038d0d7e1b0857106bd431630286690d49430e0cf81df042543062f98656a17f1a3434a85d8a17b078c10650bb8d921b148474e958b1e14642bb85a49c4b02e405e85729be73894018802b1be5389674a80271c49) (ReplayFast.packedGroup 6 0x9522d0c58f0b4107e62ca81f88b47163c2d152118a5e162490847d18b261f421e5c58b079546862cd91a0a463165c91852ff8a7e4bfa936c22724d946462cd9190a26300dc898513f847e44fa8a8c24122a144a611f9128a2e709048b953398c3243da33cc2410cf143462cd90d0a1b7166486d43d3876a0f4a388c4c70e21058e2648162849b08f41264261847e0982131c23f04c516d62cb85b48b67165c2d945b18b2e16c22d7c5970b5d097e11f825e84bb08fc12e425b847e096a272c4c309c9137e26184de89c7130c27144738b3211ca2dbc5970b6d0f961db83e48567090415944758b3211d2238c59908e111de2cc847688f3166423c47dd8b361f723eac59b0fa91f662cd87d8a66f067486442118b3a0842105c59d041542f62ce90bc841b1674106420f8b3a083a3ebc59b0fad1f6e2cd87da918f14d44635295870a4a52955c79925554a1e1c09286a4371d8490d515b847e456a867c535219d430e2ce90c2a66b065c0e453338c421e0a109c59d04254cc61ee8514a65f07dc2a8845ea65b108c22747818a76193c3c0530f8076028a3a0c14701550f2e2618741079546863b291a0a5d71e648b544dd8c561372935c68924c148f63898786a3ff072c0e7817d24d147a62ce91e8a39f0e140d2832ea2d30eec33f844c918f165c2c284a90b61224e9758892915722c449048958b2e48f2415c5f70cb520a60ce81cc904f1d6c3c287890e5a4672412c58f239e231c46188c91216243c413930e8ef3163c8ff41b780f618ac0db44dd898601ec295833d22d213d427881b9105220ac47b88c9112a243c1fe877d07761c4c26e41b78a5605b493e8779115613d448d8825036d1de6295871d24fa49ac3bc532b81da03c4011527d8a56160493e530f8a560cf403d862b261d4ca60cc924c8b4b163c2d25327865a1ec28b4c4c30a560cf431591690ef613cc486890f11ee232444a882b07fa06c41dd816509bd45a6295833d00f618ac0dc91690ef54c962c2849708914c8e10c91d0a2fb165c10c917ca643241c3b9531f830a4a1298ec595031e07e298dc47d25d94c6624486dca2770594909489da276227298bc87707294c563ce879b0bb14c4e24d8448a5a7242c44952a9a5a61e0a916d22d0361220e39c92a8906f220c41b53118b0e493a987d2f103714c362c3925ea6171a6431086fca6130c6c0e54925924e164c49287cca60f165c8c8486592022192982d18f0ef54c0e3af93018e721e128f6d1ed09d613a486352ff8ebe1e2297ec7390f05493e2cb821d249d485e2ce83db0942485a97dc4ab0de9138629984e0a2d716741c5916aa5f3036401144d1897e134297bd2b707314bd63cf836f23b14bce2c392c2a31716548c552f189ea1dea977c82f10f14bb61eb83fea5d7242c47952358a6248d28d1c57f23454ba629f8784a5cf08f419052e58f12184428a52e38eb61e12970c04903114b1e19092c706454b7e43487e9800a22f43f45187870e461a96ec57b03aa48ce2ca923289c31d1427052db86be079c88ac24122294b662f885d8a5af063c0da51958b2a465296ad117082946563a584f5232a0cba969c6e10f7d4b4603a81b8a59f05940f652cd85fa0c8293cc59b24f14b2e1468e2aa59312fc0b284d2a58f01241264e35905e2032458c8c91161205644188149c533974714826d1c694b16493889ca5871e7c1b787390f814b063cf836f23e94afe01d80daa57b161c95dc597043214e42d95121a5761b72407c241224106ee4078122836306ec27581b0a577477447752b98aa615140f652b7836a4ad6915887aa46b130c91a5211898648428bbc4c322ed4ace315852700f20f5c24083fea56322041cc48f591ee23d2957c5010a261e12956c58d0f79461e17e918687970f2c26e52ab8b361d6c3eb52a98f7e4aa43c252358e6e48d292ac51f24a91386261858b09c14a8e0cc859d042a082c0e781cb01da4a8a954c68f0d1248a2953c69d0db94a962c687c2a54705ec93452a1918e232443f8398893f127c86a529f82da07b28c6c59523194a7626184e092331ddc196c32d12314a6e8e08878a18f164c8635299a4d61dda8e6c593239949f625f816d24f94a5e0c3817f00454a562ce81a503c6084a949c62507fd4a46288850f065d4a3e0b28322a51b108c2b9528b8ade1142928c58f0af21e3c928516d86f2165c8b6432d9236241a195c32b0a260cb2944c83511922482920d2410ee5431e86381f8a50f1d9c92c5285833a4a0e29981caa4b3166c92c52818aba157c1b1527f897e49f638e84d2a4f7189436e51d18b3a474293cc38722d949de2c0852b0e3a47e28c5c1f923160e5a93ac46b020146268c48394a4e7042c1ca5271870e4752937c09d21d149b62cb924ea4d718dc483526981260224011526785ca0eaa932c74f2369467e2c785230af2467a931c9070eed22d649388b509ed49863b087650bb1497e2cb84b50a6a16ba440c8831101497649688a191ee228292dc16d0e3a46ca92cc7990fad495e03b81b8a29f1d148a7525582da06d2929c5230af61692928c7cd23be1692927c4bb0b6949362ce8389217913860c284e0a497149c312877aa4930bf419145a18a4212242d05247898e15ca922c6130cb5490e7128022a48313c41ff523f8ebe1e1291ec585095e16ba912c36d244948ee43685bf11d6)) (q (ReplayFast.packedGroup 6 0x2352a34c3790745519e16f83a2a8cb17c43c154638e261634912406f91ae01bc002538786fe0dac9c3538385fa4e0aa30c005111e0efa438c81710e20ddaa2fc6712269464e0b6857f03aa464c3bc40ad815a1182a2ec55b0b5d516e1b88739074651543df52d1867a4b42a2cc0bb0565515e24c8474a61f017498754558dde1e0aa29c3b90ae551463008748a89f0b841d1544d86e60e8aa25d2071d2951260c5832ea88f0eec22554458aee168aa21c6af08e15106306921c8f431f5c3ed92e30f121e8c3d0943f8c1a17cc2ec467b8cf6031c159543d8a0213fc1bc91d4a877078c96052e185fa4b04191832102be4b82a1cc74f0eed50de321864d0bb150d633585d8a86744741af489b913622341df43c78c9a0f1c208543185fa1e941b1542f8f1e1d3c3d687730d861f2aa16c33d0c4e1df29e6c0e3279a091aa15c0e303ed50a6126800704bd414682884cd1e6d1ace35986b10bb1509e0f080f7041550960ea81f8a8470f9428a53d1a7a207daa10c36f2491507e32984b508315076a04941ba1be1692a0cd2070b49505e0cd80a6a82b02dc06d54138a1e1062a08c3db08e1503e8f48912a69720bc8e0934aa81b162490a84df0e260eec900540b917a4b4c900540983aa07b2a03c08d03364f62935c68f24d5501628981caa80715bc2275401808e17fc1e953ff8a7e4ff63288788a7f703cc01153f98ca21e0a9aad35509a54fde1e985fb089d4fd60318262a7e71e7c9f8c36f0f891af624c86bc8ccb19942aa53ef91b218ba9f6c77307da0fd472d53eba3de168a9f4c09b038d4f9e3cc93e58eb61f529f1c09b039d4f8627e851103994f7e32585d8a4834b4c45e9240a7bb108c23c53db831607da9ecc53f03994f5e28981cea7ab228446253d38332073a9e8c4f308bd4f3e34e8461048e13cc9e6c55103ed4f2e1b987d6a7934774962878f0d3a1f2c2788460a78f0eec3899208a78b20bc0f553c3871608329e0c60d0d714a6694c84d2a45f01dc91753bf91561eb29dec45d24ba1f2a9ddc18f01c606cc9dcd22b26e54ede289820ca76b0f5c07193b526e546c68d884d2a76b4b4c1ff53b38ada11429d8c2590ed2187a9d7c04101494eb606e8212a757016405253a98f1e4e6e3a7939aa74f0e249d2c7a50fad4e8e3898784815b228441f406180c202b29d0d3150ae54b2638992c8a73f1e3c3e5539d89ea1dda9cdc69d0f954e662878788a72f15b422793958892011c1e953938086036a9c8c4250bb14e3e85f842508914e363b1938b86021c429c4c54f0f95249e2a985928d5314b4493442988521aa4238538783c64e1617e929527070d8c1af87a922a14e063c7937f8e9e1f2a9bec35d0ae54dee0f18212a6f300ec22553778b961d2217fc1a105fd4dd60609114a6e720f444f8914a45f189420083ff077613cc27881b30ee605949175371899a1dca9b7c67f0db54db63a78592a2771c4c89d536b87b611ca9b4d3150f814d9e213844aa6cb1d3c928536387ae117a920c71d0c4a49029b0c5f90d2d4d7e2128572a6bb14dc2db491b834e246a9adc5370b5d4d660c781d503ed439e2bb871d1d2a439c26753578af616940ea88bf18d207da9aac63711821692949c3d725254d4e0cf8022a6a31d3c9a7c78f0b254d360f1820aa6974ae43d851b98a7619548dc8416a69324743d842ff85fe058a9a3c42308e1498e28f871d0afa134c8d9863709ea498a9a2c55108bd4d0e2d190e709a54d060cf8162a67f19d435c533d86e6084a997c7990fb14bc63f4889aa4a748ac45e852b25e249528d8d1b1036548e6096809511ed48069008772a45f1c4c27252238fbe2062900c4f107f147fe3cc87d4a3f30bf419551b98a1e1e1a89bc37324a1448e3c383bb0c420fe287fc42308e543be3af8786a1c7059490a50d9807a010426f405f834e017c28a4c67879e4822493c5830b5d246e0d08022922b164499749138a6647fa413c53f104d242e2c7922e9213163c91149038b2a4802480c57f23f120e62c7883891ef167487748ed897e438a475c5772371239e2c7923891cb16048c248e18b1e494a46ac241226d234e2f383c288a7090422948cf84e243fa433c23b10cd232613c8c668fa7090489147cd8a6643620fdc59503f5093e11b824e8b53163c2d442f784760bda17dc23b05f50bd611d82f484a308dc12842af84720aba1dfc3af077d0ef61d783bc88bf164422f44d3897e134a267c4bf099d169e2c785a68b27164c3e641ff8b2a07fa0fbc59503ed07f62ca81fc8f9f164c3e747cb8b261f2a232c5930fa5118e2c8846488c31644231445d8b221172123c59108c108d611a8246902723244094835919220d244bc8c9112d1f8e48087e28feb24043fa4817922a205a443c915110d206e48a881a908f245442348cd922a2392408c8f7102113de48584f6917b242c48447ed92361fb20aec91b02b91556493855490eb21d447648bb90ea2382453c875114d223e43a888e884322f421048a5917a2292403c8bd100d1fde45e87f68eaf23ac3ab486d91d621b240ec8eb103922de48988b68fbf244c3ef48b99226239a400c91310011d5e48187568b7f234c2df48b7919a16fa44dc8d50b7d205e46785be8aab22e42aa47ed9176155227bc8b709ed108644d842082bb205c0ae40058fda00123f1c7e300094cee3038255846e) (q (ReplayFast.packedGroup 6 0x154aaa5567852a0174ab2c61904bd558e2cb859d028a08baab0c3911b85557e02a8254aabb16642cd86baaab71b2caacc6050c61552e02b95548e0b166c2ce954b0719056e382815b03b6431aaabc05704a955563058254a677015c99d555383aa15ec0f55551862e553e0e6822caa9715942b1954aaa9b1e243c2863923f5549639f9524a88b1464a22554b85fa0d9aaa4c8bb10a9551e30c91289b7b16642ce80c100c604126c8cd911b7a36a413f8d88aa8b14e42d94daf8a7e1e226c8cd911b5e0a0c6c24d9184f60a246c855438a7614fc05455418642136c18f511980660efc88c80d4aa7f01a40318472aa7b19c48a8521f8cd61864371921eaa7716342b95539810254de44787f8aa6b14e41119230aa670f5c23e845eaa6314c42c5873724111ab635683e108e14e862c4842309321a441e78448a1cb03dc872440b8b1a4e82020c40b0bea01041e955258a7e54560c29214aa27148423e85a2a9df1484a7754f18a4216a29eac06307613ac629386252815139e241869d09ce1f2c27484f10b464f5422e44e7925a24bc450920708ba139c2d14e4b8a66024c0c181c89c5b3a9c7ed82c72085389e3258786945b04e40a3844a85e70db4179879925490bce2c682f2932326447f38fcd04ea389a4c8c99104d20a0471949919c9609ac80442f39c5a54942e9801d05661e641b687c105e6253e189835e85e70db471695250cfe003c00e82f3074a036c09f83a285e71e641b691d90b3638b4a9283b924b214142b987c1076a174c17987650a2613fc3ec92ab089611ec75894ad05920e948a783150296253c24b86b8929f1a64a7281cd00da2754a78894f145a26442bb851901a65452a78c52329e228ac4c7894d288a034ca8954f18a4653c42d4552f91ea2312a78d4f1118938b6120836d04860d7a5b7cbaf0c4e2dba5bacb750c4a2dba70fce1f04fe09cc1458e1c9c3f387c142826d1c5953eea9790489c3f53ec70f552f9fe60b04760552d9fde3ae41609040aa4b0db43cc95250b1a1a543e15019807a02a27f1c4730d713ac67f1901905763ac2a86d50d1fe554ae7f682bb1d6d54a60a58faaaa4b0db492c87990fb254949305503aa52540c75082bd1d25540e15f9502aa533aec7f882bb2049549e75b9021057e4222a92c66b0cee538c3e15523a9c61f02a90c00900320622a8fc00700260622a8ec6e122c902fe10080bf01f5546e0e080a2aa33005400b9260aa2f17f412653438a324d0aa8ac5a32a270494a80c8151195521628c948485e70bcca805511aa1a3f92a87c4970b5d5436760950b857640a2a84c6252125541e1129306aa0b3fb475b82c1207d540e1638fd4aa030db43cc87d925b60d8a9f5c10b02324fac0fb54ff9c4a4e4a86fc82f03d13fee86f81ee9d333f8474c82c51ff553f60468022a9f709e47e353058a46189c98285a4a7eb3894a6b80da83e718649fa41e983d2151c0f954f98a86168aa7bc501241153d607b8022a9e7012402684dea44717342e986b88763098c3b286190fb907761b9869921a105e6014931d03fa15340ea81dd03b6014c27b81790762488aa78c8f50db553be2bc85a28a9320fc450883d0b2a038c1eb84f70a92117a9e2d3c5107553b629581b4a9d714b42c185b2a9d3153c22e54e7a3ba1f2aa72c1e30455538e2ae855f06c9538625c86530831537e8b88262a9bb10ac01151778a5e45daa6dc2b30cee19c437d54d98b92195aa6bc043008e137aa63c625216543b6a6390eca65717c415350eda6560846a638211041e068c87654d5812a022c01154d3816e03faa68c5250b4946a63d291a8874f086c1bd83a6a99f15b422454cd86f6078c1b154cb83c6083aa64c5010a22105a079c3e301e611caa59c09f2965531e0ef819f04194d562bb9354a683077c9a054c586f6083a066c0d10199530e318808129831fdc46f54b983be15caa0fc535283d523e34e87d0a6a7068c9a953b78b0a52e2910d3b70b6613fc2809220a76f157c2ae8383276e0e0c3eb48918cfe523a1fdc89107f552862c294a0a97f18947df54bd83aa4c72a5dc8bd0ef552e625885b4a96f14d425a85b6a96b01b420941ff815a07fa9ddc3d7277552ce32984b9082952b6a5694b529664052a5ac2b505823a82a59c2bb1d4d52b67ed94ad1fa952c615a82c3204952be15e9042a95b0adc74950cb831e432c98e53bb80ee4eeaa55c5450b4910368ef85a28807103420185148c2318443078514a90f521c2d148ab91564612a54c74f19bd529e1b1867906bd529600482b2a947128c2da54a1895e16d2a4fc3f51f61399e7338df7022a3b72a4ec48f0b4d526e291941aa81315eca04546f8af651bc47054998142525e0ce90e8a4d71f5c3ec876124d647cca4ac7430f7d4e5e9868587095e1a4c9cb91d8a9270de41b582fd2501524641781eea91f1a6437b548d86e21efaa45d22b24a9522629b8894a90f249445f5485a3de5112a3cc79f28f146fe41791bea90716343498448a9030db4a34547f85c251f61bd83a2a8f705b4485547986da4762a3bc71d0eed51d629d864f082151ce11582e5074546768ce8782a8e3184c131546f918220bca04546d89660542a30c0090149476e29b923ea363063c0ea851f02da15fc8d884d3115222cc634883723b607da066c0cd28c100164478004a8d7011406d48d58182) (ReplayFast.packedGroup 6 0x2dd299ac53302fa4cd20b1c303032e058aa02c4ff280941ee121823f066141ce0ce95c1039d3cd681e9047099a3cd279cd07b1e72133483943df87be01aa70fc09d1c3e56c2aefc0590076029a4c3c9871312008aae2c97f12fa008aab8c18527d1021e3f385be810b021400080868eeb1dd4274877ca7c706749f151b58e9e0dd48da536b89424daaa8dc4fd0b6144163be910507f152be25285b109fa1404239856f041550c611f9570a5a314ac968542d8a5650b261acc35187500f601e951aa68715dc9a150e7856a52ba260c51921cd10861c3943082bb13040ae43b3876610828d7c1d5235d570e2cd95c4aaa30dc4ae1551d8bfe5542987c295261d543e306951ca1cb1614a87442b88564392aeec53725c54f0e0d293c2a8770e14a1d48d38066234aae6c1992b9955862969560aa0f14e4a835221843e4882aedc58726b50f2e29783caa29f1e7c1b7914ea4370c1490d4469a2021aa423491270c2e12d435c525b8b02496aaecc69d29d21f3aaebc78f06ea47b2aeac84103f5537623b847507c65372ae9c5a10912574646295cf91ea1b7aab6c2fd04960924ab655cd842e48da3ecc7650ec248748f987d8ab9711f41eb845ca4e31d9c93855c9833a02843e6470b86520c7c3858748aa77078c2ce879f2a75571e10a8199039e47a493455c5898a0edc29f875b0a29570e39c87beab8313fc1984e1f8b9a171432e8e1f0cb156fe04d865aab7b24a48e087aca64b0ed41dc9324ab7714b42c19208ab670ee42e983b70b9a1294ad94fcf876a0ee42c284b1089138ce1da83b70b9a171429a84b70822104c04f86589c5338cc7148279050a3f3aadcc5370b0a16caadbc4ad2b4156d61da90a58a66061426f50a3a146414c36390a4ab671adc23855998d6e11e2809c29b04993fde2b887c29cbb276c34e89ec9c673974809826b1fed387e25c95a0919f387cacc88cf1f9a09f471955b1876a0edc29e8416a9935324874552baa564082ad7c4f503f156b6007801d01b656ae2599482ab530d5c2b955a78f3e1f0aad2c59b098a0edcac4c7672b11568e3cf8572a9070ed41dc9482ab430ed41db809d0a7a104aacfc4a72b3556761da83b90b1a1a4c228559b87720edca2155999c3e390c7ee826b200951d61da83b728e9565e2bb8ffb2889565629f9302ab1f0a746c2558b8a7e13141db875f2b13067428a5587833247c2a42d48503f155d60d28332aae71ce429f92e2a9db0ceca76556d8656095c12c91412ad743c41b1489388fe4bb444986deaac703bc2158472a77f15f49df84d2aac3160c26f555189b60f4a9efc64127bd240628f89008f4314dc3ad87a08f6b0b5436d47af8f5e15143da46db8d061b6a8f7c5a723de07ea6efc5450aa648ca6d6c3d30891368e6d68ddf1b4550a62e982b29baf279c4f585d89b4f184c14785f7285136861718c328e0b1c146e94d89848609041b34d578176203a382c705071e165c2ce8d571b4235fa6abd5510e0a0e3c6bf8db31bae36241a28d571b4e0c5c15a8d96919308dc464530f82764c3aaa7c05d014537a62e482b29bbf0ad46c64dc3808a545a6dec5c30499368609f822e9b0b17dc6c1c0450499355e2cb850d0b3a13ecac381ca9a8b04e411747bb9b4e0aec6af47058f7635a46ab8d7f071e55842b285630b3616746a28d832b121c14aa74d838b2e14342ce84fb062e08b4ab6822e9aaf355c6bf470586220d9c6de87050719355e1c795750f7604cc6b44d55826604026a9c61304b9354638182fa9a8b35446a28d531b0a0adc1a28d829aa70b0415d83451b4135466ab8d53056a356c1a28d549a8b35146c64d4780220aca6a2c2c11b591eee6bf87bb1a8a374c1a28db31abe0adc6d34d459afe0e3cab18d7f071e55d41c78d7f1ba6351c6a285970a1a167427d8107045a06ac0e6831b1abe37a46cb8d510bda00c46ef82349a8f15942b1958b2aea0514aa7831106ce4474ab94d459ba609941c78d452ad60e3cac58d471b85562e2cb850d0b3a13ec18b958e9a8b0e3c2cb859d2b1608b46a2850d09f60c5cac981ccab17562c6d955938bee564aaa7c5970a1a167427d954eab270a7cac8c03f0499560e14c9582ab1f08b4ab181ccaad7051417347bb9abe1eecab0cdd72aa355846d94de5813608b26efc0531093563c42447bb871e55d408381451ba655446e18031071e354414080532ad601f43f98847046a0b1c15d85db0bc617b46f28da71bbe37a433886ef0f7555ae2cb859d2ad5563e3fb807caaa3365c1c785970a1a167427d9550ab1b2004074558b9b860a246ef5589825a55d2ac3c22f02720732ac2c61304c1560e309805d04c11c16285850d06660cc41a88704a3eb1a7464f50c58c32097217fc17b05fd36a634e8b7c9b372fac64080e3151d36661ba8c6c9b23115c8624d898b2e16741164d818aca158c8fa4d4b807a029a6a3cd510502365a6a2cd911a8a352c6d482690502351a6a2cd9104ca36146c4826f050e3604abe8d449a970994133827b04fa366cabe8d4a9a8f09946c88d992afa351aac0c05d04bd55fe02e825aaafb0174abdc61304bd30d62cc859b18821a7461a55798212014c03e5577909e552a8a6d14d2a9555d62cb859d045d55ce2b285630a16166c286859d06c60cc41c6557184be005c2ec556f8f1e47b2ab6c12d039955ae0d5822caad3)))) (q (q (ReplayFast.packedGroup 6 0x5d458a563f8a8607bab13c0972c1706040e34dbd9b7a4fae0ba8c7a9b7b05d45e1d279197d23ee2589112916f22dc47d4b3b82ea32c2529c045017636f41594179993e038c54e4175871e07d452981750f920dd47d78b3b02f20e3259dd6431262220449491c1105e1e3c1ba81d50b0207bc1ca8ae1858a1eca0bcd643125e481cb3a89290c6e05e40d5931f15c2466c796851705fa2f0c7ca857d0e3a2cec2674ae182ca59cc5e14179ac8624bc903967505fa3e5411d817915c149ce259844c963f59041c9417594a605d463a817514a632cc8c38b1e82eb2c7c29185792cd62304465882f110205d49398b9903aa51bc0f7816501a62aa49f48c4d0672589a939c5232cd6232c44088c1105e22fc6348b7728de05949f58339280a30c49f48a8d168a49ca9f5cb770a4659aca378165119622041c98373280a4e9240fc86702b2207a0bac5232cd6232c44088c1105e15e458f931f033a461c17e8f9502ea0754a3781ef1f560594a02832f06e60d141ca87eb856e3dfa0bac5232cd6230431b8579035605d4b058bca82eb219c0ac88690fd605d40b9803709812c7e5298b1f18ea597458f8b050b020754291966b118220bc0f788cb1102230c91588bf18d20cec0c7839922ea4fac036963f151959765bb8b1fa9e62c7ab1dc747079e13928dac7330e212c7e58f8a5305fa49e47ca8b4f236a2ba259dc037167546d6291966b11824704417857903aa51bc0f7815910ce032c01788690fd6034c0bb8a5d0e3a130425991690f5d2c8e211849b089d2c7ea798a53236a2b54a798b21164658ec2c08b1f16422c8c291966b28de1a0c16988c1119605948e0888122ee1ebc1cc965d163546d652991b524f253cc5a78b512d0258ee291966b0d061c74b1d88c0ad0316045a58b4f16a2148cb35946f05a61a0c46088cb02ca470444091770f5e0e645a0965d8ee2574a92dcfc51f7e1dc47ce51b5a4f253cc574512d91020e525a1c585095e16c259dc15905ea44b40b94a53967a294a40fc81f10d1294e92d8a5306765972529d25b2c8624c4440892f232e24b447a8929105e0dd48da94eb167612bc5a18a5324e62b7a953c2d1072949ce0ea858103de49cc0fd4b4395be07542c081ef03f60e5406580dd0592054a59dd4eb118e2cec2c28b49276e16d43128a5308f6125c16d92a7168546d62be871d236959fe6349194acf3034c0f7525bacf253ac58b8b890676063c92d8caaacfb0b4c1cc567b8d061ebaa79c33b1f39535e04f8156879b018c07d404f879a4364a6b94f3009d210642081f8acf33e7419d9678a20f441c35784a30ab61574238850f0fa959e693c8b04acef0acc1b456758a4659aab39c57d2c1558fe0ea81ef03ee0e64065963eace3140c2b9551b8b0a125ca8d9346acdf125c2d8566d879e56eab35c5790b492d161b993a492234ac44884b3d8b0a551259ccb3d090e123459c4b3d949e11fc5284a57967a2d142408a56a73b13ac9ce566985a61b6ab20d641231958f616d963caccf0cec96b54bb89ea52eab32c8f5123d598e16d8a8cac8321ec275964087f3189429388bd07f213c4925566185921bdab2fc8f5106559763a783750f1e4732b2dc339260959663579656a6631da499856578ece0e1c3ed48af8a4e22bab1fc0dd2c7d59561fe806d038d594e0ce9651814243aa3a1c7430e621762b27c7130cfe4fcab26c0e31615592e25186a8a4031f943ff48af899e22bc31b9103120e48023bac6270ee959261ba8b16ac8f0b6c1cc5645a1e215cab21c37526a1590645e939cab7b1c74ade563f85920532b1ec87b0731455e2969156a28b0edc8a2563ba3821eba1f5c3eb09ed58e633f87aea78f1d3c8e5477d8ffa1fca1fcc8bd25a61df49e383f8ac6f0b6c65b56178c4a1b7aa51c33b0a561d3c1ba9616a20f1abc25194a3220e16bab1ac4a501e558ce32986f8ac631894675562f856a3fcab16c5f10cad58ae1ba8ce29097232402a884aac530b4c656562785960e62b12c3290bf21c2ab11c71d0f61578e1ba8cb2836b1fa442941798676063c29585950e9e0dd43c785932bc624ac49789051046465c3bb9175036a1c740bc55e398d24774af15621a2e20982b0fc5c50b9a19623b5c5cd0bae1dac5ba561d8b8a173432b561b8c22195a89fc2a3227e0ab2accc5cd076e174c1dc9598a533147494c56198536580ab0bc777120a31a48ee892726395856207865eac2702dc07d561184b609740339170ac1f097c033832eac1b47749b655ef86fa57bc2d955cfab9e247ab05c51d24fd582627f8501065d57de28084ff066241ecafb55bd8f1e56f2b03c5c32c0b17443a456038c02360aaf6c2a52bda0ab2b00c7670fb556f6ade9350abff13ec2b953fb81de4feaafec4a708e957ee2fc8748abf30f8c23c55f784ae008aafac37d21a157ce1be83a4abe30df41d155ef89fe4e92887c59b0f4a443c1b2543386f20bf41d1832b28660c7aaf6c05d04c557ae11e831eabd318043e251c58c4a189c540510b800e002407d449d8a6a12748e2439786ea0e5c275910aa3170dd48c595e598d24774af255e785a20e628e5c375231a154c8e6518b8676472a1cbc74f06ea0e5c8c588770aa62492af2c3752bc74db42a9931cabc331a48ee81fb0aa64db2ae0c52b06761deaad8c63d0c9248725bac3b7098a14525b7cb6f0c56) (ReplayFast.packedGroup 6 0x1ea49ef90f10eba1e1ab6cc3b9076a114277bc78f0f6539b673681151ded3166543807718b15b5e3899184adab22dc39156958fa213c4aec55f9884657e2b45d6952d1633c2b4ac4892d295b4e2989214ada317fc22456cf802e00741db80fb08e54d169628c6901c607f40fd84f326895b36292966aace3166421184992ce24d1a072c0e50d424bc2b62c6992d895b2e21380c8ad931a543595453898a514ab63c1c105551dd619c8774a8a3514418f56c3ad862aac2478cf0ad8b189436b56c38916122455756c18af24612b5fc69309561122af5c2432bd55af624d96bb884611d2b5cc18f29d9437686e87b2903b207444556b78aee133ab5ac6830f655ace3419098ad6301b40e654578846515a9d0c4c30b32108c24c86ad27414a362cc928ca7a3121407192c518d2154c2a793d0ad5f0f4426f56ad8b32108c24c86ad0d7a1a443459246a79f038c9e756ab887e10cc238569fa1ae195a9e6d69f27995aa631896a7877e5a9644388daa79b12149e656a381c65a829b7c69926dd5a869e6969f89e61182468c68305aa1b7a439c8d110e55a7638e8772a823108c24a9410a9f320fc63488a1117e53e422f56458b321ab492353a1a7425912923c5d921e2491ab4dc0e327a1510e211849928855a66ae58cfcad171224b45541d8af65072b4bc6252ba5506e2bd941b2aa55a562418ceaa487141c0cd9242ad270f8428a53d789fe4f5aa1bc69d173947663cc91d8a71f05b4269442186de1082970c36f25c11cbe2c684ad013e48441e2872f082a190c9c794368fb31f643eb5691a4564b5ab47c3d109c95a3621180f2ad1711f467e5689857a3dcab40d1cd27174e2c1c94907a63e241a860d1a12c5a43043de445d8a861172b2ac33b16095476025951cac730b4c1ca55e5858e3e1aab8c2d3162151de244947688431d9c21054bb90720e52a4bc4890b51521e2c68c50a90b180c1e95477917e53c2a0cc87510a94c6631293188a97152c1c94823a83221fa2a5d18d297621ea1f5c33b031e149c2ca874f2bca0dd4863890510464c742a5877b22ea0fac41e47c5a71a42fc3e2416382f6058a9edc52327b5013e29e8183009d4fae9679212a7b721dc43f91dd240e5a0219ac243047e0cd29c5c879105e4ae21cbc2d90c4e0e5a98fc36f1f5549fe3a29156a4171cbc9c5513784e255a2682c36f1f2d0f7e12b83de99f31acc3ee4cc5848609041af4c518d264fca483d48700e63144a9a9137120e3312676c6bb1f85241e628953500e633e489b8d0d19da1c74a4b8cef0c4a147468289070ee61d3c8c38d10a26f314467c93eb03aa33b428e871d0afa01cc74a84c111820eec41786372382482c93f816527d21ebc33f844d095a4c7a67cc07319da4fac67c8c512a6a3212682d5350e3a15f48e09187230a344267cc4b303aa1c742be8cf91d2931469db807318a234145988ced0a3a1c74597966b1a1723048e0967a9a0b33b4628807315b252840ea84b30a3a1c742be8b2f2cd633e626088c1077620bc8e0920b2c721132676c07328ee54d4ab88d05173e148c2bc81d52cd622fc4608c6923ba20bc90591371a0e4f6c67684891f72126c67c93a91a1649e466153db895a02740a780dd03ee062c937513780e651dcab88cc328ee0674ab880732a6a34145cf85232cd607549ed8ced096622fc8ee8c69230e0bf489b8d0b232a143c7dc878f0f9611f434c934719f144de0ce918705fa342c1979195226d4f6e460882f0a7a52149ed557180e654d4b438c7f0b1214ccab881852426137c1dd8c850e26149c039966b118659543158c32acab4b4c45e85270ee613c4b2a5687830a45dab42c8c1105e5022b2ec0f32281525e04e9496a66b4cd401151f38faa486c8f956418bf617e4904548582ca5022a3bcc5129094f6e460882f117e31a42c081d5013a51dc0e480dd27b54b6e021818898a301cc6288c8a9147228c42181f698a34fac0ea927700e6320ca758c5088430e1c21082fd25b61f6aae7c5fb0d2d526628084ff23a94f762c4857298a301cc642948700e631446364da1893643fa628cda100e64fac0ea857b0ef22304417920b031e22fc63481f701ba477496e837324f23e7419e8c5127ba07b40d78e1b05fa0a5419553dd81ba054c24d8c87191a4ea46404c5198aa315c17e93a90f1e4dfc9488c510d324f7298fd31f18fd368603993eb03aa15ec3bc88c1105e482c0c788bf18d207dc06e88c3245614ac259814f00da06e419e8da102a5521e0398c8aa90b01cc58354778972482c0a752338ece0e1c91953eb80e62de298fc76d0cbe3efc312862b18a948ce8f987daa0e7172434b4dbd8baa1a5a4f4c3d108951fa6399938c8fcf15e491946238a3a51da17ad5cf0f5d056e259815681c31a0c36f40df872a4bbc0f74073a7d6590459e82f52c82526498f8f9d067636f41ba874f02ea3ebc17e8f950476056c43488610fce1fdc42288512cba3e2c31182650e9e32c44f48a9d19523254291848b1d2a15dc45f948723ba57842a987d101be0384a42954b03263dac3f4829500e6386a311c265020e026c70d9073010a0a5c1478fbf1eb6188cb41c02b046959767d583451efe59749f48317056a3d6ab40d4ab26d9058e0f2816285eb05d47ce8339187d056e17a815b05ed4fde9fb844aac6f58dc54e565d85a22a72b20cf9d0676)) (q (ReplayFast.packedGroup 6 0xcaab80c5e12e0114260f187a507120d92202c50909fa144428186110542101432d57ad84aa55243174df3805a37caae8c2db293a123cae857ab8afa1c7493251898f1e46249b657a9832e05ec8f8522da45a1692966cd7725995e9e17e837923f20d7c190911d07415e961b887450d5256ec21b87beaf4747943bc57a1848609041b4579f85b62a6abcec2cb18755e6e06180feaf3339f40848e0a99f3487467c55898b365622bcbd7971e993f4e15f8fd2a0e7170483957979eda0aec73e5795ac0e4d82b41c5ed2d05490e0cb9242a31b0dd40ea878f239a13d48c65793870a475abc8c5850b5d5e3e0b281e8af1b1d7c8bd54b1895e1aa29edc7130b0e1e7c1b787c0a2bf14e411193e2a1cf4f6c1ca50bb8cb619643af915ea12b425485d90870d86422284ad08b21221b3c84a4ff1827e04ac1054fdb9fb652c487390149fb73f6c7f882b91fa95dce298858b2ee55e2e8388ff304d24042bc4c58d1c495e1e84e877121255e161cd839d1f555e0e14082751f9552561be82f28d1f1a3ca4a41ff87ae120407181fead47121cb515781842a4ca2bbfc2190b6d35561048d54a23f0d0488f8d50a98b087ca62572d8d3a5cb49d4518f8e9e463abbec19d065d59be2c2966ead6b1604b5a556b86f247540ce91f90ebe0bf4a1e836b247e0e943c4873d29ca184cab5577b84560e92bbcc5370b0e0dc4aa8873928ca5dca441c53f11054d9629193649047208c1ca48b7916e1c921cbc339072d5dde9af85d8aeeb125cb5d51d58ebe4752493c06904bd2426b8988be907321dc484883923ba13a449357738f821e0c3c2860f26295dc63a7833b23995dbe84c976d9fe65b4615e9028a72f12bc34985870f861efc9cb856d2da14c5e1ba87d1262d5dae28384f903995da634885d8a8cb1cf4a32489b875e226abb3c75b0fb55d9630991288e4f17ac39357638bea0f4a47ec3ef077d16de29c85b68e4f13341e088fd0e4d5d8626683c111fa1c92bafc6c508ae124abaec5c90cb545368a68234aeb7004400480a6aeb33e2c776810b1d19028e008800901455d5e0ac8176aeab09a411a57539f563ebc1cd8f8aaea315c4109490386ea240a25bc4b72e9f14d42d7574d8446551292bc52924ad0e0e1c182f2ae97077c105574985fa47e4197861b22515d1e112954488cb1294232417d83360854078820a809f027429e8589078a45dc256804f082605f48a280d726cd505e0e59417038d5d16377865e903b05dc40e83c282e705640b957439cae0fd484240138026006407f57418d961b4485b5685ad0a169ab9fc23d047e0a8ab9ec57b2aa620bc46085a6ae77148c9ab51ef83aa47bab9cc221013a071a330c21d0cc15406a808120a33346648ab57378712078c9d290d10a264dd41095735909e2184aaf85bd05f55cce2f083f5010a5cc6a9b83bea31f148c31285a1231e1dca6f3c7711bcd5cbe82f877120cd429e853905f0d924162853c6cd0d96429ab96d25d08c15cae029802702120202b94c5dd0c0e0fdc3678630ae4f1784b8288c8ae4b221c426572380b20294749c00901fd38b67168e92ae4313ac27983feae3f078c3d2921926ea0d92b8ec21d24614f561d893d50346084a0d6c52909e606b41ff529d8a664a72b8dd3070a0248dab8cc3791aee0bf41af832b063e0c8412c8257252e1d1c39982b10bb135de1bc956c9aeb35d46bb8572924b1e3c1ba81d510820e5427a8924ae2f461c11457158a4616a2b89d2c523ba091ab88c57d2dd95c3e38e94a2ae1b0dfc1d2570b88e211d41f180faae134454008825ead37017414880a89fb33f647f382731f9138b6b4d8e2d05823aeab4dc2c705863a9a749cff11d2638b2a11d171284552be9628c692d354f3610c819926994e26050849c91470e1c3d044ed871e241a22cc4ed08b21fb2123c461048e13c49c4446581ea52bc10e855b0abe11cc288820a88c71214b5188bf279a228a0fec1fd03f613cc27a85510aa6118c92e8464ae0f1e943ea5705909a221c1df5703804e1774b80c3f5077d5bfe08396c319de123468655c783aa21029aec4bb26b94a8e95181df2b8d5bf63ad93feadf70b6c950949ca19705b486556f98e264852a28d45106455bde0e783a100ba0a5412f56f58af61692b79c76727495bc638e919eac1f0cac2e587632c1d5bbe0d3832eaddb05b448144ef86ea13ba83dc19d0ebe41ea277d1dd18d213bab51d2c518d25a8a451c5a70b52150c45156eb8af2169ab50c0e318d24b149a283730fb61a64b504c678e76319ab74c243047e0cac4de4c678a62319aa57c21d295d5ade28c96b6abbf049caef540d8a4e5032ab6c23d2ad94fd626193f4a483146c92055d78af2575a2a4c4810a91502e293940aab9f573c22556e78dfa10dc37b467d884a19f2b72c57921b94e6627e9398adc70dd434e87d0adc3038c64e56df86ea32aa451c4eb11454f362a385a69147038c4518246922b038c24289150b4e0dcc45f87dd18d24b1434c93ccace31abcb38512da25a232ab34c29705dd53e60b288eaa44f0dd491344ef83f607f42a984ee922b12142d39345117d18fe31f83dd0821239e24280e30a42239c1eb88bf29f24b1448a54ab890659a2492c92510ed1f4663491dd0f9e1f442a995ae92130dd443b887f1212477490394ab09dd3a4e1628e92adbb1d743c456db8f4e) (q (ReplayFast.packedGroup 6 0xf047008f1d0e060be2469ceeb1d9e3b7c319c771078116f67d585e700060afcc1182650b7a0094016803711a6381c3038df71cee381478a813b3042505476b825310aa22ec319877106363d626fbc8d31c0e181c13285e7057e0ae414d83191c1e37dc70c82530ee2606a469c2650bce0afc15c8f4d1c160c641488e091f123d7c7c187710c0e606c12945bd9f56000c15c98231db616f430388d31e9a3d7c14883191f063b7470548d39db6181c2de8fab3046381c469828f1ec60c6417c8f6891a7608c00182b9057e3eac76d88d30c0e381c02985bd04ca179cc1083bf111e1fe404181af1e2a0c6c17c8f5891a73c647ad8607051e39e44698ed89e3316f47a68e091bee0c647c18edd85f23e2276dc2651f56179c00182bf0572608c78c8edd1e9a38246fb83191f063b6c7c44edd9e323b741328fab0bce3d747a598189ebb608c7ad4f1984ca3c647d585e700060ae4c1182532d4e09942f386331eba3d3418c8f830ee23e227aecf5b1e970a3c7b1877106323da2703cf4b1c0e0a3c7024f4b852a0a6c7a44f198bce5c1276ec62d00060afc15c98231bee382414d8e771dae00ec09d94149c133d3473e8edd007e60d26fbce051c1637b46fb88d3808a458a392c84f2abd18b61fa802d2e4d0f0601b85e707821c9cbb0888d0d0616f446f862c8c5f09dc63042f98ee2179c016828d077e222c44687e111be1c8c341863480073dcc0018f750bce18bc1f3982305f23d2a1e0c03707810be617c8317006e3c62001c62f07ce608c7a58603222e09947b887251c12564c80982911ef23db47ae85dd0da2181c3188f7311b20c64185884f10c23df47b7870300051c967b898231e961c947be83191ee51c96c118f4b009a445c132862f07ce19fc3928f5d051e0a4cc078f6d1ef2603436887711ee618d418b88df1e321fdc01481af30491c96c118f4b222e099431783e700aa1c9478c8029035e020c3f888211ede0c2c7b9482182b25cd2392d82311a63d2a317d8231e9619fc3178e090e4a2084132829d051e3de47ae8f71290a3dd4469804d0c065c047be877107a6162494e8f192da606bc59f83f71eee10e4c0a830b1ede5c0e0ac911eae03013430183d3099654741898f191ede00a40d781592eae5cd440c54858e4a608c7a58821053a3de431785dd1ee638241fa802d05f13b6e3b886331cf7236c443878a85f30c5c18c8f191efa0be41e04821b0463d2c33f91171eea20847bc85f71b0a0934c0a804906323c647be82f922612086c118f4b1042234e18b8f72904318bc70498231e96445c7ba83f5005a19fc78c8821302a39ecb8182f986320be47be4821a22e3dd42f396031efa0f0417c8f728e4b18bc70498231e9619fcc078f6d301a3dcc3928d85222e3de47ba831707ea0a2c78c8f71038e06bc57f4725b0463d2c7b983170e491e2e01697008e4b0994c118f4b0cfe603cc0680451ee60c647be85e50c5e382478c802911a63dd4a4284cb06163dbc7b881590e0606bc0bb881910425cd43c58f5d0e4a0a4cc0948d3b0463d2c7b983191efa234c17cc2f906163dba469d8231e963dcc18c91311ef918bec118f4b0cfe00fcac98f790bba234cc078f6d301a1b447b983191efa60cc13282911eba3dc430387710c5e236442795571db660d60939414b0670c647be91171eea0c2c18b8f6f1e3260c617c913091a7608c7a5803f0cfe404c14d86010c063df47ba982b302a39ec185831711a560ae09d982ab05f0294c16c01101b560aebad80dab0530a5c922582782b235428b1c0b722c56096041808500a6041ca0a8edab0470af47bf58219e9e0af47b85815b02a3a0ab44d6891f4d5eb630397ac91a73c647b784cd05f2234a809c03f2025607e7bf82bb1eb560767b982bb1ea1606eaa48632b0335a9c3195817853a1e0ac0acfa7057e3dcac09c7711ef16046c088e7b056a39dac08c2c1056e3d2a3f5ce8d0fd63e2ac07d80f058a0afc7b6580f9ef60adc7c3580d9cfa3a2415c8e7aa193026c864563f81c6075406982d10242202c40694af105e58fac05c223120d5c86b909256ac4f08548f4817d2c4e008ac04c16d24c552ee0ea857b2975601e88b84e2b00b08748e847d186ea1f42123c843126220fc45080e30d3a091a038cf5f1e9a09ac705406f80e201bac01c233045e06649bd5801a6a61452bffc76706655ff61ba9188aff70b7c04d814c88c30f5c240846092132424a2257f983aa21041ca84f510ee21e48ee882f2572164abfbc79b27195fd611093e8afe715ec06982d12a015fc60b684d08f7b162c26187372a6244bc3de57ef845a241abf6c37525b95fae029819103655fa638e9354afcf1d6c9d257e5844e43f2863c18f03aa0dd4863537d86b64df29c7c57f271d5f8e19d939d29d94d26456855326915f861cc92b5a56a06c2befc73f2da55f762bf816d03d55ece32a97b2afb712049b157d98eb64e9abebd29724255f562c58572afa70754aeb57d1a5122392be7c18b18d25092be6c22323495f2e0f18199042a0832be4c67f1ded5f1e0cc821526995f1629f92a2af8707541ba81ef105a31a48ee942509ea4d3abe0c09703995efe39f929caf7b238419c92a0aa0354042d357bbad62048abdcc0dd0216084cbdbc37307295ed604d81cca89b0754a26931caf6714ec20c57b188d61aeabd7c243047e) (ReplayFast.packedGroup 6 0x4b9c298853b145e062405296a72da705b470156b982da2742b53c97300ee2892271c3b502ca05b42718a30ab5b11f42418a272abe28faa74c47d09062614aaf898e931711f44a54987930e262c2c0857f29d1261e2bc8986967b086459e4dff80ee37faaced5ad2b395a76a448a3e9f7b08547de5695aa26169c4b6847b090651d44b849878af615dc4c356898332570a25ac4b528e95806a4490cf1445557e25c9474a93f527c7df54e9876a53a2aa4ca3914120694a2955318d3a3ca2a74ca352a6228a24c3c3b5001e008400e8017130e54c44ca54b98e265772a48c3b50e7e56eaa42c1d528e3481496b54538ebe4d72a25c79f27715106298875f16e901ce116807289c714c439f84e2a84749e49d38e12a7fb474494a821501fd4fbe29984dea77316740f19452a76b488cb2b53ad8a460594bf453a18a465fa29b0c5832b693da62998f68a6bb165c29b8b74a60b173400b9304a6375a247a8530585be097a973c75f0b3a06945ba52c78ad2158c28a52838a424c6a69acacd185a038c69a4ff78abe3fda08fc1ef023e499e0e993aca4070a640e74eeb831e3baa8e9c5870b5d0be633182f8a35b19bc906490b8af64c1427a890aa303042c7825167809209328a2c51b0c4a5a726f6c10b1bd93a4e0038e92a27b0614941512bacd613a49a7511f8d3a3f0a865c21b1f55432697392c6a18311ecbbf5039938e11f44e45009854651c4156500185be0e827dec19921912426241869d12113ede17186510dfd3e66a25892e9f271a6406e97749f231e648604f8d883210541e491449f070f5c23f869d29d24dfa487c0770c4a1234925890d121e440c8b397209efb042ca484f7984d240e27bbc7312fed3dd635d90649ee717acb6a4f7186e25c327afc75f1ebd119e23386ba9edf0594b5c4f6d8ade11227b4c18509c53d9e3e891d29ec30bf48fc832f0ed25bda7afc53727f907f624381fc9ebb1cfc8ab4f59a3ba4b1434e84872d293d2e1c782289e57037494a41fd86ea1a7412380e303f93c9e19d98088a9b0dacbd34549843a4d72056c3d70d3a038c056942a89ef152427b854d28553c7629491ac9e330e2cb004f1781c612041eb818f2772495a78ac5852e8d3bae294807727693b7e11f823d05493b7619d8c489db715fc94f4ed9a256508a76bc1d512013b3e0ea9409230207e2745c4c9297107460e883689d0f3d9c1418f489d031d7431c87889cff480c0d94e3b9c7638bc1338e209cf31e6c89e4e7185ca086c1d44e3186da0de41d24e198442499a70ac09b045d384e00b802103522dd2706d00904fe4002705c00902ae053423581049c135e0c7184e07895a113a702c75b2ece51043eb4df784464d72624c1d50a3e432a471c5892741186e12e90c50c361f6a410c21f23a1206611185b68ccf15fcb7641ff83aa07fa1a4c5f10dc21a5a128c3470692452a0bbc66b0dca4d82002d70b0201000ec118f5b000a3ec462480030572608c7c586030616445c1328319062e0afc809829d02ee199c21c8ded1d023a1c7458e7104a239fa333cfb31f323e447db8e5b1e4a09463b881af2e0505de88b828f053a180c809830b04ca0c6418b866704a23c9c7de8f931c2a3e6c7b381af005205642f2882100aa238c3f8881900fa447c0418177091a1c743434251a22e0a3c30190130616099418c83170d9e09447038f4b1e2e3da47b083f70c6a2364430982684a31b3c2ee82650c0e20747078e190ee209449f7481d903a5ca2624c00500060ae433f98151f423e1430191172026099414e828f1c223e947b2860700aa10e47d1972911b2213c12a48d3835e00a404145bd8c0e16f242cc6050c62207646c8633909e23222dec6312a92094a17cc6c50c16115c07486a510ea2022002d8231eb60be40028fab0c660c5c18c8fbd1f3600b479381af0b7a0c2c7c945bd899a179c2de463385f200b47d585e700060afc15c8317103a3a0473881af06320c2c74586331cfd207618b802d0bce361418c829d06163e0c78d8f891f0206bc319c4cd0b7b056440e42f9800a3eac00182bf05723d7417c8e0b1bda563c70a42f9ab260c647de831706163c9cc188f92800b3eac00182bf0cce0ae4c11800507ce0fd41f682f9062e3d3473b8e050b7a010c06d9415015e5d6c76b82651c0e015c3038255109a18be42c82ae85f300141fa83e71f56000c15f82b930460be478a8e011e3e39c478d829b007e586409d80ab014e505c1858f2b280a01740cd853f0ee23c5c19882771891094642782651c0e181c12842f9b0463d6c00283f507ce3eac00182bf05720c6417c8f891c3218bc74542f9800a0fd41f38003057e0ae417c8e0f1f063a04317c29b007e60aa17ccfab061600141f683f507ce000c15f82f90c5e60c473f462f8ee2133402285bd3062383414d80a70156505c02e819b23e214cc3178f608b7b04ec0a18e1285f3000c15c98311f0100167d580030572608c0028f4d06320c5c7c48f1b0c663e0a002c5bd1f56000c7ae82bf000a0c5c18c8e711d1618cc7404005847a18842f383bb075e08e40229603049a0c5c18585c51bee04ec0958143038e234c20a82f9016a383c7cc8f1f1f1a00b402980049bef1884173839b24b61e0ca0a8a9b1926234c10890d715ff5b845fa400591fa056400242f985f23cac70c83c1835e0a3457f42f98ee2))))) (q (q (q (ReplayFast.packedGroup 6 0x20fc4f18a2f0b2e2704ac5838f06ee272400e80171ad21b045ba8d6b01fa2554071848712aa25d400780171c0212a451380a51bfd38061148ee29ad71b042e985c509623f3caed86969ad349e4b4e483f907e278c517948913b520fe4e481fd128227241ba8a2f13c62704a29818b107e0dd4a12897a944b165c1dc84c50b0e568a41fc69d0a6e0ed41dc83b7107e210c4508931291e1f3c278878f2bb211ec23f95db144a48c42c28a2d08252dd64f185d30b9a1d6c35c9706935f07540fd437786ee27544f189af0a6e4b9ca448c76935f278c5ba94910a6e4b9c1bb89c90ba6173436097d90d6a552434e800f043200840c48f4712ca26bc4bf49b5936a0e625bad5b913c528be1bb89d4936b522c43d49b38b0a087487e499d813a43aa4bbc3730aad21ce3ad97068aaf0dac1d1437793c6155c1bb89408f2306244ce437793c60ddc2ab879110e6005c00e80fd1392038c6b488e7ab162702439c9a10f23155c4e4801d002e06643c880ff26991e461dc84c52a7627acb44887313d9153e28c84850b4e232c44088c1238218dc45f92c5099e4d0c3d887af006e154c2a787930f22179cacb97b92a66117c1ec889a90e75734242859f130e169c45f91dd0b3a14fc0cc8b750e964b9c3c7859306e6600c06e8485001e008400e80172b8a5fcc4f7441f82ca5ac21bbc96513c60ddc2ab801711ce0074c1295ab0aae003c0108189002e029400e89f12b8a27cc03b96d286ef278c473853b136a4b9c63b8525139212144f1859f11ce14ec9738977130e168c4608637117e47742ab823323560e3cad583b9098a54ec0fa8a091eb20ddc517899486ef1a7429283ad001e008400e80170f1e4e7c27387550ea6571449989f306ee107c9c7872110e525de473853b25ce26d40078021003a005cad5818912ee57144d7c16d13e525de4e497d92446397479448e78aae167c4e4800f0042007400b80fd130e56ac115818911ce14ec4da89af12ee26c40b689b31ad61d6c9da8e12935f038c77648e78a4a12142d188bf18d2003c01081890b3e08ac00b80a5135e063ca1588e703aa26124d7c9af12ee26c44d6c077135926d62559474935b05b4700495d86e650922abc97b138226b44ae958b0aae067429f83b5077247ac51681cc92bb27044ae89ad2b16155cadb83b5077205944da844b019640e4b9e49b582ca167c4c3847b2d0926b64e4859f130e25744bd9695118220bcad581d513a24a7c4b2499d8d3a3ca4b5c896492bb167c7958fb7130e27044e4800f004225dc4d690df133a2574ad589b1031205b44d9955f096626bc23e8f24936726d44e485d30b9a1ad4a9889b2933b0ed41dc853f2b6e562c99b93e3135e155c036899d0a4211f4a89844b118612cc96989b30c524bb286fc9ad1e5627044e480cb12ee167c4c395c312ba56acb4a89b1118205b486f55c3877256dcac59337135e155c2b18565027a35d623e8d74935b3cac4e089ad1e5625dc4e0800f004208844ae95ab0a4a26c40c4816d26aa1c4c17e836b064526b62cf89ad045a1c14ac555ad8b1a4b0aad5c3b50a62162439f92089f6f1e941da85d30b9a4f9435c955f09663edc3729273027e40e47dc4fb78b9a174c3d293e50d72557c00e8f2b002e0414bf383730b3e261c4e48fb72b86062c4d0897b284a31a445f9513138d3ede25995ab0f4a5f9c1b980170eb646ac2cd859f001e1314116942302a60554aa18fb72296074c4b289a125ba1f9c4ca4f2b9e5647444e054e986d64002795c5d30b9a5bac795875b0d724862795d6eb1392174c2e686b507721314a9d95ad1e5628ec241869d215a04d494a8a009e5756b40078021003a005c79594e9131e1a748568135252a5712795d5ad0f1e08542cf89872d2a22fc46091c10f6619fcb6c897112ce120c79593c8adb356b4b6c80cb02524a54c1556d9842a0ed40078021089a5b6409a8589252a06244f98c7702da606aad6c3b9098a54ec10a859f130e0ed4ad6899912ea290427185a7118220bc8e081e925721ecc065867f1412113409a9294add75f641da82150b3e261c1dc84c52a762724c1892730cfe5bacb4a88c1105e4704c1a8ef70f6625d427192b8b06b5e4c50056958ef25a52b75c59f130e2654a7489992dd660ce3c790dcb06308540078021003a005c0658129252a259cae2982b8ef2230441781e902ca05b4bef89f2a98b078ca625827803a005cc12c0ff25294a7e2bd929eb047189c849490b867a242ac10c5c5076a174c0f780cb0d2e1132b0fc53d076a0edc20884130142587ac0dc69d1e8d60662e985d70b9a17146eb4a298e3a28a2c0ac69708915d9e297858b076a5d9a4b9c96f0e3a25cac09ca310e3a2902c07ca2b0e3a28eac06ce5d1dd15fde24284831299387e29e93e31c3d5fa610a97a7833249ba196c32d0c455dfe1da800f077200742c284a901b6112abb3c74524113c1e0718f06aec31c744e85757876a1d14add4fbb82da3d0a772cfbb1dca1a740718954a3ff47fc983575193c6241c4d0573581c63c4ab94c21d276d5c9e814904905724262b85c5892b695c0e26283b70a6656228ffc4ff244647fab80c21d11f55bdeab0831d2b754c863d891c126415bb600783b9003a161444a90cf095e14b406d93f6adab0e2c8b581a52ea15a9e07f82129ff7034c7fd4a2f820e003c01080171402) (ReplayFast.packedGroup 6 0x38c774494d801e0084bab8189129a287c4b58a130d3a05b4794494d86de003cbab8021031250cc88f8a0892972864983943d13f524de2e985cd0d6a0e9c0fa80ad1392007400b893709da03f44a680e3301924de1d3838f0ba6173435a81f5015a272400e8017120e03f4867838f120e1db4b0e8ee50c4a289c0fe894a87d747fc1a3c3a7015a272449b898313720d1c93c89d513f625fc1f5894308b3121cb1f43eb92fe27ec3b6800f004238ccc05961d13e25d5c4b381890c4a3eec4f94347868e260c519898f144a074c4dc80ad147e161c1d389c9141a288c1f589712e9a1164b1f894c941b433c51943478ba6173435a89b913060e9c05689c9068e1a7451c8a0d219e0e9c0fa80ad0eda272400e80172c3a289c31284b101fa25540718f0c941b272405683a7126e260c4dc85d30b9a1ad41a3869d147226640fa876d001e0084510961d144e11fc3128a0d30165d5c4ba8189146205b479f4a0d874e07d44e4801d002e03f47838954868f0d1c51c90cf0eda5874a638a26868f0dd44ea909f144a0d1c84d49b9930624dc05689c90ba6173450c8a151372287c35a869d14192886719961f0451283650c876d219e2834b0e94c6937349e44f74983930626564f6898ba4f227024c1c937074e02b429189c91306120c2d488bf2dc627124c1c7c91432263c47088bf1cba1f4249bc3a7015a27242e985cd292a1ad449b852313162654bfb85a9117e31a49628982932b25ec11094950eda003c2e685c5132a0b7c9828145049a196472e8e291371265629196f5117e31a41b6944d12c9262ea4a89ec9273034c09049378ba61734a4a86b506da1e7c1d38939126e28e42c39507044e26643e0975712ea255438991b1146124e651985872a0e089c3e0975712e2263c4a68713236228aa49bc3a703ea27240078021003a005c34e89d52a0e089cbab80fd03123c447a380e3126e24e40b68a9493075fdc4ed93cf128124ce31382cf0db920fe3a790c6874f0e9c4d0801d002e27048e8883f2529246685c89832141227e28993a6907f087407f454f8676259a22cc47f09025bb44a643a7874e27521d6c89f12563e0a1d3c9a1075a57341d380ad0a46167c2ce876d1392007400b837b0a9e086c4998541123216a445f80ff252a4dec22c89f10316144c4c5883f015a508cc09498b87ae148c2c8874f116a12fc4e84919890a262a22cc9330a9e086c22c891913e524ce2a7821b06f6078c1da801d002e03fc9bd85010b12482449984de9313482418e84de92db0c4418984e48a9f0dec20bc36b07490e9e056854f06f6086ca6592370a02105c3b685cd0b8a0dac800865905ca0e9a20bc3b5076e104409884168a9f153c38992110a9e609c056883f13e61c745004935899a39d22a7c54f06f6078c908917712670dac18a835f06c6007433c454f815a25942a7821b1232609c4f94919815a148c1ec982712fd153e29191d113e60f644bf44598436609c4b343d982da4d521d6c9a1138a25b44f6854f131225b4056859d0eda272400e8017126a14bc1d6819927fa1daa1d6c3ad117e59d44708994875b0ed41db83ad1382474448c9294875b47743a7859f0eda148c2ce8591046647446bd876b031622d450083d90a4616441d6800f0042007400b85790f1e59ac9c088c111861a7cae289431266259c8e08459245623948ba81d703b21c5438d806e926b167c4b6854f001e005c49a8941144208cc05291d11c36259c03b89f0944302b42ce876d003a005c0cc8533304a1daa49ac54f12da1674056876d126a0664299821523a21daa49ac54f131224d44e349898b16512a49ac9c9015a11f4a7888bf23ba4b147c188cb1102230c45e88c123821d3c4b685d30b9a1afc4bd981912ca276c2bd8ef7067657041cc867f0c4259822a7c54f27721e34a2589eb13a25bc4056454f8aea25b40f180ad139220fc2a789eb0f1e5d848cf454f8bae1db42e28749143e24d45188a41302626644c281991f8a153c10a8954930b287c5188a4113323c9c4ba4983899a3d1a4b7d803299525b693c897f12da27443d28589277125b63d293b90aea02b429185a5118218dc41f927912da49f4500496d92ce0e240f1801d002e0664bc096a692af1c743d74919826a04b4209483f87721314a9d44e3870e1e9417e85d3003a59da25ac2fd28a10dde3a7891911c90cb638e874f065a2392056c377015a26820ffc6971f9d02b64f18a2f0a6e165c4e4883f015a138c50f875b2fce5c1c5ba935d28460dcc34c84b5031637dc4c18a0d03fe2522271c9e3235602b4517899906ee27240078021003a005c2c297e52e8e03f44aa89752922038c27181891da902b6517858513c628bc29b85af096202b44e4883f1292038c00b8377003a03f451789e329121f244e485d30b9a286435a869d1e2102b64f18a2f0a6e2724bf297470b5e524423d895713122a544b781d5031e52248678a2b015a28824abc9e3145e5d1cbf289c912da24e4071893912ae005c1bb801d01fa1f2451789e31392003c2e985cd2912433c35a898f130a029434e80771bf925b651789e312da5f944a0496d801e28bc4f19747004252440c485370b5e11ec00b8377003a5f9407e89c903aa1f2451789e30ba61734a4490cf0d6a35a44b8896d015a062ca2989669ad3038c28f816d27763b4c34e9600907f)) (q (ReplayFast.packedGroup 6 0xf9c2458077014a396a177c021291201cc01084a3290601cc010910713da278c1db83b9094611c434c89eb0f1e4e0449491c105e6274438e857d05dd0bce039964b00410bbe3d6867f143900860398021092e16142da80730042125c1da83b90b0a112c1db90fb001e007409480da8043276c03983b90ba60edc2e689d500420bbc4e282f30d6e289c4f6847101ba03d425089a1138e13bca3b42f393aa008403984e301ba03d44d0834700e6008427180f5134203744ea82ef138a0bcc4ed83b9076e25ec0ea957313c65d44470973b026a22fc46188c509ea11c4b0f8c69117a23d434c89c703f61224312924b07221b72271c02100e60ee41db849b08e50bce01080730936138a177c02113aa01cc1dc82ef13420bcc250936b2b4203741a3c9650a4a063c9ab897a85e700842e685d300e60ee41db82f30d6e126c23842f393aa271c29089db09120bbc4d0802100e60ee41db849b08e625ec06e857b03aa5bd41a388c106e620bc179982085df008403980f504360deca6540218042239c4ed89d512820bbc4e389f1118a23d446588151186123c41c80dd12f6261e16a89389073289c1c191ab13c60edc03983b908f21a64239922b25a622f44e389db0b9a17143b6883891cf17342e289db13aa250401082ef138e27c446288f5118648ac96988bd091e01cc1dc83b7003a005c07d89f308f2289c34c94952356278c41cc6570c4a1b7441c8c672e16259241cc9e30c4a27ac2eb85c513a21d2438e9241021e3c2a177c9db12820b544ea894113b6123c03983b5076e20e44f1853b05de03744c38b75119620540918495296920e64ea89db1282123c03983b52e2a232c462881511ea0bbc06e812101961254a08936f08990bbe86b80728043276c4ea8941138a00844f1897b0af620e44e382ef12ca0cecb7d483993b627544a0848f0042278cb8a88c511ea20e403983b9076e189436e8699131611c2177c02100e61254b0f4021804256ac4e8402189960bbc4e38941001e008400b897b11ce25940528189046626b2473c0730b32239a177c0730b32239c41c89d52b56274474a897b118218dc007802112ca0624119816d14563c6c38982ef22aa27024c5c47b13c635a44f5898b13aa15e44ed9715118622f446091c1117e477429183b5003a005c51389ed01f61e3ca1796f10e2627044e891d11ed208ca6b4c79f13b611ec4ea9715118a23d441c807307720edc00e80170b1a4ee407d849508f2271c34c927a89c701cc1dc83b70b9a17142e984710d6e0ed4c0a855f09c62702633c47b0a5601cc24a8589245e271a5bac5a713a920e64e289db05b62502393c375107100de01b872694af0e24b8f4a41805a5cca51fc0272af10f6628c83d88f23160477b45298a521e4251dc19d2ffd28d611097fa9467147cbf848fd8bce23f2518c21f2e350d263358348945f01b46f94a2b8a3e4e3a514c03f2d3527ce1dc89f287bf1e9c1ef4091834e0242513d59900e52896ad98072944716246334a21ab3601ca50fd59f00e528769928072942b44a42e4915081cb1a7c07247c58b1a1f12509c7a523e503361d780cc941b121c9e74a019672295a4fdc1e7221d27e62c696be93e75b3c03949f18a42525a4e4c09f29c10f7e3b1920a812302441ef49b986d650ca4ccc7cb24ba11824cac75d0c2636ba4c7c1d52cf1261601d941493071e9c9c64975807602ec09e80da92e70c64c0349719fce09e47e4495185860b1473b407180e225c44a88f4892e309c41378e3a92d71624b574967a0a2419a4a8c27b1ec5252e4a8894b1fb209bc13b8fdc92a32544706827b050640124a8cfc91f8e0a247e6494b84ce09b47bc49439c9a09ac7f442118482002400e80c1042124de76290ab058e3fd22a7cfc31f721b147e043a791f616144638dac868f15ec8f741eba49a144c90c40fd81364f62068c57f01a205c40f540738b8a17342eb85d3068e375c1d3897b12d601cc4e297d3132902b616597bc80e70d1c2e985d70b9a17146eb807312d62712039c0ad074e0d1c4bd896b01fa01cc2a79279130a46348d7833b12e5153e2a78967301227ca039c0ad074e25ec2c0834712d603f403981d5076a5584add81650e2607b48d78831117a48acbf1896724f225d2039c1f500e6285207ec0ad074e0d1c4bd896b076a03f450a8a3513f2461c51c91af0e263da44a540fd939202b41d3834712f625ac0fa876d0bae00742e2801726c21d24c0580fd126e287450989490e3a5cd249bd80b26c224dc54a89510e3a46bc4a1918712a924dec05897126c214e4b76893718ee603cad291af147d24dec0596ed01c6175c3b685c526c21d2429c81fd2efe587449b95a530263c4a49bc9f313e21c7449b49718a7213141db96ed147607f45209589140125ae4e0894d86f2174c00e836b05fa0acc1af494b945228d225ac36b0969091e071972d048e13cca1541ff8ba617140ff49378c4a42d23c8c48127751ad616897fc868f56741a344638b0e16d48e983eb8a7208a21a3c3470ba6173435c965713810d1e4ed89c9015a0e9c1a383eb0ba6173435a897b13da275434e876d001e008429196f508c622fc96291dd1f0627044a089c71c3e5d9c3c843eb868e27242e985cd07d61ad449b894b129a447c4cc494d874e07d405689c9003a005c4a69507143e1a7448380fd1292) (q (ReplayFast.packedGroup 6 0x28ea6fecdfd1d0e3d8a6fecdfd1f3609a47aa4dfd84da09dc7a74df7a87a37ce0ce8f609bcf067499b90e90cbd376e8fc965705fa18646ed4de3830a071a6f0c0f721b5172e2e591389bbb248441a81e89bb7097412f87672ddd37661108093038d375e3d291a08e230c143884dd58b1214c49044dcba7b204e48f8427f8b02249413f97c3107637068e082c50f2109fe0ea827e9b7f178497847d98f4a1f626ddc04322e645046b54db986f236de11084169b6b31ec9558c7c82b70b940ad4dad86f639c26cfc4232625364e2bd9679254e5fcc0e98d928ccb1e4c33287b29b2b1d7c9744d9381ba4cf26c3cd8727b1363e0e68d87838e06641174d6f8a6e43926b6c581240a53b26b5c7a506d135a6169979c9acf175c7ef901705763aaa6b2c57d0f1e0cec3a7871d264e188a43fc39510ee21fc6b0d1dd240e44aa6aac2b30cf6079c2b94d51a7be1e0a6a7c5812695353610c95869a9314fc9804c678bce00cc1df4c61818203fa5bac2791097009c4254a218256534a271c6e92f0a138c50ec12b05d927de29883d289c75e1437482e909c60a749ba89f39eb63a3415d8f7e93db162494649eb8bee0a7432d46598bee0a7432c49db8b1a112a4e2c53b0825262e3a3921290db505400394d2802f0edc0398a1f002e1abc23c45598ab248fa428c22d1f551dc61c890708b9b1d6c29b95dd0ab317cc3c4420d8332086410644c58b021e342ae882f238207b489d87b0883717f4995433f892e108c9ca932c84ff0dd413dd5af269d099e2828507065d05660ac82c11b2906d61628dcc82b3374413d81b5056e369416480cb0ad6140c282850709f20c64162815904fe2144133861f2a7a0a440e6836f06d60d14a2f821328da08a46be427f84fe376a133c5030a0a106a0acc2c509f209ec18c85050f0e0adc6d28267036a130c2818159222e318419f841b8bfa214412687d30c3d0cfe6b78de3099a37620acc2c506320adc6d2834b04f606d419f8ddb1ade37846db8de31b7e05642ef89f311b221846a8433f89f209ec18c85050f0e0adc6d281b50592032c2b585030a0e214430f93b12a7a0a440e6836f06d60d14a2f821328da08a44ed8aa484ff378c3b88dbe84f7032c2b3855904f621b4228427b856e369406585670ab2214413d863d0dda445c225427b856e3694a2f836f1ba1099e13d826704de361c13d827304e209bc6a495931b7509ee6cf82b71b4a106c13d86130b9a090426384c5067d09ee20d898b04f609fc6dd498b93ee363a20dc41b13e20adc6d2841b10a209944c5911713d635324c5c2b71b4a106c4288265050e445c4f58db890db159c261855910c6101c22748518482131c26286710bfa176220dc61308360a1c1458dba8837184c20d8d4f0512352220dc2650b82564219fc67125b10916139933a836b370415b8da50cee09042828507143a0914162937510a20cfc159834506a200440578d6d1b9a358c6e58db513da00bc144823b02b236741988057267626fc0da433f943a15ac2b4833f06320c4c1b1433f856e36949ba82c5144209bc20d833e90a3131c262860d0bee176220dc8511b9a35946b78de30696262c6db884d02b2106c6a848519bce09044e2433f84de359c6ea839113160cfc4368850944328841918d9d05fa114a510c34b1b3e14142838b74943b0adc6d28677048214142838a2106960c9450e8b7588a60d141974a1d943a0b24152894b0a0a141c1878331186128861608d8a943b131c262943e93ef0a246c349c5938a37724f9c60505121dc489949ed8cfe19ac4f649f1852256024f6c4c7098a08fc30c825f0bb2092c19285f91b2527ae06585590776159c22849db821635824ead6a50c6127462f1826d0c0e18c24e3c5f10dda196a4e2c60d098e13142f8943493831b944d6c66b0d712686029810f0101262e02b824e92f713e4aff484984d600ac0d788492ea90be608682f892cb182caa58941a8321a92473c853100e03a241cd0431d4e0afc80a45d78bae0b0416282b71fad175e2eb8e97056a3a8a2ebc2b905863a3a2e6c2c1058a364a2e2c33917b916a62e085c30d6d03ee4fb92f0802f005c00e80fa8b330fb4846446d8b32140c236857289c70824099839d045208bc29c90e51aa9128e1ac95a88943009c08b808085f3015c05882f8881b1d8c8a3434782c20622179d6e50b510bbec089796814b01cc010849905de275401085d30bae17342e280a505e6278ca3a89c7091612844a042f38042174c2eb85cd0b8a0d1c17940a58042174c2eb85cd0b8a0bcc0108a2113da0bbc4ea80a5138a01cc1db83b908e21a6423980dd0f1e10344f19475138e53bc45f91dd09de1f3c4d089c106e6475a206c5790a4610349c040a5814a00842e985d70b9a1714250c2f300e60ee41db847301ea26840108a2113da11c434c80dd05de27543c7834713c651d44e3852112f65bd49ab88bf09ea539a1a3c2ef13aa008451089ed00e60ee41db84710d32148c9c0892f240e5bd44bd40a5804228844f68073076e0ee4238869905de275405289c728ea278c291959d13d659ac10bd1df270102964a082ef13aa02942458fb8814b27cc10b896512f60bbc4ea8021144227b403983b7077211c434c85d30bae17342e28779117e477405289c728ea278c9c082f3a906375a052c2ef13aa25944a0800f002e) (ReplayFast.packedGroup 6 0x7d412395070f3e0db49db8f7b0f862a5423d8497087e3a340698bc520ce2f1a123d05121d2528446395b90b0a57bc29495350a722a542d88497048e2f145e48bc717962eac5db8d250f1e1d3c0718998848f2a546fb8cdb19be33740ea8c77048e3352294d05121d2528446395b90b0a57bc2948adf178a2f245e38bcb175614ac312874f1a4a4e0449588bd0ee62e44389854c9a4b1a6434e951b176d14a682890e92b72329c6398b0d03aa414487494a1118e1614af7943d246216c454a84970a52348c6938d25048e347a84fc78f213d14a654a837906d647dc17e83a123f2447418f81650a523262874cc7320a243a4257943d2f21441e21f8ec0a1d343a4828836d0b0a1e7c3e1868d0b2e31cc1bc836d0f3e4b048fb856b1aa943a66398b7f20a232a410f8bef044e2a548b68cab0f1e075484f8ca4848f121c1234a3581ba28d26fbc36b06f237da86fc0d31d19419e5d5862520cd436eb5a96650f6942e60f48e35024942d649491c12d6a3372850c69d1331427e2c096b5251259e2833cadf16c22eac7758bb6a0a302446515047844e4eda821c2ed209140e607a8072a04b4f0c2b8916aa02f15eca4e500181a60b4406f4d878142361a7dbcfb729393f7e2ae856d0895283604d946c90e30274adf409181222dfa350c21523a11a7e350869f0e361c544384091812228347ef9000a02b0b54a8050058d165da2800cc73033a40048028c83230e0bf45f78cab194e32a48e8838511c2085494888bf1182232c54a91dd105e22049c086991b2611ec242934719314016a1d8beea0035e4c5f74fdf941a3f7c0484ff58bee18043c34fdf98e6320c7ef92791fb93f7e64191871fea320c17e91870b1a06740ea857b0d264fcc3898fdf0a46238445f88c318d222f48ca87770ee60ce43108cab186e0dd48f687d12bc21a6406e945719324f4454a84b305c61be27efcca718e6461caca8fde9feb15ec6528cab0e4e3f9e1ba96389fbf320c7eeccab2fa632a27ecc22f1f553eeea7d8f779aae3b226f9c47900e5283604895cd17de3ddc6398379033a461c17e943d06d647e49488267065e37cc6c091710ec6088450684b502ca2a54653852301a6506a506ca9506f20dac17e835f28f24b048b7856f1f7611e46558ca7194a238445f8c69258a283464c4fbb80c602fa7bbcc7306f23a460ce91d49b8f12acb19409181222dfa3e2c79f0b1a0bf41b7873927e61f1419086951d2102460488b0d18e6167c6e38f770ef222fc46091dd23823eec0d291d1252a08cc09980f5026a49c46548ca7195632643c89381275219fc34c86fb19493eee2cf822d19062fbc6548175194d3dde639943b0122167c116931e9b8f31ccbc98c73161a024422d8c832fda2fba5f0c4832e250dfe46096f4812331cc9c38c7301222c341bf845ba4f232aa1bfcbef06fe0dac3bc88bf18d24d640c788c1238247742928ca719524e043a7878f08b65ad4652445b8d3203740ea8c690b1e515c64c942b08b6115c54a88b50966371a1bfc37906d6167c8d5837f19561de446091c1194a32a44d8c78f2d690dfea3983a481232c34639809106fe1e7c1b681e3252a0d942c6953d1d450dc61b88739255e3eea048d287012232aa195d14101b2113a048c779118622f445f8c6906f20db466294790b1a15ec65282fd1eee4b0c960832b25c215bc38989b126b203740528ca7231e50b46478c37012235dc12c9141063e42fc1e48fd893630de4960856f05fa0cac2c692c31eee0db466289b1184250b45f08d7704b2095c18f90bf2282012c7ecc04308a13f5e06b92f89fa7144c28086510f0d3f3e05192be9f9b59e42a996b49f935cdc2844fc781a607a27ddc75f2606516c39c95510f060e8c199853b28ca60a2037d2f100de06448ba489f913e49327dbc2db22590d861b0827e916f1e3cbb885790a4a471cb359251117e23043a9875523ba47043e78ef70bca198c45b4f9ba7020cec95889309ef7161c2da4e2f84da38ba7bcc1831bb13d8e8fa8cbe839314e410c8199039108c61188f8a9ec31614946446d80ca140c2b9846d2f353d5eab08f5588721aa27a7ce571fe60a148494f499d82426479fc2bf20513cae73b82e329aa0552794c52524593b5676a8fec9e4b449499d4f1380aa181ca614f0d89fa13fc30f4f0bae5e40ea783c79f06cd39de1dc8e769ddb156c2af80c89dd30adc8114ee587ea2dd2744d0490d4b3a2481445bb8b761a9276ad021056a40fa764d0292c5e4122238c3b7077211c403944a7876e0ee403984a71d913b4e33b86be9d9311c49ba867b08e53aeea52824c9d470db4ad3495d831e28ac45483a318d2257274fc0390bde453274bc6fb0c1a1bfa73bc3b71cee01ca748c76921920c8c1248259031206841984e8fa08e3afc15b90269d130adc760483990723a2474782b71d753a3e8128e89858a0ae47504e8789865f5273bc4a708e539d6bd78a049ce3000c73a8e711f0d39d60018f7a9ce30ad47ab49519ce225447ab82c11d1139c67a695e51cf9359e07a95fc8baf175c6b34e5d8b161392709c57b1c2538ee33586e122b1359e6b38e3b058e3f4a71dce91057a3a7a719c53f0e2648fa714c0190016036a70fd063058e3aba709d49b03dd3836164811b021e39b2700c2c91d320b0c1608ec89bff17049bb4de78c2656046f34a3b8702)))) (q (q (ReplayFast.packedGroup 6 0x199c5a745f3a2b23cb45f4875f25fe06746ca82fd0be61c4c198899510e24f640b288eb17e13cb68ac838f045a3eac5f482fd15d60a667ce8f950ebe132c0b683371e5a547c18d83171f8a1e0c9578f5b0e060cc417b861310c2097c42282992d06386a8acd79322b13d067a08f470d9a3cda8acd159228f14fc7de81992f8e08540b180ed01ea5e9c0e780732bbe04bc934823d04820bba89dc57f227645b44908553228d45668ac857f22ea07b40b68b04a2eb20bc4608e9518e945b62bf890122762c9459389212309456663b85530afe45648b685530aa215fc63a8c7109ce31f28b6cd2309fa143c3c251598e2644ec49091478f6233841ec8b24a277481c4588e9514562c8289cccb505b230f2398c4ff0a265ed22e6c7312435075e0eb85cd265d44cebcf8cb48ee31dc483e512d85a22a6a895c1812f81447e03b84811cb5007e93c801e991f20bc8e08c8ea1bf4e9c86f8a1283af1e940eb510f834a49c200fc01f18f143a61698f84a1bf1d9487b4fa9913e08cc740c1330299372e3b3838b2ae936867908fa1099a3ea2509c38921a105369d383890a264dea038c38903c60da200fc14d29120534038801e933710b421e857292c308bca0b407180e207d43ad91e11b5e4ba41c7857f099621cc9d286e10dd2005c1b98827001a08f412097631ce208bc0ea927301963f6c0f7831b105a5f3c6e540718a7e1d6c74092e90e7a1cb40384915a61235c2038c75b10e64e9c3538017133e176200fc14d29120534038801f0e2607d443986a70d56005c8fd8ed712c1007e0fa84cb2436005c00f919c802f0ee400b45cd8d5e01ca038c071029902a68e1966a803f090c006801f047a0624192407190e61abc039875b071e4e9c11686ab0d4e49e40388783134a47ea038c75b23c221cc35780730d561a9c93c93a70c8a194437490c500e247ec5094071802a003411e899b015201c20a6c14d216a05342e689148807100c76c481985b22f6a3ead2031bcd173629f875b0f1218842e6875b2e0e5f9c1b982db0d320e5443e88f50dba11ecbc845cda30e2a343ad853f0f121734aee822310325d34252855d0abe1f548d08871038e368418a90f706cd24560a689152169274e90e93e4922b437c4e9814d2fb224527dbc3731f6d24568c38a8d091e0b6c8c387a50a3215fc2d288c511ea14fc3ad8fb706e61f6c34c86dd0c421e1c39e872d17d2245405289bd0d6631c286fc14d230e31d24e9c9d3029a42d68c38c7693a7274c28c857f0b4a232c440875b20cf4e941b996389f37157c1054d4f9bce0cc24e9c14d0a7e1d6c3c2873d0f12274c3d291a110e258a43ad93a506e649e46a48ce1072a21e429f87850e26353c0b281cd0316571c5f84ec5829211324e9c53f2d12274c9514e0ba50603a20a6c14d1c160e3cbec82292b71382e0a68e0b1d8a2c3c28c857f0b4a23044178a491ef7263c5754ec59c160e3c0a68233204a2c12705d2791c165f648c98be89c1749e463a4dbbae2233826d0c31b2bb935ae07a96bc829b5f640a64d2381ea36820a6d5ad1a3e0534582814d16221d6c1c3965723aa5ebc8fc86990a02186458785192dea231447a8b151bb6029458686b129562c2a0a6c14d1a3f14dc667c4b12f2105360a68be9071e08b40a6816d09962fc43bc83d911821c4c417875b070e595c8ea82fd23f2376c28081a1034e4554713878705260a64c14832503d206240658e0a829b464c0a694b91dad05361c7822d18ea1d6c1c3965723aa0bf48fc97af0a0206840d38619014a376c58685c30d6219dc6b581e722823b5ca6a810504921c4c19287871b7605348aa9828961b47ec4c18e270bb1273e39c95dc9397509c38dc0f9004501be6538b0d19aa01bc691927918e501be6538b0d1cde3354828806f06ef1e941c487d709fe2252037c06f26222a54168930d06760e6443d88bd2456521c389943b06ed01be2cf89cb139e32ac6548c731a3e01bc54a437786764e7492b8cce83b301dc240812283af0dbc935406f867614ac1bb871b0e2a1d3c2c095e701a60b4443c887b1f3620bc8e088bd245607bc0f48ef72b82075c0ec816b0d0218140374891a70222443c84e6f994a116e653845b18e537de10c932888b7116c8288cd5048e37dc9918bee9bef602c54a927919330b6c655837503fa32640ea93171f2657526ecc38912dd349e97781e89a4b078c2c385970712496486884ff0a0a1d94872933e88b72c34653845b1a4a50ec6394d2598e6335493c8d239956462c5f7445b88b631ca647c5811f9920fe3fb8868878f50441ed83c70d65116e0488ca71952091c22d8c83194a2c343c7874f048e0cec41f8bef23a2347c54a8233121e433c6474d1fb00a328a66fc48d075a4b4c66d4cdd83ea08a40ba432ba6721ae46b584250cd60caa66dc52b00ee4a4a66ac2471905308694d967c980308941d24adf8ec60cba518c1811bb1266674b86be90433abc73781131d8914a62b6856f06c5091e12390e920a216142948a310f3e0db49db8f7b16c21f0c54a843f21bd14a6123905121d22664294882117212666adc8c2123a2336a410c24720a243a4a5088c70b0a57bc2948c01246e531428080dd246216c454a849719ba337ca54878f1042348c68f90b52751208663b90a119a914a6123905110422fba123d05121d2528446395b90b0a) (ReplayFast.packedGroup 6 0x266bc980988e37025ca7a40999bba3664010801f18fa3d3463a85191d2a22fc46088cb23ba470440a8c7b11ca1c4c38d8a8d02c6066429f80a5186226f416b887f06e64dec06e80f901ee008c0c093d92f7602642458c6e8e371e3c0b181990a7e194489587870a1e1d2c92887cb06e61a649bd96e9014a378438d4f4d833231d474a88cb110223044178a8d18e212146c94f2d814a008a78dc2d1153d37768a38d998042522401092f51b31370606592729b6b28cc8b487b29b33008400f979318f65e4c63e8d99160a5e4c0b6851f16aa59ac460882f03d2034c5464d99af262c14bc98c7b0a3e05b42bf8b552cd623044178637238207a45198791019630861dd867f24e52d56bc98c7492bf48f41ec486f871e038666782288043008497980e089cf03d4be34021804232b407084e717e6464c588959518ed139e07084d1a87631da010c38f0042007c07084d12b2a0e341b784e70f56257c4b1886f045e3e7a437c1ab020e21ba4b1c38f1b322fa2437c86f17d1257e1c7838d1b691a6e34d97c6804303843cf836f03c6362426884e700425f14a1d8e9511962204b1c838f06e625bc54680dd1207123cbf947c58ebe5df234dd0392f89139e07084d12b2a31d2268c90301c2139c3e2801f162e0dbc39c87ab0afe2bac4af896303aa59248f68f67160a1e5c3ca869b05fa4a3c2684903961e1f1607084e7003e2d5426580211206464c4cf87c517d1240e0b6857f12062fc25aaccb323262fe2273c0e12876139c1c7823301c20dbcb31838f05da3e12273c0e128762c1400f80e128762d540b6857f18ea3a54460882f0c6e4ae40f681e91466154406583bb09ce280c6384b55a87631f2539c48714e52a8e0b28fc694e7261c34e9713101520d641a8b26944b05948cd486f9d2a230441788bf18d214642bf81d506ea5b8c27781ef1046479ca1280b105b206541a080e9100e21ba503c19b0112073a501c58d241d272e5258a7323262a8a41acce32326301a332c3752ff108c69d185f281c3199465b801f01c208c441a8665153a32fc4e5857f17ee279e0ea837520010cfe2c2833e9397058c29b917d279a066410c8d4d06e64f4c0c0806d118e0b6c06e802113ce32544e5848d193e048c7ac880a936b4b2418f48ed892e4d1a332c0e1106a199454c857f18ee06748ea837311da075480048ed8cca2fcc422d79318ed199641a823101c2199447682db124a21145f4819d136923b6546932314e20b4c4924665906a19940ce88ed05b626d68ea8373072a249e6478878920314548b8892691db038400f8a9e908b0b6c29b917d279a066410c837301ba073c1ca806d10fa20448608122906b007c0708231106a211458a80e1046220d400f8845197e05b42bf979312062fda422c84511da2c442bf816d12065e4c5f948ed91da292416d89252f262baa476c75f0a6e15fc0b6851f2746134a422ccb9108a2c5a2f9c57f0be5211628f8a9f05b605b4179838f2f260bf411482ed1f023e1478d831b062e3e247a687190e420bdc4308845046a034c3ea80390aa623b241ac83518f523fe19b8075256a591a41acc7701c219943c78a8d160a05b43eac0d31bba5ad2332c01f18f917ce480934914550bce19b80752fc108c6070838f046214fc179875f25fe067417e91cf066208bc3ea44d19d2a230431b851909a10bce00f80e105e631ea268c8eb1ee61342179c5f318ee1e3c5468c750a32123c34182f28be732e46718e951182323c554423181c208c42f9429996aa34fc8c98c2e84630e3c1198fab05fa08c414c8b1084630e3c11991d105a60bb411845f381c2007c2f98665164a30148c98ce08ccb17cc63b913b0e264ccc2bf8f2d14e6300c34195d08be731dc1c782330afe44ec38992af217a2a347db8c748b2b1e1447f878881c317cca9a80e1003e32fc2ca83750cce2c522cac5f30b2a60145fb80e18be654d42ca801f0be628942bf80e10cca20d4455c9252f8609fc6e08928906b60145f944d39156134a332c66506ea2494b8895708ccb6014575866510322f6c19b8399136a21dc0c584f523ba47541b9934e8ccb1e3cc02899f0a6e161425886830cc9038600f8cb90b2a007c2f98537106a038458b81d50afe05b428f81ed14063102070c01f162e07543af857f02da147c3338ed7031e07b43898831106645543c3922b115a23d464b862125ae06cc519839107de038241ad80517f1199628f816d0ebe15fc3d993bf12421c4c41a88b113061e1c0f48a3327be032c1dd8664940720c419b96908eaf17c4c144665884a112a2cacc7b0be61654332892505a631da332c5370c135c745f44595803e1824a9a801f18ee165459346098a6e5c7460345bf98425ad22cac1d50b2a007c2bf84bf02da147c76b8667031e07b438987190e42281c501882d106220cc41b922b115a23d449192d7036628cc3328391066e01b41dd8c4d2372334c1f483ef07ea22d436e86090eae16fa2f9c01f0be5456657c833717c917ce2f9915922da0dd433391751d2a5f4c460882f28122c540b282fd132945d66588b0f1c6646ba8b6c5f322b20bf465991931d2a2304417940902ca2c5c4cac75f0a7e067419893d92f6a2654ac051598afe31f41ba91590e4e58e463b5159ac5224946704f2d9e5a0dd43338b211f3b5f4c5924f2d9e5a464c5934f2dac56)) (q (ReplayFast.packedGroup 6 0x1e3cbc9873f0a621a24380865105c61e1c3a592510f960dcc34c937b217a04d437c470198ee45ec287874b1a464e7c34e8c708d13144c8bd463fa71647341c984f509d24ada2a4d7d9195513be0cc8215030a47c220fc47300e50d062ce81e30f3e1ef2179c4ad0c7d0a66bec979318f90726337869680430dd4be1892502160d844d7401f8afe00840e489e7003d034620f811c8043008414c80d10a924c8c5fa4121a3ba4d3a068c12101a2008458940d1803e0dd40ea81c90afe05b48d8818f297a5c4441d883d105e18dc91580d114663c742f583bf11161f8439187010ea6431a090c02102421524a1d8bf4824300845fa854906820e1494a80dd00422c4c17e81c9020e0084896816d03920bcc14c802102da15fc61e80d3252207a44188833115a20445198121023a0fbc036941f19250d060108cbb00422c4c0b6801f0f1e00840e487d51969072601081c9153654d414c4181844606648f4846500e6060217fc09b27a5072600f802103920dd43338b128393008454d8299004231e4c028bf4830349a4011818103910abe4da83208533007c14c8021055e1d548f3857f0a32208c74a88c1105e22fc6348bf503aa5fb42779425281207bc0588195032605c44ee89e10fbe21ac1658340855f1524a1d801f05321464010857f0d120abc3aa912d10450abe2a481a50d1200841c78299003e3a544658881118247042bf82fd23a20e1494a81e304660bfc0d591cf2f5e47e4b04876900c644a4132912b225a50541cc834113c62a6c65d886b00461e3c3d980d30d02215c05780c1055e3a92344c0210532007c34487e397ea5f4c65d475586ea2fd2344c299003e152474a88c1105e008435091d1252a04d409486890aa61e3c94f8b528d133a5446091c10c6e00842bf8b131b6a32ea2a4c02118f10a660108cae803f008400f8cbc813338544144021804252240108299106a026448a8549071e1c14ac58755033a14fc3af82fd066224046ca871303aa15fc3448e9512b223ac4608165105e05640f746899b2a1c4c8d789948a9320d40108099053224541ba81d50d1215fc2a487e319c2146474a8823154e22fc4608f7d09dd1f8ebe98c748a930dd40ea86890afe0e3c08388ab132a146474a91e7104627f44ff88bf1182230c63484ef105e4b4ca12940903de062c0ca819302ca05c4058854927b226743f18c4b00da334440282891c1526563448cb0915715fc455491597d20e3c382958b0eaa14fc0ce875f05fa0cc44808d95132a08bc48a49958e0a0e3cac587550a7e06743af82fd066224046ca89950636374241ac2990132008400f883493970d141a5832e906b20d4344c79f0e72352497e836f2586191495487bf0abe1a243768d8908e248a24adc09b105120d6a448c7d033a1d7c17e83310e0a562c5fc853f071e1d544808835197d256628c819d23aa0dcc2bf8822906b06748ea8373196607542bf85192cd652ec460882f281207bc0b281588eab06743af82fd0662058c83d853f0ca244ac12b82590a921e1c8a08023161a0c6c39e82b121e51c86914954c8a9314fcbda822f23e10a6601092f50042026400f82990e421d5441a854915d61d7c74a88c3245605b41ec87130f0225648ac8c1b17ca01ec0d849598afe3a54460816d238220bc77b81e90cfe032c4ac8373058a21fa4acc75f07b21c4c3c0857f1d2a230431b8a33077605b4461922b12b60cdc939895892b751ec0c591d492b329bc5ef91d503163c7241ace951196220446091c1105e15fc4ac8c0515da2f7477b816d066e37741cc4755803e008404c82990e421d54a44875f106a0dd4587971118920cdc6314835871e08b42658c2715ea2f8c0b685f3066e3c7c389951f0f02305c80c807b1c1d1d5600f802101320a6460187218e4252243aa883523262c5a41acafb17ce0cdca3d97a303160dcc8ea47558afe31946148b4f066e07540b6851f28e11c8641a8721291234fa390d48918511526be997ed16290a663aa801f0042026414c854912b63a5446091c104ca15fc390495b9ebe36646dd8af502da034c69392a68a93007c0108099053215244ac8be88a93007c01080991a9a0a6614c854918f92566be997ed16491d566a5801f0042026414c8e9511824704132857f13961c866e08de10e425f4c58a47219d2a23048e088bf23ba14642bf8af912b625648f392510f1e461477b87190e420d043aa87cf0cc648ea6f0ce951182470441785190afe05b4bf6882303d20b143c88bf69b830dcc1ba91d517ee5b5c7e949cb9a96007c010809905323a5446091c10c6e20bc2cf89cb1b8237847ce8aec9bc33a5446091c1105e15fc0b697ed180a21fc77b8ddd858a07a26e0c57f06ea30145768ef702da28cc33f8ae183d20eec6e04299906a377428c859f0afe0a644118b171d2a23048e0882f0afe05b40f492b915c137761b991d51fa61c4c1ec964915f520d62cf88349a97007c01080991a9635347af8d9917e236ee3338b0e9b330dd45f84d4d80420264601d4891a9a300c6dd8b209a9b0dd460145499ebe30a4af185489a9752246594d3fac5615266148d3f2e222d3a04cc0211b32152404c4883858e3a0a2a4d2fd0e721e7c0f1836f25521efc6c486ed08e2220a04ccd99004202640cc82192576157c10594b70a9214fc6a693d300b2352c9fc831b1f55) (q (ReplayFast.packedGroup 6 0x165c14c8021034a5c04070932303c64a542368b13196a2a6c65e85af219e4394bd88c932e46327403b869d1cc5038614c827f00425c0454d81a501c232ec2c1852d0b2e0e2c5a18cbd04321e3c589838503c64a5406e812301a60c1a091c9e313be238c64e8a9b0986203489681d91926484499887470e660bf40e840218532038465d858113be278c13f852d071e2fd40ea852f196a00841958a9b2266595c34c83df193a5b8424396a310ee202c4169647024607b40b281af16260674bdd43df8f4a14b4261966f045256240c183de8657038413f852d053214bc01089df13c60caa010c2991976160465e802108d114bea58827e88db1d9c3d2846d220111a613f8299199e44cc4928ace87bf3d841f1914086571e941e583870962160c93881a71bb60bf4b2b838723f2096419543cb8962160c26184231ec258d40f28fd713d245021c5c1a50ece0e2c8b58f190ae21e8c234821286c30bf48e743078b0220bc8e0978f2331038614c801f194e0c1c13f852d05320e3c1b083cb197a03848c843cb86c20a649758cbc86c30c1c13f852d05322254a1d8b13053232d43aa8bf503aa4c7463488772c710c1e14c830704fe4af42968895053209fc1b08755072a21dc65a8bf52dc6075498b95d51f2632721b0d13322be44e21a0c4b322350c1e93c8cbc84ff09fc1b084e107960a641a087e3060d0f2e14c8cbd0d1209fa1a0c27f06820d8414c87050f920f7c0cc801f225a0f2c63c43df8a66078c0cc8163042a1a848f4817d1c961dac3d043cb870a00d21a0c307053232f413f9781071206649bd80dd06c20d040f187a505322a6cbf98485193a1624b3843618532007c653427f85322c4c13f83df05320f2cbf68bf484ff0f7c1e5801f053201bc1a08c25031e0dd4a128843126209fc69e858b06c10f7e2a4870087970a64589837f034a167400f829900de130c1c791d1070a078c94a823301ba03d409a8133060e1ef42c5879f07be15ccbd0841d0ef222fc962807309860a6464e9533192614bc99883cb27211ef63bc88c1238215241a0829905fa1c6c65e867f05321e4465d471b9d2e1bec35f86770f520da21b0c74518a10d0614c8cb506c21c6c3de837f060e1c0414c87550af61f841a0979e8fc31d541ca872717e90d0600f82991cde14cc89c809b06822fd23dec36106fe0c1c350929501ba0a644818a9a806b14cc0d584c3030a0bf48fc81cd22e227c4ac082951e6e3f8481a8035103d1e864ef80228e770edc1dc8df28e370d84344d18706fd0d861b08549060e0a643448bf52fda32f22a4d27906fd0d861c7836104660a6489982ed1f150d861b0801f0532453c737436186c20c1c2a486888e030a6465e468985322c4a2a4c2990ef222fc63c929501ba03d465a8cbd1976327424193c886ff0a6463c4361853231e40d28f19071645ac2b887a3042603d435c86191b950c1e6578299860e522414c41d1a1e207442ec4299860e0d842c197bf05320c1c1b0838f0b0614dc07090fc86c30c1c14c801f06c20dfc6528537234a21bc5f792792f9a326454a4361803e32a400f830706fe0a641b08bef0b0215242cb958b20f606743af853711461a2469c91af00421c4c54a90ef05fa088c8af8d4e8d13165cac5907b114616040ea82d319320e5454a8879044620bc96791ea8a93165cac5907b06e60dd43d08caa86c32fbc93c96df195215240ea8b491a720d8498e454985a62494ae3818f16950dfe00f8c72860f0c1c00f837f2f1a02421bfc01f060e5e346514307803e0c1ca929050860f007c1bf83070a9231d21bfc299003e0c1c344837e8307060c4b54689af1a2bb42bd873f0a621de4460882f0e025e34382917b0eba1d644d489a50ea51526582873f0a621de4460882f21c65022277c8cb11020e6440c8bf286ff0a645f843419052059419ad4091d9e20bc275837e860f024466c4299803e0a6418383350b064aeca4483408027004c861434186820cd21eac3e121f50d06bc98b050e7e455c0b2979307aa52442c184c303c614dc2ce8c7711fe26f41a08c3087ab5e4c546434194461c8c3c396db0c821c443a943378a621cfcbeb4307803e0c1c1a09050860f007c828952505320e3c11991d118f60a641c7823323a20c1c00f833720a22c148e889bb137e22dc1b9868921790cde8289525071e08cc8e88c74866b5e4c63943338dd64232183c01f0a920d0400f82990a920c1cbec83370e76037438d81990a62130c0f1859d07aa1d7c1c29441066a0cca1eac531098628246748a0514461624277872319ae145424283d48e774a5463e471b833214c426181e30b3a2aa44a989550ebe0e14199d1cf06660c248b88752866f5f6426181e30b3a0e3c11991d11412281451185890e4645ea183c5492fb214c426181e30b3a0e3c51c8a3719c61d7c0d291d1070a4a5428a823300ca473c199830722e2240419b873b21e211b426c8d87039a1c6c76c47538986288c2d3c58908bf43c4bbb43d587aa15ec2d388bf08be2302391c75d245243c49af445fa58a117c262c4c30aa21074262857289df4a343d490f124525a4a14cc9b3003e414414c84ef2f262c12380c55f03a64faa19bc75f22f10a6600f829916aa41441a0979318f65e4c3bc88c1238222fc8ee852520a21e4433f870118620cdc3bc88cb11020e641658c308e03) (ReplayFast.packedGroup 6 0x12ec29c82230b62157c0be89cd030106c6009829900de1d540d88b04882701843c7858100421d3c009829908b201bc209851d0e3a1d549908b110c4a433c584445988b24c8c53893230a721e3c2c080210e9e004c5f7851d065a1c74bd5932106722394269839117b624840b28813116220a4b2984cf00da2fb406983ed02491166009802118e62fa4bd5837322f9104e3c7858100421d3c009829900de1474196871d0eaa5eac990833911ca0dcc582839115fa24845248aeb252a0bf440988b101ba4a4426780d3023a01b41fa941f16110f2e17a8b14878f1474312937107950bd676e802080c301845e1806118f509fe010851d02da599a0ddc539014212a49f08412832311fcb0b4061804206441c782f5301609fc03081bb02ea07d4b8b8a8c85eb064413f80610e3e06ea16cc2d90ee906ee010838f0fd220ca0d8d80515d5018603081b124f231ea0d8ccbf00c306c413f81bb00c20b6c93c82f518ed018693c838f020e008466e871d03ea26f405282f518ee1dd4618806108b231c217ac38f020e008441a8cdc837709fc0d882d1071e041c0108cdd03aa31f417e85390a3a1c748d18165105201b40ce82f506723104b288c97112a5e448728cb908f6328492081ba86ef109c9fb42f587320634b3f8876836309fc0d8819117ee041c1bb963724f20bd210cc16d0676086217acdf7164a27f4066419184fe06c438f8191230e2fa2030c585004214e4083857f0b2e125c21182f518de4e241e390d30c86193426385d10ec2442c923806122810bd638e8625091a22bc1dd84490cfe0bd241ac53911290646010871d03211dd619c89110ee91dde80284488e3f49e43aa8b04843346cc27a9298836332fc41a827f00421c745fc81918a72066410c8fc526123eaa0c6c9110eed0336010833b02da15fc28e92f7073213d40c6819110f221ec94c882f0c6e48ac929871f03d21cdc0d883f5019920d613f8cbf10671d5458b418182c6060213fc299002609fa40fc0e71951206634e86dd11de4b148ee8f828fd3602c54f4013a29e004a3f1c47129b90d0606b834085ff085417f47e18e7a389a3dec129282915663af8558865b0cb401047a1862e25ca3b5c6c91b2101c63d280708e231e9c3884127824e26123aacf2700411cde2bf8a328e0300b447e46ab848e2e7a0c1c53303051a9e470802085331db414c46898d561a9c35780730bb114be09b927481cf1e3c2c0802106ea4d4449491c10f6614bc162892481cb039c07245bf8e6e5dca1d3c4b1074d162e13c88588a930dac966452f8b025f0a262c50d248511b61b58d7688d30de4ba4401f92ae007a212c4811dd510262c0898e880351bc01043fd94b605d452243fb9cce5e640878dec8027004ca7543f986762baa1efc33b15d90e2e8bb831b24210cae3d387e881c3115c4b24013a96214b40108013044608641c5832b01c2350c5658c2b06ea06141ef882918ed0f7eab083bb0d5211ec296806d081234b487285271a660f5c9a283fa81c30cac1c5801304322fcc0708cb886570e2c1958c7687170f7c63d83df00420e2c354847b0026086411185830a5a067454e82db07fa075494e81850e2655840e683bb00da1024872840103fa348417e83f8880334c42008d368377038c0dd43fd833a1aa423d80210b0614b4617929d030a1c4cab081cd0776102460d90e51d620eb460f43df87161aa400982190b060f7c94e871307fa038463e43fd895216040108c0717fa1d3c3c786250a4e4c821efc02107161aa423d80130432160c296819d253a06143899561039a0eec036840907be075407083fc8803038c75881ba87fb0bf464b83f98c4a149c7588401107a440c8ca890d0ee50f7e2c1929d0e260614ab083bb0b0200845f68eb1123a46145fc432b80260e3c19543cb8c4a149c1fe438b80260e3c195838b030a55841dd8583253a1c4c16d802122ee31bc312848d281621ec479839503ba1b721c5c013071e0cac1118a8c86570864111971680270e3c19581070452004c1c58cb7071614b401090e5162a0cec35d8f6320f10e2e1c58b1118ee008419d86a908f64a5406e82d1073221f440889388717008429690e5219e1aa423d82db07160f2c58d8b1d164e189434e912127510f2e0ec852d21ca01cc0e8c1e30b06165c261838505fa5ebc8e787690ec607421c5c2db00420cec493839886570e3c00981ff0452008429690cf21ca0e2c52d8acb15862b4455f833b06550e2e54c8021219e14b487281e30d5211ec2c185970716294452e8a4f0d3a1d3c3c793a907ae4ef4262892887170764296802121ca433c0f186a908f6160c2cb84c306760f2c1cc82c903920e2a1e5c5830a5a21dc43d91dd07f22b049d48ab68717008419d837f0f1e16fa1bfcf1b0d06418a195c32b075907fe2968cce80270e3c0ff8013045107fe10e927918ee1e940ff8c7b160a008419d852b17d207540c78d6d137a05941e5956122ae45dc63883bb0e2631bc312847f07ae4412195c5830a5a11fc1fc427f80de14e444a8e6e80cb0c3418791568027078c2c184c30f4a0e2494680130b2e160c26181e30f4a15cc212842707125e849dc852d02464d4c011937b00ca4404a8c81d98e8e59b2010c02106fd048e0c3896a81c316040ea8375235e1e3c389915702ca45fa010c299003e329c13f85830a5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdcc1c897cb151a50ec54e878f2c4600d454a437f86ee058c0f18021010e0ce40cc9365014a0dfca1d89bd1862589c546437f953a1a8463d437783c6021c35388cb102a2304417819906ee0dcc1c8937b01ba0dfc1b7879f06ca163433d897b01a10dfe010808706ee0e440cc837326f6037435388cb102a23048e0882f0af60dfc17e960901a10dfe63d878f2d82588c38982f518e50dde35388cb11024a9a043c0210d4e230c45e852328721d3c3bd85df1182470445f91dd06fe0ddc1b997cb127e24ec546943b05fa2a7483493810f221c5417b86050cc6021a1bfc2d125421a9a1bbd1e50d4d083606180cd030e1a840c38021033216740098377152e034c94a838528760bf48fc8cb12c12099c8b8806304be160489594151d5e0a5441487cd02ca083465141b180e603d473b8a26818703340d880c30d425e0463e40c383c61a9c4658815118247044178199071e030c17683cb252a0e148c3943b05fa037478d960901a22b4456696b506fe1e34a9e83688797030c0cc8a8d0d4e232c44088c1105e364c2478c768187004c1c780c324f2376406e8a8d0d4e232c40a8881118220bc0cc8d9305a20344242848b09fe14f490c86af1999030e1e5816303c61a9c46588151182470441780210af6148c0cc8f1b10460dcc9bd8e7501ba0f7ca1d82fd23f2473cb04825904ae1d8c895941501a22b444aa80230186030480283690aba1e3487884512c460f3c54a40d181a603440f443df8d4e232c44083cb118220bc0cc8aa901a6364c0f4848b02ca594466943cb80421a9c05688c1105e004c1c783cb24f2376406e8a7d15461a9c4658815110223044178021015a066453e80d31b260b4408e848b00da43ac62243cb804202b462043c78c5634a21cbce4b266906c60d8910f030d0dde1688a96865b16249fa42f58a6654520f5c1eb030d09fe004837683d749e40d8c0131965061e0098c74819b0e3c0098187045a03340d88020830f07ac0668013160a474494a80f5026604d4587857b0d4e22fc460827f23822c441c281e30f9250ec17e818683d72c148878b1683033a0444f40cd83d603340c082f5065a1a9c46588812c720dcc1ba83cb1489033601081eb00260e3c1198397019a1a9c46588812c720dcc1e383cb14ba10841fe43cb8d4e2304417857b191e59e40e981d525822be21e3c02103d6033435388cb110259f4460882f0af60e5c525898f07bd0e5e009838f0466474444f8b2683d707ac17a818114921a9c460882f0af63dea196c2f50d4e2304417857b0302292cb3c81d515d90bd60c080210026295457a80d305a207541ba80df254e151423241eb960a07ac93c8a5c83d7033435388c1105e15ec7bd8013071e08cc58b8b11149237640f58fa90d5e0b44069886d1cf909fe94a80dd01ea2c2c10cc69d17c106c64838aea830f2c54be4871a8303004c1c7823323a22c12066c013161d01860c385892d1d004e10c8181096206c401080cd00c20e5c1ba874f030213b40098299071e602c037857f020e07542cf82d32c724c5c33295d51082037c43b887b0d3a05c40b484f3032a033c8ee88bd25a603a49b6880510121e5443287f5114e0bec03e83c70922396c0a2904920660d0c8254061871e018401080cd0b0e0604c0581b10d820a641b7827f24f212dc58d8f912a1109fe1c780cd00420604c058b168363004c14c8021071e03340308181301601bc0d8837505ea4bd4588421980260a64010838f019a0604c05806f0afe07540b6920504fd0606030838f06de0864360818084330184066821903ea0e3c54c84af08c50866030879f019a07d42c3838f06de118c3e181ed81a6441a0d8c1b124f20f2c65c41b1879631da066c1b12a6a03320d8c1b10d8201841c7836f03030bb41699048819b0604066802107f2018410c81b10d820a64009845b0afe00840c080cd2cfa21dc43c91dd105e18dc575816d0c7e1cdc0f692b903d20dcc1dd81d32736032c9608a0317fd0866030836f030203341c7822903621b0417690e8836306c441a8181019a2fca0d8c013053201bc0c080cd07962bdc03081810b0e086438993f318ee0dbc34681b106e64b048fb81e70565033603092bd00c2161c0668661065a601463740cd80c2004c14c806f08b21344a1d8a8d05b626ec06644d187961344030460988fe12ea196c02108b20cec1e5806128760cb463b44bb8c4a2062232d60d10ed0cb6010874f065911660308413a8762c12196d24b221259f20c0c0610b0e0cb4ba683cb0302018414c80131cde2bac9ed821883030084030832d079650ec0c0821d1a090f2e97a8060843315fc10c8020865b01841968f1b05a20b4c538893d15320e240eb432d80c20e3c1b792f52085060619d8b271a4a2bb2030c0610302039c010838f065a602c1ba801305320f2c037432d80c206040738a9d00c206041ba81d5065a15fc800432d8026018440f8180841b147438e84d2830308340c08b3d17ed0836106818117ee08748e88c7a841b004c14c806f03022a744f28b1505a203320d8c02102da0cec31f41818042018400982990b02104c0d8853904460604737851d0e3a134c5128608830306c411185390042004c25d85b10abe06048af832d08ca083403983732f562734951432d80422fbc196833917b506060c097ab06e645f44b1418197de) (ReplayFast.packedGroup 6 0xac61608f5085333e9c4418f5084b300ecc174257889a112c2b781c8841b59040e441f98936108cb2e928c83af5f4420441cf89023bf20dcca230b7d065606b8913032e066c7eb419383aa038c4c3880b101a52bc41785432cf1061e8c1935882e308841d54169819628d207dc0131901039e0738a7f00f62aaa073c07700ea313a06fcc870d3a3202066c0131905030e0098c8a815b1d8c18491ce81331894293848d0e9e42841d683d709764b4c08783fe812b004c643408b80263222043c013190900d62c092648043004c646401f960e004e0108013003e06ac1c78035045a53ca01ac0950d4e232c440801f00420cec0f1967d2f460dcc04587a5221e5e8463b81d701161e9400f802106765e8c1b981e3221e4f54bd086a7119622041cc80a505a20b2405688c3245622f429581ab05322a346188c7b010e1d54155803500dd022e35388cb1102007c010833b07320b24bd183732cfa078c46188bd1182470445f91dd0af606ac009838f011650ec17e929523a208cc09480ed026a03d404c8cb9196e1e441628eb281331c6ca6d867f06d21e343d98cbf0e9e1f2c98595c081171a9c4658881003e008419d839905a25e8c1b9967d015a230c46086370af61c140d5829901161e7c1b783650cf63a1c037816d0e6e494c7948c77151a30c41dd83f5296631ba045c6a71196220400f8021067659f463e8c77011631ea01ac0350ec20c148da4095803e008419d81ab00260e3c0c3929523a208cc09480ed026a04cc81d962929b63acc15b901c8117008400f833b0d4e232c44083990592230c45e88c1238222fc8ee874f06ee1884ae0408780da025404581b921da062c91c40358c420e443a595c0805f1c4c38e929d1cdd007e06680fb014a00bc353803503aa231447a88cb1102230441780210af6058c00f836f010e461c2e689bd013231dcb3c963905a610040f78a8d06e60594065858d01361cc49f0976b13f61f6c1bf869918e24c642418c6f0dba14f425686211f190266043801f06de4762043c01f06de033427080fb014a00bc35388bf18d200d40ea88cb1102230431b882f004215ec2918299010e0bf404c8e6f055e55b41b981f903260654b1c840103de41ac4eb89d902e2033c96f88668133021c01a81d5005e033407d819d0d4e22fc63482fd232a007c1b784e104ca029446188bd118218dc41780210af6148cb3c840103de02440b28169019e0abc924956d0e260dccb5b877303f20ebc52081950132489c3e887970f2a181406f823b1276026c7234099814a0e4c54f4087803e0dbc01a8087071e0e3463e837520f9007e07d802f0d4e00d446588810042021c0668013071e030c00f918718f631dc0ba8401045e05943989066803f030c07d802f0d4e00d40ea88cb1102021c0668013071e073c200816501323f7400f80e706ea58e465b401f8d4e23048e08cbf19721a0c00f40c3819a03ec01786a7117e31a401a81d51182470441780210af6021c009838f041a461c3d28c7b02ea10040f7822f02ca032c04d80c30a6631cc00f8c210981083606680fb005e1a9c45f8c69006a075446188bd118220bc010857b010e004c1c781cf033a0bf48ca840103de59e40b280cb2ca202647ee820d01ce0dd4af090e7153a03741648a0c841b148c65f8a9f192e1c7426084b301364fb20e7cc7b2bae31f207dc1cf071e0dbc07d82e91ad2412207dc0fb05fa073c1b780cd09c200d40ea802f0d4e230431b882f0af6008429180ad2cf207bc61b8a7b01960abc34981eba22e49ca0e7c0cd01f6067401a81d5005e008493880ad187e575c62040fb805e00840568c3081bf1a9c46188bd118218dc010852323761dccb5b81711b7d00d606f8705005e1a9c46091c1117e47740108087019a03ec0f581cf06e6258c052899f17e6067417e91f92c12095c895914125822fdcb60879127021c74363803517dd073e01786a711962204043963917e503ee01780210af6021c07d874f17b6596c5f940fb810e033407d80870042171401784ef0d4d037e0f580cd041a00bc35388c1238222fc8ee8021010e004c1c7816301be067417e83cb06e65ebc8fc9609065e029412b82592256073c8a0802325822fdc1bb879127021924206867f0d3243c4158867c879700bc35388bf23ba00842bd8523010e03349b2936d0aa60f2c27080a517de40041c98a708797021c5fb4391ab62192434487dc839f0b8c14a822f039d08360178087004202b45ed41eb810e033406f80fba30e2fe206fc08717d1026629980992509030e0e6818b0a264f2ca12402f830e0bf401780cd03d60834061839106de138404d826506ea0754009829901f639bcb148e5720d615fc33295d501be219c41f8a3e81f702941c884e103aa008407d851d07270bf41b781630b1a1a4c1a090cd0e26468c0b2895b063e0924afb40c3810e004c1c7822f263e004c1c780c281f7004c651402f804200bc19c8013187100be0f5820d072200841ba81d50e9e004c8e6839323965a0458f85450f2e1e5443b887909d6064c0ca81650e261f44af0882f0a9607bc2ef8605005e02c4a1080fa8723039c0098cb081f727d407d437f8b1a126c99696c9268d0836009808717e1030e117802116762fc2043c0cd0186021c106437791220082043c021010e1a9c46091c10af606642ce837706fe)) (q (ReplayFast.packedGroup 6 0xebc84c909b21261b0c3df909d02760174808823700a2015c0538f052822534a02ec13b00ba4c3c053826125fe3da497d8c5e8b1742642c5829b2b26404c88e91172126170c2ed8601202242148a8909d075e3c1402b8755046f08dc36186050cc65554bd6884d119a205c38a86868b1742647f982c702e63b02231c5e90cc6162c842846308721b14846458b807245321e6d09b2132000472b83cd0ba240a415f8ec12b1e424c2ee86c30b161cc41e1458bab1e424c88b8439051e423480883f70b15174672b90990cc6000488e90110ba2424c2ee86c304f20f0c1da911708c63b04351867b0ba51a8e01382790b1210d4431908d07ce045c78945d39ba2374c251956d16ed1746000911d2022563c14e8ec1222e009c22686f308b63c1408480b101aa1ffc3f286e72a95116e09b82ea879b395c84d90990cc600047f985e9058e3b041e6901104d6116c84986c30a8b0f0c231c43908c642340708f0488b7426c135805521320af481482c71d8200ac2f4845b229a3c1222dc001087b374c6e88463025602ec838843d08b5118e023916288b7423484c90850e020fbc44793930ff2234c79e443da2a2174c2e885c90b8619ec095824101761bcc21e82ed0946117c1d280db000e02fa1e6d0991fe60af481482c71d8217a484d800108c6424c7a786c3079a3c141e18439211a5aec37a845a8787395c1e19084879b3b0405d812b11aa0f341c281e32705118e84c82bd20520b1c76080bb00020acc2e985c90b86090484d8dd11ba6456c14b8d531e0a1f4c12f891b2bf201a485d86f3211a115c5be4255852a016451094112bbd05ce09d803b21f100066e88dd3209205cc2318791211a15143ee803f0bfa1fa484986d5049a09941489011000242142208445085e3b04352811926ea3c1435182448003181c36a85e107da18c446c88db109e221c12a8001077d1fa63ee959302e51f767dd84628a8b1e44846846302e6412484d86cd1f7600fc2fe824d04ca0a44808854520523a2433487dc8a8b17f401f824d05224044ac990931aae3b0408c953d1e0a115c2a2479188c605cc8248437087e421476080330f2200fc2fe86a52b260934849829120221fa484d93751e0a02c408587fb04891fa60b9879108c617f401f824d05224044132843f1d8210dc842803320921fa478280b10216552c3fdd20101a91fa6231843f0eea41223c8c4630c6b10fca7d4463a09242641f987970c6a1e4437f908d2092426484986d10cb205cc84d86632e4e118c80882730fbb03843e8c1271e09118e84d908d052228542314791a13241240b9879107e51e5e8b997268f2325d4b93463582e6196414f90492afa404431a81730cb20a7c5b444ef881e13ba31ac26f20e113ae161904888c73c14b5d845a88030b0c7f94173a092395c200817308c6423408d84ed1d821a94338863521260a2c1fb84eb0ef7009c058972b0efa035231ace57209210040b98463211a13b476080270d4a046c31a901100aa09c43c8909b26ea3c1405880d50ef61ffa3c8c4ed1d82009c08d9137109a1ff406a80af101d18d633885fd05263aea276c11b088a370c842826507de1e4484986d50f16290444688df0c6a41c4bc381af063a3cf2231c437087e421476086a5005a0454338846321361b8c9ba8f0500a602c406a87ff0ff62224400878b2126183407484550d71118e338843f1d82045421b9085005a10ec27690930dda48343cb901100aa09c489b88530fee01f43cf87c1063a118a3cbc671241a184c14992c322c91e5686b86b88f2300b413282932022015438cc0810fe21fcc4278887077e16e412a4173a09242640b983f3858a3b020b9d09908024124b9391731cae0fcc846811b0da637446e9909b08e205cc2218431222e099438c90930bba0fdc2e688d911be213c45291372ebe404478288d5094655b238cc265023637446e98293202244dc351c84f10b60b74251877087e710e43268173a10a179c72b817321260a2c1e1d7430f165a942e641738cc61b1c01685e7075e36141499071202208dc89b860b109a215446b88cd1036221c43a8687077e0f0c351871907e615f484e84d3062606bc0b9906a8ef71f9412744019cae1964a7d90491fe609f4015843f088a423484285ef07de0efc764888f0ff226842004659a0923fcc1619098806f1eac14e89eb0cb2093488b83e70eda1ce40249085213a00dc79e4775aa7a1a923b1c1331f551d86808875584ee41c2398c28d20e11b9e13a907089df1b9c277471f826a3eaa38dc28720e11b7636a8f248d4f1fd403f46659cae4214ba1802d0bc22684a60955a8c9b45cc84d463f8b82097a2e6c6c32ab117162fe90128b7f02c408684d08a97045c88c45458162091402b88e689e70fb41df44ef8c1a0a7c41544ed85160adc814867107ea1784aad88df0fee5cac275d1511e0913461f685e1223102ce05980b1080240a2232c1291f55118e79e81af20e1116e22b8bba88b30a0c83843cb87962e0a210ca67175e01dc571440d9aae370c7644401aa7a3c121ffc46b21ed0ff6a1b8ba687f35d0c84943df96f20b6c53043cb8d76426c1d6cda917110e4e4838ae487230aec760437f97461c7435540e781ce29321bbd0711fe65e2c14095671cad0cbe16a84ba83e315fcb3988b3115a20dc48e81f10aa6588a184c0031f4d) (q (ReplayFast.packedGroup 6 0x431412f83810ece01a43eb856d0ce63f8a3f4cf311e5e0af479d47dda03641bc15e8fe48fa7185c23947d18fa2382480347d18fa209acbc18fe48fa3388c1348e488f234e64bd947158e2a420a3bec77d21020fdc727477d87da0fbc72947258e4a423a386c70d21111dee3fa88e88ec3097412d85c1000e09323a0cf011cd60b1c777472b84b609740088de88e4b3fbc15e902282f305e45fb47159fd60af480f470da0420af47f646a382223bd228acae900ee2ed20e2c1c5037e14521efc3df1705181e395917886ef181c1bb46878c1a18543c446319b0a093439e87828c171674c004453a4f2114a303c11b022a3ada2e9c70d258d015e02b8e51022637ea268c2a50c3257b224ac03f2a9d116647684fd21c9102e013808086ef37c408c8e5a850f198c070425580ee316a129c2531ca60a1c836425385160a2472440af8bde00e41df96a513a1015e08d810f1df9014609483aa806f182c4a09568806309048784001800200c412a86e50cd6015c2e285fd1cae1a5c01b909300a2099413c824d2022001cab24051800200c412a86e500ae17f43358697006e424c2e28e57015e3b04059802700a2404402a8253086e423408b83f701aa1df40404253800200c412a80570b8a395c37285fd0cd61a5c01b909300a20ccc80840378c1a00da057c5c51cae1114ac78dc3210a424c147878b20222214303872480af00c400083771fe60954018800100ae395c205908d015e40a41c8956720223fcc09d81271e0a1254849860708b25c9412944958dca0a8417540af84aa00c40008dd11ba654f46ab880f080a3c1476080af0b1a11040868349210a1344849440b84aa00c40008dd11ba610fc21d8ec12a16101633586e51aaa1e7c3d285a90d2d015e7f9825500da125480885d3211a101481483910056111484285ef07de0efc02b8884880b09540188dd11ba60904a9e8d57101e19ec7828ec1003a031420285f10c1a102c1a445d380da3fcc12a843f1d82542c12a843f1d8210ec018866b00021b946e88dd32a7a203c6aa8f05018a1e7c8d68404892b01b401882550cd60004372861913821adc21184952a7e49e4131449580020954018861913821b9421f921f092a3b04782875708090956018800104aa424c34385d30d0e18c4000803121320954849805d1d8209e4808911d1e7d1a1e31880010062426412a909300ba1a1c72b829b0d461a9e88b844c8d470a6c0a486eb05d51a1e12a90930d0e404400080312132017476080270d4e3c1405881090d460352353c0010062426412a909300ba3b049ba8f3e8d471ffc3f288c88d0f0004018825521260144318cff3000200c484c825521260174307c2c71d81178e375852f07fe5ec430a93a680bb017439885d39cae559c3b0405d80ba3fcc8b990290bba174c72b813b2ace0a6c8089117210a0bac36086eb211a0fb42de87d08ba701747f980512022174c40e908c8ba710e4199c62d210901460368619051e551c12f91171e0a014484297430f1600b444787f90102041c088833305d5162e21c908c84ab0004018824f1d82426412a8ff30bee0a7479f854b8cee3aea12ac0010062093c76082c72131093e84c958f1fe601768b996d080af213c02a824e8063000484d80570062171472b805d21260954808827909e63b0405980270c5a55a4842884d086e1ff4846811701a913ce3028e57087e111484690852e861b242f089d50f15095602e90930002015c01885c51cae0a3c6e191171d824214ba180b30bc244642a58107211a1bc4175405d8002015c01885c51cae426cac78ec101660174814866904aa4044207c62f109a1b9cab442558062015c00085fd053a09340248f3d0b8a395cac78ec1004e02cc377915b30523c141f38053081e41c406a81af0d4e1ffa02ec03100ae00042fe829d049a003cac78ec10dde171472b953d075e517c78290110b1a4b0c207974507ce41c413a877a8063015c84d8ff300ba424c12a901100623c14a9e902905763b0421f844508b24234842888d0d920fb446f89d080633fcc02e909304aa404413685e300ae426caa5884d110e11647608031229911662f1843f088a4234842803909e5095684d805d212618147f985e300ae000422c902905763b0421f8445211a4214364803907da0efc442888d1172237c3b586311e0a09547a7445980ba424c7f9805721360004a9e8f051aae19ec7608405052a560430e84790b16423422b845916e1162e378814905d510168498e571e9e04243bd83f72e8610dc846405d9fe6015c84d80010dde1014808858b20520aec760843f088a423484285d11cae0a8402e45d18bde00e4135805507de5c14aaa458b8002015c7f984052022426ca9e8f050b163b040598031081e03543ff87e52f16552a207c6ef1ba2374c084810d1cae42347d582a1081e271c3a09615038a06fc30792e48b17355c02b44058be21bbc84d8dd11ba6456c14b861330523c141f3941100e60ebc81482bb016a3b0421f8445211a421422b80390bde0efc4428801079a395c2029583261e067485d43cd80a6044407443afa2ba184c14b823f0be21bbc338920d2862354c39a898284c3421411bc4451d81017609d82ea80af426c0009099079a162c81482bf057a3b047f980452b1e586414d90132126445c2e085db00ae56043b04057a10a) (ReplayFast.packedGroup 6 0x1bdc04a83ab0746093c782828707e5093e1b9810f195a2a641bd8221049e2fca04ac06700a201a414990932132017488e86f720921b4404a800080d3019c02e805100d24262127d2dd162101a688e87552091019e7f9909909d63fcc033909900ba01a48b9860e80d3014414b909304ca017484c806905be118a034c051052e424c84c826500ba01a4307909b0d86000400983c30cf604ac0a18f05211a11d422b8cfc80d30994171846280cf014402e840100ba3fcc84c909b00ce01a412790930d8630ec17284638786183a127c05100ba42646e98dd11aa6093c23185c328b2183a127c24f0c1d019e000801300d230ca02ed0991ba6374402880670d825dbc02e90490da2424c14fc29309090176bb780670d8240a484c8dd31ba20144147829f2136121402e9092853f0a3c3608dd31ba21b0c242909280d33fcc034805080cf014414f8066850f04a42324067ae4e014403382872edd12162fb843d88c6354a143d09920520a1c15f8ec12b1e0114b01863120e25e1c65a428785ca0a1c21e4069a0e20a04141806880cf0144033829faede0a3cb93406780ce5c9a034d0932afa395a033d76f00a2121430c956704be0974034806720e2395c00080131ba637442c58c55053e15122c5ce570002004c37486eb2126423414683f725aa313a242d76f205200040098485190d15161469092890b426421e958f0dea050c173446580c60824b09425384a6410481b828d1c79015e02b86a31c79118e309957b00d2202a200c6192e110af62e085c31a8e097a14fc5f721750a1ea358d83002218fa127c29705ca55ec0f5c007305901460f59099049e0a7c82482bd07e6404484c805104ca404482490930da20a1c782812705550a1e00080131e4a043c0898e5712ea4232028c0bb2092426402886c7222a426a028d049050e3c14200805110b10af6b93829f849e42640f5826505be0a7c84982bd20520f0c76084630d861b3c84d908d0bc63c141638ff30536395c08490990d06207c54e446384ca0b7c1e18ec105c2215a1e1c5dd22e643e484d804700760f0a15ed011057a1b0c84d805d80ba10f615f8ec0857b177416f8265057a0afc7f98ec10536011423294150b7a3c1214fc1eb20224264132829d05423fcc72b82bd2052183c02a909922e6426c21e84631e09093e84c829f20920fcc127909321320a7c82486d10002004c80881eb04ca12142a2972710b2049c0838f251e091516127829f054a07aa242c24f053e0aac0f5429fa13207ac14f8ec1090a0a6c41f4485853e3b04808824f212642640f5848521264264367908d0d8254a417644859cae000413280d3103a423424295291065121617187e8853f093c84c81eb053e04ec14d803b21f25db2232ce572e860fdc2c5429fa126404414f86c300ba426a14fc5dd04ca017484d86630a89093e84c824f20920fcc84c824f20920a7c363879721350a7e0f5829f0ca21f7214fc24f209242641f9824f209242640f5826508ca1b0436386d3213642343068439210a196414f8e5722220f9c2428f0507fe5c9a242c02d0bce5cc44d04465a092404484c82871e0a1964b93846510b10a1e000801304ca0b0c7f9829f1cae0ae4087902905ba21743f291370c99093e84c81eb053a3fcc307901103d6093c3608a1d053a3fcc1508e57005642642f482651e0a0af48149173229a426a127c0cb202207ac1508e5700aa0b240008013050e3c140958715103620cc2bd824f2a025bfc242941119f91c5605b812b0542395c14e909904ca1bcca0a9393087a011c38a428783d6404484c82650fba1bcc374908d050e426a435cf0105723bca432d125226d216605d946a8d471a8c81f48579706034c54c483d90021fc23f4ca8f002629823eec09517051c563ee870d0e2a1fa41f787012a6e234a419ca6700262aba0f5c1eb0cb2412484c97270eab0b145298ec084d7157c7b641eb84d6426476081eb058e21947f941eb83d61d541358ec121320004419885683d707ac3aa826b1d8242641638ff3106e20f20f5c75504d607ac42b885910cb445c7d5814b089921667609099000220ce88b80d3150a1a0c41992a51511215e13588439d82426441fc2c71fe5102e02a840a83d709ac7609099058e3fcc0f5909904d63b043aa82c71fe6000441f883d2b2641c4bc38601202520f63608ec1202242640008e57004e20f484985dd222e034cba18f12907b1bcc41e804d089920fe0698a86907b17dc1264755a0221b9c72b978b0eaa17dc80947558eaa424a41bd0132b2618043c147d38cf61aec8b793750fa520d6298853b10c51f1e2ae87c6906715749d9482b8abe500a40cc199042509ae135881922e6426484d82eb0256050c782908d0cf6115c36284751935207e2c68ea29033206409581430276426480890291e0a423472b82bd1fe6563c88b90930bba09e436797430b79206e68680131799206613582ea841f08cc107426b903245cc00090112136004c135812b02860b94782908d0cf6115c23a8c8084d745cc84d9099017651ac06d8ff3008e00ec2f490851cae09ac1e190930de617448464819aede563c00090112126004c40c813b05ca395c3988c329033445c842958f21264264a35805d0c5a1bd472b84ab2eb5205e2189148901b32140098b809017019c85d47ffa2e657d23fdc6192a8e)))) (q (q (ReplayFast.packedGroup 6 0x395c082909301660004028845b08c6426c1bb908d07ee046c365828b00260b746568c9110ba105446e87f52ab602142ef83d9078a091a1bbc0510166116c231909b2092395c082909305160ddc824805108c6426c365871f1531118e38883a288b7412472b810521260a2c00080131e0a043c22d909b0c0a1b2c33282dd10ba216c46e88b908c642341fb84570b76556a231c43700a1116e8248e571e0a043c082909301660144203908d0daa0fdc54c8c91081b05442228414880f1864028866b0d6e114c199d049048b1d0c0284105a092395c38d80b30c2604141228333225202cc14987148667412484d908d0d9a01442f886131e0a115c11a8c5d21aa196a122c0510be2091411ac05105263eea082c05107460df471d40b39cae014480880b3020a0b9437286f105c21bbc84d908d212609e411a8f052a7a40a419984071d8108d60888a7a820b02cc36090111cae00040098051209209c40829093046a426c89b884f10b60b741bbc115081d08d68088e5701664124082909304e21b04000801300a21b8c846811b1e4a0ddc782410584e2000400980510dc21bb484d878b211902ce8088105046a02cc2069092881f13cc760433385763fcc88b8332881b395c206845b211a09e4405440d9cae09e402a8f05076a423408883f7070618cc3f843b580a210fc7608e57021209e430740b3846a041472b901100a21034a9e9029076a426c334845b211a101c76080b3081d101e0288dc322c63fcc02385d121090ed602885f11cae543c2038e3b0dce11ac23783b509c626dc702440d846a04148088e571e0a103484d8463211a1b9c22b811100aa0144ab488530fee201c130c38301d20fbc059826088c71b9c20dc051087e3b0408480b300aa55a442987f7100e5cac07483e708aa3eac0a584bc881b014411a81050fde435c203c60d138108d608290111cae00040098051209209c411a909b226e1e2c42a908d1176103484984070bb617ecba1955a881b01442f8840780a2091621f840700a108d68088105048a395c8248051046a0dde9ba8ec906ee1a9211ac051046a13b4846438380a212840408ec10056370c7f942459cae41241388001002601447828245212617c41c1909b0f16423421f84079d12118ca7d4245a092395c1388051048a214c3fb840d1cae3b04a7d972b222e5d0a1c1c0510cd61fbc3068794805b0f9c13884070eaa42143f887f3005a213c44395570b720efa082d0111cae0004132810508360b7c3fd90930706426c41f8ec101a6215c40e88478d92423241fc4f300a1207672b860f8c1e01421c1ce57020a106c3fd909300a20b7c13290110706206e846880b87ee015402888c90c5a214c84287f7088a12847604383af6249d4235838320e627023fdc0512a7a40a416f82652022015414e90711fe61fec84d95690576214c76087f7016e4e4c222843f1e7a421484683ef11a51fee1a494951c75106e08282651cae404400080132092106c84687e58f1613b484d478b82360a8a276d04900a24dd476484ed0d49106e082904900a210fc3ba42358cd611ac9e041059cae0144782810505be106c11a908d02221e2c39490930f730fdc54b8a991522120c86b8a928f174234782909b08ae2a5c54c8a930912435454842359cae4044082841b046a424c3b08050846b0994028829d1fe600ac394909b2ad210dc4269085108e17bc11a47298be21834b4f89c08837041416f8f051cae1ca484681110836424c3c8939907ee2aec55c848321fe2ada20dc2df05920004028867f0c42195420d472980a2041478290111cae1ca48498761886e0cca394c2df05920004028867f0c42195421f8ec10212106e54b8a99152215ecae941059e0a09948088e570002004c02890490836043c082908d0546426c33586dd2126183471d86b923565a7a151c6cd10c9041678290112092395c028841b04ca374c6e88729020a0a8c84d913710a61fdc3aa962d20e6163421f83c30d491d561f38407134200b484242a38cd618343ca8656820b4124052872900a21904151973f020a1d0e21f86a4820b19c40824729a022412472b810f04ca014484982a706ee3b04307c84b086e5d0a082c60f28bd018e14791290c3a17242fe824d0012551c03181050d2e0b94378934701fd041614787610bfa09340048dc3222e018c34982eb0266280c7b881048e2b51a489f47118cd6186435b838103e513ae3be84ea8deb19ac8b046a3a8ca48a48f046598ce217f475d464d8c3219ac35b89c109361fea31fcef305763bba242c4851be115162fe85450bb1183e03487351aa117a677692688bc754e43c545bd8ab61ee423984fd25c511be335860d0fde1ae423789c48b1757ac8fd45458e8639e2275d0871ca20fd483f44859c720aec711410b890a042c275441f856e3ada1dcc19f2e950ede1db83b9083d12162428e6a89d73bd4086903e878719c41e144859d4e044c75b446580225182231c6711d7510062f88671048218e491485d923f61c42085c11902163bf21f9cd8b1b560b046ac43c38f3e35521bbc2ab1b8509be7398eb5099a3afa127c26f04e641b204ac3771c7a3a9c08b903e80d31ca473c4067b03a3a0a02ec73526d10146028909900ba019c88e904900d245cc1f94069a132019c02880690526424c02e911d20921b441488e570002) (ReplayFast.packedGroup 6 0xed60098ae315d22b6c56e82d30c110ebe0098b8287230cec3128077091a5c821c1cc8b054605b45bc43339aca2dfa16ec01316ad0a8e28e871d0afa134a0b7c33b2bce21ec91588bd10f2470431b852b0e3a15f4931862303e64e743d784cf02de1d443a6879324ae1a1444d429380260b44531428b80262e2211bc0130f1e08dcbb8427d8676004c5ec827d16c9046608981191bd50a1e08b8e6884fb063c9e34271816a2cda0f8c16d03e109860098b84848b004c5c3423786ea2d5a11ac01315ce3374569420580de1aaa0f9c57d2c4503ae0098a6d14d603ac52141ed80262dda082c01315a902160098a6d00260212075cd65152903a62408cfe816b1c742f940b38006385a03cc0b300ea01e459f40b3957a01ec52c408594d65ff452f405d98b22c02028c01316d100b60098b7a80030004016806305d100060318e570002004c028805d010a02cc84696ff022e08dc20a40b380a201740f68000810b395c016805d010a3c1408380630002004c059908d2dfe045c7d58ec1046608bc10280b7272643aa059c29d1fe6395c0428f0500a254f40749028810b09f4028405d80ba00b4031876305d9017601680631cae00040098f0500ba404414b9093010a426c059908d0d920fdc22b8cf121aa33f2059c02d00ba404414b9093051e3fcc72b802b04ca0b72042c02d00ba404414b9093051e3fcc72b802b1e0a014c13280510cd6186437a86b908aa114c81480b5020a42341fb80812b1a1fc202ec26500ba424c72b881b076a3c1202ece571e0a014c132802d00c60a747f9802b00ba4234042909b08ae552c42987f7100e01f407581ab1f5607d411640859e0a01740168dd31ba20144335860d010a40a420283490e5238ec2de86b8810b01748468e57005a0a747f9802b00a2014c13282bb1d82111484283ef0e310176016829d1fe601441328e571ba6374421f841b1d82426c15d902908761012016c02d2092018c72b800100260174849828b1865017601680510be201746e88dd30879017672b9049202209c40318001002630cc016d0491cae0144231802d00a254f4042805d211a412484986d500c600040098e5707ee33c420a8051088a1a92042c02d00a20214149953d1d91021602e908d005a09948248e570002004c3f2901080bb00b4031871f0fd100b682480631cae000400980511e0a043c016909300ba423436a83f7155e1034678405d805a424c8248f0504ca014402e845b21350176203802d2126412472b8f05021e0994000801300a2404436e8761211900b6132904900c60004009802d213601741498085211a1b3464340858c6a014202ed0491e0a426c0288e57021e00040098dd31ba24044151908d048a19c4143920c805b00b411a9010805b1834028866b0be23c146e98dd1005a0edc02e82410bb20d243cd858d1aa9017630680510cd63b241a4823d0a8900b6824860d00a219ac2f88e57021e018c0008013005a195c19982410692163421f843700ba01cc501894880c7395c02880b3010a07cc17286e50de20b84377909b211a424c1fb838304c254f403190291fe60aec2074261a1363c14088845704c10e0e042805103e61bbc84987311cad0986540849f150507ce04280b31ba6374402881f306ee40a413080631fe60bac095839084c3395c0288f0504fa01446e88dd3016607cc1bb902904c2395c1c1873121250e0e0f980b31ba6374402885f108790dde33882bd0d2e0a1e2c683c284c3395c059808503e63c14130909b0e760a1c849805306ee42341fb876b0ef60e0a1bbc1f3010a395c0598f0504c2426c39d82872126014421f8ec1004e0b72143c05300a217c4c1483e7075e40a405a8287211a115c1c1883d07990a1e05a83e700a210fc760972b0fe619a4317426183e6021405980510c9a0baa0f9c0850166000413282972126098414381f3213620fc0698ec083e701440f986f50e225bca143c08500a20984a9e902901660a3c7f9829721260994143909b107e0e42143c26101660214838829721260b7c72b80510cd6487c0f986f5211a4a1c1fb81770d2e1e0cbc385fb082a2af2130ce5700a23c14130827d8222042414342619cae02cc042828f1fe600ac14b909305be0994130909b04fa0b7672b8f0500a6014421b90852e86178a13ec8471531098604280b3052e424c1478ff305be395c02886f508a640a408287b92119041602880e9887e0e42042c0b31cae01448248085020a098413e828b1fe6424c6e186130dc21bb4760909b211a025407487751e0903a637086ed08e2370c2fe86c100a602c422b80e91012229c352840109260f9c32e4261820a021482480b31cae01441308f0508c60eacaa397650dfa04d453d4261820a021436090491cae0004009810f06ee426c16e885d10b61fd4400826121265b9c332426180a60144376908d08ae09821bbc10f00a61b04000801300a21b8c370908d21260fdc1bb838288c7045408d82879d8210fc8464105820a021482480b300a2513c1d5953d050e1a92082c265010a41240598e5700a23c1411a9093020a426c37e845b886e1992082cf052092043c11a909304ca1b04000801300a21b8c84683f7020a40a46ab8ec12e560dde3fb885f05b904167829049021e014402982650d82000400980b505ba216c40080e908aa57c48864085a092)) (q (ReplayFast.packedGroup 6 0x333c29b84b10d5208c411a823780de2f1a11acccf0a6e4edc10e8227046a2e8c608866706e652646634235999e14dc1304231846a08c40328ccf0a6e12c43549279046e01bc5bf4237816a2dda11ac23100ca333c29b93b7043a089c25886a9046a08140378237179508d638e82351dae09c41c18ba684e308dc1454235816a2d6c11b8b66846301946678537276e089c1188bd500263462118c065276e089c10e8ccf0a6e12c43548235046209f427f8270860f2efc0098d0085b334540098bd084fb304c0098b6484e34e941b98667170d08d60378bc8846309f41c18d1c83b347f421241d1881238d44c3406586d6161403285370b6608a4bec806525e6161403285370b6608a40e8801f2f262b5a0e8c58500ca14dc2d9822903a2004c0ec823515425e341188a94846b004cbc98ccb0a6e522411a827100260b62138c0132912341cbc68c76846b004c4228231199605b43c787d484631d7c11841d980265e4c66441d180ca522429b90e50b0a16cc11485af03a207640f68b8a83b314dc2cb81a50f121e141878331080659a41ef8db083a30194a44853721ca16142d982290a0a1d743af8c770b0a165c0f190f507be0bb41d69064831b07540c7849281d71894207409987ae12042c8852b031e038c78b842526e61dbc27b406586d60dbc2c2809901d6063404c858524f2019411494eb0b66081427f93a506e62e2c583866703b23042032c0990f4a49e40e8818d0b0a433c2cb93a703c6053450984ff0a0a1d2c3b2857301ba16bc1ff841d08f601c45c58065040a08d45988b3316522cd45959145113a4d8a11accc703b302d4664418d813216140c680eb892e439407585b4831b004c04c9279172a026493c81d10026133c66e8a6324f2004c56b9279099e004c0c6823516c5063619d80130b0a433c0a68a13274e037434c84ff0e961d942d783ff00e206340328514831b0cec29580130e3a188c0c6890505b64b145dd8461175d074604c94a1112a03ae11484ff274d02662c290cf0b2e026422c849721ca16d435484f909fa08a487d80f9017e09c4075409984e201cc04c90cf060e345c5d38d1d156a346c59b8cf71a0602d43128205084a332c0ec81d118290c1e1388099219e0d843c7830717462ac46898cf319fe123434e90da860f01cc867832f040a1aa4a75847b04520ff40ec81d115421e3c069830711e224a463b939b2c6223421fecb9b15b229945ce8cdf17410cbe3c782a30afa588c48b91dd27020ed40b6832f16610ed61fe8ba086c32cd45598d191a2a340466f8cf484e30264a508229112a0d8404c84af0d52528411488950a8e33241388c8886c3151c5c540998b0a433c2cb84290132116424b90e50b6a1aa427c84fd045243ec07c80bf01d716a40e4833e813310a4867836108f602640098bb515d22f5c5368bc117a6336c19d88991102591a04cd0cf002610a427980eb170a1e3c00990cf076a2b8c5218adb01322b721dad4eb04520cec8678073076a004c0ec8e4d03a2100421043b58a5a161486c93ab252a07b2075d0cf002610a42798b850e9e03ac1da80130a390d8686784290b0a16d4bc886a9045213fc009849f06c216e224fc01309e601b41b08bb515d22f5c5368bcb17822f4c24f833b2c790d86009836109e514766b2833b0a2b2f144878baa86c30d842008c7689e72f445ea8bd917662b9c5358cdf177d10a6a50889509fa151411490fb01f202fc12284af0852108c27986a92dda004c2c290cf0a3a265c5eb8a6d17965ab4b22871d0a2a17fc732451d8a3a09122a2c4f3095e004c86785450b732ed45748a6d223e2f022a2d0cf002612bc27985450a3b528411484af0d52225428e8547870a52622a2cbb315ce29ac88f8bbe89e7225427f84fd294208a425786a90b0a433c279842321f601649d593af26f1147e0098b9489e7004c27983611732147628e8013172114760098b951aca2b5a279c01317aa2ecc5738a6b177e0cec240907489e34d44663425787a6095a276c92110260492271c3192b261e1a11bc78f0026138c11b8ad289c70dd4bb881048667004c199446f8d6a11ba269c01317325eac5c842718eda0814138876d040a0a8c0b68b06899f004c5cb44bb8a3e05b473f81e8894307f45df449f88fe4902249c51f1db605b473f447196ce2d7c25d8b5c88df30340098b6088d729d40098a5e88c730240098b5c865f293459b8b2916562ce4197445d9d6223ca22dcfd7089907de0ea89af03ee0dcca24445395de241c599441ba88e1cda017c76d005d103e204965f11a110365a081d715e1101e2e194d887330d1473840df81be3232106c4c304190e460c781d50afe05b4902925485b31e3c3ea816502da3d7464141bba30e14e42c280130d060e4416c87af16d6248448e891f1246225c45888bd11ea22041ca8373073214e42be851d2ce6133c0b283bb039a06ec2898b8d0fb61234b6243918e261c7494e8b90846b1eac009838f19ba08d41c88a5e8733101c5c8848d0c4a0614a06439185b6004c1c781ab067608a466e8399118e21ec5ae92d324560e42203cb8d07162e4211ac013071e08d4572440580262b542028b5705a61a0c1ba818f1dee151c42044018f1e004c531868308022e3a202c9231102004c7f38b5688031a7424387b511de23c496291dd23821f2c77b84f108b9) (q (ReplayFast.packedGroup 6 0x322205ac579001e31dc6658cc70f1e07f2053cbd703222b3a007c00f00e349e40f640158a4a2b52007c36b00e209f400f80b50a7e5bf43ad92e923c20c6c00a800f12c2287c4e18826801f00340078826802b1d6c8f096fd0a7e0664b4481cb039a209c10a8015001a029a038c27d230e007c6428c8b016a1d6c13e823f0b360ba40388c330a7e1e1c18c837f05e2252a128c6830f5e46f40484071847e02d43ad862100e21cfcb838699059d01c611f862104fa01c405a875b17d609443ed86992a4a0b3e3ee868301223a5446288f50db20b3c619425186e60d0c1858b8b0a7e094419284e3039a062ca128c69117e3a54048430b8a7e06143d0832485e3141cb0842ef832e1842128c16505e108fe00f8c8504fa02d4128823f047a286c50b857913021a0c0c8894501365cfc15482c90c421954ae98a0a84a3029405a875b04fa01c400f830b045e0bb419a825109a257b43ed90730731094613e875b066a0bb4038859b003e1954b61830d2fce0d1473882ef0692094219ac53f062e138c0e3425184a2140cb55430d897a366c0808ee2861709f405a875b1b5e09f405a875b06160c64974430b816a195413e809b0eb614fc3f0887306924ba4396831b0d66501cb45900927d2052c09f893685e32fec19a8b8a80e309f40cc80b50a7e1d6cb4483af070e5f141c4921926f60bc49ba8071061a0c3c18593d90f0e049c1a485d6870f007c642827d016a3ef41c343af84860904038438796f2322c3ee8191151d0dfe29f878706360c649ec957f129509f61b5827c865715dc34190dd1d2902a62bc80a884fb09f419583871bb50ab646082ac84fb007c13e8c84865f11f4605427d96320dfc05a83af174a09f43bc88c1105e0cba1d7c37f016a2e2c292966b117e31a4bf38373297a2fea1c1d4452a5e1b6a1bfd7d901690d8603d8b9a865749e41b5801f190a0dac1954331814a4872195c32b19150cbe0ea9409253e0594bef8d0886572c1c29280b506561c4c396873d0e7e0cbcb3588c123821ebc34187dd0d1221ca197ca1107b22602195c0b527f21d6c8a985250af259ac46088c5105e470447a832f0fba1a0c19587b30c42154c3c3853119064a7c5bc432b8af21a0c19587b30d321f6c1b98ddf17d50cbe292966b118a23d4460882f117e4b149fc875b22a6486c3d2859b003e0e240f1921927aa5e8434c832f06621884325832b174233c46838a19253e1acc2a8969886631e1c28090bd26f608cc099812d05550cbe8a985310f0e1884320832b14321d4a195c6830dae122463f42db8a62448c6ea42ad8ef259ac2908b28848b08540cc913c816b0ab405a8244855b02d40bac36b191502d60ba80b5170906ee168882282eb05d405a918716ed064e8cf871305ea0dfa0bac0b502ea443c5bb417586d6064c05a801f045a05d45ab4193816a0dac5bc4181862e0ab205ac36b016a461c0c3414d830a064a05ac36b002632241b58187003e0dac0c082d9029a287c0098387221e08b422989ab016a081419581bb246506060a682db06d6004c00f823303020cbc44f8360865f47445f541818a46004c0fa81d52dea0cbc11a88bf2cb229346348d9b26b1053616d836b24f20cc41c18181113e4e9c0a68a132e6e1d9409480f500e21ae4185866b0bad0e0e00f82d906c3004c5fd4331a4f2004c00f8233113e0cbc607819108d50cbe47088c1105e004c2048aa085b7004c1b5801f19090b660fa97ee84e305940c29409237e091a0c8c581032108d62c08ffb2ce90186389871d00c2091a118c01f170107f634181dda1ba59d20e8c0031f8106ee2c483cf0e8e4824272830d2c11064e2c4963a8323405c460882f23823f320c3c01318d903ae354824680cb07540c3402fa0ca3b2c15b902e803f00bc2c2801f1e2a5d34032808580262a3a032c01f0a72439478a802f0026320401780650b0a007c29c85af08f6064c00f8539112a3c543ee406583a200be00f8f1516f2161400f8f152e9a1fa40329279003e14e48728b8f00ca02140178585003e14e42d7847b112a06440dd887705b649e45ca97b72fcd019600f8f1516f2007c2c2974d14c2021400f853921ca225478a8b7d0fba07f45c4402f86de161400f8f152e9a1fa401781dd00ca161400f85390b5e11ec8728f15219e004c0c98d0101d633aa017c02f003e14e444a819083bb01940e8c013003e161495d8f1517d500be0328585003e5d3478a8013151e08c403290cf0b0a007cba68f15257614e444a90e503ba16bc23d836f00260744681802f1a01074600980e303a229cc68e4231803e14e48728f15112a01942c2974d1066433c95d81dd06de004c68b8d15005f00bc0eb41dd802629d42318c0b181e305416a860880cb019400f8f1516f106ee9a281dd2d45064693c8c7680cb0dbc0328585003e5d3495d95451e2a5c5c29c90e5112a433c1d782d3172e2e3c5318b8d03761a0c293862500da224a042c01f0b0a4aec5ab406586de161400f85390b5e11ec872889525763c54ba690cf04620614ab0915707761c4c032808517b229b45e08bb517a61a0c16d845d032102161ba823505a602148c484a0846b20cc5e882d1231108c6032823504620a2a11acbc9152a11bc5e5423186ea5eac5358bbf03fa0b62032c46b16c60b6c238401f80ca4edc1138231003e2b52118c36f00ca) (ReplayFast.packedGroup 6 0x8ee05a82ae842309e478941ef9bce354a0f4c4f90f11003e007945083b702d4b8c41ad816a58920c9c00f0e15060602a884882eb007c824416b8b0259e208fc7130e8a047a056c779118648ac96988bd118218dc45f85250b1e1224312924b035a02b207ec0fd02d6453c123946307b105ae20980fc82cf06942349294829b02d4a3e40fd81fa04d69c38c7681fb033c9c38c7b01fa1de4072c8c123820392091c6550f210486389873f023f0f6412340fd83222922072c19113622aa2068c0b52091033e86580b586de003a056c4bf02da1cdc45a83e90365003e056800f02e902b60098b87001f0dac007408782da0a8a007c0b5001e02b4043828a815b003c043830a81532d9c0098c14810f033c2bc8087015a02a400983750e4e21fc9b292a705962e148e487131b2a54940098a630af20dd41878ef70cfe21fc16491c90e26004c0688b73013619447e9818101f903460098f6716d61a6425986510df102a61b580cf0f1e02a406881931745034605480cf015a0dac3c7857903aa47b41b980d1198e467c389871d05ea330a068c36b05fa5824644919f0e261c74a8a80908153033c056836b01a22e2c3c795250d56146471980a881a31e3c2bc81d523da0dcc7488c6c815b02b416e8122819f02b4067801f071e08b4382857905ba0dd4aeb91c910fe0c3c0e981db1dee0b0c1628003068a0d3c1a58d731d0a3d4c7c783170e060bec7918869111a205c8988fac819f0dac5bc836b01a202b400f822b0f1e15e42c78087023e35ec09085250ef20b3c05488bf11820d2c63491dd105e47047ca8ef704761c0c2f2868102460754204940926b2219c0f78555128e2ac40b3816b10d2033c9c080e50765048e1b580ad17d504865268aef01ce2cca08fc579023e1de4460882f04fa29d406981e902ca05b411f411f949a2bbc58c81d708121d7c389882f0f020ab2073c1d5046903463c780ad0af2021c00f80d106d608b42298d7b1afe35f4292966b1182470477b867f000609041a6834f094e12cc7dc80e717460b645ad40e78c6e20bc1b5858f066a08141c5858911c615cc20e87ed03aa0cbc60440d18f1e02b42bc801f06d608b40688ad929a214945c588c101521d7c8e087131dee000c95789ca81a302b400f836b045a021c5838779118220bc31b857923823bdc33f833501220b3c253834f069a090433d836b096609f44718589071630246ba8c0a815b003c056828b06d60c34056c0d1023e039c0f681e30b3a0e1417e80ad239e5ebc133876900261e3c5c280a5233e1c745bf814d0b4d047e09080d100260e3c00f8233023e474428f8ad705260bc2090c0d1001e0484be584e70d420dcc0398123048a004c2698b948247004c4be97c482430344043800f0af20414292966b1182470477b867f03da078c8e89295070a0bf407a80ed026a04cca6d83690f52266416d411f81a2039ebc981ec81a3034407381850a661e3c09096f9233d039e00f836b01a2047c11991d11716007c1b5823323a2039c16783451f5e27bc091411f823e0dac3c78579064a2e8cb3a81dd042222fa192c36b0af22c1c3bc88bf1182470477b82118cfe47741b5808702424e0434c82db18d9048e1b982cf217a0904108850102464d4a16dd1d1252a04d409986fa82430dac644811f81a25494bc9836b01a2021c08f8b8b003e0dac119873f0a6216742bc80e70ef20b3c4608345069e470485e832d1dee3f4c33f87a105ce254208fc36b16f2039c292877911864b4c0f1836b01a21cfc261859d010e003c0d889c30716288c2c488e318fe1c8c640847d07ae0b6a073c36b160d0346068809106d61e3c28c80a90e3a3222068c12101ce02441b58b7906d61fa42bc8e951182232c40a882f0f1e146405487130a7e066406981e902ca4f64068837306864944192874b09c503460cc836b01a607a40b293d900da5e4c29f801f12de047c06e848b01a20b3466096511885039e0908087003e0dac119979317160244bc9878f0af2146474a80a91182230c389882f238248ac77b8003068a42f40c585131fa62c640b681e90366034c8f080e68243003c19d81990a7e08549e997a906d6270c090433b810e36b45bc80871b5a02442bc8e951182470477b867f0c6e20bc583833582da2b8439b432b846a2aa218dce011c3e3a6218cc4b30df61bf431c9004861f245c6b08920859f15e43bc8003306508c62af928a816b007c4064087816a08c400f80b506d6021a0fecd1d00262f6205ac0b506d6072e0618b86816b02d41b587dc824347a40d89268816b0c643c780b5039607f46ca8713061e5b0409080a883fb02d40e583190f1e5e340fe82cf0ebe0bf48e78404859f0cac35541fd839602d418c836b2f1a1e3c00982cf06562cb2090c7c5122e13a41b9812083970c640e5878f0af207f413041cb86d6072a18cc00f05160c62178c52306760bc218cc36b061b003c646430b86d6323205ac0b5061631dc0098579061a1a0c1698ef71242481ca4e8a630632258c43f4319802625fc4be97c52d9a2b5a186c78f002615e40fe8b948617003c14580b485e34a84b3540b586d631dc5c5800f016a332c3c782f12a4a0cac66142f1801e332c58c82cf8ef223048e089b084fb0754a6888c1105e3b6ca048165047f5f7c04840b586d602d20e5c00f0af232343c7868303ba))))) (q (q (q (ReplayFast.packedGroup 6 0x51e417280b50a3206840c482211b7205a41d08373284a062c27a926f036231346748cd30e3a18ac3b941b198d2477413d8c7a83130684a3c82470af6062474a88c10c6e31ec93e8b048343091c0398e95117e477463481d528f20b9405a81a1044236e41d0837303e609ec67241a1a8f215ec63c818986f20622039c2e5016a57c4a3c82e5016a008403981a1044236e41d08373180e00849b28bf6834301cc123802103420dcc1bc81b10e3a0f649b28afa834301cc12380210af606240d8871d07b22baa0c4c2470a320bf4a1e91f9059e099c2d288c10c6e02b411d960f096a547c024825f031206848b84251a36e061a019c033048e07ee28c857b1d2a230431b8a8d030f02d417e8379030d07de32c89f127e60c744144033806603340d381f718ed05a611081d502d107de0fb81a718fa525463d82470e3a09420fbc1a718f107ce1be8ce683675cc4b954187a3f2061c17840ad85fa08ec00ec37905e211b400e9428806703341238519034e03ec0ea8e95117e31a40198221015a05a6bfa94e902ca0dcca0d816903f502b674a88bf0442477496280ad04e25ce2056cc7718f230c43138c6f0cbe12247c18fb3093631c2019c1a7048e31dc63c89bb137e2c14019874f015903ee0d380fa8363008460241a7816a091c28c857b05fa0de48fc82f11d2a230431b8187847644741d140cd848e03342bd85191d2a230431b811f0b3e2a34090c0a52ad5033606680b52356091c17294791c32155c1b983790a3215ec2d288bf18d2477409081d525ba2c9c13d8b2482430084603802117ee14642bd85a5118648ac0108aeb24a205b41a681210e9613d40d98bdd0f0201ec5fe40cd819a091c0d3857b0a323a540c395ad18f5069e12380cd1d2a14642bd818718ee091c74a88c1238226c42bd82470a323a540c391ab18f9061e4608637117e31a48d580b505fa0de4a1e91f90ebe0d7c0fb823b23aa03747fa81a7144e11b412f85c91d75057639c8368819b033407dc02117d103368d582470a3200842bd82fd06f23a441b885a5118218dc8e0823b01f6033457c40fb86f20bf413382cf0ebe47e4a1e829f12bd033657b89b115f5022e11582cc810b051400040339d2a230c91588c10c6e20bc45f8c6903aa14640b683d9031e4d64bee873712161c5c0d997eb01625cac01987f110c21f7c17b815c80e72fd4010c08503c601d427080210f4a0c04181808500ea1384010859f2f02376405a8509018203740cc87a502c6078c00983af0b3a01cc066808b11c222fc962818701f607cc1b784c3189e06c4bed41f3810a01d427080210606022c47080cd01f6230c9699187256607cc1b7c0752d0e02120f9c0131981061e29987cd225653f2066c303010a01d427080210b3e5e046ec80dd0f4a078c00981870b3a2ac455688e1117e4b140f99687155502160668021010a0dbc181801319060c0c2cf807500425e046ec80b50a12318402c808b0332004c52b84ff19164eb40e6408b830e022a1b7c6af2886143c90c436b891e4052042c08501f21e940f180b50a120c0486f408581f201d485a830301f2167c03a97811bb20374042848f030e39bc28c857b0b46232c40a898683e7130ca9981b1883a4f72042c07501f25e0404240f981f20daa08fc243047a08ea010c3030026270c01040f98606004c4e187c9004203360098303023d0246055800e80430c0c01083030026322c0668091030e03e4b43807481f30c0c2cf810701164d941b9896f01ba06c4181859f020e4d941b9896f01ee03e403a8163014a060c01141b18606004cb3a88bf258a320463f95330aa208d2066c1870606004c64583030f1e022cb3a88c1238207cc066409180260c0c0d8807501222a3c0cc8215281d0246181818700ea066400981b101222ad40f1821523d205f40b192692c16008a048c3030026322c009830300ea0dbc7cc809086df2a3cbe586a106e613c207dc30301f50dae1818020830f5e4c0c3408b8606022a042c30301090da6121823d0545061e1818186869f1b0c82b4303ab9a01d2180c4c313d90b7611982cd816a3eaa0d8c1b1129101d603a8187023b0e1408e414da1261b74808411fa87631b208ec1e3016a4e1207ec0a5252d01d605a80fd28fe01d2055c30115bd01d61bd938703c6047407e80b5029a0b94055834f00ea0b743cf811f229e0c9c1b287bf0606203c32c800903120ab203aca9d01a60da41668075187d0da619e8c4a869f4bd458a42cd9d663f3c726416baf0e41c20b3d11712d9047607e811d06f60d2a08ec16b01fa0534055837b02ce1de4172811c8157059c63c816b0b3e02d407e814d05ca02aa08ec8c324562a34618807525a2062c08e416b81fa05341708167160904764658815118220bc069816b059a499c08e434d82424fe21a5c2e10aad02ae09087830c9e02aa07ec0fd068702d47e4433b82ca0ab2055c0ab00c507762bc81dc81bf1b0406f4335808a18c2197c01f212507a628281e8865302d4ab64327816a4322192c5dd0b990bce29d82f28647007c6004321ad1a07aa18fc01f2be50c5e05a9540861b02d4a33430b8522125217dc7590c0d0bc605a91f685bb02d434742db803e4e5a167c0b51b010b2e05a8326855f02d419142ad816a0ca2151c0b506410a4e05a831e84fb02d4af54245816a374a11fc5050e45) (ReplayFast.packedGroup 6 0x5c61be8db6818f090c11e8185052502ae2998a31030a02ac3a3824c804705c4011953505ca0b7c03380c700ce2da2063c0331871008e05282df0442378c2998185227a04ec055819722821d1c01195910526540c1ae8589018d06e62e38dbc80cf019c0dc82210a7e071c13293d703de05a40df41ef9fea459a0dcca3100ce02d40b48265044206fc12685f721260884132816900ce06fc88b8a31049a17dca648de31e2a0ecc01981b90c52189c695419b814a066a033c3af027602d4132822100ce0a6488b83b683730f1c69d406782d2099404e81b90cbe0ebc11085c500ce41ccac08dfc80cf019c1d7809d0292024c09d858d09c24fda033c3af0b8a088405a813b0cf6019a0dcc0a502d20ebc05a809d012605240f794650a7e04ec12b830f10e216342e781b927ee09fc2b3856105de49a212bc169075e02d40a481ef0a7e0884097813b0f12144c89e87830a7e1e24a0283150a161414a328093013a0f3c2ad856f0cf63c1c12b43cf814a1e0c04e853f0f125014a8e946513b6112c34b85d50ce25ea42f441ef906e04ec42141bf84ca07cc0f781bf079e0a0c1428e4c879f4b2c7f443b782763b121d9c26516de2f3c3148bb08763029422d43af84420eae05a83aa818f029428685070ae61314063950287535a2c6778cfb08fe34321d0cd971abe0b046d9439f92ce0e7c15b8ecd126a3b0a1cfd0311e66133481542759d8e3fe415d902c84d313ec285878484230fdc2ee821083e709a44a1827503e5025e1b980968733029483986970baa19ac4e9438b9bea0b147224387852e10f21c0c0031f690dfe009897886ef078c7834363848208f4a56434f814a19ac30a93150bb21c1c3e0432b8aba533a186c43f2f210b3eb2194a312561c4c9158f6f22ad061e16481870339099e50b801313190956853906521661b54856405180a230ca128c3511b4508ee010880c83ef07dc829905b0d8a41720fbc1f70d9e1b2483041f7869e41520ced0a30d9a1b4c85741878d961b5485440ad8f76365a04bcf5b2ea60ad47bf4073815a025ca3c8072815b02b41868096815b094404b82f705ca2e1c0c380fa812f0de42cf80b5270e0bf417891f9012e02b4115854d07421c4c3a2911d048e53e414940ad86f20bf41339493059e47e4178943d09c2067412391710a3215dc74a88c10c6e02b40fb823a812f0de405a93870b3e5dec128809704a90c3e83985f110e1094618782470a3215e4128416786c6059cb04430fa70e0cac04b81a1061d0dd6060867b0cf215ca1b8caff15350dbe1ad867b12f50dae71690f91fb50cae9c3832b06d60c361bc830c86d7061c19541b1862606c21b1d1171311061e05a84c306f247e417882cf030e0bf4a498529074604fc0a58377089d0c0e0a28302869b1624b20432b812e0c3e2cf822b030d0c0e1cf800086033d6c7e082c71d190bde1bc855685eb15e43c7830f0f590b6e0ea93c52979005600a966a853f29a407d8ac4850352c416d427194da03ec5644269a01638dc1408fd084ab03ec5c342178d9e41020fdc6412db905861568161054507ce1348e2a837f3fe483b82811cbd069e5b580cd188d066e3d2914106c9062e2b493150c2e182a0b1c39114f1039e00f8faa81cb11cc23a83e122dd029e7328e59099a380a046d2612749022e12a8a8880bf085c470401781f602140c29525012e005cbfa8c7901ce2a3200bc05f010a03ec0c2827d0a660084055874701160df400b87d8811703ec0428533030a02ac38980972a4a017c045808d18f1022e07d818503aa15ec172808a812f061413e853305fa524c4a688290526262c0ed9590811b0754195967511824704b60408b84425ce489e83a903160dccab7942518d222fcb3a966b0a4234ba02fc08501f6061429995250116017c0728163011a025c14d82ad0e26029a04bc7cd0a2646a2046c05f0f4a0df42cd9525030a09f429980b509860e8417a87470336025c04681bf01420ec4b0d82a506264a041b195b52281066e17a87a50b3602d426187cd0a26066c3ed900906260d7c94086771aa9029e07d9525014d058e07d80ab0e26029e63b80a71a1659d2072c37d030a09f40b18533016a130c51882211bc60ea45038149025e0edc011858913f5029e0c88aa4811703ec04281851372029c1b9808a814f03eca9280b5074a088463b80a701ca59d2055d8070559029e0ea80a7213e2a92045c1d50af655bc63e40858b3e008404580ab03aa02141b981a683630c4490a41a78fce2c120d0c37905fa02d429482f1198a524c25984a70312076c88b8316831311246ab844a815700842cf8187015608aa0c3c379082d02ae1bc80858b3e02d4042405f830a14cc414819d0986166cb818767070228ec02f80ab22e2097c4f895c9055a1d1c2cd827d07021d9cac48a3b1052017c30e8cf907c905a605a8e1881f70334a3c803281c702d41bc92c129260bc4167856b07863fda019c2470a3215ec2d288c10c6e061c63b8033048e14642bd85a5118203ec0b480cd292a18dc0c380d30af60dac07180dd18f20b542c68c7d18e2062486b8c6e83135a5cb27918e82d356b4066c0cd034e31ea066c0fb048e00cc74a88c1105e1022042c3a507460514031407386da167ca4080851c6100ce12381fb0066033417280b52be2091c0398e95118622f445f8c6903aa)) (q (ReplayFast.packedGroup 6 0x12242418ba880f7120c5db406783ee061c368819c80b7163488b824d016a0cacaf4400b8966016c171911701da002c7f88dc304d5002e02d82e5001602d41719117096649cc2e286ef029e105410e82150252004c0108c53165e33bc03d8066825302d4782908d212642142df8ec081db016c1719117096608f428085110346067c0cc83b12a2e17143778049083202d41e08e5680b7002c259823d0252086c1dc815302aa016c0764129ae5208ec0ad40ed8966002c094823d01da082c88b951704d505ee06b81e12d95056e005929516ed016e02d839a81db12cc0a980d701d904a6022803f02a103b61dc8f2a819302d4b93400b81da0324407800b025202d409984471d1104a607680c9101e002c223827b0251055e30f805e8253002c0648441088e17f42c284b32b2202d40ab815b0dde077a064c00b0b1202d40648129026649cc41c911710c64dd46e340c98016162425980c90886445c43182e329ad032625980b5089a04ac37d93750611013600980211a1d002e064804d0016545c2599117049a11342fb812b0dfd013607680f1096608f4796839b009a00fc22680b502f60b943778133249e077e20a81df00260fe45bd41df882a2de401090851f4a1664677417b896608f4078839b01da3cb4026844d016a03b415b40c981e203b40648249047a3cb40ef859d09920dd417180b5107204a418440c981da03c411e80c90ca2092479682530f05032607680f1047a092479682530192095c2228129296605ec17f84e505550bfe0bf82aba94215020bdc17b27d1095e07680b5101e095a13dc0b504af0b8c7444253863a0c4c9a040c981e20324076868b056612cc1718253036210cc103425381da1a2c15982e3088e081e05a8e8883631674745814d847a3cb41cd825681930b8c34585fd047a15b406492172966194c4e483dd06621afcb7340c9896609ec2b682e3047a032437095930c7a359c129822101ae03b40a840c9896609ec17f80b505c608f408382650192088406b80ed02a2054c514820720921dc4782814d211903262fe85710ada1574345823d0b3a0774259827b0ae215b42b4855d05c616748b881b101ae03b406484a3042509ee2b6855d008a095e026844a836315c42b6855d047a3cb415580fd10c64fdc5168127041503f611e80fd03624d02129c38f07ca174a0f8c5e107da1814b54416782a637940a841358a0e3552039c7dd01c601cc63b40e78c6e106a071cb8301ce32dc0718c7681cf32b478a83fd0f56411c00f813501ce2fcc0ea840903ae20b43898c7718d247748ed827b06e61c4c12b82fd23f2524c0ed8327054617dc0b3911d0616094c62f41db86f20bc2073c21f01cd04d65a881db026a30b20edd047147a034c0fa818f081220b44188c6924564d6469a8d6f1a8207c4968824718d6076c63b43fda08e2a621f4c1eb01b6065405d836487bf0d343c3436d9b4a36ac15a8d8a860704ec95f42bf85fa0a8a137c26f0c0256441b6806306da09bc3008d831d820db418183df1f5640a411382bf05d61a4c84c43c1a12641c479e974307810f7e1378601049a00241ef8587101e3a8a1efc36d04de1804ac880628607207c137836d0c0209340048d83056f203c744426f856e445ca4685fd049a012472e80091b860db4123880f04dd017603c805c856f445ca4685fd049a012472e836d0f3e091c15b8da1073a548a15bc659291909be7478f3504de0adc79884cd203d071e18e86012b22071a0d0cf3504de0b1479d9083099a425a0c5c67700bd033e8238c75016a411c5f8821b2e1902ae05a9070802f005c82380ab05ca02d41818faa815702ac0c5878f0e9e411c01183df07d2033c4bb8593006a24a4497871d2382465c12389b1297a06845a640cf8156062c1ef8023019e411c57a8087048e0fa43c7874f12ee164c49491c11362068461143e9a08e31d21efd04705ee2e4a0c5d04719610296052818a811b02940464319814a0c621ebc0a50d450f3e052858a8063029401841f9814a07e21e3c0a513a50ede0528720872f02941cb43b3814a117a1d7c0a50eed0cde0528336847f029411f439b814a3f5a1c7c0a520090d360529228868b02946a84329814a5352187c0a51c090bbe05293fa84af02942a44221814a4d4a106c0a5098907be052977883b702940ed41dd814a491a0dfc0a50e5d065e0528328832b02948a04183814a4c520b8c0a523f505a60528734819b029487840c7814a23da042c0a521e5018605290be80bf02942ec4017819e008c02f807300c22c9400b8aea80c3008c02f807315ad017e05580c7010a02942bc878f00e60e3c5ac89a5134e268c06684c30b124d9402f81dd233e1a6433f86830e26018463b921105ca12cc5fe86f9104a2f7431e864921e207e434f8bfe810b031c0118073010a2dda063c07318f502ae65f9047196601cc05580c70042301a063c073173102ae03980171731019e3be8e50806739443648e52805f15f4ade402380460b7c1d7402384423eac1b68221082e54d41bc816900ce2da4011803318e9008e052822100ce05a40b884c30a66281c0638f792282008c1a68589005e30d40e44023814a3de406382210a66281c05580230736065418d402f814a16240c182210a66281c0b48195228200bc106955d1af100be0b4802316460e6c1a286bb005d) (q (ReplayFast.packedGroup 6 0x1614a4484af003e02640388ab114d2497c07581cf14ee199c0c6837300f2513c5434071813201dc006807114ca2254a1e8a6280e3003404c84af006a01dc03880a9010e03ac54740a9813201dc006828115662254a1e8aa681331614936828100ee322c04c807100ee00d40d5948929620814043858524da01dc5bc40998b0a49b403b9489191101c603b800d00e21614a4480a901322b3c9368d1a81530034038858505022b4493681fc813301dc01a81ab00e21614a448099015249b45d38c570b020cf40748c150cc25c0467b81b7040903a619e8ba70a5606ac2c294850722059410291770a5a137467b40a9813201dc01a800d00e212bc55a8a6d151603ac0e7833d02c5026603b8035001a01c4257801f01322ad453680eb039e0b8438e895d14f1026601a8077035601c42c2948924da2e9c04c80a903aa49dca58820481331614927407780e20a2ca44826105025224038800d01ea0a040098b8700ee5c04199803480ef004c0068a60806b00d40828076806b00340388585291212bc140801f208e5d1c44a925f01d629745218a5b14b2145c527857d0e3a1e3c3a79321006a18ac1b9944f148d01de0068b072a6a1fa2006d4a101320a040e781cb095e1aa400681f503ee0b2486780992912073c59e8107003e03e40768077002640a48468239090207845c2816f161501de1028b79160e034c03b816d026203a485c40ed81da00b41028b2902622e6a0fbd0fb09fa22520fac4af01322cf400690cf003e041c085825900ad075e88b95170899003600f810701320034a0a8201041252c42c284af0b5e433c9fb856d0a520dbc1b2400d8132080400681071d25003625786a9013203dc25784230d5a041c2c281d7001a07d4a359393008e0ebc263928d0e1e1c2416541f588461614257801f265a112c40783c910c652b4372845883af108c2c284af282a433c9fb41cf843e528204cc1070b0a12bc04c8423219e225435484fd21f6442c0e740ed81da33ca0e7d41527ed063e5d9801319e902661408099031e041c0808585095e327c92f8f09090232520c7c10702f102961688c8881331614a4484af003e1aa42d790cf0a72026457f82370afa2c4c0528bb1183205b403240a595fe041c0808077039e2ef460e80d3031e12ea04cc1070b0a12bc2d78539219e040403881f5013206fc58380eb0e3a3c240528481081a2b6a052cadd168e075c579409983ea161425785af0a72433c3549489040a1c740528b5716f602645be41f58b0a12bc2d785392942041c7a541e1976e12045d54105912a14e408241bfac9a2baa098c71d014901c644a84af00e213fc2c291a9274e06fa038c58524da01c45bc82810b0a225427f853924da493c25786a900e2522410281e102622cd46098b450ccd04c6583871d1dae04c20f0d48900e216149368c8883bf3894a3541199b1637341618daa81f31614257867b031203e405d804701b503e633d8585095e113c40788950a6a14b413f407580ea396c08c80f8837f16bc1f585b481eb004c07a8a612a6a2b5207cc0f91bf103d60098b5717122e1c5c282cf01e906c61c98ad281eb004c5c28b8717122dfcb878b5680eb01d407a41a59f0a0ac474141a388ee11d427e945c833f0304a5341198232383472d419d871639820c5c62d1d39061e7468fc1058a3e2a08cce0d023105f6306818a82f70bf4149415baa7a0542098d27917f504a62cd867527c9046e08d86cd0da642da08dd0ab02271b1c85640fdaa8643ba07cc113021a37ba03ac11100e903d6736811b050d03ce1d48013025103b60098bb0814b05b451590e11f8d01d67068e6d02123aa2027c0012026412200ac00b016a0054027849b01ea108c69180f3242e14441f080e50d6e05ec33586730362157c2c4820b10c6113409f9726809f005400586ba802b01d4b94800b00e6005400980f91a22013c03dc0b52135013e34c869d1ad633ea00ac00b00e6005434c8d6b075901362fe9142802b2e24026800b047a078c00a81a516ed005603980fd0af2056c45f85a1002a08540be820b23d2037407a86bb014a013c0768bab215a04c41cb404f895a013c03d90ac802b01cc0ad88bf0029056e3c791dd0f9e0dcc10980dd01ea08645be40fdae522e02052c9092fd22ea2026d729014a01d40268b86814b5ca40058073014a0b4c05a904902b603f405a800b0b8a000207ec0b50b1a08f43e187bf1fee5c9c0c38ff101ae036411040a5814a01d440640a582b6163405280b50f1a1f041898376814b01d4010819d1746056c2c6800b047a067c124824b037e126c07a96bb0846348c07984fd0a1e03f421580a481fb348c27e8423242e126c07980b5047a035c0d1839b01fa218a0dfc523174e01cc1da8b9d26fe120c496892f1142481ca2285a30d56150c0df95cb1735068e2c6823d093603d4b5d84231a4603cc6cf834f09fa029605281b0833f163488b8b6d033e280c6e18d9e833f2e9c03983b5173a4dfc241892d11ea24ca0cec0b50b1a01d411e87390d3601a43e087bf15b201843ce85fd068a445c5b6959105e60d8472b41878ada16343db874508a2381c431415b8cf654ec0a6c0b51ba101d60a6800b03ea033c01180750d76086c03983ad1f85053610d800b093603d42118d2301e603941dc817b029a14447cd412981da2ee423f8bac81db) (ReplayFast.packedGroup 6 0x2d47d580b52a1a02d4000858d01ea48943cf8245065a02fc1b681cf0aad02fe05a80f500021634912832d04861c4c8a78247292a1e7c21f869301960e7409f836503d60fa40e9803b00c6541c867830d09fa02fc1358a01041a0f2a05fc0bf21f50cb605a829306be0e7414840f381e61f72191c22d13e5000605a8ec9016a0cb41918001276e04fca86432d816a0c8c1768ec8864702d4349976e863f02d47d14239816a3a2421f8fda800302d411c8000863302d4a86430f816a3eea0c6c14d0bfa06341384063816a018a113c0b50f2e089a0f7c0b5020207ba041c1af00fb55a442987f70cd20154041807d0902123401b430b88ae0f320d9c3ef03650c2605a86a4860f0034a2f42fb816a366c77042f3816a3f62165c0b52a09059e9ba8166858b02d4a7d423b89b6136411d4291816a0c74a7d80b5063a3dda0abc2910a0a055a14cc0b51b1637146b18dcf1d3e3672135c0b5211909a605a8ec882bb02d44358ef4810f02d4bb791731085017605a8087003e167c00690cf01c6057402e865f3045057605a801f00da3c54867859f001a038c043833502ba14dc3e881eb061a3d3c134826b2b09021e78a801f001a433c039829900ba057429b8087061a097214cc0b5219e00343b6865f2126471416a82eb209109a605a806d04ba021c7a792450fa1097605a96b280bb3c54867805c83ef02d47d241d9816a38420e6c1cd059d05868b986f880e301c43c140f5816a5dba045c0b52635021e0458b0280e303d43288d85055a010c0b083690c72191413492af010e14c48bc82fb0a1e1d7c1a680cd065a01c437491630276097433e806b03ed01c605a80710631021e05a865101ea36140ec8fdb0c721914018811904d20a8c1ad8305010e266c37d41d98ca203d46c282ad008605841b486390c8a1ba414c80bb1e5a4b6c29f81d9027e281a14cc369053206fc066867c8533058496d82ac81eb02d407a82cb0c8a194414c82f3058a540c1a8832685e702d416586450ca220e41798e2c81eb02d416586450ca21bcc07a883905e709340248351055d0a6614c80b50c8a194437488390a9638b214cc2cb0ca21bec1ce80b5089a445c14c42cb816a194416583a30de60bca17fc0b51cad0bce35382ce85970b2c167c0b510850b2e14282c58ca2445c93982e6856f02d4042835f03c60e32158c0b51e910a1605a8226826304c44c882851c5e3882142c28512e10aae0a581d0853f1e7c956428d82760b9a145c07305070a0c85990b10d8e417a143c22d002a08ca046c67701190a0eba090630d861b4483242819e8a3d1c3618f4284ff13fca094209841220e213dc5f904e107ee00c867b0cf207942b9416983f605a2138c6710d2d062633d818883e758840f9426b8a6e1562133c4370d51089e113904880d31a340348739068903c605b941501e23cb210bc2670da6085a133d0870da240fa12bceb91dd24102129c37b06bd00be138829f01f600bc563423f918e218a11dc0bb26cd055e28184c702ad04c64c882830261077e0a681de847304eca864237827e0742114cc8500422de2113c21d044302d4760421d858a086e05a9098843308cc0e8411b8236418c83286c520b1085629f81fa841b28ac87097dc841708f41208fda831f0c1c23f818e84073c0c77d84cd1da107666c181cd81764e4c15641bf8a7e0eda02dc04500b502ce004824c80070e0400180b302223b9a0cdcffd205e0aec765413184ee0a3470e401fa35213fc3b2801f001a43944d695f4803f073400f87a506fa066c3ff813125020c4c421419b803e0df4662819b037d07360e691a90a0a007c2cd81d90f4a0df4afa83230406540ca7194ff0559080e3d2801f026244542c19521055907662c2836903b107be1b88f0483b3007c3d2837d0262066e00f837d074657d40e691a90a1e144c27f922129c616bc375852f05d60a3c14d824900d6066a0e6c227063d06fe00f976e823f06fc524401ba356003468f82ed0b0a006a074c0750b560fea00dc11f0a6e007c2d7814d00363f6c716859b2fce10b4251401b8a6e1d6c3c495dd00361804396801f0a6e347c8d5811f21fa16bc0a6831d01d2375c02f40e9861e17243d180e9078e080c277808710720114114820d0399047e6b787a50a6e1d6c3c4800d27ca46844d640718cee19ac7ed401ba19e090411e8537003e006c1b1830d1fb5006ebec89cf001a1d6c29b801f0036099c038837f1302282c2c08d1f128a123487281d9023e5494508411f9416146c4a289ab0eb6283cb5088a9023d01c64c980131435006e2ea8241047a006c2e785c70eb64b8c1cc859500e2540c16f939283b3251450789ab12d20764505415d82ba07ba104c6770ded0816113806284030a7417441fd816a00020fbc0bb1e5906d605a8d59036a36aa0accdb102b235720facf3105763cba0f8c0630b8a54320f0d021083e40fa04bc0970749073e1a9914a83971e7c1f441b7832a15ca0afc4c902be44ba0c6c245078505f6137945e82df18fc73541638bfa459a098d0d10fae445428289fa8253007c2c395a6820b19ec25140f9820e036a07ac6f30dda38b2076d3e725c61a1c358816881d747a41dc832881d31e8c09440a98d9207c204cc36907bd021e120817c80f31b9439440778a1608fa038c0b5079d00d61d68072801b01dc01a81ab001a)))) (q (q (ReplayFast.packedGroup 6 0x1e0c00f860101650126017800514a500be017800d003a001419a802f059a08f4268804904a60e74115848f28ca1a2c0df402f800a007419a82cd005e0184024402f805e0074002826f20e60cd416690cf23c61e0c241839d02f10126268835e805f0074002833505610076166800500ee089400e8fcf00ba0bfa00ec077000a445cb7b8247003a09bc024802f222e123c0b19795073d01261668077044a001488b96f7003a09bc18382eb048e445c04281a10092548412685c3003d021613786012c0e0934004801e80ef0074166807703e20214002817d05d60a12042c06106bd01de0028dc310b20324017c00505d600760068005005e17f400e4061873a081a017c2cd000a00bc3008d8300c2123c1ce848280c300140178601049a00240068d8304de0c4c16691171d7619e4b0384a104564294231839d050900be01780c910b20a12017c00d059a001488b823d073a00bc022946b07d20cac255975b00c500be166839d000a07c419382af06be170c1598011007a018a00fc2b3091d0076ac88062800b00bc1d5800510b2007401780c8803b0014223801d1aae17f400f837b005e08f4115946b017201840538077042a14fc3c283130109029e2238445214a10cc2fe80a70d160914a3580b9047a077c0ee856906aa18f426c8dff055d029e89a866d02b1018624a83132449007e0178005008a00741be859f0b2e092c1d58225043e5054a3580bd0172007c2c290cf001a5484123825907a6038c0c6843f061a018427c84590202080c08f8f411e7206bc053418d800a00bc42c80c8805f00741ce800510b200bc22381d0805f00140178159848a077a017c01d000a51ac0f3802f10b20e7417087a9226a0742017c14d0b1a3a8c3cf82452295001600e9785003a0df40178597000a161478a81792f4a081c33d880f094654840ac4179860e081a017c02f050a081ca9e81ce805f0a1433f83ab049600741bd8379099a0df41b9823d0456081c1ac835728be19c40df8a63025200bc54a4129840e19ec261858901d309142b94005891e19ec0da801d0b3e165c0948105075616ac10f800d01c61f4c1419593000a03a42698a9c800b030400241018ae61edc0e4401f9eaa5bda00ec34b003a092c2ab82c9009d007611e859f0b2e007c071824b0492105c2ab8225043e053414e801d0f7a2164a35835f08d2072c0f390cf06220c4c0e48f57048e218c19f86bb0502136c48c401d8aae0a6c14e8417043e092400e8101093a0f5200ec557053a105c10f801f003a16140308459031a0d7c189981702d607ba00ec557053a053420b821f044a0074124824b003e167c0718597047a068c2d685ab056219ec0fd817908ce45bc88a86770c2a00446aa81a9258d05e6751817908f20f841f180cd036d05e612e81788347007c15887d30346007c2cf80e30d7611c21eac58521ca125c211852d27ed018611e804d0d76172c1ea806089b701cc01a816d023e0dc43618f0e82f305e47b18f1089b3070cb6381bd22e1133613784cd003a07c43cf84a1292a453c26c86930d1a16349128713048e01cc5bb80fb09ba136c10344dd85aa2a5c5f8802309262c3a26dcdb11b66355226cc285099b136c1374205828a08120f8c1f1099a136426dc29b00c5136618984cd223a13440319593015605ac19882c304ee30f20f8c4cd03e20ac2269c25d00e5134618987832b26018a267c7830dde01c2266c55706a2081a05ac0b509d5085e05a8216840702d41014069816a01a2104c0b50411094e05a8252898b02d4428416f816a05ba102c0b50409025e05a809684af02d412b420b816a082a0fac0b503e90fce05a83f2823302d408c44bf816a544225ec0b52a4d078605a81e083e302d40f841a5816a069225dc0b50e81072e05a81ca80af02d402b4485816a121225ac0b50e4912be05a870c833f02d40cf44a7816a4a921b6c0b506d9013e05a804e87f302d41fc41a1816a06821f4c0b507d100ce05a803284a302d4128436b816a0daa250c0b5299905ae05a816a849f02d41274095816a0252085c0b50215127e05a8528892b02d47834493816a2572247c0b51071122605a8ed4890702d44a7447d816a1422238c0b5212911be05a8d8888db02d4a96446b816a54aa234c0b529c5118e05a9280810b02d40424461816a3a6a22fc0b51f95117605a8d8c88b702d46ad444f816a3562225c0b51d71112605a900e887b02d475a442d816a3bea215c0b5210910a605a901e884b02d481e4421816a3e8220fc0b52101107605a900c883702d43e14419816a422a209c0b52089103e05a8e54881b02d48484409816a3af2202c0b51e5d100e05a8d8a880302d47f943ff816a3f521fec0b51fd50fee05a950287d702d47a843e5816a388a1efc0b51fb50f3e05a8e72879b02d479843cb816a3c821e4c0b51b910f1e05a8d7086cb02d41b243c1816a421a1dac0b520810ec605a906c875f02d480143ad816a40fa1d4c0b51d6d0e9605a8df0874702d47414397816a3bc21c9c0b51ec90e4605a9006871b02d47cb4377816a38f21b8c0b51dfd0dbe05a8eee86d302d47354367816a0d9a1afc0b506bd0d8e05a902086c302d47ff434f816a3a821a2c0b5204d0cf605a8e38866702d481b4331816a424a161c0b52021083605a8f0483a70b0c10d41cf816a41248c08ec0817f) (q (ReplayFast.packedGroup 6 0xb3a007c0050006445c00784b3086e0b9c18d40c987420c6c1f9912e801f003c88b8003048a0b3c0a6912e801f445c001831900061f1c00786ef0bf615a42b1855d0cde0904407800906ba03243e385fb019a1bbc349911701d237fc15140e9878a00b402881590c560cc2064c34d0f1214ec4fb400fa22e007a001c443088a03a40018341001e445c064813f0cf2022a007c003088a10e4171800f0c0617d40b083de819319e41ef400f888a000c074843905c61bfc31e80310191000e2228439001a05f43019117001e2164064958f20260634001873f02465002001c0470f0e09fc4319525282a000a0c6c00502b205ac18e8d8f0431000e002823300061fa2007c17d10b2111400780c883130014640400f82fa20d4ac7800f02d60562007c17d106a03a418e87090626135424a800e82fb11140238179a1f203d2074c14d0862110c074417785c6073204ec09d005905c620a802c82d3081c142945f0589058e7df8fb907da3ec2050c0a100590566130811e82631e7c20d412d92960142095c005120d04a62cd81fd029a04a43b38f192daa4094893812d038a0212094c1ed016504860028819041d047e0028c88822b00143f4402d805a045208cc4b10b0e062208ac00518fd03ee00282ec81e700141194051800a0142071c6ed0119033e1d6837707de1092059c005045102a6002822d0349029e0028d4481470014179409781a20454110408d88560bfc1f7826a810b001416e4077800a1312038c00518d901ae00282e880c700145b58013188501860028c8a80bf04fc166405d84f6389c138404f800a03ca021c005101900f60028b788003001411e82410001008e5098389011a11f200bc0050fb9001e39f8070800b00f4003801703e200142b6856f0cf60d9a002c03d000e005c266805d0bfa0014a2f8309009d001602e867f008600f40038017000a0de40f8802305ca081c1ab8359101e04a41239521055e1c4c02f80cf1702124c590405f807a010c1bc837d06e6001c00b84cd01f62e5c17a8b8880bb005c142804306fa00f40038017099a00141bc82c905be0b9488b807300ba1134228847b0936162412380fb006a0e0c5cb4043882e00141028556802f001c00b8a53000a0b7c1d581390085017601e8c74808700f40314017800a005c11b80c9002f001c01e80051b86111c219844505be0eac5168062800f001400f82df000e0df43d29495274a434493c861b2dd2144c2878765002e1ffc09d812b06ca01ac0f2839a802f0014172801707f60d94234866b138215bc24d95ce802f0014172911521ee126cab14007802e001c002801f05ca01cc167813f0286022c8b9854e802f001400f82e505be0b3409f8145059e005c18c867104e2017c90682bd026230f201ed0470009007e1878038800f163403b4005800a001c07a801f000e001416780bb257e018a00fc007000a03d42cb8007000a00342c2801f017645cc33d82b30cf211642e4803d05d609949c981eb10da036c14989b904c6011c1ad82990ae500f62ab81190209007e003801e803b170cbae4007800a010c0038f15001a021402e867104f609c415982ad2cda5482003c005007a105c00380bf0b1a05341228104800f00f41d580610dde1b9417086f1082e0de40038043000a0c64407835106b20d5c39582930546091411d95fb098e44bc00e4061807a105c021800506320d4413d82a2807b010c0028085012e0184338803d20e609ec90682ad05460afc1758005056600440048263055207041a3921108c900f60218085012e01843388007000a1a4417082b300c6004401e80a32eb65a1c0c94097800a0b12042c58d000a01de05f8245029a0f0a030c05d00870b340218d5703b600141228007017e1114219844700c209f41568293035a17e439984c3214a137ca7284fd09fe25ec0e483b306aa155c0bb82e10dde187c0f5825a80c3010c6ab8005088a111c9c981eb016e02e403081c1037a070c8528077073a09a203bc1db048a02fc223814d00ee0d2ca6f91ad055101de0f981a680c308aca90837b04a64dec18a94f6808700146ab80bf087e111c78a935b0d5206b471492da807303440e98400803b3ee47df8f6b1f623f0c7ad826d007202a2003c01d000a010c00382e100c2519413890730372033403b8319088e07a40f582450242389413192bf055101de02180070542018a02ec0050631010e00e800700861944348868b00ba3b7c1a68dae803b001400e83df063602ec00381eb257e0bdc8044061800e00143cf84a70d1a02fc2c68241244a05a427c84fb0785017ea328696800f001c175800700870014021805f07e60c6c1d0855728ca04142c6827080bf010c00280bb2726155c1a88292808700141344007800a001c2ab804304a20d441a9835506da0f7c8a5820680870a4c15182910636010c1b5405d8aae0dec11583aa8093090418c4007899e1cb400e86ef0dca1a2ca328005009204841db805f1e1a1cac12d80070022036c18c4049803a133c002824304820cb404b401f800a0b3a00ec005059e018c0028303017603d2002c01d003e20dc0028062805f1e0c3c4875d02e10016002801f001a0baa00fc005003e17dc126802f0012203c6c28284803f00bc00e80050092007c32c805c803f05f42ab878306fa18041268009003e19dc145405d8412) (ReplayFast.packedGroup 6 0x52c0e2402982b60f0a012c111022e0da2004c0a30032001c0048019002e00940238143027e07f40d380290bea10c41d34029843611c48b984af0d9e12d2012c009059e07f486781ff10c500760a583008013023400e80a3004a002422285fb003210dc1e283d1017e1a34016824d09c20a743a280170052135c0bf809902b218941e0803323a606fa019c23d029e069c177804e805300b491a927f02b206fca5f401d81460094004808d088a17ec00c9073085e06e48a18697086e0f141e8866d005a007401489eb015a11ac0af803304ce013a019c2ef08e900a600c802903fa00cc20c83f7081900ce00b88fb02665dd40258159003600ae01a801301bd00a60148018803b002404683d1086e17ec8a18025088a006400e8029890a103c126829d0066005a00ec009011a0f140168441086e17ec2179073004a111400c807d13d60074014802b080901f6bef81fd002e0564025c625065d009600485fb011a0f14217843704e2056ca9e84c30786165c2cd83c301ca013c1e44009811a11142fd809510c60f4c0048025009610dc220842f101e0076016801908d602fc24283f72b9e450c13a8407003a066c3ab84bf04ca020c052807d035e07d41e740a586c20aec230407d80fa0d3c1e68117022a06042f683450efe333c0fe4083880a0ffc041845e812b10dc04684410129028e046809781f6006204ad74f03f902360038019812a023422280b7003207f202bc0a500262ee200cc0b700ae023404a8097014602d42f880cf04e2111c00c84b70059033e04b808d012a355c05f4097811a025421f8095011a370c05b8017016a038c321860d005a025c06740e3816a02dc04680e30a6a14dcb1640e3999e015a00cc0cf003212240e183ef056a0ff205bc057011a0254071802d0972072400f4057811a025408a80a300ae02dca35830e81a3433c01640a3811a10fc04a408d812a00e4022808d10b2505410d81cb011a04540ae810f01a1023610d8095014607340e780170226085c30680d901ae02342fa97630886040c10d821702261834341820b066e1cfc190818302d60eb41698060811b028c0e7808d0059073e0e681ce8307060c95641cfa19e07f20e6c0a3012a000c046801f039200b20e5c37705720cf20e4c0b529663612051c4b3014507169db81fc838710a41f78362812b025414241bf82fa0d0c055415b8b0e07f204ac207012a056c0df80a3012906fe0e18095037e05449ba86fc83870254a9e81510dda028e25881fc812f09ac366807a812b045404b809506ee0e941c582d105aa034c10d80a3037f10dc37681b6837b12ac01641b789560fe401641b5a93e07620d8c33105fe09e416140e1800e0fe201bc6ef04361ba437986c104d601ec17f82c30cc603841068037035b04cc16640378dd201ec379826b0d821bbc10d866301c2083408a8117044200dc22a886c8227044c36986c50825044e08983ac8353093c224418d851209dc1d7413b87620ccc1398390825f0eb41da83ed0849038e07183f881db0e341e581af03b102d620a80b480bb005c016813b025e05240a282a103ee0634180831f0c4a19ec027815908e603943ad84fd01da01720d3d113047d068e10383a107e60f0a0d0c3db0059018e19c8062832f14d40164193ae9e00b20c2c59f105205940c293a120a102d605a802c800b001415b418f800a0a320c6c005064505f6002828682f3001410040c3800a030a0b5c005031d059e00281b082c3001416c4123800a114a06fc00501bd0486002822e821b00144e140e9800a0b9a055c005045902960028cfa814700145d04085800a3212024c005160d00c60028bea805f00146464027899207ea00cc37707ca0ad419e400f919e0a9c028400b8ce20acca9e800900321f8a001c00b0d16111400380030ae215942b5855f1aaa081a005c007050a10e400382270df5001e001800f008e02e40058007222d002e00780470016017c0bc400f8016000c006882b0966078c051400b8016000c0068445086e17ec34586ef001e445c147901305c6009c17f802f02b205ac26a886307ce02aa017c00502b205ac18e8160804f20d4017400f8aca15ac2b8855f1aaa0c62005c23d0482002c11e824101e9002e2228318800f0b8c06d4003800e000c0a68245225d000e003868b0bf6003c001800d00160c3c013804905c60d349ff8084804f002c0018049000e000c2fd800b0d260c641ae80cd05460c5c6ff400b800e17ec21b800f0006003401382e300160294b73863d0062081a052c00505c6059c1034027800e17ec21b800f0006009c43180050ca608f4349868b07ae03a437e820726ea1e9c1ac8749032e05ac5528821014a3be4086905881d3194c1f3828f20260bfc055c22105860cc4135811716e9009e00384410bf610dc0078003001a0f1401680ab053a404c0139455253a00140ac823324b5009e002831d09aa363c01340ab801a158c2b482072a7a041409080a2804f08cc7df8e1b07ee3ee2003c0e9004e12ac431800d0006003c2598435029a001c24c817d000a4a7412282b101560dd40828197024208cc091815882fb001407480270956218c00680030966180c1429013063a13540b0cd8f05b9009e00180e90c06003c3608285051e0a74809822105860bfc198821b04d6009c08b82108247595417d40e98006))) (q (ReplayFast.packedGroup 6 0xb2080c1a108ed03fe0d0847281f7041c07f40f3820e0482078c10701e503a608380e881df054c08a409981320452048c0910229027604e811481db12cc08a40eb89620452073c49b0229038e252811481c3050408a40df8296045206dc13f022903660a2811481af051c08a40d582920452067c13d0229032609c81148113022408a409381260452062c0ef022900a601481148017090400540c3800205a205fc001073100d6010803481730004138404d8002013205bc001226902c6000920c815b000434b40ab8536063a052c00120e5028e0008348813f0f9c1e9402d882200b204dc3c500590266256802c812f194c01640958c9e00b2048c09f0059023e31d802c811b191c016407d811e00b203dc3dd005901ae1bf810c806b004c0388075229e004c086805f0986002401a853100f6005c0c88683022a086c8398589144643648a180cd2cae07e4003806a80f714c42bd801324f200bc3c785890006482426f871302ca1ec49449408806b017c0048013021a07542cf81590a4608d4709941d022a032c0b281610256022404d8093028a051c0ca858902d2075c01a80c927dd01d6009803080e71db43d593a126ca05941b9809080d71aec03d40698136045202ec00100bd00de254802c8067085c10d402b8df200da013c075002b054408a4007805601ca000c095048a01ac6ab80090076005408a80070b1a000434980bf0d2a10ccac98dc3048a053406d80b92f1201a4080879902b201cc16a8f0a802b005401981390011007620a802d004e017400e8e4080bb0fb41fb8e3e804f1054013802c80b710f41fe82c1084900ce00380330b1a068c04a4033801200cc2cb8095000e00542c681470b5e13e402e40338066025400a80ab0b3a01aa019c0950bfa00cc0044027a0a6390c1f7904e802b0264003803900b6009c25884ad09660054046402780b6001c0aa8099041601f406c802701e200e4046c29f011a1ce418e80ed012d009e122858d004e02640e8405b8132001c01c807d01ae082c09e805b06520744122858d004d026603e80d7101e01f434a80d70012049c00080bf1b8600cc19483b9276e01da04bc1670026048a03ec00700fa061a046c58d0f3e4fc418e93e9038d01f6003858d048a1fac1e383c280d7001c2c6814d00bb0f0c103403381365642003c033000e16343cf841b0de209aa019c0fb00660174003806b00fa12f2035c03300ba0aaa00ac129002900ce019805d000e0c6421f826a80bb16343cf8095001219ec40780c512f619c4a9e806b01f609040a481450536027c04d85b100ba167409a80ea800f00a4003800d01f5001e046802d00520454240848d091616346568693000e1af402b40958b1a04c2046c02908f603ec0748693000e194c4fc844d082a109c95f4083887a08742124081876a0874225407f8012052414d80e880fb04fc1c0407985360022033c16d0afe52f416d883b0196039a02fc0c3170d0156111811480a704ec0c681a90769012e29e802c808f0a94096403780ce005a01ac0031fbd00ce2e2800880530b340a28008803b41341fa9052803354f41034009803200740048029016a050c0db80fa8053006401480e9052e099401b80fa8053007402f8018804b2df40098188803b002417f8035145e011c00e802500aa01f41fe836f005200cc05a846b0be2012c0cd83ef0162014c084845706162014401880911121fd43fe88a7077e0ef403f80d5092217ac1ec403380fa00d4014802505fe01541b78109022a01e400c4029804a0bfc02a803500fa0dbc0848115008e0064019801d0ce200d403e840308ba002402380b50052483203ec07d008e002400c8081006602d2040c081003a01f433880470012483408c81fc8103011c00c808d004a0bfc02a803502de042408a82bb001210a42f78a2f003206cc23580798296607a02ac01d003254f40128047006a03ec099981e804b00640128369008e03ec09983a2804b011c00c8025009f041c07d404b817e450a012c019022a013c17f8035001210f400e8047145e006405a83a907de00b42f8805301ba113c22d806b070e099432a8461010201e43f895770811007602382ff001200d451780190436012c00e80b5126e1c041f7888f0ff2020c02a80250976014c046808080ab456c03580fb08c2099408380550101020e10d8701111e1fe41f782c7022e020c25d915b00d6117c132840a8107179c04681b2803b00d40238019003a03ea03ec047012d013e0a583a2809710f416383fc808f00d41678009008e006201ac0090032012c01a80478de21bbc05a40358442006417f8035008e05e40048019016a03ec0838137085a0dc47728396808f0bfc01a80090032042408a8047016a052c027839302122dd40fb404f80320454004807d0169012e17f80350012012c00c821b016a013c041807d01f5020e041843d083a107c07d810716e9020e07d8107026e020c633888f0ff202541b8839704f2102a04acc67111e1fe4b95808d84ca01aa041c18b089501f60a581b4809f002402580b500321bac10d803505fe06c4070842b066201ec73d832480970ac410d8035003217dc14e80e90a96011c3798221058601ec13582f9035a0832023c179003100d600c828f223a03a401a82ab003200246d380b4806b0064147800900d6369c37880b48067) (q (ReplayFast.packedGroup 6 0x3dc00b80110002003c07480f5002a0acc00f801300861624b024017801e0a74074400d821e0c3c0438009061e001c00c4005801200140838007004a003a002c1e30012003c02c8095002e025c006855d08de05640288005005e008c769803506ca40ec1c2806300e100160f1855d08de002404b801700b20014007400d80120034004801700b2009c03580cc804f002404b801700b2078c007846f000b03a4003801900460c3c01b811d0cb20c14002400d802e01640f1859d005e00a410580230d7e053433a4009808e00240068049017600fc007804500710036004803f001e1234003844d0136010408c800f05aa001c0ce8027022e4dd475586c51d5900260048049040d00260078009001a043c1ef400d81d20a740064009801e028c0048127015500fe2f8803e809304640074047800e09aa00bc08d002d000e0018016808705dc00b403f8d8202e201ec6c1016d00de1c780168063515c00b402f8dd2005a015c6e5002d00a63708016803f194400b40198df6005a009c649002d00463778016801b01e40454007801e001c02786f1001a0b3c03c82cc801b01fc003c009003e00fc11e800f0036007cac9800700da11ec00680f301e2066400c8207019603e40938011018e0dcc0928013102221f41ca401b85a2004a00cc00f003e564c00380f301e206644ba80c3003210ec05e86710bfa1b8c0ab80148033003c00f9593000e03c44ba80c3093200f4001867b01e60664118808308a2084c2ba8373003e564c0038081001e06f41f880430376004a00ac67b0b3a04149be81e3033e0122006c00d047225d40d2400d801e003400a84990fd600f4bac400d801e03e405d8018800f000402f800f001a00dc24b801705aa1a0c003801b02b21894015843f20b5001e00b82d5000d006621f81d0801f00040074015830e04443f5400f8062005407680e7005e00c4014801501da005c073809901d600640238055001e10dc21f81b500d2227c054404780520054076801701320144314833080330054076801701d6026423d804700a218a400c4047806200a400a80ed002e02640238015009a015606a8008809b017c018801501da005c12580670d0602fc7c34031802a038407680df018500ae12b8111010100a6310801501da005c04c80eb08f60066000805f00ce1a0c36f88f9240e53bc0214015805200640308015002e00ac08d805500b900ae00a806100990066030844d0062005602b806100560034001844d002a002402d80bd00d205f400c80ee802b0184001844d061e081cac9801480af0d0c02b4031840e00c4015405780ae018406140318ce20444058803100b5015e030800d00ee007c103828500ae0056a9e801480af01a4ac98064805700a4030802b00061134187802b00c2000c226868b0d22081ca9e80571d7500ae030801700de0954030806f005602944d6866b01fe081c06282b280570184226831b091e00ac88b937500ad01be00b800100be1a0c10d85f100b9019e169801280c3018400440658dfe02f400f406181920b32026c285009a0b1202dc2cb00b60fb4236405d8172081a02cc08f002d015e048801480ab17ec2fa802a800f001c7ba40498b3a128c9bd4047a97e056201ec0c100b203ea007c6c106360f7c14180cf2672003a01ac2d7002500c62fd80ac804b09ac24080568027004c01e402181e20b32009c02100260004069800900be01b4023800d002e0b54341848d043601740ba90b90e26171419d40138042003400b858501d6004c03080010012017c06c80c90d06086c012847f0219009600082cb060e0782009c02100c20154009804900ea01bc01a8021002600c40128cd501c615fc0b6806701ba0192033c021001a004c01a803100e201cc1b985850846019a039c2fd05e2127c072406f8042018402a801b02b2000402f807303aa01d493b806e80eb008401280e30d5101ce01a807480c3008407580350042444c00685850b6214dc737815909fa005c084807b002600c40248fb908fe009487d800101ba017c9ac91a724f9017600480d305aa59ec03684ec808f03440104035823a004c038402f800e33b2010c013010a00d4009802f002601c40098085016600c40308e95118220bc0108049008e032c0538a252aa5011e02e8013010a02cc0308e95118218dc0108049008e03cc8cd816511d659cc3898d9502b1011e04e80690112024c03982cd012601a406b81c101b21134023824d02f5011e2e085f10bfa5604023407389960eec04f8041098217fc07e406180260184017c501005e49c4038402f8026021401080490a7e047c28084cb005e01c417e807300b901860008013010a018401080490202047c0c280708203004c0428519016600c4a0e8021002601240b28013020601c206dc0f3059900d601a8cd48043010c01081ab00ed02f62fe9590815711ec2468101090e009202bc48b00ad01e605580db087e044c074807901e902ae06d8113022a03c40908017001203a40558303024e028413580f5017a122c24086e508ea015a090c0db02331b040274115801a161400b810d091a09aa022c04501f1044e0b98008822317f405c4097812e005a087d593001103f607e8158812b025400b410d806e064a084c197006e16c207fc42301fd041e0068016820714fc414407b80aa03ac2db402d80f6) (ReplayFast.packedGroup 3 0xf000a03a400080070232000c00480b505360a540838001000e003c078839308420fac0b180af03ed0026002800f0232041c00180e90002001c05a829b0142002422683190056002c0124009800e000c000800500f2058a002c001000e0024001800d02e20014050804b00fa0144016825f00a500160048004801b00240018001000e04bc00d800e8013001c00080330012355c1348009000e003c16a8001088a007401d8447007a09140a6866d1c4a03e2004c007001e0024103937502150026000800704a900160078107004100060008009020e036c00740018012001c002800d005e4d1c01885110a06)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36452 : (runProg 6 (evenMask 217) (s36452,get4 s36452 0) p36452).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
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
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h23 h27 h30 h64 h78 h87 h90 h92 h93 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36452 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3382,(R Z7502 u92 92),(R u1 Z3 1)⟩,⟨Z752,(R Z4508 u27 27),Z752,Z752⟩,⟨Z1863,(R Z5252 u27 27),Z1863,Z1863⟩,⟨(R u113 Z2557 113),(R Z6748 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z164,Z3619,(R Z7777 u30 30),Z164⟩,⟨Z1003,Z4790,Z1003,Z1003⟩,⟨Z2056,(R (R Z5544 u23 23) u87 87),Z2056,Z2056⟩,⟨(R u22 Z2743 22),(R (R Z6922 u16 16) u92 92),(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨(R Z350 u87 87),Z3854,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u90 Z1284 90),Z4949,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2230 107),Z5772,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u49 Z2898 49),(R Z7141 u30 30),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4150 u78 78),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1605,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1605,Z1605⟩,⟨(R u45 Z2339 45),Z6296,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3099 u128 128),(R Z7332 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3420,(R Z7599 u30 30),(R u65 Z32 65)⟩,⟨Z820,Z4600,Z820,Z820⟩,⟨(R Z1913 u38 38),Z5300,(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨Z2628,(R Z6783 u92 92),Z2628,Z2628⟩⟩,⟨⟨Z187,Z3684,(R (R Z7831 u64 64) u128 128),Z187⟩,⟨Z1034,(R Z4839 u27 27),Z1034,Z1034⟩,⟨Z2082,(R (R Z5571 u23 23) u87 87),Z2082,Z2082⟩,⟨Z2804,(R Z6962 u30 30),Z2804,Z2804⟩⟩,⟨⟨(R Z377 u16 16),Z3878,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R u90 Z1355 90) u92 92),(R Z4997 u27 27),(R (R u90 Z1355 90) u92 92),(R (R u90 Z1355 90) u92 92)⟩,⟨(R u43 Z2247 43),Z5800,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2963,(R (R Z7179 u16 16) u30 30),Z2963,Z2963⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4200 u23 23) u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1672 u92 92),(R Z5153 u78 78),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R Z2456 u64 64),Z6404,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u109 Z3143 109),(R (R Z7363 u16 16) u30 30),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3465,(R Z7655 u30 30),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4732,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u102 Z1986 102),(R (R Z5339 u23 23) u87 87),(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨Z2663,Z6823,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z232 65),Z3759,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 Z1107 22),Z4875,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5663 u27 27),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2840,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨Z394,(R (R Z3996 u23 23) u87 87),Z394,Z394⟩,⟨(R (R Z1437 u26 26) u27 27),Z5028,(R (R Z1437 u26 26) u27 27),(R (R Z1437 u26 26) u27 27)⟩,⟨Z2294,Z5870,Z2294,Z2294⟩,⟨Z2989,(R (R Z7282 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z602,(R (R (R Z4376 u23 23) u27 27) u87 87),Z602,Z602⟩,⟨Z1755,(R Z5177 u78 78),Z1755,Z1755⟩,⟨(R u113 Z2506 113),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3207 u128 128),(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3553,Z7682,(R u65 Z125 65)⟩,⟨Z986,(R (R (R Z4754 u23 23) u78 78) u87 87),Z986,Z986⟩,⟨Z2020,Z5405,Z2020,Z2020⟩,⟨Z2680,(R (R Z6880 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨Z305,Z3800,Z305,Z305⟩,⟨Z1245,(R Z4916 u78 78),Z1245,Z1245⟩,⟨Z2204,(R Z5700 u27 27),Z2204,Z2204⟩,⟨Z2867,(R (R Z7059 u16 16) u30 30),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4066 u23 23) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1514 93),(R Z5067 u78 78),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 Z2319 109),(R Z6106 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3037 107),(R Z7309 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4411 u23 23) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u107 Z1827 107),Z5202,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2525 49),Z6690,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3318,(R (R Z7433 u64 64) u128 128),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3390,(R Z7526 u92 92),(R u65 Z20 65)⟩,⟨Z758,(R Z4512 u27 27),Z758,Z758⟩,⟨Z1876,Z5268,Z1876,Z1876⟩,⟨(R u49 Z2586 49),(R Z6766 u16 16),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z172,Z3635,(R Z7783 u30 30),Z172⟩,⟨Z1007,Z4797,Z1007,Z1007⟩,⟨Z2066,(R (R Z5548 u23 23) u87 87),Z2066,Z2066⟩,⟨Z2762,(R Z6928 u16 16),Z2762,Z2762⟩⟩,⟨⟨Z354,Z3860,Z354,Z354⟩,⟨(R u93 Z1293 93),(R (R Z4970 u23 23) u87 87),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u107 Z2235 107),Z5777,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2924 113),(R (R Z7162 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4168 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1614 93),(R (R (R Z5114 u23 23) u78 78) u87 87),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z6312 u92 92),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7341 u16 16),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3436,(R (R (R Z7604 u30 30) u64 64) u128 128),(R u1 Z37 1)⟩,⟨(R Z824 u78 78),Z4676,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u109 Z1930 109),Z5306,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2647,Z6790,Z2647,Z2647⟩⟩,⟨⟨Z191,Z3707,Z7837,Z191⟩,⟨(R Z1039 u92 92),(R Z4848 u27 27),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u102 Z2086 102),(R (R Z5575 u23 23) u87 87),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2816,Z6976,Z2816,Z2816⟩⟩,⟨⟨Z381,Z3882,Z381,Z381⟩,⟨(R (R u90 Z1359 90) u92 92),Z5012,(R (R u90 Z1359 90) u92 92),(R (R u90 Z1359 90) u92 92)⟩,⟨(R u43 Z2251 43),Z5807,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2973,(R Z7185 u16 16),Z2973,Z2973⟩⟩,⟨⟨Z559,(R Z4208 u27 27),Z559,Z559⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z5158 u78 78),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6456 u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7368 u16 16) u30 30),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3495,(R (R (R Z7659 u30 30) u64 64) u128 128),(R u65 Z69 65)⟩,⟨(R u90 Z923 90),(R (R Z4737 u23 23) u87 87),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u102 Z1990 102),(R Z5360 u27 27),(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨Z2667,(R (R Z6839 u30 30) u92 92),Z2667,Z2667⟩⟩,⟨⟨Z244,Z3763,Z244,Z244⟩,⟨Z1201,Z4897,Z1201,Z1201⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5670 u27 27),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2846,(R (R Z7033 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z398,Z4012,Z398,Z398⟩,⟨(R u93 Z1496 93),Z5043,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2306 45),(R Z5990 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2993,(R Z7293 u16 16),Z2993,Z2993⟩⟩,⟨⟨Z613,(R (R Z4396 u23 23) u87 87),Z613,Z613⟩,⟨(R u102 Z1770 102),(R Z5181 u78 78),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u113 Z2511 113),(R Z6580 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3211,(R Z7401 u92 92),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3560,(R (R (R Z7696 u64 64) u92 92) u128 128),(R u65 Z130 65)⟩,⟨Z991,(R Z4765 u78 78),Z991,Z991⟩,⟨Z2029,Z5413,Z2029,Z2029⟩,⟨(R u49 Z2694 49),Z6889,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3821,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R Z1249 u86 86) u87 87),(R Z4920 u78 78),(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨(R u43 Z2213 43),(R Z5707 u27 27),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2873,(R Z7065 u16 16),Z2873,Z2873⟩⟩,⟨⟨Z466,Z4082,Z466,Z466⟩,⟨(R u93 Z1518 93),(R (R (R Z5074 u23 23) u78 78) u87 87),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2323 109),(R (R Z6168 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3045 107),(R Z7318 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4415 u23 23) u87 87),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1841,(R (R (R Z5223 u23 23) u27 27) u87 87),Z1841,Z1841⟩,⟨(R u49 Z2529 49),(R (R Z6712 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3325,(R (R (R Z7452 u64 64) u92 92) u128 128),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3395,(R (R (R Z7538 u30 30) u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z775,Z4566,Z775,Z775⟩,⟨Z1884,Z5274,Z1884,Z1884⟩,⟨(R u113 Z2604 113),(R (R Z6770 u16 16) u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z177,Z3652,(R Z7788 u30 30),Z177⟩,⟨Z1018,(R (R Z4817 u23 23) u87 87),Z1018,Z1018⟩,⟨(R Z2071 u38 38),(R (R Z5555 u23 23) u87 87),(R Z2071 u38 38),(R Z2071 u38 38)⟩,⟨(R u102 Z2772 102),Z6934,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z360,Z3864,Z360,Z360⟩,⟨(R u90 Z1341 90),(R (R Z4975 u23 23) u87 87),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2239 107),Z5782,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2942,(R (R Z7171 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u43 Z521 43),(R Z4180 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1630,(R (R Z5132 u27 27) u78 78),Z1630,Z1630⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6332,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u45 Z3111 45),(R Z7347 u16 16),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3454,(R (R Z7632 u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z828,Z4692,Z828,Z828⟩,⟨(R u102 Z1976 102),(R (R (R Z5328 u23 23) u27 27) u87 87),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2651,(R Z6797 u30 30),Z2651,Z2651⟩⟩,⟨⟨(R u1 Z195 1),Z3713,(R (R Z7845 u64 64) u128 128),(R u1 Z195 1)⟩,⟨(R u93 Z1088 93),Z4865,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u102 Z2090 102),(R (R Z5579 u23 23) u87 87),(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨Z2827,(R Z6983 u30 30),Z2827,Z2827⟩⟩,⟨⟨Z386,Z3886,Z386,Z386⟩,⟨(R Z1410 u92 92),Z5017,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2271 107),Z5816,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u90 Z2979 90),(R Z7218 u30 30),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R Z586 u16 16),Z4232,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5162 u78 78),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2483,(R (R Z6490 u64 64) u128 128),Z2483,Z2483⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R (R Z7382 u16 16) u64 64) u128 128),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3503,(R (R Z7672 u64 64) u128 128),Z88⟩,⟨(R (R Z958 u23 23) u27 27),Z4744,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R u102 Z1994 102),Z5375,(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨Z2672,(R Z6850 u30 30),Z2672,Z2672⟩⟩,⟨⟨Z258,Z3769,Z258,Z258⟩,⟨(R u22 Z1215 22),Z4903,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2177,(R Z5678 u27 27),Z2177,Z2177⟩,⟨Z2853,(R Z7044 u30 30),Z2853,Z2853⟩⟩,⟨⟨Z402,Z4044,Z402,Z402⟩,⟨(R u93 Z1503 93),Z5053,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2310 45),(R (R Z6028 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u43 Z3007 43),(R (R Z7298 u16 16) u30 30),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4400 u23 23) u87 87),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u102 Z1775 102),(R Z5188 u78 78),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u113 Z2515 113),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3236 u64 64),(R (R Z7410 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨Z152,Z3608,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z152⟩,⟨Z995,(R (R Z4770 u23 23) u87 87),Z995,Z995⟩,⟨Z2043,(R (R (R Z5525 u23 23) u27 27) u87 87),Z2043,Z2043⟩,⟨(R u113 Z2714 113),(R Z6901 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z331,Z3827,Z331,Z331⟩,⟨(R Z1253 u86 86),Z4928,(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u43 Z2222 43),Z5757,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2882,(R Z7086 u30 30),Z2882,Z2882⟩⟩,⟨⟨Z477,Z4108,Z477,Z477⟩,⟨(R u90 Z1558 90),(R Z5081 u78 78),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u109 Z2327 109),(R (R Z6258 u16 16) u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3067,(R (R Z7322 u16 16) u92 92),Z3067,Z3067⟩⟩,⟨⟨(R Z696 u30 30),(R Z4480 u27 27),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1851,(R (R Z5230 u23 23) u87 87),Z1851,Z1851⟩,⟨(R u113 Z2549 113),(R Z6722 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3351,(R Z7457 u30 30),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3412,(R Z7579 u30 30),(R u65 Z28 65)⟩,⟨Z810,Z4576,Z810,Z810⟩,⟨Z1888,Z5282,Z1888,Z1888⟩,⟨(R u113 Z2614 113),(R Z6777 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z182,Z3660,(R (R (R Z7793 u30 30) u64 64) u128 128),Z182⟩,⟨Z1025,(R (R Z4822 u23 23) u87 87),Z1025,Z1025⟩,⟨(R u102 Z2078 102),(R (R Z5566 u23 23) u87 87),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2787,(R (R Z6945 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z369,Z3874,Z369,Z369⟩,⟨(R u90 Z1351 90),(R Z4992 u27 27),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u43 Z2243 43),Z5786,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2952,(R Z7175 u16 16),Z2952,Z2952⟩⟩,⟨⟨(R u107 Z545 107),(R Z4188 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5137 u27 27) u78 78),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6356,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 Z3134 109),(R (R Z7356 u16 16) u92 92),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3460,(R Z7647 u92 92),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4708,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u102 Z1982 102),(R (R Z5335 u23 23) u87 87),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2659,(R Z6809 u30 30),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z225 65),Z3733,(R (R Z7852 u64 64) u128 128),(R u65 Z225 65)⟩,⟨(R u22 Z1099 22),Z4871,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2094,(R (R Z5583 u23 23) u87 87),Z2094,Z2094⟩,⟨(R Z2836 u87 87),(R Z7004 u30 30),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z390,(R Z3980 u78 78),Z390,Z390⟩,⟨Z1431,Z5022,Z1431,Z1431⟩,⟨(R u107 Z2275 107),Z5859,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u90 Z2985 90),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4260 u23 23) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5173 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2490 49),(R Z6542 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3201,(R (R (R Z7387 u16 16) u64 64) u128 128),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3519,(R (R Z7677 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z971,Z4748,Z971,Z971⟩,⟨Z2008,Z5387,Z2008,Z2008⟩,⟨Z2676,(R (R Z6868 u64 64) u128 128),Z2676,Z2676⟩⟩,⟨⟨(R u102 Z286 102),Z3793,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1219,(R Z4911 u78 78),Z1219,Z1219⟩,⟨Z2200,(R Z5693 u27 27),Z2200,Z2200⟩,⟨(R Z2862 u64 64),(R Z7054 u16 16),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z4053,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1507 93),(R (R Z5061 u27 27) u78 78),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2314 109),(R Z6066 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3028 107),(R Z7305 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4407 u23 23) u87 87),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u43 Z1801 43),(R Z5192 u78 78),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2521 113),Z6638,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3261 u128 128),(R Z7424 u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨Z160,Z3615,(R (R (R Z7767 u64 64) u92 92) u128 128),Z160⟩,⟨Z999,Z4783,Z999,Z999⟩,⟨Z2048,(R (R (R Z5529 u23 23) u27 27) u87 87),Z2048,Z2048⟩,⟨(R u113 Z2725 113),(R Z6918 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z344,Z3831,Z344,Z344⟩,⟨(R (R Z1278 u26 26) u27 27),Z4935,(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u107 Z2226 107),Z5768,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2889,(R (R Z7117 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R Z484 u26 26),(R (R (R Z4134 u23 23) u78 78) u87 87),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u93 Z1599 93),(R (R (R Z5105 u23 23) u78 78) u87 87),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u45 Z2332 45),(R Z6284 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3076,(R Z7327 u16 16),Z3076,Z3076⟩⟩,⟨⟨(R Z747 u16 16),(R Z4496 u27 27),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1858,(R (R Z5234 u23 23) u87 87),Z1858,Z1858⟩,⟨(R u113 Z2553 113),Z6736,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3359,(R (R Z7482 u64 64) u128 128),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3384,(R Z7503 u30 30),(R u1 Z9 1)⟩,⟨Z753,(R Z4509 u27 27),Z753,Z753⟩,⟨Z1869,(R Z5253 u27 27),Z1869,Z1869⟩,⟨(R u113 Z2558 113),(R (R Z6763 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z165,Z3620,(R Z7778 u30 30),Z165⟩,⟨Z1004,Z4792,Z1004,Z1004⟩,⟨Z2057,(R (R Z5545 u23 23) u87 87),Z2057,Z2057⟩,⟨(R u22 Z2749 22),(R (R Z6923 u16 16) u30 30),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R Z351 u87 87),Z3855,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u93 (R u90 Z1286 90) 93),Z4950,(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨(R u107 Z2232 107),Z5773,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u49 Z2902 49),(R Z7143 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z500,(R Z4152 u78 78),Z500,Z500⟩,⟨Z1608,(R (R (R Z5111 u23 23) u78 78) u87 87),Z1608,Z1608⟩,⟨(R u109 Z2356 109),Z6300,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z7333 u16 16) u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3432,(R Z7600 u30 30),(R u65 Z34 65)⟩,⟨Z821,Z4608,Z821,Z821⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5303,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2642,(R Z6784 u30 30),Z2642,Z2642⟩⟩,⟨⟨Z188,Z3688,Z7833,Z188⟩,⟨(R Z1036 u92 92),(R Z4844 u27 27),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2083,(R (R Z5572 u23 23) u87 87),Z2083,Z2083⟩,⟨(R Z2809 u23 23),Z6967,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R Z378 u16 16),Z3879,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R u90 Z1356 90) u92 92),(R Z4998 u27 27),(R (R u90 Z1356 90) u92 92),(R (R u90 Z1356 90) u92 92)⟩,⟨(R u43 Z2248 43),Z5803,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z2968 u26 26),(R Z7180 u16 16),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4205 u27 27),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1673 u92 92) u128 128),(R Z5154 u78 78),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R Z2457 u16 16),(R Z6416 u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u109 Z3145 109),(R (R Z7364 u16 16) u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3467,(R Z7656 u30 30),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4733 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u102 Z1987 102),(R Z5353 u27 27),(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨Z2664,Z6824,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z233 65),Z3760,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u22 Z1108 22),Z4887,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5666 u27 27),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2841,(R (R Z7021 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨Z395,(R Z4004 u27 27),Z395,Z395⟩,⟨(R u93 Z1493 93),Z5036,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2299 45),Z5871,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u90 Z2990 90),(R (R Z7286 u64 64) u128 128),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z604,(R (R Z4382 u23 23) u87 87),Z604,Z604⟩,⟨(R Z1756 u38 38),(R Z5178 u78 78),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2507 113),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3208 u128 128),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3555,(R (R Z7684 u64 64) u128 128),(R u65 Z126 65)⟩,⟨(R Z988 u87 87),(R (R Z4756 u27 27) u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2021,Z5410,Z2021,Z2021⟩,⟨(R u49 Z2682 49),(R (R Z6882 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z309,Z3810,Z309,Z309⟩,⟨Z1246,(R Z4917 u78 78),Z1246,Z1246⟩,⟨Z2205,(R Z5701 u27 27),Z2205,Z2205⟩,⟨Z2869,(R Z7062 u16 16),Z2869,Z2869⟩⟩,⟨⟨Z455,(R (R Z4067 u23 23) u87 87),Z455,Z455⟩,⟨(R u93 Z1515 93),(R Z5069 u78 78),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 Z2320 109),(R Z6134 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3041 107),(R (R Z7310 u16 16) u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4412 u23 23) u87 87),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u107 Z1828 107),Z5203,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2526 49),Z6694,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3321,(R Z7435 u30 30),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3392,(R (R (R Z7530 u64 64) u92 92) u128 128),(R u65 Z21 65)⟩,⟨Z772,Z4554,Z772,Z772⟩,⟨Z1879,Z5270,Z1879,Z1879⟩,⟨(R u49 Z2588 49),(R Z6767 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z173,Z3637,(R Z7784 u30 30),Z173⟩,⟨Z1008,Z4798,Z1008,Z1008⟩,⟨Z2067,(R (R Z5549 u23 23) u87 87),Z2067,Z2067⟩,⟨(R u102 Z2763 102),(R Z6930 u16 16),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z356,Z3861,Z356,Z356⟩,⟨(R u90 Z1338 90),(R (R Z4972 u23 23) u87 87),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u107 Z2236 107),Z5778,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2928 113),Z7165,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z512,(R Z4172 u78 78),Z512,Z512⟩,⟨Z1617,(R (R Z5128 u27 27) u78 78),Z1617,Z1617⟩,⟨(R u109 Z2361 109),(R Z6314 u30 30),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R (R Z7342 u16 16) u64 64) u128 128),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3437,(R (R Z7617 u64 64) u128 128),(R u1 Z38 1)⟩,⟨(R Z825 u78 78),Z4680,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u109 Z1931 109),Z5308,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2648,(R (R Z6792 u64 64) u128 128),Z2648,Z2648⟩⟩,⟨⟨Z192,Z3708,(R (R Z7839 u64 64) u128 128),Z192⟩,⟨(R Z1040 u92 92),Z4859,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u102 Z2087 102),(R (R Z5576 u23 23) u87 87),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2818,Z6978,Z2818,Z2818⟩⟩,⟨⟨Z382,Z3883,Z382,Z382⟩,⟨(R Z1407 u92 92),Z5014,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2252 43),Z5808,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2975,(R Z7186 u16 16),Z2975,Z2975⟩⟩,⟨⟨Z565,Z4214,Z565,Z565⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z5159 u78 78),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨Z2476,(R Z6458 u30 30),Z2476,Z2476⟩,⟨Z3158,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3498,Z7661,(R u65 Z70 65)⟩,⟨(R u90 Z924 90),(R Z4739 u27 27),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u102 Z1991 102),(R Z5361 u27 27),(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨Z2669,(R Z6843 u92 92),Z2669,Z2669⟩⟩,⟨⟨Z247,Z3764,Z247,Z247⟩,⟨(R u22 Z1212 22),Z4899,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2155,(R Z5671 u27 27),Z2155,Z2155⟩,⟨Z2847,(R (R Z7035 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨Z399,Z4016,Z399,Z399⟩,⟨(R u93 Z1497 93),Z5046,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2307 45),(R Z5992 u92 92),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2999,(R Z7294 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4397 u23 23) u87 87),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1771,(R Z5182 u78 78),Z1771,Z1771⟩,⟨(R u113 Z2512 113),(R Z6582 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3232 u64 64),(R Z7402 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3581,(R (R (R Z7704 u30 30) u64 64) u128 128),Z139⟩,⟨Z992,(R Z4766 u78 78),Z992,Z992⟩,⟨Z2032,Z5414,Z2032,Z2032⟩,⟨(R u113 Z2708 113),(R Z6892 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z325 u23 23),Z3823,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R (R Z1250 u86 86) u87 87),(R (R Z4923 u23 23) u87 87),(R (R Z1250 u86 86) u87 87),(R (R Z1250 u86 86) u87 87)⟩,⟨(R u43 Z2214 43),Z5754,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2876,(R Z7066 u16 16),Z2876,Z2876⟩⟩,⟨⟨Z470,Z4084,Z470,Z470⟩,⟨(R u93 (R u90 Z1546 90) 93),(R (R Z5076 u27 27) u78 78),(R u93 (R u90 Z1546 90) 93),(R u93 (R u90 Z1546 90) 93)⟩,⟨(R u109 Z2324 109),(R Z6172 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3047,(R (R (R Z7319 u16 16) u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4416 u23 23) u87 87),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1847,(R (R Z5225 u23 23) u87 87),Z1847,Z1847⟩,⟨(R u49 Z2530 49),Z6713,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3326,(R Z7454 u30 30),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3397,Z7558,(R u65 Z25 65)⟩,⟨Z776,Z4568,Z776,Z776⟩,⟨Z1885,Z5275,Z1885,Z1885⟩,⟨(R u113 Z2605 113),(R Z6773 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z178,Z3654,(R (R (R Z7790 u30 30) u64 64) u128 128),Z178⟩,⟨Z1019,(R (R Z4819 u23 23) u87 87),Z1019,Z1019⟩,⟨(R Z2072 u38 38),(R (R Z5556 u23 23) u87 87),(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨(R u102 Z2774 102),(R Z6937 u30 30),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨Z363,Z3866,Z363,Z363⟩,⟨(R u90 Z1342 90),(R (R Z4976 u23 23) u87 87),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2240 107),Z5783,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2946,(R (R Z7172 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u43 Z525 43),(R Z4182 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5133 u27 27) u78 78),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6334,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u45 Z3113 45),(R Z7348 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3455,Z7637,(R u1 Z42 1)⟩,⟨(R Z829 u78 78),Z4696,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u102 Z1979 102),(R (R Z5330 u23 23) u87 87),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨Z2652,Z6801,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z200 1),Z3715,(R (R Z7847 u64 64) u128 128),(R u1 Z200 1)⟩,⟨(R (R Z1091 u86 86) u87 87),Z4866,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u102 Z2091 102),(R (R Z5580 u23 23) u87 87),(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨Z2830,(R (R (R Z7000 u64 64) u92 92) u128 128),Z2830,Z2830⟩⟩,⟨⟨Z387,(R Z3926 u27 27),Z387,Z387⟩,⟨(R Z1411 u92 92),Z5018,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2272 107),Z5848,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u90 Z2982 90),(R (R Z7226 u64 64) u128 128),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R Z587 u16 16),Z4240,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5163 u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R Z2484 u128 128),(R (R Z6492 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7383 u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3505,Z7673,(R u1 Z89 1)⟩,⟨(R Z959 u23 23),Z4745,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u102 Z1995 102),Z5377,(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨Z2673,(R Z6851 u30 30),Z2673,Z2673⟩⟩,⟨⟨(R u22 Z261 22),Z3771,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u22 Z1216 22),(R Z4904 u78 78),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2178,(R Z5679 u27 27),Z2178,Z2178⟩,⟨Z2856,Z7050,Z2856,Z2856⟩⟩,⟨⟨Z403,Z4046,Z403,Z403⟩,⟨(R u93 Z1504 93),Z5054,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u45 Z2311 45),Z6044,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u43 Z3011 43),(R Z7299 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z618,(R (R Z4402 u23 23) u87 87),Z618,Z618⟩,⟨Z1781,(R Z5189 u78 78),Z1781,Z1781⟩,⟨(R u113 Z2516 113),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3237,Z7411,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z154,Z3609,(R (R (R Z7753 u64 64) u92 92) u128 128),Z154⟩,⟨Z996,(R Z4772 u27 27),Z996,Z996⟩,⟨Z2044,(R (R (R Z5526 u23 23) u27 27) u87 87),Z2044,Z2044⟩,⟨(R u113 Z2718 113),(R Z6908 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z333,Z3828,Z333,Z333⟩,⟨Z1254,Z4930,Z1254,Z1254⟩,⟨(R u43 Z2223 43),Z5758,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2885,(R Z7098 u30 30),Z2885,Z2885⟩⟩,⟨⟨(R Z480 u26 26),Z4116,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1572,(R Z5082 u78 78),Z1572,Z1572⟩,⟨(R u109 Z2328 109),(R Z6262 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3073 u64 64),(R (R Z7323 u16 16) u30 30),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4492 u27 27),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1852,(R (R Z5231 u23 23) u87 87),Z1852,Z1852⟩,⟨(R u113 Z2550 113),Z6724,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3352,(R (R (R Z7460 u30 30) u64 64) u128 128),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3413,(R (R Z7588 u30 30) u92 92),(R u65 Z29 65)⟩,⟨Z811,Z4582,Z811,Z811⟩,⟨Z1889,Z5283,Z1889,Z1889⟩,⟨(R u113 Z2616 113),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z184,Z3668,(R (R (R Z7795 u30 30) u64 64) u128 128),Z184⟩,⟨Z1027,(R (R Z4823 u23 23) u87 87),Z1027,Z1027⟩,⟨(R u102 Z2079 102),(R (R Z5568 u23 23) u87 87),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z2792,(R Z6950 u30 30),Z2792,Z2792⟩⟩,⟨⟨Z372,Z3875,Z372,Z372⟩,⟨(R u90 Z1352 90),(R Z4993 u27 27),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u43 Z2244 43),Z5787,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2957,(R Z7176 u16 16),Z2957,Z2957⟩⟩,⟨⟨(R u107 Z547 107),Z4190,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1653,(R Z5148 u78 78),Z1653,Z1653⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6364 u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 Z3137 109),(R (R Z7357 u16 16) u92 92),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3462,(R (R (R Z7651 u64 64) u92 92) u128 128),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4716,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u102 Z1983 102),(R (R Z5336 u23 23) u87 87),(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨Z2660,(R Z6819 u92 92),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z226 65),Z3735,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u22 Z1101 22),Z4872,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2095,(R (R Z5584 u23 23) u87 87),Z2095,Z2095⟩,⟨(R Z2837 u87 87),(R Z7005 u30 30),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z391,(R (R Z3993 u23 23) u87 87),Z391,Z391⟩,⟨Z1432,Z5023,Z1432,Z1432⟩,⟨(R u107 Z2276 107),Z5863,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2986,(R Z7261 u30 30),Z2986,Z2986⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R Z4373 u23 23) u27 27) u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1731,(R Z5174 u78 78),Z1731,Z1731⟩,⟨(R u49 Z2491 49),(R Z6550 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3202,(R Z7389 u16 16),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3545,Z7678,(R u65 Z116 65)⟩,⟨(R Z983 u87 87),Z4749,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z2015,Z5388,Z2015,Z2015⟩,⟨Z2677,(R (R Z6873 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3794,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1221,(R Z4912 u78 78),Z1221,Z1221⟩,⟨Z2201,(R Z5695 u27 27),Z2201,Z2201⟩,⟨(R Z2864 u64 64),(R Z7055 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u1 Z420 1),Z4055,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1509 93),(R Z5063 u78 78),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2315 109),(R Z6068 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3031 107),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4408 u23 23) u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u107 Z1815 107),(R (R Z5194 u23 23) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2522,Z6674,Z2522,Z2522⟩,⟨(R Z3262 u128 128),(R Z7425 u30 30),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨Z161,Z3616,(R (R (R Z7768 u64 64) u92 92) u128 128),Z161⟩,⟨Z1000,(R (R Z4785 u23 23) u87 87),Z1000,Z1000⟩,⟨Z2049,(R (R (R Z5530 u23 23) u27 27) u87 87),Z2049,Z2049⟩,⟨(R u113 Z2726 113),(R Z6919 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3842,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R Z1279 u26 26) u29 29),Z4936,(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u107 Z2227 107),Z5769,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2890 u128 128),(R Z7138 u30 30),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u90 Z488 90),(R (R (R Z4136 u23 23) u78 78) u87 87),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u93 Z1601 93),(R (R (R Z5106 u23 23) u78 78) u87 87),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u45 Z2333 45),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3077 u64 64),(R Z7328 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4500 u27 27),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1859,(R Z5248 u27 27),Z1859,Z1859⟩,⟨(R u113 Z2554 113),(R Z6739 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3372,(R (R Z7485 u64 64) u128 128),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3385,Z7507,(R u1 Z18 1)⟩,⟨Z755,(R Z4510 u27 27),Z755,Z755⟩,⟨Z1873,(R Z5256 u27 27),Z1873,Z1873⟩,⟨(R u49 Z2576 49),(R Z6764 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z166,Z3632,(R (R (R Z7781 u30 30) u64 64) u128 128),Z166⟩,⟨Z1005,Z4795,Z1005,Z1005⟩,⟨Z2058,(R (R Z5546 u23 23) u87 87),Z2058,Z2058⟩,⟨(R u22 Z2752 22),(R Z6924 u16 16),(R u22 Z2752 22),(R u22 Z2752 22)⟩⟩,⟨⟨(R Z352 u87 87),Z3858,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u93 (R u90 Z1287 90) 93),(R (R (R Z4967 u23 23) u27 27) u87 87),(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨(R u107 Z2233 107),Z5774,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u49 Z2911 49),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4156 u78 78),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u93 Z1610 93),(R (R (R Z5112 u23 23) u78 78) u87 87),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6304,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R Z7334 u16 16) u30 30),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3433,(R Z7601 u30 30),Z35⟩,⟨Z822,Z4616,Z822,Z822⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5304,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2645,Z6786,Z2645,Z2645⟩⟩,⟨⟨Z189,Z3694,Z7834,Z189⟩,⟨(R Z1037 u92 92),(R Z4846 u27 27),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2084,(R (R Z5573 u23 23) u87 87),Z2084,Z2084⟩,⟨(R Z2810 u23 23),(R (R Z6970 u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z379 u16 16),Z3880,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R u90 Z1357 90) u92 92),(R Z5000 u27 27),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u43 Z2249 43),Z5805,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z2970 u26 26),(R Z7182 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4206 u27 27),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z5155 u78 78),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6446 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7365 u16 16) u30 30),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3488,(R Z7657 u30 30),(R u65 Z67 65)⟩,⟨Z883,Z4734,Z883,Z883⟩,⟨(R u102 Z1988 102),(R Z5354 u27 27),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2665,(R (R Z6828 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z237 65),Z3761,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u22 Z1111 22),Z4895,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5667 u27 27),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2843,(R (R Z7026 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨Z396,Z4010,Z396,Z396⟩,⟨(R u93 Z1494 93),Z5038,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2300 45),Z5972,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u90 Z2991 90),(R (R Z7289 u64 64) u128 128),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z609,(R (R Z4384 u23 23) u87 87),Z609,Z609⟩,⟨(R u102 Z1768 102),(R Z5179 u78 78),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2509 113),(R Z6574 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3209,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3557,(R (R Z7686 u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z989,(R Z4758 u78 78),Z989,Z989⟩,⟨Z2022,Z5411,Z2022,Z2022⟩,⟨(R u49 Z2687 49),(R (R Z6883 u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z315,Z3811,Z315,Z315⟩,⟨Z1247,(R Z4918 u78 78),Z1247,Z1247⟩,⟨Z2206,(R Z5705 u27 27),Z2206,Z2206⟩,⟨Z2870,(R Z7063 u16 16),Z2870,Z2870⟩⟩,⟨⟨Z459,(R (R Z4068 u23 23) u87 87),Z459,Z459⟩,⟨(R u93 Z1516 93),(R Z5071 u78 78),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2321 109),Z6154,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u107 Z3042 107),(R (R Z7311 u16 16) u30 30),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4413 u23 23) u87 87),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1833,Z5206,Z1833,Z1833⟩,⟨(R u49 Z2527 49),(R (R Z6700 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3322,(R (R Z7444 u30 30) u92 92),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3393,(R Z7532 u30 30),(R u65 Z22 65)⟩,⟨Z773,Z4556,Z773,Z773⟩,⟨Z1880,Z5271,Z1880,Z1880⟩,⟨(R u113 Z2602 113),(R Z6768 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z175,Z3639,(R (R (R Z7786 u30 30) u64 64) u128 128),Z175⟩,⟨Z1009,(R (R (R Z4814 u23 23) u27 27) u87 87),Z1009,Z1009⟩,⟨Z2068,(R (R Z5550 u23 23) u87 87),Z2068,Z2068⟩,⟨(R u102 Z2768 102),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z357,Z3862,Z357,Z357⟩,⟨(R u90 Z1339 90),(R (R Z4973 u23 23) u87 87),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u107 Z2237 107),Z5779,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2930 113),(R (R Z7166 u64 64) u128 128),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4174 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1623 u87 87),(R (R Z5129 u27 27) u78 78),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z6316 u30 30),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3105,(R (R Z7343 u16 16) u92 92),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3451,(R (R Z7626 u64 64) u128 128),(R u1 Z39 1)⟩,⟨(R Z826 u78 78),Z4684,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u102 Z1973 102),Z5309,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2649,Z6794,Z2649,Z2649⟩⟩,⟨⟨Z193,Z3710,(R (R Z7841 u64 64) u128 128),Z193⟩,⟨(R Z1041 u92 92),Z4861,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u102 Z2088 102),(R (R Z5577 u23 23) u87 87),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨Z2819,Z6979,Z2819,Z2819⟩⟩,⟨⟨Z384,Z3884,Z384,Z384⟩,⟨(R Z1408 u92 92),Z5015,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2269 107),Z5812,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u90 Z2976 90),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z573,Z4216,Z573,Z573⟩,⟨Z1678,(R Z5160 u78 78),Z1678,Z1678⟩,⟨Z2479,(R Z6460 u30 30),Z2479,Z2479⟩,⟨(R Z3179 u64 64),(R Z7370 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3500,Z7667,(R u65 Z71 65)⟩,⟨(R Z932 u86 86),Z4741,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u102 Z1992 102),(R Z5362 u27 27),(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨Z2670,(R (R (R Z6847 u64 64) u92 92) u128 128),Z2670,Z2670⟩⟩,⟨⟨Z249,Z3765,Z249,Z249⟩,⟨(R u22 Z1213 22),Z4900,(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2175,(R Z5673 u27 27),Z2175,Z2175⟩,⟨Z2850,(R (R Z7036 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨Z400,Z4036,Z400,Z400⟩,⟨(R u93 Z1500 93),Z5047,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u45 Z2308 45),Z6002,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u43 Z3002 43),(R Z7295 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4398 u23 23) u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1772,(R Z5183 u78 78),Z1772,Z1772⟩,⟨(R u113 Z2513 113),(R Z6586 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3234 u64 64),Z7406,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3585,(R (R Z7736 u30 30) u92 92),Z141⟩,⟨Z993,(R Z4767 u78 78),Z993,Z993⟩,⟨Z2035,(R (R (R Z5522 u23 23) u27 27) u87 87),Z2035,Z2035⟩,⟨(R u113 Z2712 113),Z6895,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z328,Z3825,Z328,Z328⟩,⟨(R (R Z1251 u86 86) u87 87),(R Z4925 u27 27),(R (R Z1251 u86 86) u87 87),(R (R Z1251 u86 86) u87 87)⟩,⟨(R u43 Z2216 43),Z5755,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2878,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z472,Z4088,Z472,Z472⟩,⟨(R u93 Z1549 93),(R Z5078 u78 78),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u109 Z2325 109),(R Z6198 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3052,(R Z7320 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4420 u23 23) u87 87),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1849,(R (R Z5226 u23 23) u87 87),Z1849,Z1849⟩,⟨(R u49 Z2531 49),(R Z6715 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3327,(R Z7455 u30 30),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3399,(R Z7569 u30 30),(R u65 Z26 65)⟩,⟨Z808,Z4572,Z808,Z808⟩,⟨Z1886,Z5276,Z1886,Z1886⟩,⟨(R u113 Z2612 113),(R Z6774 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z179,Z3656,(R Z7791 u30 30),Z179⟩,⟨Z1021,(R (R Z4820 u23 23) u87 87),Z1021,Z1021⟩,⟨(R u102 Z2076 102),(R (R Z5557 u23 23) u87 87),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R u102 Z2777 102),Z6939,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z365,Z3868,Z365,Z365⟩,⟨(R u90 Z1343 90),(R (R Z4977 u23 23) u87 87),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2241 107),Z5784,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2947,(R Z7173 u16 16),Z2947,Z2947⟩⟩,⟨⟨(R u43 Z530 43),(R Z4184 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5135 u27 27) u78 78),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6346 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u45 Z3117 45),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3456,(R (R Z7642 u64 64) u128 128),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4704,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u102 Z1980 102),(R (R Z5333 u23 23) u87 87),(R u102 Z1980 102),(R u102 Z1980 102)⟩,⟨Z2653,Z6803,Z2653,Z2653⟩⟩,⟨⟨(R u1 Z206 1),Z3716,(R (R Z7848 u64 64) u128 128),(R u1 Z206 1)⟩,⟨(R u22 Z1096 22),Z4867,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2092,(R (R Z5581 u23 23) u87 87),Z2092,Z2092⟩,⟨Z2834,(R Z7002 u30 30),Z2834,Z2834⟩⟩,⟨⟨Z388,Z3970,Z388,Z388⟩,⟨Z1412,Z5019,Z1412,Z1412⟩,⟨(R u107 Z2273 107),Z5849,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2983,(R Z7229 u30 30),Z2983,Z2983⟩⟩,⟨⟨(R Z588 u16 16),Z4252,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5164 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2485 u128 128),(R Z6498 u30 30),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7384 u16 16),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3506,Z7674,(R u1 Z91 1)⟩,⟨(R Z960 u27 27),Z4746,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1996,Z5378,Z1996,Z1996⟩,⟨Z2674,(R Z6853 u30 30),Z2674,Z2674⟩⟩,⟨⟨(R Z269 u38 38),Z3773,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u22 Z1217 22),(R (R (R Z4907 u23 23) u78 78) u87 87),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z2195,(R Z5687 u27 27),Z2195,Z2195⟩,⟨Z2859,(R (R Z7052 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z404,Z4048,Z404,Z404⟩,⟨(R u93 Z1505 93),Z5056,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u45 Z2312 45),Z6052,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u43 Z3016 43),(R Z7302 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4404 u23 23) u87 87),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1784,(R Z5190 u78 78),Z1784,Z1784⟩,⟨(R u113 Z2517 113),(R (R Z6626 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3258 u128 128),(R Z7414 u30 30),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨Z158,Z3613,(R (R (R Z7758 u64 64) u92 92) u128 128),Z158⟩,⟨Z997,Z4774,Z997,Z997⟩,⟨Z2046,(R (R (R Z5527 u23 23) u27 27) u87 87),Z2046,Z2046⟩,⟨(R u113 Z2719 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z335,Z3829,Z335,Z335⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),Z4932,(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,⟨(R u43 Z2224 43),Z5759,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2887 u128 128),(R Z7109 u30 30),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z482 u26 26),Z4120,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1582,(R Z5084 u78 78),Z1582,Z1582⟩,⟨Z2329,(R Z6270 u16 16),Z2329,Z2329⟩,⟨(R Z3074 u64 64),(R Z7325 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z724,(R Z4493 u27 27),Z724,Z724⟩,⟨Z1853,(R (R Z5232 u23 23) u87 87),Z1853,Z1853⟩,⟨(R u113 Z2551 113),(R (R Z6730 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3353,(R (R Z7478 u64 64) u128 128),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3417,(R (R (R Z7596 u64 64) u92 92) u128 128),(R u65 Z30 65)⟩,⟨Z812,Z4584,Z812,Z812⟩,⟨Z1890,Z5295,Z1890,Z1890⟩,⟨(R u113 Z2617 113),Z6779,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z185,Z3680,(R (R (R Z7796 u30 30) u64 64) u128 128),Z185⟩,⟨Z1028,(R (R Z4824 u23 23) u87 87),Z1028,Z1028⟩,⟨Z2080,(R (R Z5569 u23 23) u87 87),Z2080,Z2080⟩,⟨Z2795,(R (R Z6958 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R Z374 u16 16),Z3876,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u90 Z1353 90),(R Z4995 u27 27),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2245 43),Z5788,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2958,(R Z7177 u16 16),Z2958,Z2958⟩⟩,⟨⟨(R u107 Z548 107),Z4192,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1659,(R Z5150 u78 78),Z1659,Z1659⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6366 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u109 Z3139 109),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3463,(R Z7653 u30 30),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4718,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u102 Z1984 102),(R (R Z5337 u23 23) u87 87),(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨Z2661,(R Z6820 u30 30),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z227 65),Z3756,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1102 22),Z4873,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2100,(R (R Z5585 u23 23) u87 87),Z2100,Z2100⟩,⟨(R Z2838 u87 87),(R Z7006 u30 30),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z392,(R (R Z3994 u23 23) u87 87),Z392,Z392⟩,⟨Z1433,Z5025,Z1433,Z1433⟩,⟨(R u107 Z2277 107),Z5866,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u90 Z2987 90),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z592,(R (R (R Z4374 u23 23) u27 27) u87 87),Z592,Z592⟩,⟨(R Z1753 u38 38),(R Z5175 u78 78),(R Z1753 u38 38),(R Z1753 u38 38)⟩,⟨(R u49 Z2496 49),(R Z6552 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3205 u128 128),(R Z7390 u16 16),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3547,Z7679,(R u65 Z117 65)⟩,⟨(R Z984 u87 87),Z4750,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z2017,Z5399,Z2017,Z2017⟩,⟨Z2678,Z6875,Z2678,Z2678⟩⟩,⟨⟨Z300,Z3795,Z300,Z300⟩,⟨(R Z1226 u23 23),(R Z4914 u78 78),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2202,(R Z5696 u27 27),Z2202,Z2202⟩,⟨(R Z2865 u64 64),(R Z7056 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z429,Z4056,Z429,Z429⟩,⟨(R u93 Z1510 93),(R Z5064 u78 78),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2316 109),(R (R Z6098 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3033 107),(R Z7307 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4409 u23 23) u87 87),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u107 Z1818 107),(R Z5196 u27 27),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2523 49),(R (R Z6686 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3263,Z7429,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z162,Z3617,(R (R (R Z7775 u30 30) u64 64) u128 128),Z162⟩,⟨Z1001,(R Z4787 u27 27),Z1001,Z1001⟩,⟨Z2054,(R (R (R Z5531 u23 23) u27 27) u87 87),Z2054,Z2054⟩,⟨Z2731,(R Z6920 u16 16),Z2731,Z2731⟩⟩,⟨⟨Z348,Z3847,Z348,Z348⟩,⟨(R u93 (R u90 Z1281 90) 93),(R (R Z4938 u23 23) u87 87),(R u93 (R u90 Z1281 90) 93),(R u93 (R u90 Z1281 90) 93)⟩,⟨(R u107 Z2228 107),Z5770,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2891 u128 128),(R Z7139 u30 30),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z489,(R (R Z4142 u27 27) u78 78),Z489,Z489⟩,⟨(R u93 Z1602 93),(R (R (R Z5108 u23 23) u78 78) u87 87),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u45 Z2335 45),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3078 u64 64),(R Z7330 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4505 u27 27),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1861,(R Z5249 u27 27),Z1861,Z1861⟩,⟨(R u113 Z2555 113),Z6745,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3373,(R (R Z7487 u64 64) u128 128),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3388,(R (R Z7522 u30 30) u92 92),(R u65 Z19 65)⟩,⟨Z756,(R Z4511 u27 27),Z756,Z756⟩,⟨Z1875,(R Z5257 u27 27),Z1875,Z1875⟩,⟨(R u49 Z2579 49),(R Z6765 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z167,Z3633,(R Z7782 u30 30),Z167⟩,⟨Z1006,Z4796,Z1006,Z1006⟩,⟨Z2059,(R (R Z5547 u23 23) u87 87),Z2059,Z2059⟩,⟨(R Z2755 u38 38),(R Z6927 u16 16),(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨Z353,Z3859,Z353,Z353⟩,⟨(R u93 Z1292 93),(R (R Z4969 u23 23) u87 87),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u107 Z2234 107),Z5775,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2921 113),Z7158,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4166 u78 78),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u93 Z1611 93),(R (R (R Z5113 u23 23) u78 78) u87 87),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u109 Z2358 109),(R Z6310 u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3102 u92 92),(R Z7339 u16 16),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3434,(R Z7603 u30 30),(R u1 Z36 1)⟩,⟨Z823,Z4620,Z823,Z823⟩,⟨(R u109 (R u102 Z1925 102) 109),Z5305,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2646,Z6788,Z2646,Z2646⟩⟩,⟨⟨Z190,Z3696,(R (R Z7836 u64 64) u128 128),Z190⟩,⟨Z1038,(R Z4847 u27 27),Z1038,Z1038⟩,⟨Z2085,(R (R Z5574 u23 23) u87 87),Z2085,Z2085⟩,⟨Z2815,(R Z6973 u30 30),Z2815,Z2815⟩⟩,⟨⟨Z380,Z3881,Z380,Z380⟩,⟨(R u90 Z1358 90),(R Z5001 u27 27),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u43 Z2250 43),Z5806,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z2972 u26 26),(R Z7183 u16 16),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4207 u27 27),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1675 u128 128),(R Z5156 u78 78),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6448 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7366 u16 16) u30 30),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3489,(R Z7658 u30 30),(R u65 Z68 65)⟩,⟨(R Z907 u26 26),Z4735,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u102 Z1989 102),(R Z5358 u27 27),(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨Z2666,(R Z6830 u30 30),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z239 65),Z3762,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u22 Z1114 22),Z4896,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5669 u27 27),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2844,(R (R Z7030 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨Z397,Z4011,Z397,Z397⟩,⟨(R u93 Z1495 93),Z5041,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2301 45),Z5984,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u90 Z2992 90),(R (R Z7291 u64 64) u128 128),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4388 u23 23) u87 87),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u102 Z1769 102),(R Z5180 u78 78),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u113 Z2510 113),(R Z6577 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3210 u128 128),Z7399,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3559,(R (R Z7687 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z990,(R Z4764 u78 78),Z990,Z990⟩,⟨Z2028,Z5412,Z2028,Z2028⟩,⟨(R u49 Z2688 49),(R Z6885 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z318,Z3818,Z318,Z318⟩,⟨(R (R Z1248 u86 86) u87 87),(R Z4919 u78 78),(R (R Z1248 u86 86) u87 87),(R (R Z1248 u86 86) u87 87)⟩,⟨(R u43 Z2212 43),(R Z5706 u27 27),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2872,(R Z7064 u16 16),Z2872,Z2872⟩⟩,⟨⟨Z460,(R Z4076 u27 27),Z460,Z460⟩,⟨(R u93 Z1517 93),(R Z5072 u78 78),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2322 109),(R (R Z6166 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3044 107),(R Z7315 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4414 u23 23) u87 87),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1837,Z5207,Z1837,Z1837⟩,⟨(R u49 Z2528 49),(R (R Z6710 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3324,(R Z7448 u92 92),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3394,(R Z7534 u30 30),(R u65 Z23 65)⟩,⟨Z774,Z4562,Z774,Z774⟩,⟨Z1882,Z5273,Z1882,Z1882⟩,⟨(R u113 Z2603 113),(R (R Z6769 u16 16) u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z176,Z3641,(R Z7787 u30 30),Z176⟩,⟨Z1016,(R (R Z4816 u23 23) u87 87),Z1016,Z1016⟩,⟨Z2069,(R (R Z5553 u23 23) u87 87),Z2069,Z2069⟩,⟨Z2771,Z6933,Z2771,Z2771⟩⟩,⟨⟨Z359,Z3863,Z359,Z359⟩,⟨(R u90 Z1340 90),(R (R Z4974 u23 23) u87 87),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u107 Z2238 107),Z5781,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2937 113),(R (R Z7169 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4176 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1625,(R (R Z5131 u27 27) u78 78),Z1625,Z1625⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6330,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u45 Z3108 45),(R Z7345 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3452,(R (R Z7631 u64 64) u128 128),(R u1 Z40 1)⟩,⟨(R Z827 u78 78),Z4688,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u102 Z1975 102),Z5312,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2650,(R Z6796 u92 92),Z2650,Z2650⟩⟩,⟨⟨Z194,Z3712,Z7843,Z194⟩,⟨(R (R Z1068 u23 23) u29 29),Z4864,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨(R u102 Z2089 102),(R (R Z5578 u23 23) u87 87),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2821,(R (R Z6981 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨Z385,Z3885,Z385,Z385⟩,⟨(R Z1409 u92 92),Z5016,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2270 107),Z5815,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2978,(R Z7193 u30 30),Z2978,Z2978⟩⟩,⟨⟨Z579,Z4220,Z579,Z579⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5161 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2482 u128 128),Z6476,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R (R Z7376 u16 16) u64 64) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3501,Z7668,Z87⟩,⟨(R (R Z957 u23 23) u27 27),Z4742,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R u102 Z1993 102),Z5373,(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨Z2671,(R Z6849 u30 30),Z2671,Z2671⟩⟩,⟨⟨(R u22 Z255 22),Z3767,(R u22 Z255 22),(R u22 Z255 22)⟩,⟨(R u22 Z1214 22),Z4902,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2176,(R Z5674 u27 27),Z2176,Z2176⟩,⟨Z2852,(R Z7037 u16 16),Z2852,Z2852⟩⟩,⟨⟨Z401,Z4040,Z401,Z401⟩,⟨(R u93 Z1501 93),Z5050,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 Z2309 45),Z6010,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 Z3005 43),(R (R Z7297 u16 16) u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4399 u23 23) u87 87),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u102 Z1774 102),(R Z5187 u78 78),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2514 113),(R Z6590 u30 30),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3235 u64 64),Z7408,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z146,Z3586,(R (R Z7737 u30 30) u92 92),Z146⟩,⟨Z994,Z4768,Z994,Z994⟩,⟨Z2041,(R (R (R Z5523 u23 23) u27 27) u87 87),Z2041,Z2041⟩,⟨(R u113 Z2713 113),(R (R Z6900 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z330,Z3826,Z330,Z330⟩,⟨(R Z1252 u87 87),Z4927,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u43 Z2221 43),Z5756,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2879,(R Z7073 u30 30),Z2879,Z2879⟩⟩,⟨⟨Z474,Z4100,Z474,Z474⟩,⟨(R u93 (R u90 Z1552 90) 93),(R Z5079 u78 78),(R u93 (R u90 Z1552 90) 93),(R u93 (R u90 Z1552 90) 93)⟩,⟨(R u109 Z2326 109),Z6218,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3061,(R Z7321 u16 16),Z3061,Z3061⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4476 u27 27),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1850,(R (R Z5229 u23 23) u87 87),Z1850,Z1850⟩,⟨(R u49 Z2532 49),Z6719,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3328,(R Z7456 u30 30),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3403,Z7574,(R u65 Z27 65)⟩,⟨Z809,Z4574,Z809,Z809⟩,⟨Z1887,Z5280,Z1887,Z1887⟩,⟨(R u113 Z2613 113),(R Z6775 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z181,Z3658,(R Z7792 u30 30),Z181⟩,⟨Z1022,(R (R Z4821 u23 23) u87 87),Z1022,Z1022⟩,⟨(R u102 Z2077 102),(R (R Z5558 u23 23) u87 87),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R Z2782 u86 86),Z6942,(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨Z366,Z3873,Z366,Z366⟩,⟨(R u90 Z1350 90),(R (R Z4978 u23 23) u87 87),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨Z2242,Z5785,Z2242,Z2242⟩,⟨Z2949,(R Z7174 u16 16),Z2949,Z2949⟩⟩,⟨⟨(R u107 Z542 107),(R Z4186 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5136 u27 27) u78 78),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6348 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u45 Z3119 45),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3458,(R (R Z7643 u30 30) u92 92),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4706,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u102 Z1981 102),(R (R Z5334 u23 23) u87 87),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2654,(R (R Z6805 u64 64) u128 128),Z2654,Z2654⟩⟩,⟨⟨(R u65 Z221 65),Z3719,(R (R Z7850 u64 64) u128 128),(R u65 Z221 65)⟩,⟨(R u22 Z1098 22),Z4869,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2093,(R (R Z5582 u23 23) u87 87),Z2093,Z2093⟩,⟨(R Z2835 u87 87),(R Z7003 u30 30),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z389,Z3976,Z389,Z389⟩,⟨Z1430,Z5020,Z1430,Z1430⟩,⟨(R u107 Z2274 107),Z5852,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2984,(R (R Z7237 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨Z589,(R (R Z4258 u23 23) u87 87),Z589,Z589⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5172 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2486 u128 128),Z6518,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3189,(R Z7386 u16 16),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3517,Z7675,(R u1 Z100 1)⟩,⟨Z970,Z4747,Z970,Z970⟩,⟨Z2006,Z5381,Z2006,Z2006⟩,⟨Z2675,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R u102 Z277 102),Z3774,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1218,(R (R Z4909 u27 27) u78 78),Z1218,Z1218⟩,⟨Z2196,(R Z5692 u27 27),Z2196,Z2196⟩,⟨(R Z2861 u64 64),(R Z7053 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z405,(R Z4052 u78 78),Z405,Z405⟩,⟨(R u93 Z1506 93),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2313 109),Z6056,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3021 u27 27),(R Z7303 u16 16),(R Z3021 u27 27),(R Z3021 u27 27)⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4405 u23 23) u87 87),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u43 Z1789 43),(R Z5191 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2518 113),(R (R Z6628 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3260 u128 128),Z7419,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z159,Z3614,(R (R (R Z7762 u64 64) u92 92) u128 128),Z159⟩,⟨Z998,Z4781,Z998,Z998⟩,⟨Z2047,(R (R (R Z5528 u23 23) u27 27) u87 87),Z2047,Z2047⟩,⟨(R u113 Z2720 113),(R Z6917 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z341,Z3830,Z341,Z341⟩,⟨(R (R (R Z1276 u26 26) u27 27) u29 29),Z4933,(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R (R Z1276 u26 26) u27 27) u29 29)⟩,⟨(R u43 Z2225 43),Z5760,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2888 u128 128),Z7112,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4124 u78 78),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R (R Z1593 u23 23) u27 27) u29 29),(R (R (R (R Z5103 u23 23) u27 27) u78 78) u87 87),(R (R (R Z1593 u23 23) u27 27) u29 29),(R (R (R Z1593 u23 23) u27 27) u29 29)⟩,⟨(R u45 Z2330 45),(R Z6272 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3075 u64 64),(R Z7326 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4495 u27 27),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1856,(R (R Z5233 u23 23) u87 87),Z1856,Z1856⟩,⟨(R u113 Z2552 113),(R Z6732 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3357,Z7480,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3418,(R Z7598 u30 30),(R u65 Z31 65)⟩,⟨Z813,Z4588,Z813,Z813⟩,⟨(R u45 Z1904 45),Z5296,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2626,Z6781,Z2626,Z2626⟩⟩,⟨⟨Z186,Z3683,(R (R Z7816 u64 64) u128 128),Z186⟩,⟨Z1031,(R (R Z4825 u23 23) u87 87),Z1031,Z1031⟩,⟨Z2081,(R (R Z5570 u23 23) u87 87),Z2081,Z2081⟩,⟨Z2801,Z6959,Z2801,Z2801⟩⟩,⟨⟨(R Z375 u16 16),Z3877,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R u90 Z1354 90) u92 92),(R Z4996 u27 27),(R (R u90 Z1354 90) u92 92),(R (R u90 Z1354 90) u92 92)⟩,⟨(R u43 Z2246 43),Z5796,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2960,(R (R Z7178 u16 16) u92 92),Z2960,Z2960⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4198 u23 23) u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1665,(R Z5151 u78 78),Z1665,Z1665⟩,⟨Z2435,(R (R Z6398 u64 64) u128 128),Z2435,Z2435⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7362 u16 16) u30 30),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3464,(R Z7654 u30 30),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4720,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u102 Z1985 102),(R (R Z5338 u23 23) u87 87),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨Z2662,Z6822,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z231 65),Z3758,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u22 Z1105 22),Z4874,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5586 u23 23) u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2839 u87 87),(R Z7007 u30 30),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z393,(R (R Z3995 u23 23) u87 87),Z393,Z393⟩,⟨(R (R Z1435 u26 26) u27 27),Z5026,(R (R Z1435 u26 26) u27 27),(R (R Z1435 u26 26) u27 27)⟩,⟨(R u107 Z2278 107),Z5868,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u90 Z2988 90),Z7278,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z596,(R (R (R Z4375 u23 23) u27 27) u87 87),Z596,Z596⟩,⟨(R Z1754 u38 38),(R Z5176 u78 78),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u49 Z2505 49),(R Z6554 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3206 u128 128),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3550,(R (R Z7681 u64 64) u128 128),(R u65 Z118 65)⟩,⟨(R Z985 u87 87),(R Z4751 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2018,Z5404,Z2018,Z2018⟩,⟨Z2679,(R (R Z6877 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨Z302,Z3799,Z302,Z302⟩,⟨Z1244,(R Z4915 u78 78),Z1244,Z1244⟩,⟨Z2203,(R Z5697 u27 27),Z2203,Z2203⟩,⟨(R Z2866 u64 64),(R (R Z7058 u16 16) u92 92),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4065 u23 23) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1513 93),(R Z5066 u78 78),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2317 109),(R (R Z6100 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3035 107),(R Z7308 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4410 u23 23) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u107 Z1819 107),Z5199,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2524 49),(R (R Z6688 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3317,Z7430,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z163,Z3618,(R Z7776 u30 30),Z163⟩,⟨Z1002,Z4789,Z1002,Z1002⟩,⟨Z2055,(R (R Z5542 u23 23) u87 87),Z2055,Z2055⟩,⟨Z2734,(R Z6921 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R Z349 u87 87),Z3849,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u90 Z1283 90),Z4943,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u107 Z2229 107),Z5771,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2892 u128 128),(R Z7140 u30 30),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z4144 u27 27) u78 78),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1604,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1604,Z1604⟩,⟨(R u45 Z2336 45),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3092,(R (R (R Z7331 u16 16) u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z750,(R Z4507 u27 27),Z750,Z750⟩,⟨Z1862,(R Z5251 u27 27),Z1862,Z1862⟩,⟨(R u113 Z2556 113),(R (R Z6747 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3375,(R Z7492 u30 30),Z3375,Z3375⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36452 ok36452)
