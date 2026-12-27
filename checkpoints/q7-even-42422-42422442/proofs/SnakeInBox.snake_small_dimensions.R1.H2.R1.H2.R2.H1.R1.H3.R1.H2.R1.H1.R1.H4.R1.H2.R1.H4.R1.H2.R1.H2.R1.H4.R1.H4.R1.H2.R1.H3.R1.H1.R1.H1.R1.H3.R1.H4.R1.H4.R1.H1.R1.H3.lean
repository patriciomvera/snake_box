import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1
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
private def s27104 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 954852741804097566) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390243469) (lf 927840484519739432) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353681) (lf 103363220307976) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577896691) (lf 9002839861568947552294) (lf 16577896691) (lf 16577896691))) (node (node (lf 95117487743115) (lf 1135030262339436640) (lf 95117487743115) (lf 95117487743115)) (node (lf 101716973625493) (lf 9371900851529957670964) (lf 101716973625493) (lf 101716973625493)) (node (lf 1007709) (lf 738678309348737038) (lf 1007709) (lf 1007709)) (node (lf 1121530463204868280) (lf 8560136028093227171896) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 12147925139) (lf 9371954874934276915216) (lf 12147925139) (lf 12147925139)) (node (lf 1564735) (lf 122607358803980) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 134150351650836) (lf 1892515) (lf 1892515)) (lf 3359007)) (node (node (lf 303139) (lf 810734797835272222) (lf 303139) (lf 303139)) (node (lf 8560262142083443769480) (lf 127558315540584) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943787) (lf 1062977066146562152) (lf 16040943787) (lf 16040943787)) (lf 3506545))) (node (node (node (lf 4630585349) (lf 94568939094056) (lf 4630585349) (lf 4630585349)) (node (lf 7449600043) (lf 1117009263874179112) (lf 7449600043) (lf 7449600043)) (node (lf 134704470204565) (lf 936836692819181580) (lf 134704470204565) (lf 134704470204565)) (node (lf 112434676557187076642734132) (lf 6936777505910978658346) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 113809185431691) (lf 1008885487810871312) (lf 113809185431691) (lf 113809185431691)) (node (lf 11437512784544167936022) (lf 9371954905720602493000) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1728715) (lf 7674593210272011567118) (lf 1728715) (lf 1728715)) (node (lf 2072701) (lf 130854501072956) (lf 2072701) (lf 2072701))) (node (node (lf 12416376969) (lf 94560953106460) (lf 12416376969) (lf 12416376969)) (node (lf 12685090977) (lf 1044957718626762766) (lf 12685090977) (lf 12685090977)) (node (lf 16443580645) (lf 96768164626470) (lf 16443580645) (lf 16443580645)) (lf 3522871)) (node (node (lf 1026919682631049378) (lf 9297933719155262193694) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14832672909) (lf 1071979319478042684) (lf 14832672909) (lf 14832672909)) (node (lf 16980517101) (lf 6936741473815424745508) (lf 16980517101) (lf 16980517101)) (lf 3441021))) (node (node (node (lf 1006706695) (lf 1135014320024813612) (lf 1006706695) (lf 1006706695)) (node (lf 16308936883) (lf 9371756731943835041836) (lf 16308936883) (lf 16308936883)) (node (lf 1827033) (lf 90169349013516) (lf 1827033) (lf 1827033)) (node (lf 9298276040563618513108) (lf 11946819634) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1225023080250834952) (lf 900799095143464976) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 12685041819) (lf 9150666041026793046100) (lf 12685041819) (lf 12685041819)) (node (lf 1810645) (lf 96767761874964) (lf 1810645) (lf 1810645)) (lf 9335178535360133824700)) (node (node (lf 2080612379) (lf 1135001672419213340) (lf 2080612379) (lf 2080612379)) (node (lf 11953940565910645915652) (lf 1728672) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911047) (lf 11409817642) (lf 16040911047) (lf 16040911047)) (lf 3539279)) (node (node (lf 57728185999397) (lf 9371846796239801221150) (lf 57728185999397) (lf 57728185999397)) (node (lf 8781650092566125297862) (lf 16376291444) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735759) (lf 6936804524210208047140) (lf 140203907735759) (lf 140203907735759)) (lf 810737552788455440))) (node (node (node (lf 13490004101) (lf 954876383787122766) (lf 13490004101) (lf 13490004101)) (node (lf 64325524332597) (lf 9298276000423524368428) (lf 64325524332597) (lf 64325524332597)) (node (lf 5973385289) (lf 8707691942095406694412) (lf 5973385289) (lf 5973385289)) (node (lf 2039929) (lf 13960085584) (lf 2039929) (lf 2039929))) (node (node (lf 7674638247921714299016) (lf 9150395787665754980368) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1126004372394033306) (lf 1004379691844468744) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1585320401457315920) (lf 828759098391986196) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3285391)) (node (node (lf 10551960982613777399830) (lf 1008922871206674460) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1646665) (lf 1004407181648838694) (lf 1646665) (lf 1646665)) (node (lf 136905372803303) (lf 846777895753318456) (lf 136905372803303) (lf 136905372803303)) (lf 3514795)) (node (node (lf 59927477723179) (lf 9150666011339979096094) (lf 59927477723179) (lf 59927477723179)) (node (lf 12396716465226540187664) (lf 1044923083607834632) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1657386792662138960) (lf 8707908128071660404772) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 131954482479132)))) (node (node (node (node (lf 1335429) (lf 1080950779503992862) (lf 1335429) (lf 1335429)) (node (lf 130304812884133) (lf 1116991671687872552) (lf 130304812884133) (lf 130304812884133)) (node (lf 1745107) (lf 720657313635139596) (lf 1745107) (lf 1745107)) (node (lf 16846315699) (lf 8781713119864653971494) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731940485) (lf 1117024662070427760) (lf 9731940485) (lf 9731940485)) (node (lf 134702322458773) (lf 9371954894725486215220) (lf 134702322458773) (lf 134702322458773)) (node (lf 1007691) (lf 828750301896310798) (lf 1007691) (lf 1007691)) (node (lf 8389615723) (lf 127555697705016) (lf 8389615723) (lf 8389615723))) (node (node (lf 14295670933) (lf 9298275985030361579536) (lf 14295670933) (lf 14295670933)) (node (lf 8523341855) (lf 1062972117002059788) (lf 8523341855) (lf 8523341855)) (node (lf 1990851) (lf 801730904363253796) (lf 1990851) (lf 1990851)) (lf 3490079)) (node (node (lf 1368227) (lf 1008893184392364062) (lf 1368227) (lf 1368227)) (node (lf 1925323) (lf 1728688) (lf 1925323) (lf 1925323)) (node (lf 1941613) (lf 15839002732) (lf 1941613) (lf 1941613)) (lf 3252619))) (node (node (node (lf 4630814725) (lf 123156241842216) (lf 4630814725) (lf 4630814725)) (node (lf 7449403407) (lf 1117015860944044072) (lf 7449403407) (lf 7449403407)) (node (lf 9002984002601856041108) (lf 1098966279404814348) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664576213) (lf 103365502009386) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 711647915559436422) (lf 1143993478645252112) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8120639529) (lf 8265096221399022469198) (lf 8120639529) (lf 8120639529)) (node (lf 1663131) (lf 9002866869972572291086) (lf 1663131) (lf 1663131)) (node (lf 14020088513050675216444) (lf 130855037943876) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12416360585) (lf 116553870016540) (lf 12416360585) (lf 12416360585)) (node (lf 104466222612656) (lf 1004406080929234964) (lf 104466222612656) (lf 104466222612656)) (node (lf 15906676933) (lf 1062940782262845478) (lf 15906676933) (lf 15906676933)) (lf 3547567)) (node (node (lf 1368103) (lf 7822230222052832739358) (lf 1368103) (lf 1368103)) (node (lf 990906280788394124) (lf 1071979319612260414) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 15906676909) (lf 828759099465728036) (lf 15906676909) (lf 15906676909)) (lf 3359103))) (node (node (node (lf 11208302727) (lf 954870335466537012) (lf 11208302727) (lf 11208302727)) (node (lf 33538930286643) (lf 9298086849239174463532) (lf 33538930286643) (lf 33538930286643)) (node (lf 1728711) (lf 6567806579146423091212) (lf 1728711) (lf 1728711)) (node (lf 9298262528114529304756) (lf 12349472824) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 97316511015049) (lf 1080943082922639376) (lf 97316511015049) (lf 97316511015049)) (node (lf 12819259563) (lf 9372062998708729348180) (lf 12819259563) (lf 12819259563)) (node (lf 778319) (lf 1044923084413141012) (lf 778319) (lf 778319)) (lf 14093884496544902398014)) (node (node (lf 1269907) (lf 1008905279020367900) (lf 1269907) (lf 1269907)) (node (lf 15369674949) (lf 122607359000612) (lf 15369674949) (lf 15369674949)) (node (lf 9076870068535266164902) (lf 114361021759568) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424597)) (node (node (lf 10920940896786378440712) (lf 9150512888952648220702) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8781650092016033906830) (lf 792710509358055432) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144046262788374758) (lf 101166076067876) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 1135014318145765392))) (node (node (node (lf 9597722763) (lf 1144027568137027662) (lf 9597722763) (lf 9597722763)) (node (lf 33538661720085) (lf 8265042163909842763828) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120901705) (lf 8560136003903971360780) (lf 8120901705) (lf 8120901705)) (node (lf 13872496543863466033208) (lf 1071986465498316908) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1204243) (lf 9150485859658302554128) (lf 1204243) (lf 1204243)) (node (lf 68723570810909) (lf 1004396184519131144) (lf 68723570810909) (lf 68723570810909)) (node (lf 1013431976714698912) (lf 11812372500) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3326217)) (node (node (lf 8191075032088930599054) (lf 1144030862041055260) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 57729259970569) (lf 122607359049770) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150666052579048063176) (lf 1098979474886524984) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3260771)) (node (node (lf 59926403915789) (lf 9372062969021915398174) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448465) (lf 6272631650169745866760) (lf 14027448465) (lf 14027448465)) (node (lf 132507192074417) (lf 134151425392676) (lf 132507192074417) (lf 132507192074417)) (lf 86864103235614)))) (node (node (node (node (lf 1335431) (lf 1116982328389730334) (lf 1335431) (lf 1335431)) (node (lf 8707655931444491223180) (lf 1117002666804314152) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1744981) (lf 747685508469276684) (lf 1744981) (lf 1744981)) (node (lf 68727597867061) (lf 801737502104109098) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1171471) (lf 1144052856904466556) (lf 1171471) (lf 1171471)) (node (lf 9002857884217955877012) (lf 9298276004821570879540) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827037) (lf 1071944681774759950) (lf 1827037) (lf 1827037)) (node (lf 16980599027) (lf 8781505966376422457404) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237139) (lf 774706000279355420) (lf 1237139) (lf 1237139)) (node (lf 17114325151) (lf 116009215311886) (lf 17114325151) (lf 17114325151)) (node (lf 7315726437) (lf 882795697656070180) (lf 7315726437) (lf 7315726437)) (lf 3326245)) (node (node (lf 29140078370853) (lf 1144001175226744862) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027415693) (lf 1004406083345154104) (lf 14027415693) (lf 14027415693)) (node (lf 139104396091627) (lf 792724804888477732) (lf 139104396091627) (lf 139104396091627)) (lf 3449251))) (node (node (node (lf 13221568645) (lf 138549404860456) (lf 13221568645) (lf 13221568645)) (node (lf 1360147564766478350) (lf 1135039055815114792) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 729111) (lf 792723703766220812) (lf 729111) (lf 729111)) (node (lf 139104933028021) (lf 114360618450986) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 927828394321764486) (lf 7822131135164449013776) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16711622837) (lf 9371954909019137376334) (lf 16711622837) (lf 16711622837)) (node (lf 8389402717) (lf 8781695092272004923406) (lf 8389402717) (lf 8389402717)) (node (lf 139105067245757) (lf 134155988795496) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14564139145) (lf 138546786926620) (lf 14564139145) (lf 14564139145)) (node (lf 103366442483872) (lf 122606956314666) (lf 103366442483872) (lf 103366442483872)) (node (lf 15369543845) (lf 801734202898137130) (lf 15369543845) (lf 15369543845)) (lf 3260741)) (node (node (lf 126455045701766) (lf 9297969747952281223198) (lf 126455045701766) (lf 126455045701766)) (node (lf 1062970472298741900) (lf 1062977070374420584) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 69826572574799) (lf 1044931881579905060) (lf 69826572574799) (lf 69826572574799)) (lf 3473791))) (node (node (node (lf 7305658333200028598407) (lf 1135014320561684532) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33538661834789) (lf 9150539918246993887276) (lf 33538661834789) (lf 33538661834789)) (node (lf 2023647) (lf 846773496364630028) (lf 2023647) (lf 2023647)) (node (lf 991351) (lf 1062952877964492860) (lf 991351) (lf 991351))) (node (node (lf 97316510998665) (lf 8264916043329066860560) (lf 97316510998665) (lf 97316510998665)) (node (lf 16845889707) (lf 9372026976508780085344) (lf 16845889707) (lf 16845889707)) (node (lf 1827023) (lf 6567779561946705330196) (lf 1827023) (lf 1827023)) (lf 140204310388927)) (node (node (lf 10478020865789331144716) (lf 1144013269854748700) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 5302198343) (lf 1062972118612672548) (lf 5302198343) (lf 5302198343)) (node (lf 66528037642341) (lf 134152231059572) (lf 66528037642341) (lf 66528037642341)) (lf 3424599)) (node (node (lf 15772000427) (lf 8855392005370522796062) (lf 15772000427) (lf 15772000427)) (node (lf 44535523123217) (lf 720657313366704136) (lf 44535523123217) (lf 44535523123217)) (node (lf 1144045712696983758) (lf 8707709969688055742500) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 13086556188))) (node (node (node (lf 10403045515) (lf 1117009268907638868) (lf 10403045515) (lf 10403045515)) (node (lf 101716973740197) (lf 8265069185507607035956) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777877) (lf 104463000387596) (lf 1777877) (lf 1777877)) (node (lf 136905775554793) (lf 16376004724) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12013756563) (lf 9298086833846011674640) (lf 12013756563) (lf 12013756563)) (node (lf 1548461) (lf 1062972116733624328) (lf 1548461) (lf 1548461)) (node (lf 1892581) (lf 97866467393556) (lf 1892581) (lf 1892581)) (lf 3178773)) (node (node (lf 10805829777) (lf 1144037459110920220) (lf 10805829777) (lf 10805829777)) (node (lf 110514274869385) (lf 1071979318270083114) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117024664621465800) (lf 1062952876890751036) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3178861)) (node (node (lf 97318390292621) (lf 927836086473162792) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206729) (lf 792724803009429512) (lf 15101206729) (lf 15101206729)) (node (lf 132507057660081) (lf 855780697364217894) (lf 132507057660081) (lf 132507057660081)) (lf 774708756708950046)))) (node (node (node (node (lf 1597579) (lf 1144001175226703902) (lf 1597579) (lf 1597579)) (node (lf 4228210727) (lf 1080977167783411752) (lf 4228210727) (lf 4228210727)) (node (lf 102762974726248130400632852) (lf 828750301762093068) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329169461) (lf 1044931881982558250) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 43432789811215) (lf 810727101253779472) (lf 43432789811215) (lf 43432789811215)) (node (lf 4228325415) (lf 8265096218100487585864) (lf 4228325415) (lf 4228325415)) (node (lf 1810587) (lf 90169483231246) (lf 1810587) (lf 1810587)) (node (lf 17114816747) (lf 114361826410556) (lf 17114816747) (lf 17114816747))) (node (node (lf 10671546503) (lf 1080950779503951900) (lf 10671546503) (lf 10671546503)) (node (lf 12819308721) (lf 1004396184921784334) (lf 12819308721) (lf 12819308721)) (node (lf 7315693605) (lf 1071946882005975076) (lf 7315693605) (lf 7315693605)) (lf 3457327)) (node (node (lf 99517413499013) (lf 7822194193255813709854) (lf 99517413499013) (lf 99517413499013)) (node (lf 15906611409) (lf 14161477688) (lf 15906611409) (lf 15906611409)) (node (lf 15906726061) (lf 91270471270436) (lf 15906726061) (lf 15906726061)) (lf 3219847))) (node (node (node (lf 11074183301) (lf 1008913530458210348) (lf 11074183301) (lf 11074183301)) (node (lf 16174686353) (lf 1144052852273938472) (lf 16174686353) (lf 16174686353)) (node (lf 581655) (lf 7010501415318493364236) (lf 581655) (lf 581655)) (node (lf 139104664461525) (lf 134151828045866) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 44531361898505) (lf 9297870661063897497616) (lf 44531361898505) (lf 44531361898505)) (node (lf 12819341483) (lf 8855446078252865290324) (lf 12819341483) (lf 12819341483)) (node (lf 8389369885) (lf 134149948997646) (lf 8389369885) (lf 8389369885)) (lf 1139548161054703836)) (node (node (lf 972878684649324680) (lf 927836086473162780) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1663171) (lf 122608164274236) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 1044928582776586282) (lf 16040927463) (lf 16040927463)) (lf 3359055)) (node (node (lf 31338833174537) (lf 8265042151815214858270) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929465358) (lf 1071986468652433516) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523735119) (lf 6789203550022498926628) (lf 8523735119) (lf 8523735119)) (lf 711647908310794256))) (node (node (node (lf 9740205152082650513412) (lf 1080973874818842696) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 64324987412517) (lf 9150593961442522431532) (lf 64324987412517) (lf 64324987412517)) (node (lf 2023575) (lf 1098975075497836556) (lf 2023575) (lf 2023575)) (node (lf 16712130791) (lf 12752126014) (lf 16712130791) (lf 16712130791))) (node (node (lf 114910844559497) (lf 7600869285471334072336) (lf 114910844559497) (lf 114910844559497)) (node (lf 1126004373065187498) (lf 9298276037806919712880) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 12986944728738600517712) (lf 90169885884436) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1148553160883421374)) (node (node (lf 85837127663780156267462668) (lf 1117002666804314140) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15503843527) (lf 14966620196) (lf 15503843527) (lf 15503843527)) (node (lf 66527500509225) (lf 855781796473192498) (lf 66527500509225) (lf 66527500509225)) (lf 3408225)) (node (node (lf 33538124898341) (lf 8855446048566051340318) (lf 33538124898341) (lf 33538124898341)) (node (lf 62128917192777) (lf 801728703729385480) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913489) (lf 8781505953182282924068) (lf 62129856913489) (lf 62129856913489)) (lf 113262784528412))) (node (node (node (lf 7453250302387237781643) (lf 1080987063388209187) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 99517816152213) (lf 8265096207105371308084) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711885001) (lf 8707908114877520871436) (lf 16711885001) (lf 16711885001)) (node (lf 1121531563521933496) (lf 9002857882564526833714) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 46731190509573) (lf 9371900831738748370960) (lf 46731190509573) (lf 46731190509573)) (node (lf 16980091053) (lf 122606285062156) (lf 16980091053) (lf 16980091053)) (node (lf 1876131) (lf 9002857866071852417044) (lf 1876131) (lf 1876131)) (lf 3440925)) (node (node (lf 1319057) (lf 1135043453861691420) (lf 1319057) (lf 1319057)) (node (lf 8560262142083443769540) (lf 122607895969848) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846266603) (lf 1062957274937262148) (lf 16846266603) (lf 16846266603)) (lf 3375473)) (node (node (lf 130303739125925) (lf 1116987273641295912) (lf 130303739125925) (lf 130303739125925)) (node (lf 15101206673) (lf 1044931879700856840) (lf 15101206673) (lf 15101206673)) (node (lf 1085498367650955440) (lf 6936804525309719674918) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 810734798842003486))))) (node (node (node (node (node (lf 1106053) (lf 954870333990141982) (lf 1106053) (lf 1106053)) (node (lf 130304007577765) (lf 954862082686615592) (lf 130304007577765) (lf 130304007577765)) (node (lf 8855446076609906933904) (lf 127552476479496) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16846332147) (lf 101166210285606) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731940491) (lf 1135030264486920288) (lf 9731940491) (lf 9731940491)) (node (lf 134702591025317) (lf 8855446060660679245876) (lf 134702591025317) (lf 134702591025317)) (node (lf 761883) (lf 747685508603494414) (lf 761883) (lf 761883)) (node (lf 2056315) (lf 9002857885863061717048) (lf 2056315) (lf 2056315))) (node (node (lf 14295408787) (lf 9150666003643397701648) (lf 14295408787) (lf 14295408787)) (node (lf 516127) (lf 1004403881369075724) (lf 516127) (lf 516127)) (node (lf 1990891) (lf 747687708834709540) (lf 1990891) (lf 1990891)) (lf 3408159)) (node (node (lf 319523) (lf 900806791724859422) (lf 319523) (lf 319523)) (node (lf 8560262142083443753096) (lf 129756533489772) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846250155) (lf 1099005863165591656) (lf 16846250155) (lf 16846250155)) (lf 3424627))) (node (node (node (lf 2483134469) (lf 107213926793256) (lf 2483134469) (lf 2483134469)) (node (lf 7449436175) (lf 1135023662652096552) (lf 7449436175) (lf 7449436175)) (node (lf 9003002018649834406084) (lf 1044923083876270092) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104933028083) (lf 97867943788586) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 87420906365063) (lf 1080943082922541072) (lf 87420906365063) (lf 87420906365063)) (node (lf 1515577) (lf 9150666034429723279432) (lf 1515577) (lf 1515577)) (node (lf 2056403) (lf 91268994875406) (lf 2056403) (lf 2056403)) (node (lf 68727329366077) (lf 134153036005436) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10805747849) (lf 98959536488476) (lf 10805747849) (lf 10805747849)) (node (lf 12685025441) (lf 1071979316391034894) (lf 12685025441) (lf 12685025441)) (node (lf 15638241477) (lf 801732003874881574) (lf 15638241477) (lf 15638241477)) (lf 3277113)) (node (node (lf 1026915284114751620) (lf 9371720695450234617886) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15906414733) (lf 1099000917242314812) (lf 15906414733) (lf 15906414733)) (node (lf 139104396091565) (lf 8707628904894762926116) (lf 139104396091565) (lf 139104396091565)) (lf 3473789))) (node (node (node (lf 2617319431) (lf 1144021519279570988) (lf 2617319431) (lf 2617319431)) (node (lf 16308920467) (lf 9150485875051465343020) (lf 16308920467) (lf 16308920467)) (node (lf 1777863) (lf 792724803277864972) (lf 1777863) (lf 1777863)) (node (lf 9298276040563618513076) (lf 1044936280431722552) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 79724190736521) (lf 927820693310341136) (lf 79724190736521) (lf 79724190736521)) (node (lf 16845873331) (lf 9298239993616737894484) (lf 16845873331) (lf 16845873331)) (node (lf 16980353237) (lf 801728704534691860) (lf 16980353237) (lf 16980353237)) (lf 1139544861982818492)) (node (node (lf 10671579283) (lf 1144008871808172060) (lf 10671579283) (lf 10671579283)) (node (lf 14295834821) (lf 1826976) (lf 14295834821) (lf 14295834821)) (node (lf 16040911015) (lf 97868347342898) (lf 16040911015) (lf 16040911015)) (lf 3244369)) (node (node (lf 57727112224777) (lf 7822347315643144585246) (lf 57727112224777) (lf 57727112224777)) (node (lf 8191291231262545068174) (lf 16376389748) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773485263) (lf 7010591500505180471332) (lf 140203773485263) (lf 140203773485263)) (lf 1008913528579162128))) (node (node (node (lf 13490069641) (lf 1008919579315667022) (lf 13490069641) (lf 13490069641)) (node (lf 31339638464533) (lf 9372062976718496792620) (lf 31339638464533) (lf 31339638464533)) (node (lf 8120901717) (lf 101164465455116) (lf 8120901717) (lf 8120901717)) (node (lf 66528306077753) (lf 1062977067220303976) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7674638256168252850316) (lf 9297969740255699828752) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1548349) (lf 1004380791356112904) (lf 1548349) (lf 1548349)) (node (lf 1013431976714764496) (lf 846773496901500948) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3293443)) (node (node (lf 10551960982613777399822) (lf 1080980466318344220) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729259987013) (lf 1044957720237375526) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835915977) (lf 855785095008075832) (lf 136904835915977) (lf 136904835915977)) (lf 3539297)) (node (node (lf 59926403964941) (lf 9298239963929923944478) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027448521) (lf 1062937482117349384) (lf 14027448521) (lf 14027448521)) (node (lf 1657386792527921232) (lf 127554355527716) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 136352529055772)))) (node (node (node (node (lf 1597573) (lf 1080953531370700830) (lf 1597573) (lf 1597573)) (node (lf 130303739076749) (lf 1135006070465789992) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728707) (lf 792714907673067532) (lf 1728707) (lf 1728707)) (node (lf 9224480056519836713138) (lf 129753513033766) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11611021453) (lf 1144046259834699888) (lf 11611021453) (lf 11611021453)) (node (lf 6936804533563976614036) (lf 9150666023434607001652) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 614427) (lf 855771899660582926) (lf 614427) (lf 614427)) (node (lf 8523833459) (lf 129754720993336) (lf 8523833459) (lf 8523833459))) (node (node (lf 954862087049461892) (lf 9372062961325334003728) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564831) (lf 1071979316256817164) (lf 1564831) (lf 1564831)) (node (lf 1990819) (lf 828752502127525924) (lf 1990819) (lf 1990819)) (lf 3522847)) (node (node (lf 1400995) (lf 1080950779504033822) (lf 1400995) (lf 1400995)) (node (lf 1663115) (lf 1826992) (lf 1663115) (lf 1663115)) (node (lf 68727060930605) (lf 15973220462) (lf 68727060930605) (lf 68727060930605)) (lf 3375481))) (node (node (node (lf 9463472261) (lf 123158389325864) (lf 9463472261) (lf 9463472261)) (node (lf 7449600015) (lf 1135030259721961512) (lf 7449600015) (lf 7449600015)) (node (lf 9003002017000365523092) (lf 10738565132) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576181) (lf 8781505956480817807402) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7600770206283894702214) (lf 711647908646338576) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 66524279119913) (lf 9150539936938691559502) (lf 66524279119913) (lf 66524279119913)) (node (lf 2056347) (lf 104463134605326) (lf 2056347) (lf 2056347)) (node (lf 14020088513050138345532) (lf 9003056057440805912656) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14563844233) (lf 123151745089564) (lf 14563844233) (lf 14563844233)) (node (lf 104466222612640) (lf 14161182740) (lf 104466222612640) (lf 104466222612640)) (node (lf 15906676901) (lf 1071947981517602854) (lf 15906676901) (lf 15906676901)) (lf 3178821)) (node (node (lf 335911) (lf 8264952079822667284510) (lf 335911) (lf 335911)) (node (lf 1062963874826322060) (lf 14161526846) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16980484269) (lf 846773497975242788) (lf 16980484269) (lf 16980484269)) (lf 3383707))) (node (node (node (lf 13355786375) (lf 1008905283517022260) (lf 13355786375) (lf 13355786375)) (node (lf 31339638579237) (lf 9371873825534146887724) (lf 31339638579237) (lf 31339638579237)) (node (lf 2023635) (lf 6936741460621285212172) (lf 2023635) (lf 2023635)) (node (lf 9298276040562678857908) (lf 855787295105073212) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 97317584773263) (lf 1116971880478474256) (lf 97317584773263) (lf 97317584773263)) (node (lf 12819259547) (lf 9372081013107238862932) (lf 12819259547) (lf 12819259547)) (node (lf 1040479) (lf 1098966279941685268) (lf 1040479) (lf 1040479)) (lf 14093884496544365527102)) (node (node (lf 1269899) (lf 1080962874132037660) (lf 1269899) (lf 1269899)) (node (lf 14295801989) (lf 1004403882979688484) (lf 14295801989) (lf 14295801989)) (node (lf 1908841) (lf 127555161292904) (lf 1908841) (lf 1908841)) (lf 3490133)) (node (node (lf 10920940896786378424328) (lf 9298086841542593069086) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1712209) (lf 8707493781512778776584) (lf 1712209) (lf 1712209)) (node (lf 1080995317913796814) (lf 7010609514903689986084) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 1144021517400522768))) (node (node (node (lf 10403029131) (lf 1008922875703066708) (lf 10403029131) (lf 10403029131)) (node (lf 64325524299813) (lf 8855337974269622157364) (lf 64325524299813) (lf 64325524299813)) (node (lf 15101272277) (lf 8707709956493916209164) (lf 15101272277) (lf 15101272277)) (node (lf 113643491687329514818043960) (lf 1099008063262589036) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3422724115) (lf 9298059812248247402512) (lf 3422724115) (lf 3422724115)) (node (lf 68723570745373) (lf 122607358771208) (lf 68723570745373) (lf 68723570745373)) (node (lf 1013431976446263456) (lf 6789203541226405904404) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3375377)) (node (node (lf 8191210140627843104918) (lf 1080987063388209180) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729796874249) (lf 1004403883382341674) (lf 57729796874249) (lf 57729796874249)) (node (lf 1117024664621465828) (lf 12349341752) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3309923)) (node (node (lf 59927477723149) (lf 9372080983420424912926) (lf 59927477723149) (lf 59927477723149)) (node (lf 132505178595529) (lf 792723703497785352) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507191877809) (lf 792727004045983782) (lf 132507191877809) (lf 132507191877809)) (lf 89620801191966)))) (node (node (node (node (lf 1597575) (lf 1116999920575774750) (lf 1597575) (lf 1597575)) (node (lf 8707709976289488486540) (lf 1135017065582231592) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 64327135043605) (lf 765699906978791436) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306045013) (lf 828759099868381226) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1140973579) (lf 711647907975233552) (lf 1140973579) (lf 1140973579)) (node (lf 9002857885867424645268) (lf 9372062981116543303732) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810643) (lf 10738581518) (lf 1810643) (lf 1810643)) (node (lf 16980599019) (lf 104466221613116) (lf 16980599019) (lf 16980599019))) (node (node (lf 1302679) (lf 810734797835190300) (lf 1302679) (lf 1302679)) (node (lf 12819341497) (lf 122606285078542) (lf 12819341497) (lf 12819341497)) (node (lf 7047258181) (lf 936838893184614436) (lf 7047258181) (lf 7047258181)) (lf 3424553)) (node (node (lf 88255274378863047984037892) (lf 6641602572536254922782) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15906463941) (lf 1044957721445335096) (lf 15906463941) (lf 15906463941)) (node (lf 16175177963) (lf 6789149506826970382372) (lf 16175177963) (lf 16175177963)) (lf 3473785))) (node (node (node (lf 10000375941) (lf 139648916504616) (lf 10000375941) (lf 10000375941)) (node (lf 11879686289) (lf 1144046255204073512) (lf 11879686289) (lf 11879686289)) (node (lf 974931) (lf 6567779557548658819084) (lf 974931) (lf 974931)) (node (lf 136905641205973) (lf 127554758180906) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 927828394254614662) (lf 8264852992934283558928) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16711622837) (lf 9372026966613175435342) (lf 16711622837) (lf 16711622837)) (node (lf 6510321693) (lf 9003056021156922195982) (lf 6510321693) (lf 6510321693)) (node (lf 139105067180221) (lf 130857722298476) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 828750302433935496) (lf 139646432772124) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 565315) (lf 14966718624) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 828755800662409258) (lf 7449944167) (lf 7449944167)) (lf 3293509)) (node (node (lf 31338833174565) (lf 9371756724247253647390) (lf 31338833174565) (lf 31338833174565)) (node (lf 61028331806735) (lf 1071984269629177960) (lf 61028331806735) (lf 61028331806735)) (node (lf 8523751535) (lf 1062946280089419812) (lf 8523751535) (lf 8523751535)) (lf 3506559))) (node (node (node (lf 1122313) (lf 1144013272338382900) (lf 1122313) (lf 1122313)) (node (lf 33538661834773) (lf 9298113870836938735660) (lf 33538661834773) (lf 33538661834773)) (node (lf 1826967) (lf 882802293383659532) (lf 1826967) (lf 1826967)) (node (lf 1040503) (lf 1098981674983522364) (lf 1040503) (lf 1040503))) (node (node (lf 114908697043081) (lf 9150359758868735950864) (lf 114908697043081) (lf 114908697043081)) (node (lf 12013887643) (lf 9298276029010826690656) (lf 12013887643) (lf 12013887643)) (node (lf 2089183) (lf 6789140490831622602772) (lf 2089183) (lf 2089183)) (lf 1148555360443678942)) (node (node (lf 10478164980977407000588) (lf 954873077803057180) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13893181639) (lf 1071979317867429924) (lf 13893181639) (lf 13893181639)) (node (lf 66528037642313) (lf 1441952) (lf 66528037642313) (lf 66528037642313)) (lf 3359067)) (node (node (lf 15771984011) (lf 9150539910550412492830) (lf 15771984011) (lf 15771984011)) (node (lf 62128917192783) (lf 738678308946083848) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 9002857874867945439268) (lf 1974385) (lf 1974385)) (lf 94568939094044))) (node (node (node (lf 11476787339) (lf 1135023667417153620) (lf 11476787339) (lf 11476787339)) (node (lf 101716973740181) (lf 8855364995867386429492) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101272265) (lf 107761535320076) (lf 15101272265) (lf 15101272265)) (node (lf 136905641238745) (lf 6936804531906789441586) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 7748434236364146507923) (lf 8265096187314162008080) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2072765) (lf 1071979315988381704) (lf 2072765) (lf 2072765)) (node (lf 1925349) (lf 6936804515414115024916) (lf 1925349) (lf 1925349)) (lf 3277077)) (node (node (lf 1319071) (lf 1117024657037197340) (lf 1319071) (lf 1319071)) (node (lf 128106595147913) (lf 14161362986) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117024664621449416) (lf 1098981673909780540) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3244397)) (node (node (lf 130304007577771) (lf 954857684640038952) (lf 130304007577771) (lf 130304007577771)) (node (lf 16174948553) (lf 8707610875103090622472) (lf 16174948553) (lf 16174948553)) (node (lf 132506789224625) (lf 1044931881714122790) (lf 132506789224625) (lf 132506789224625)) (lf 774706001822973982)))) (node (node (node (node (lf 1597587) (lf 1144003926154002462) (lf 1597587) (lf 1597587)) (node (lf 2886000655) (lf 1135020364117164072) (lf 2886000655) (lf 2886000655)) (node (lf 102762974726246480931749908) (lf 846764700271607820) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 112434676557187077582389300) (lf 1062946280492073002) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5301739535) (lf 900799095143366672) (lf 5301739535) (lf 5301739535)) (node (lf 4228276263) (lf 9150539933640156676168) (lf 4228276263) (lf 4228276263)) (node (lf 1827019) (lf 6272640660667535507470) (lf 1827019) (lf 1827019)) (node (lf 2089211) (lf 8707908141265799938108) (lf 2089211) (lf 2089211))) (node (node (lf 10805764245) (lf 1116979577059786780) (lf 10805764245) (lf 10805764245)) (node (lf 12819308705) (lf 122607358820366) (lf 12819308705) (lf 12819308705)) (node (lf 7852564549) (lf 1098968479770247204) (lf 7852564549) (lf 7852564549)) (lf 3359031)) (node (node (lf 125906229502117) (lf 8264916051025648255006) (lf 125906229502117) (lf 125906229502117)) (node (lf 14832771213) (lf 14966784056) (lf 14832771213) (lf 14832771213)) (node (lf 139104396091621) (lf 792727003911766052) (lf 139104396091621) (lf 139104396091621)) (lf 3375485))) (node (node (node (lf 13221666949) (lf 1080971124496269356) (lf 13221666949) (lf 13221666949)) (node (lf 131953275011216) (lf 7822230229749414133804) (lf 131953275011216) (lf 131953275011216)) (node (lf 974871) (lf 7674584201973245181964) (lf 974871) (lf 974871)) (node (lf 139104664461493) (lf 828760199782662194) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 44531361882121) (lf 9371657637358869921808) (lf 44531361882121) (lf 44531361882121)) (node (lf 12819341467) (lf 9150593983432754987092) (lf 12819341467) (lf 12819341467)) (node (lf 15101305045) (lf 738678309751390228) (lf 15101305045) (lf 15101305045)) (lf 1139548161054703804)) (node (node (lf 972878685320429704) (lf 1008900880973791260) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1613893) (lf 122608298491966) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 1062942981286101034) (lf 16577798375) (lf 16577798375)) (lf 3440975)) (node (node (lf 57728185999399) (lf 8855337962174994251806) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644900102929432590) (lf 15839420524) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735787) (lf 6936777502612443775012) (lf 140203907735787) (lf 140203907735787)) (lf 734173610343907344))) (node (node (node (lf 9731907719) (lf 1117002671837872200) (lf 9731907719) (lf 9731907719)) (node (lf 64324987412501) (lf 9298167914032467279916) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798002143725928598) (lf 11812306956) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114783987) (lf 1062957276011003972) (lf 17114783987) (lf 17114783987))) (node (node (lf 114910844690577) (lf 7822230214356251344912) (lf 114910844690577) (lf 114910844690577)) (node (lf 1126004373065187482) (lf 9372063014101892137072) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 12986944728738600517712) (lf 792727002838024212) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9408965512754617893054)) (node (node (lf 10478164998020038557708) (lf 954876376337989660) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 13893165191) (lf 1004396186532397094) (lf 13893165191) (lf 13893165191)) (node (lf 108807751488355205487820872) (lf 1044932980823097394) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3440993)) (node (node (lf 24741897609229) (lf 9150593953745941037086) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750363153) (lf 828750301493657608) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129722695761) (lf 104464611000356) (lf 62129722695761) (lf 62129722695761)) (lf 116559171977244))) (node (node (node (lf 1155085) (lf 1080987068958376032) (lf 1155085) (lf 1155085)) (node (lf 134702322573477) (lf 8855392017465150701620) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777865) (lf 127552744914956) (lf 1777865) (lf 1777865)) (node (lf 1121531563521802424) (lf 103366038880306) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 46732801187861) (lf 8855446040869469945872) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058221) (lf 1004392886252634124) (lf 12685058221) (lf 12685058221)) (node (lf 1925351) (lf 103364025614356) (lf 1925351) (lf 1925351)) (lf 3473693)) (node (node (lf 15100813457) (lf 1144050653250650140) (lf 15100813457) (lf 15100813457)) (node (lf 7969930299079227113608) (lf 116011094638652) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726091) (lf 13154648132) (lf 15906726091) (lf 15906726091)) (lf 3408241)) (node (node (lf 103915460059277) (lf 1135001672419213352) (lf 103915460059277) (lf 103915460059277)) (node (lf 16174948497) (lf 11812274184) (lf 16174948497) (lf 16174948497)) (node (lf 1085497268139327664) (lf 7010591501604692099110) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 878300893987373086))))) (node (node (node (node (node (lf 1138821) (lf 1008895937332641822) (lf 1138821) (lf 1138821)) (node (lf 130304812916909) (lf 1008905279020367912) (lf 130304812916909) (lf 130304812916909)) (node (lf 696403) (lf 129751499767816) (lf 696403) (lf 696403)) (node (lf 16443662515) (lf 103365233573926) (lf 16443662515) (lf 16443662515))) (node (node (lf 11610988683) (lf 1144037461594194016) (lf 11610988683) (lf 11610988683)) (node (lf 103915996881045) (lf 9150593965840568942644) (lf 103915996881045) (lf 103915996881045)) (node (lf 680011) (lf 765699907113009166) (lf 680011) (lf 680011)) (node (lf 8523849851) (lf 103366441533496) (lf 8523849851) (lf 8523849851))) (node (node (lf 12147925125) (lf 9298239956233342550032) (lf 12147925125) (lf 12147925125)) (node (lf 1040447) (lf 1004406080392364044) (lf 1040447) (lf 1040447)) (node (lf 1925315) (lf 765702107344224292) (lf 1925315) (lf 1925315)) (lf 3440927)) (node (node (lf 352291) (lf 927828389891735582) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 129757338796140) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 15570567272) (lf 15772246187) (lf 15772246187)) (lf 3277173))) (node (node (node (lf 4630618117) (lf 98966985670696) (lf 4630618117) (lf 4630618117)) (node (lf 4228177935) (lf 1144030862041055272) (lf 4228177935) (lf 4228177935)) (node (lf 8117540287063797563540) (lf 1062937482385784844) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905641320661) (lf 101166478721066) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 113809185431687) (lf 1116971880478375952) (lf 113809185431687) (lf 113809185431687)) (node (lf 3825639465) (lf 9372026963314640552008) (lf 3825639465) (lf 3825639465)) (node (lf 1728667) (lf 101164599672846) (lf 1728667) (lf 1728667)) (node (lf 14020088513050675347548) (lf 134153170223166) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12416458901) (lf 109955994943516) (lf 12416458901) (lf 12416458901)) (node (lf 12416589985) (lf 14966439950) (lf 12416589985) (lf 12416589985)) (node (lf 15638241445) (lf 828753601639153702) (lf 15638241445) (lf 15638241445)) (lf 3277117)) (node (node (lf 1026919682161262724) (lf 7379508364282998194206) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15906611341) (lf 14161510460) (lf 15906611341) (lf 15906611341)) (node (lf 16175177901) (lf 93469494558756) (lf 16175177901) (lf 16175177901)) (lf 3506557))) (node (node (node (lf 2617368583) (lf 900827139937992756) (lf 2617368583) (lf 2617368583)) (node (lf 1089970077883973778) (lf 9298059827641410191404) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 2023641) (lf 91268860657676) (lf 2023641) (lf 2023641)) (node (lf 9298276040563618382004) (lf 1062950678941237304) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 97316511015053) (lf 954842291477217296) (lf 97316511015053) (lf 97316511015053)) (node (lf 12684976283) (lf 9372026969911710318676) (lf 12684976283) (lf 12684976283)) (node (lf 2072797) (lf 828750302298963988) (lf 2072797) (lf 2072797)) (lf 2089087)) (node (node (lf 10671579275) (lf 927840484519739420) (lf 10671579275) (lf 10671579275)) (node (lf 125908377215173) (lf 1004393987374891044) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577781927) (lf 101166882226232) (lf 16577781927) (lf 16577781927)) (lf 3375445)) (node (node (lf 57728185999369) (lf 8265069173412979130398) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092566125297806) (lf 720652915320127496) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773452495) (lf 8707691955289546227748) (lf 140203773452495) (lf 140203773452495)) (lf 1080971122617221136))) (node (node (node (lf 900799099506311300) (lf 1117005970372755534) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64325255864357) (lf 9372080991117006307372) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510288969) (lf 7010609501709550452748) (lf 6510288969) (lf 6510288969)) (node (lf 13872496543863466164312) (lf 1099005864239333480) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7674638256168252850312) (lf 9371756716550672252944) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 33538661785629) (lf 122606285029384) (lf 33538661785629) (lf 33538661785629)) (node (lf 8302034753247350751392) (lf 1062946279015677972) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3350935)) (node (node (lf 10551960982613777367054) (lf 1117009263874179100) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 57729796874309) (lf 1071979318001647654) (lf 57729796874309) (lf 57729796874309)) (node (lf 136905372803301) (lf 1044936279357980728) (lf 136905372803301) (lf 136905372803301)) (lf 3162467)) (node (node (lf 33538124849165) (lf 9372026940224896368670) (lf 33538124849165) (lf 33538124849165)) (node (lf 15101206735) (lf 1098966279136378888) (lf 15101206735) (lf 15101206735)) (node (lf 132507192107241) (lf 129753378816036) (lf 132507192107241) (lf 132507192107241)) (lf 138551552344092)))) (node (node (node (node (lf 1138823) (lf 1080950779504255006) (lf 1138823) (lf 1138823)) (node (lf 6936768500368374268044) (lf 1144013269854748712) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1990867) (lf 81373255860236) (lf 1990867) (lf 1990867)) (node (lf 2007157) (lf 130853024677926) (lf 2007157) (lf 2007157))) (node (node (lf 11610988677) (lf 1135043458626453624) (lf 11610988677) (lf 11610988677)) (node (lf 9002857885867424759972) (lf 9298239976024551850036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1007643) (lf 1044923084010487822) (lf 1007643) (lf 1007643)) (node (lf 8523833451) (lf 134152767569976) (lf 8523833451) (lf 8523833451))) (node (node (lf 1237015) (lf 9372080975723843518480) (lf 1237015) (lf 1237015)) (node (lf 2089151) (lf 14161117196) (lf 2089151) (lf 2089151)) (node (lf 1597603) (lf 846766900637040676) (lf 1597603) (lf 1597603)) (lf 3227941)) (node (node (lf 1466531) (lf 1116979577059868702) (lf 1466531) (lf 1466531)) (node (lf 13893197963) (lf 1062972119552196658) (lf 13893197963) (lf 13893197963)) (node (lf 13429734148749317144620) (lf 16375873652) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3408249))) (node (node (node (lf 10000343173) (lf 131954482479144) (lf 10000343173) (lf 10000343173)) (node (lf 1360147564766511142) (lf 1144037459110920232) (lf 1360147564766511142) (lf 1360147564766511142)) (node (lf 729159) (lf 6125057699778824273932) (lf 729159) (lf 729159)) (node (lf 139104933028069) (lf 104465013653546) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 927820697673220230) (lf 6346391609265000529936) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1405189058262892584) (lf 9298113889528636407886) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 9224371956932425629850) (lf 8781532962685419290638) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14020088509751603462204) (lf 129757942218856) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 12416458889) (lf 131948911853596) (lf 12416458889) (lf 12416458889)) (node (lf 104466222547104) (lf 122606553661476) (lf 104466222547104) (lf 104466222547104)) (node (lf 16443547845) (lf 11141382182) (lf 16443547845) (lf 16443547845)) (lf 3195205)) (node (node (lf 11208507526) (lf 8855247890182446678046) (lf 11208507526) (lf 11208507526)) (node (lf 1062970472298791052) (lf 14966833214) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 9298240007368016167084) (lf 855780697230000164) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3408255))) (node (node (node (lf 11208351879) (lf 1008913530995081268) (lf 11208351879) (lf 11208351879)) (node (lf 31339638579221) (lf 8265096202707324796972) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728663) (lf 8707628891700623392780) (lf 1728663) (lf 1728663)) (node (lf 2023543) (lf 882808892869345340) (lf 2023543) (lf 2023543))) (node (node (lf 114910844559503) (lf 1134986279256391696) (lf 114910844559503) (lf 114910844559503)) (node (lf 16845889715) (lf 9150666047623862812768) (lf 16845889715) (lf 16845889715)) (node (lf 778271) (lf 10738630676) (lf 778271) (lf 778271)) (lf 14093884494345342271550)) (node (node (lf 33537051025421) (lf 1116991671687872540) (lf 33537051025421) (lf 33537051025421)) (node (lf 8412670170696942895236) (lf 1004406082002976804) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642343) (lf 129754184548460) (lf 66528037642343) (lf 66528037642343)) (lf 3539285)) (node (node (lf 1400875) (lf 9371873817837565493278) (lf 1400875) (lf 1400875)) (node (lf 53331750412361) (lf 76974940848136) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144046262788374734) (lf 7674692301558441803812) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 107212987154460))) (node (node (node (lf 11476770955) (lf 1008922877850550356) (lf 11476770955) (lf 11476770955)) (node (lf 64325524299797) (lf 9150485879449511854132) (lf 64325524299797) (lf 64325524299797)) (node (lf 14564368585) (lf 103363488743436) (lf 14564368585) (lf 14564368585)) (node (lf 13872496543862660726840) (lf 15839133804) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10403094675) (lf 8855364976076177129488) (lf 10403094675) (lf 10403094675)) (node (lf 1423171020843745308) (lf 1004403881100640264) (lf 1423171020843745308) (lf 1423171020843745308)) (node (lf 942183) (lf 6936777493816350752788) (lf 942183) (lf 942183)) (lf 3457297)) (node (node (lf 8191210140627843104910) (lf 1117015860944044060) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 99135754527527676485877828) (lf 1004407181917274154) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1080992019110461640) (lf 882808891795603516) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3211625)) (node (node (lf 11068532865973856010252) (lf 810742494416699432) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912858284177) (lf 8707601867903835865096) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507057856721) (lf 828759099599945766) (lf 132507057856721) (lf 132507057856721)) (lf 107212987236382)))) (node (node (node (node (lf 1204363) (lf 1134996726899245086) (lf 1204363) (lf 1204363)) (node (lf 8707709974640019669132) (lf 1144024264971190312) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102762974726248130400632900) (lf 96767761809420) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528305913909) (lf 846773498377895978) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1140973575) (lf 79167521783824) (lf 1140973575) (lf 1140973575)) (node (lf 4228325427) (lf 9372080995515052818484) (lf 4228325427) (lf 4228325427)) (node (lf 1810635) (lf 6125057700878335901710) (lf 1810635) (lf 1810635)) (node (lf 2072827) (lf 107764756545596) (lf 2072827) (lf 2072827))) (node (node (lf 1237127) (lf 954849988058529820) (lf 1237127) (lf 1237127)) (node (lf 12819341489) (lf 1004392886386851854) (lf 12819341489) (lf 12819341489)) (node (lf 7047258149) (lf 1044925284241702948) (lf 7047258149) (lf 7047258149)) (lf 3457321)) (node (node (lf 88255274414891845003001860) (lf 7379472335485979164702) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13624713357) (lf 1062972119954849848) (lf 13624713357) (lf 13624713357)) (node (lf 132507057873069) (lf 6936723459416915230756) (lf 132507057873069) (lf 132507057873069)) (lf 3506553))) (node (node (node (lf 11074117765) (lf 139651063988264) (lf 11074117765) (lf 11074117765)) (node (lf 16174686381) (lf 1135043453861691432) (lf 16174686381) (lf 16174686381)) (node (lf 778263) (lf 6789140486433576091660) (lf 778263) (lf 778263)) (node (lf 136905641205941) (lf 8781713122063677227050) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1187857) (lf 8855148803294062952464) (lf 1187857) (lf 1187857)) (node (lf 2039993) (lf 9298276019115222040654) (lf 2039993) (lf 2039993)) (node (lf 8389369941) (lf 127552879132686) (lf 8389369941) (lf 8389369941)) (node (lf 139104664527037) (lf 134156257230956) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 972865490509791368) (lf 810742494416699420) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1614019) (lf 122607493185586) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 846770199171924010) (lf 7047274535) (lf 7047274535)) (lf 3342661)) (node (node (lf 22542605918217) (lf 7600959365160463040542) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644900102929465414) (lf 15570985064) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584211023) (lf 1098975077108449316) (lf 7584211023) (lf 7584211023)) (lf 3539327))) (node (node (node (lf 40133315338247) (lf 1144021519816441908) (lf 40133315338247) (lf 40133315338247)) (node (lf 64325524299827) (lf 9371900847131911159852) (lf 64325524299827) (lf 64325524299827)) (node (lf 2023623) (lf 1044931879969292300) (lf 2023623) (lf 2023623)) (node (lf 16712130803) (lf 12617908284) (lf 16712130803) (lf 16712130803))) (node (node (lf 97317584773261) (lf 9297933711458680799248) (lf 97317584773261) (lf 97317584773261)) (node (lf 16845791403) (lf 9372063005305799114848) (lf 16845791403) (lf 16845791403)) (node (lf 1826975) (lf 6936714443421567451156) (lf 1826975) (lf 1826975)) (lf 1148555360443547838)) (node (node (lf 10478164998020038606868) (lf 1008916274136809500) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 15503794375) (lf 1099000915631702052) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642281) (lf 828760198708920370) (lf 66528037642281) (lf 66528037642281)) (lf 3318163)) (node (node (lf 1053936882281627786) (lf 9298113863140357341214) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 53331750412305) (lf 765699906710355976) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856946281) (lf 103365099356196) (lf 62129856946281) (lf 62129856946281)) (lf 107213926793244))) (node (node (node (lf 11476885643) (lf 1144030864524427348) (lf 11476885643) (lf 11476885643)) (node (lf 134702591025331) (lf 9298086853637220974644) (lf 134702591025331) (lf 134702591025331)) (node (lf 16711950553) (lf 8707800028486463782924) (lf 16711950553) (lf 16711950553)) (node (lf 136905641238713) (lf 9002839868166017318962) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1220629) (lf 9150539902853831098384) (lf 1220629) (lf 1220629)) (node (lf 12685058221) (lf 14966390792) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 9002839851673342902292) (lf 1990885) (lf 1990885)) (lf 3375389)) (node (node (lf 15100813471) (lf 1135039055815114780) (lf 15100813471) (lf 15100813471)) (node (lf 128106595131529) (lf 14966669354) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976939) (lf 12617777212) (lf 7449976939) (lf 7449976939)) (lf 3342701)) (node (node (lf 103915460059301) (lf 1008900880973791272) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027399313) (lf 91268592222216) (lf 14027399313) (lf 14027399313)) (node (lf 1085498367919587504) (lf 1098975077242667046) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 810734797835231262)))) (node (node (node (node (lf 7158066364012550996100) (lf 1144001175226966046) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449436199) (lf 1144027563506122792) (lf 7449436199) (lf 7449436199)) (node (lf 134704738771093) (lf 855771899526365196) (lf 134704738771093) (lf 134704738771093)) (node (lf 112434528969722038816768052) (lf 1098975077511102506) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5301854223) (lf 927820693310242832) (lf 5301854223) (lf 5301854223)) (node (lf 11437512784544570687510) (lf 9298113886230101524552) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 2056415) (lf 6789149494732342476814) (lf 2056415) (lf 2056415)) (node (lf 2056435) (lf 127555966140476) (lf 2056435) (lf 2056435))) (node (node (lf 10134659209) (lf 1134993975837704220) (lf 10134659209) (lf 10134659209)) (node (lf 12819243169) (lf 1004403881503293454) (lf 12819243169) (lf 12819243169)) (node (lf 6778560549) (lf 11007164452) (lf 6778560549) (lf 6778560549)) (lf 3424567)) (node (node (lf 125905692565637) (lf 8855211861385427648542) (lf 125905692565637) (lf 125905692565637)) (node (lf 15906513037) (lf 1004410481660166204) (lf 15906513037) (lf 15906513037)) (node (lf 16175177957) (lf 6567806592340562624548) (lf 16175177957) (lf 16175177957)) (lf 3391869))) (node (node (node (lf 13221798021) (lf 1116999921515298860) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 8264952087519248678956) (lf 1466419) (lf 1466419)) (node (lf 103367511432038938879508502) (lf 8560027917512914272268) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 139104664330421) (lf 1062947380406353970) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1225023080250851340) (lf 774698303698042896) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 16845889725) (lf 9298167936022699835476) (lf 16845889725) (lf 16845889725)) (node (lf 1843421) (lf 747685509006147604) (lf 1843421) (lf 1843421)) (lf 1139548161054572732)) (node (node (lf 972878685320413320) (lf 1080958476085461020) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 11953940559313576148996) (lf 127558315409512) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257863) (lf 1071950180540858410) (lf 15638257863) (lf 15638257863)) (lf 3457359)) (node (node (lf 57727112241161) (lf 9150485867354883948574) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644899552838074382) (lf 15839518828) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203907735783) (lf 9002812838871671652388) (lf 140203907735783) (lf 140203907735783)) (lf 711647910458277904))) (node (node (node (lf 13490004103) (lf 1135017070347386952) (lf 13490004103) (lf 13490004103)) (node (lf 33538930286629) (lf 9371954890327439704108) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777753) (lf 6936777489418304241676) (lf 1777753) (lf 1777753)) (node (lf 17114783975) (lf 13154779204) (lf 17114783975) (lf 17114783975))) (node (node (lf 6493974569610265067656) (lf 8264952072126085890064) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1126004373065121946) (lf 9372081028500401651824) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1585320401457348696) (lf 93468420816916) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3162371)) (node (node (lf 1302559) (lf 1080977167783411740) (lf 1302559) (lf 1302559)) (node (lf 15503777927) (lf 122607359016998) (lf 15503777927) (lf 15503777927)) (node (lf 108807456308923179341512744) (lf 1098976176351641650) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3473761)) (node (node (lf 59926403964965) (lf 9298167906335885885470) (lf 59926403964965) (lf 59926403964965)) (node (lf 62127843385361) (lf 846764700003172360) (lf 62127843385361) (lf 62127843385361)) (node (lf 1657386792662171752) (lf 8707800041680603316260) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 116561319460892))) (node (node (node (lf 15944059559941) (lf 1117015863829921888) (lf 15944059559941) (lf 15944059559941)) (node (lf 134702322573461) (lf 9150539922645040398388) (lf 134702322573461) (lf 134702322573461)) (node (lf 2040025) (lf 129751768203276) (lf 2040025) (lf 2040025)) (node (lf 9187586568371679461560) (lf 129754318340146) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10182981046450943836164) (lf 9150593946049359642640) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16980091061) (lf 1004393985764278284) (lf 16980091061) (lf 16980091061)) (node (lf 1990887) (lf 129752305074196) (lf 1990887) (lf 1990887)) (lf 3490077)) (node (node (lf 1843361) (lf 1144052852273938460) (lf 1843361) (lf 1843361)) (node (lf 8560226109437932765320) (lf 122608164405308) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726059) (lf 1062963872007028816) (lf 15906726059) (lf 15906726059)) (lf 3457393)) (node (node (lf 130303739125901) (lf 1144008871808172072) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085524113) (lf 8707691939896383438856) (lf 123709085524113) (lf 123709085524113)) (node (lf 7852679219) (lf 8560118003799113007142) (lf 7852679219) (lf 7852679219)) (lf 900827138461597726))))) (node (node (node (node (node (lf 1204357) (lf 1008913529518686238) (lf 1204357) (lf 1204357)) (node (lf 103915460010125) (lf 1080962874132037672) (lf 103915460010125) (lf 103915460010125)) (node (lf 942163) (lf 720654015100207116) (lf 942163) (lf 942163)) (node (lf 16577880243) (lf 104464745218086) (lf 16577880243) (lf 16577880243))) (node (node (lf 95117487743109) (lf 1144037463741677664) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702859460773) (lf 9298167918430513791028) (lf 134702859460773) (lf 134702859460773)) (node (lf 1007699) (lf 96767761825806) (lf 1007699) (lf 1007699)) (node (lf 8389615731) (lf 104465953177656) (lf 8389615731) (lf 8389615731))) (node (node (lf 14295408773) (lf 9372026932528314974224) (lf 14295408773) (lf 14295408773)) (node (lf 8523341855) (lf 1044957718492545036) (lf 8523341855) (lf 8523341855)) (node (lf 1925283) (lf 96768030408740) (lf 1925283) (lf 1925283)) (lf 3473695)) (node (node (lf 1351843) (lf 954849988058611742) (lf 1351843) (lf 1351843)) (node (lf 1695947) (lf 130856850423918) (lf 1695947) (lf 1695947)) (node (lf 9224444023324234301610) (lf 1071986464424575084) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309941))) (node (node (node (lf 4630683653) (lf 109964249595944) (lf 4630683653) (lf 4630683653)) (node (lf 7449600039) (lf 1080987063388209192) (lf 7449600039) (lf 7449600039)) (node (lf 9003002018649834406036) (lf 1071944681640542220) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905641320629) (lf 8707709972986590625834) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 113810124972175) (lf 1134986279256293392) (lf 113810124972175) (lf 113810124972175)) (node (lf 8120639541) (lf 9372062992111659581512) (lf 8120639541) (lf 8120639541)) (node (lf 2056395) (lf 103363622961166) (lf 2056395) (lf 2056395)) (node (lf 14020088513050675347516) (lf 129755526299716) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14563942549) (lf 113254932480028) (lf 14563942549) (lf 14563942549)) (node (lf 855787295642878112) (lf 1004392886789505044) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 16443613413) (lf 1044926383753330726) (lf 16443613413) (lf 16443613413)) (lf 3350935)) (node (node (lf 8412526040113556504708) (lf 7600869293167915466782) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1062970472298791108) (lf 14966816828) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16980484325) (lf 801737501701455908) (lf 16980484325) (lf 16980484325)) (lf 3539325))) (node (node (node (lf 9597689991) (lf 927848737702264884) (lf 9597689991) (lf 9597689991)) (node (lf 1482805) (lf 9371846803936382615596) (lf 1482805) (lf 1482805)) (node (lf 1777815) (lf 792727002301153292) (lf 1777815) (lf 1777815)) (node (lf 9150688575524852891828) (lf 1098979475960266808) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 88520417992841) (lf 1008885487810969616) (lf 88520417992841) (lf 88520417992841)) (node (lf 16845873323) (lf 9298276022413756923988) (lf 16845873323) (lf 16845873323)) (node (lf 794719) (lf 846764700808478740) (lf 794719) (lf 794719)) (lf 14093884496544902529118)) (node (node (lf 1302683) (lf 954862082686615580) (lf 1302683) (lf 1302683)) (node (lf 117111478853765) (lf 116010289233956) (lf 117111478853765) (lf 117111478853765)) (node (lf 15503777959) (lf 103365905481788) (lf 15503777959) (lf 15503777959)) (lf 3391829)) (node (node (lf 10920940896786378440740) (lf 8855364983772758523934) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 8781650092566125265038) (lf 6051162634893771505672) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372026984762366017742) (lf 9002839860469435924516) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 1116999919636250640))) (node (node (node (lf 2885804043) (lf 1135020368882270286) (lf 2885804043) (lf 2885804043)) (node (lf 64325255864341) (lf 7822320306140008218676) (lf 64325255864341) (lf 64325255864341)) (node (lf 8120967257) (lf 7674692288364302270476) (lf 8120967257) (lf 8120967257)) (node (lf 13872496543863466164280) (lf 15570698344) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 7674638256168252833928) (lf 8855337954478412857360) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 68723570810925) (lf 1004392885984198664) (lf 68723570810925) (lf 68723570810925)) (node (lf 1013431976714764448) (lf 1098975076034707476) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3514795)) (node (node (lf 86441664369572064459407374) (lf 1135023662652096540) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 44535120437257) (lf 14966636582) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803273) (lf 1062950677867495480) (lf 136905372803273) (lf 136905372803273)) (lf 3228003)) (node (node (lf 59927477723173) (lf 9298275992726942973982) (lf 59927477723173) (lf 59927477723173)) (node (lf 16174948559) (lf 10738532360) (lf 16174948559) (lf 16174948559)) (node (lf 132507192107185) (lf 130852890460196) (lf 132507192107185) (lf 132507192107185)) (lf 139651063988252)))) (node (node (node (node (lf 1204359) (lf 1080971123556745246) (lf 1204359) (lf 1204359)) (node (lf 8707709976289488486564) (lf 1008916274136809512) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728659) (lf 738678309214519308) (lf 1728659) (lf 1728659)) (node (lf 68727597867093) (lf 134151559610406) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 774698310208405636) (lf 1144050657881211000) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9002857885867424759956) (lf 9372026952319524274228) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 104576584825608356753915930) (lf 1062937482520002574) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114833147) (lf 8707718990081450033212) (lf 17114833147) (lf 17114833147))) (node (node (lf 253975) (lf 86864103194652) (lf 253975) (lf 253975)) (node (lf 17114325151) (lf 14966423564) (lf 17114325151) (lf 17114325151)) (node (lf 8929278100447367282850) (lf 855774099891798052) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260709)) (node (node (lf 1351717) (lf 1134993975837786142) (lf 1351717) (lf 1351717)) (node (lf 15906513099) (lf 14966734898) (lf 15906513099) (lf 15906513099)) (node (lf 13429788191944845590572) (lf 6272640672762163413028) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3424633))) (node (node (node (lf 11074084997) (lf 136350381572136) (lf 11074084997) (lf 11074084997)) (node (lf 1360147564766511118) (lf 1117024657037197352) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 974937) (lf 6272631652368769122316) (lf 974937) (lf 974937)) (node (lf 139104933028053) (lf 107763548586026) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 927828394321764490) (lf 6641539514444890226704) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1515701) (lf 9371900865823608832078) (lf 1515701) (lf 1515701)) (node (lf 6510321749) (lf 114358739402766) (lf 6510321749) (lf 6510321749)) (node (lf 139105067245805) (lf 130857453863016) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14563942537) (lf 136347495235612) (lf 14563942537) (lf 14563942537)) (node (lf 104465954111648) (lf 122606687879206) (lf 104465954111648) (lf 104465954111648)) (node (lf 16443547813) (lf 96768433061930) (lf 16443547813) (lf 16443547813)) (lf 3227973)) (node (node (lf 15436406946) (lf 9150395795362336374814) (lf 15436406946) (lf 15436406946)) (node (lf 1062970471896088716) (lf 14161576004) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1957999) (lf 882802294994272292) (lf 1957999) (lf 1957999)) (lf 3441023))) (node (node (node (lf 11208417415) (lf 1116999922052169780) (lf 11208417415) (lf 11208417415)) (node (lf 64325255864371) (lf 8855392013067104190508) (lf 64325255864371) (lf 64325255864371)) (node (lf 1827015) (lf 93467883945996) (lf 1827015) (lf 1827015)) (node (lf 8523817079) (lf 1044938479454978108) (lf 8523817079) (lf 8523817079))) (node (node (lf 88520417976457) (lf 1143993478645350416) (lf 88520417976457) (lf 88520417976457)) (node (lf 12819194011) (lf 9298240000213807661152) (lf 12819194011) (lf 12819194011)) (node (lf 1843423) (lf 792723704303091732) (lf 1843423) (lf 1843423)) (lf 115457101795695841518534718)) (node (node (lf 33537050976269) (lf 1135006070465789980) (lf 33537050976269) (lf 33537050976269)) (node (lf 1630279) (lf 1044957720103157796) (lf 1630279) (lf 1630279)) (node (lf 62129454243913) (lf 130853696176238) (lf 62129454243913) (lf 62129454243913)) (lf 3359063)) (node (node (lf 11611234443) (lf 8265096195010743402526) (lf 11611234443) (lf 11611234443)) (node (lf 62127843434569) (lf 8781289765007005958152) (lf 62127843434569) (lf 62127843434569)) (node (lf 1144046262788341966) (lf 8560136017098110894116) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 10939072540))) (node (node (node (lf 13624254603) (lf 1080980471888609364) (lf 13624254603) (lf 13624254603)) (node (lf 64324987297813) (lf 9298059832039456702516) (lf 64324987297813) (lf 64324987297813)) (node (lf 16711885013) (lf 8707718963693170966540) (lf 16711885013) (lf 16711885013)) (node (lf 13872496542763149099064) (lf 15973351534) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12013707411) (lf 9150512881256066826256) (lf 12013707411) (lf 12013707411)) (node (lf 1548469) (lf 1044957718224109576) (lf 1548469) (lf 1548469)) (node (lf 106994141370981130044981282) (lf 9002812830075578630164) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522833)) (node (node (lf 8191210140627843072142) (lf 1135030259721961500) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99135754527527676485877768) (lf 1044957720505810986) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1117020816129425608) (lf 936852087324147772) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3309929)) (node (node (lf 97318390292645) (lf 900814488306286632) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178595473) (lf 90169080578056) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507057856689) (lf 846773498109460518) (lf 132507057856689) (lf 132507057856689)) (lf 774706000279396382)))) (node (node (node (node (lf 1335435) (lf 1135014319085289502) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488437388) (lf 1008919572671741992) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 102762089264516544363790356) (lf 801728703997820940) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329300565) (lf 882802295396925482) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 2080514063) (lf 774698303697944592) (lf 2080514063) (lf 2080514063)) (node (lf 3825623079) (lf 9150512912042392404040) (lf 3825623079) (lf 3825623079)) (node (lf 2056413) (lf 792723703900438542) (lf 2056413) (lf 2056413)) (node (lf 17114816755) (lf 8707800054874742849596) (lf 17114816755) (lf 17114816755))) (node (node (lf 10671546515) (lf 1008893184392282140) (lf 10671546515) (lf 10671546515)) (node (lf 12819341473) (lf 1004393985898496014) (lf 12819341473) (lf 12819341473)) (node (lf 7315693637) (lf 1062939682751217700) (lf 7315693637) (lf 7315693637)) (lf 3457325)) (node (node (lf 88255274414894044026257412) (lf 7600833264370896437278) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15906463885) (lf 1071979319209607224) (lf 15906463885) (lf 15906463885)) (node (lf 16980484331) (lf 8707610890496253411364) (lf 16980484331) (lf 16980484331)) (lf 3187075))) (node (node (node (lf 13221601413) (lf 954870334929666092) (lf 13221601413) (lf 13221601413)) (node (lf 132503030833297) (lf 1144050653250650152) (lf 132503030833297) (lf 132503030833297)) (node (lf 974919) (lf 6936714439023520940044) (lf 974919) (lf 974919)) (node (lf 136905641074869) (lf 129753781469226) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 44531361898509) (lf 9150296708473952649232) (lf 44531361898509) (lf 44531361898509)) (node (lf 12819341491) (lf 9372081009808703979598) (lf 12819341491) (lf 12819341491)) (node (lf 6241820701) (lf 130851414065166) (lf 6241820701) (lf 6241820701)) (node (lf 139104127525053) (lf 134156391448686) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 972878685320429716) (lf 900814488306286620) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1630403) (lf 122607895838776) (lf 1630403) (lf 1630403)) (node (lf 7449927751) (lf 882798996190953514) (lf 7449927751) (lf 7449927751)) (lf 3424585)) (node (node (lf 57727112241189) (lf 7822320294045380313118) (lf 57727112241189) (lf 57727112241189)) (node (lf 100948774286038799349235726) (lf 15571083368) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8523735143) (lf 11812503588) (lf 8523735143) (lf 8523735143)) (lf 107212047613968))) (node (node (node (lf 40134926016521) (lf 954873085252239432) (lf 40134926016521) (lf 40134926016521)) (node (lf 29140480991253) (lf 8855446056262632734764) (lf 29140480991253) (lf 29140480991253)) (node (lf 1630359) (lf 1062946278478807052) (lf 1630359) (lf 1630359)) (node (lf 17114800375) (lf 1062953977476120638) (lf 17114800375) (lf 17114800375))) (node (node (lf 114910844559501) (lf 9371720687753653223440) (lf 114910844559501) (lf 114910844559501)) (node (lf 855787295240175770) (lf 9372081019704308629600) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1843297) (lf 9002749779680795328532) (lf 1843297) (lf 1843297)) (lf 1148555359906676926)) (node (node (lf 10478164998020038606860) (lf 1080973869248479260) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 13490512007) (lf 14161313828) (lf 13490512007) (lf 13490512007)) (node (lf 62129453998121) (lf 846774597218435122) (lf 62129453998121) (lf 62129453998121)) (lf 3375457)) (node (node (lf 1417261) (lf 9371900839435329765406) (lf 1417261) (lf 1417261)) (node (lf 62127843434513) (lf 96767761776648) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856946257) (lf 8707718976887310499876) (lf 62129856946257) (lf 62129856946257)) (lf 109964249595932))) (node (node (node (lf 13624500363) (lf 1144030866671910996) (lf 13624500363) (lf 13624500363)) (node (lf 103915996995749) (lf 9371873829932193398836) (lf 103915996995749) (lf 103915996995749)) (node (lf 1843417) (lf 114358605185036) (lf 1843417) (lf 1843417)) (node (lf 1121531563521933528) (lf 101167015591986) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 46731190509587) (lf 9298113855443775946768) (lf 46731190509587) (lf 46731190509587)) (node (lf 16980091061) (lf 1004380791624548364) (lf 16980091061) (lf 16980091061)) (node (lf 1876163) (lf 101165002326036) (lf 1876163) (lf 1876163)) (lf 3391773)) (node (node (lf 15100813471) (lf 1144046255204073500) (lf 15100813471) (lf 15100813471)) (node (lf 128107132035209) (lf 122607493316658) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 12751994942) (lf 16040960235) (lf 16040960235)) (lf 3285391)) (node (node (lf 95119232770189) (lf 1080958476085461032) (lf 95119232770189) (lf 95119232770189)) (node (lf 16175079633) (lf 828759097586679816) (lf 16175079633) (lf 16175079633)) (node (lf 1085498367919390896) (lf 11812519974) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 810737553727979550)))) (node (node (node (node (lf 872488965) (lf 1144021518340046878) (lf 872488965) (lf 872488965)) (node (lf 4228210703) (lf 1008922871206674472) (lf 4228210703) (lf 4228210703)) (node (lf 134705007206549) (lf 882793497290637324) (lf 134705007206549) (lf 134705007206549)) (node (lf 112434676543674628493180980) (lf 11812552746) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 87420906365067) (lf 954842291477118992) (lf 87420906365067) (lf 87420906365067)) (node (lf 11437512784544570589206) (lf 9371900862525073948744) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 1826971) (lf 6936723447322287325198) (lf 1826971) (lf 1826971)) (node (lf 2056427) (lf 129754989428796) (lf 2056427) (lf 2056427))) (node (node (lf 10805764233) (lf 1144001175226662940) (lf 10805764233) (lf 10805764233)) (node (lf 12685090993) (lf 1004407180038225934) (lf 12685090993) (lf 12685090993)) (node (lf 15906709733) (lf 765703206855852070) (lf 15906709733) (lf 15906709733)) (lf 3506487)) (node (node (lf 810742502000967812) (lf 9150359766565317345310) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15906611397) (lf 1062972120223285308) (lf 15906611397) (lf 15906611397)) (node (lf 132507057823917) (lf 6789167521225479897124) (lf 132507057823917) (lf 132507057823917)) (lf 3416479))) (node (node (node (lf 7231862348606289805445) (lf 1135001675037114412) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12148170899) (lf 9150395803058917769260) (lf 12148170899) (lf 12148170899)) (node (lf 1777875) (lf 8707601870102859120652) (lf 1777875) (lf 1777875)) (node (lf 134705544077493) (lf 1098976177425383474) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1225023080250851336) (lf 810727101253877776) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 12685041835) (lf 9371954912317672259668) (lf 12685041835) (lf 12685041835)) (node (lf 16980386013) (lf 765699907515662356) (lf 16980386013) (lf 16980386013)) (lf 1139548160517701820)) (node (node (lf 1269787) (lf 1116987273641295900) (lf 1269787) (lf 1269787)) (node (lf 97926681115941660810297348) (lf 130856850292846) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 1098971778305130538) (lf 15638257831) (lf 15638257831)) (lf 3490127)) (node (node (lf 31338833158153) (lf 9298059819944828796958) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405666967695) (lf 15973736558) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192058063) (lf 97867541135396) (lf 132507192058063) (lf 132507192058063)) (lf 878288798419763216))) (node (node (node (lf 9731907717) (lf 1144024269602144328) (lf 9731907717) (lf 9731907717)) (node (lf 33538930286613) (lf 9298239971626505338924) (lf 33538930286613) (lf 33538930286613)) (node (lf 6510288981) (lf 97865930522636) (lf 6510288981) (lf 6510288981)) (node (lf 1144050661371822310) (lf 1098992670099800144) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 7674566190327676371080) (lf 8855247882485865283600) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1126003272882405530) (lf 9372081032898448162936) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1585320401457348688) (lf 801737500627714068) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3252619)) (node (node (lf 10551960965571011592206) (lf 1144027563506122780) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8486430125394151096454) (lf 1004403883113906214) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751456828358694338600) (lf 11946688562) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3490145)) (node (node (lf 33538124898317) (lf 9371954882630858309662) (lf 33538124898317) (lf 33538124898317)) (node (lf 62128917192721) (lf 936836692550746120) (lf 62128917192721) (lf 62128917192721)) (node (lf 1657386792662171728) (lf 114360215797796) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 123158389325852))) (node (node (node (lf 24740957921293) (lf 1117015865977405536) (lf 24740957921293) (lf 24740957921293)) (node (lf 103916265447589) (lf 9298113875234985246772) (lf 103916265447589) (lf 103916265447589)) (node (lf 761931) (lf 134149814779916) (lf 761931) (lf 761931)) (node (lf 1121531562716496056) (lf 134152364916786) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10182981059645083369476) (lf 9298167898639304491024) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16980091053) (lf 116010289037324) (lf 16980091053) (lf 16980091053)) (node (lf 1892547) (lf 130851816718356) (lf 1892547) (lf 1892547)) (lf 3522845)) (node (node (lf 15100813457) (lf 774706000279437342) (lf 15100813457) (lf 15100813457)) (node (lf 8560262138234951729288) (lf 122608298623038) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846282987) (lf 13959954512) (lf 16846282987) (lf 16846282987)) (lf 3482023)) (node (node (lf 103915728511141) (lf 900818886352863272) (lf 103915728511141) (lf 103915728511141)) (node (lf 132505178546321) (lf 101164197019656) (lf 132505178546321) (lf 132505178546321)) (node (lf 111830139851395719213236274) (lf 8707691956389057855526) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 927848736225869854))))))
set_option maxRecDepth 524288 in
private def p27104 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc1c33c84cb1d7e1c043d58757104205f40bc89f5117a12cc41189ef0ace27dc1ef84de904711941ed84da90433d1c4fe84cb12423e8c4bf814113da0ad423e867b060e114475f87010f561bd432a86790a7611644108823026e3d0c07a89f5096605541718ec49f4727b415a847d0cf605cc7d143ab880a117c26c841707960cec1d54fa388a211647d0c30b1d853e7e26184269f3b16cc2f0470b8e521c2a7cdcd611ae609946864f99897a0fe42724ec59d8a1aea2b6c0630ad93e5e25586bc9f2b1e4438e4f938cb219542874f9185b23daa7c7c6950d793d46269830f02d612ac36a46999ea21c0234bc6990d2e143a7c6c4090982109a7c5c409084d108e1a184229f130fa41c383a89f0f147c2d64f858812108a3afc7610ebd3e0e26084ac9f03133404b81649eff16bc2f04f7d87ee138a7bdc6270c6a143a7a0c4051e8127b64f68f4713f93de62dd85bd0a1d3dbe2638ec10eae1eac3808ebe9edb11f409b4f4989963d227a8c7ab0ead3d2626e87570f561c043d48f48828b051404f81688e431ca439049ed93da24827a5c4790ace19fa4f9cf4b0e8d27b67b789ed13ea27c626784751eb527b67b6897f13e227cc7a880fb13da18c47b889fa9eef1d5c7b9c7ab0f513d464f88f5113e53dbe7b6897f13e227cc7b98f6f13f53dd62b385fa9ee705f44fa8f718d0a3b043ab87ab0f523daa7b7c9f113e63da431889ed01f63d4625b84050c1a3d427b6c1731e553d9e34a8f57898a168435f4f5581f63d52795c30b060a35da4f8cf670c5e27ec7ab89f509621a1431b89ed1e56183449082e90d521e743cf87030eb21eb459c89f09ecf18bc4fd8f5713ea1a1431b89ed08de132c3068f6705d224827b5c4cb0ca60c1c3644f6789621024354879d0f4a1e7c3b087590dfa137423289ef02e624844bf814102aa03d47934f57899e05f47b34f2b9e563d5c7b4c17d13e93d5e7958f5713e618bc4fd82e30c1a131c25883231e8e27f434286a90f3a1e7c3ac87ad09be13741e5842f08ca1b1c4f781790b5e22f41ef89f70ace17e2795cb431eae27cc31789fb05c6183449084b91e8e27f43428f6713ea1aa43ce879f0e061d643d689f18996137c26e83cb086210bc23286c90d8e27bc18085af1e5625fc0a0815f01220ecc0c289f09ecf11bc25d84e69ecb16cc3654f638ca63d3a7b0c73f0d513d763cf879c9eb31e843a484189eaf3d647ab8f5d13e93d7e3a587610f4a1aa27aec47502fa3d6e25e84e69eaf248425b84050c1a117c7ad8f5708313d6e22f8f4713fa248425b87470f3e1d6426584dc9e7f11f415a8f3e9eb3248425b840505c6183426a84cf12fe27d40a0845f1eb23d023a4c7910e913d664908f5781f60bbc4f64f55896e3d4e2028f5188be106476c8ec09e9f132c3428f2f0d923d363ce8f4b8f3e1eb27a4c16108761b227a3c69b0cae3d16269830d0da93d0e23a8f389e8310643a487910df2055279fc173022604da79ec6a909ba1cfe39f879c9e771834354462d8c4618b428747098ec21c2237bc79f0ded3ce625f84e69e6f116433d4f358cd23cce3af87610f293cc626986570da93cbe34286a89e5b1c043d586f49e57044c7614f2988de19ea793c4c1068610922a3c06d0d6515162a3854508b53c962c085c89e273c4c302801b0a1d3c8e036808e9e43115c1bd4f1f8a3e15aa78ec5210ad53c6e062808e9e3314b43214f178a7e1dd2392c7770e493c5603981d486830ccc1a04f13831a09d430282448e671d543994f11872e0e9425643a1874212b2787c35700390cfe1998413067d3c36290856c8d0300ec210810a8cf319e422286809e17052c0a4801c9e13131435e4f078f561e2a36ec6dd00013bce0268ef29e0b14ac2d647718666146c2098340873f061c01c8285034d0e4e1cf839309591b0e27787710f2e1d9235dc6bb092e1b0a781c5390ad93c0629c856a9dff1cc43c2c7770f091b8607587310dc21bcc07f4efd830e00d4103819e8eeb01340d846e58dca1dd277dc187007a14c40d2457b8af215ec2564ef9830e14bc30281a7000e091277bc6050c851e260c38ef5034613c427987889deb000c0028ef3836213ec0ea4ef18afa0752777c335007a14c41a64789836200340ea43b1876212541d5472f8f121cba3b3c187007a14c40d1470d8ee61e2438646df8dbe1d9c27746b38b020752102c6b3040a16b2776c7ab0e013bae25483a8816310f438287910ea102be057800d01613ba6302827b0c8d3b9e47088f50c322422772c07709593b4630285210c8115ce2b98983137a15544dd45738ae626342a9898a8ae7155c2ac89e08ae315cc2788570830b13447684183830606040c28d8e9dc701b40f8808e9dc316042e545838b06075276fc2df0d3b1a7c34e850e8707051400e437d8706110c1be4edd88f604e276dc47b02753b663ac8ed78f3e1d1a76ac6f70e7f1e7c3ac46e78dce1cfa21ac43b086a1b22769c4d106a60e1c1f183c29da30d4c1e34ecf8d361b5a766c4cf07e212f42714ecb870e0e9a764c2b51319173e5f88bf703762fe22e6c5cf09f61732763c6c905b31c243b087b2827b16142564133827a111c09942d785b212ac16b4ec58b2e169c2874ec3828e05aa760c4c708be12bc26e4ebf821e058275ec06b00de12b275dc50709e600e40d34eb981de09120c9c1810325) (q (ReplayFast.packedGroup 6 0x131c1d54799899241023cbc47120591e4625b8f408dc3093c370478f8ca63fb23c1c4af1ea51dfe0c68f128eef09b4818476b898e208a3b2c4c71f551d860c58ef28ea7145c1a042058af20812270c18b1de9058e2668162867b131c270419786660cf20c0c181032d0ede26483b68833101420c4415880a105220dc4050835137e26384de8d93132c3644167899a059a0afc4cd02bd059626681648d97132c36546c789961b1a367c4cb0d9d0ef626483bc877713241dd43b589920ed21dcc4c9077106560c081948dfb1d8437e472d8f321cb238bc77f0e2d1bb63bf86ec8e2b1dfc38a45ff8f2217fa21ec79108791c4e3c887128e6b1e443c7448f8f56123a393c7270e691bce3bb86f289df1e5c27746dd8f2e1b722ffc7830bfd13be3b284ee8ea31dac277448f8ea6123a21ec7510879136626384d8a08b043c0b0c4cd02c1136e26384da884711b42608422a087044c0b546cd89961b327ccc4cf1f313e960bf8fa48ee3009c3b84f1583163c523bac1890ee9151e0c585469dd314bc7744ef984f63be22c1c18b0b053b3e2698ece834f061c0d341a5830e06921a6c3350699182e206860a81e7103c07941a1830e06820d1c1870345067e0c3819e89d3133c27444e7899e139a272c4cf09c9138e26784e2836306240d841af831206ba0d6c189035910ae204842a884b10242124429881210a21e1c4d1078513ae26784ea86bf0cdc1af41d5831607521e2c4d107890f0626883c0878f13441e343c989a20f2236dc4d30db51b4e26986d28daf134c36b4245831a091275cc18d1d7105be26a816e82d313540b4416b89aa05aa0b6c4d502d91b5626986d48db3134c36c43f188e60fc2798c68f1e613c5e0c48f168f1307bc3c4504182be122c1db503f86a60fb41c0503d870e0eb281dc14500393ec67d88668a0730fd41bd50378a42190481ac4fd0ad540ce29d856ea063099c1378dc0a05f0a94742502d826e04ec0818fb6828b13540a2502b86e6116a814c58907613d6630c8f5887e3133c25e83f109c9407e30c901e9eb3101425c82e91eb1409e3a587a49eb31aa407d8f58a04b3ee433550238aaa3fe204fc09f01460072810c37d06f6148429e856a9efb12f47be501f89720ba47a044dd898e137280ec1411f5d406e22b8380a0330aa480bc6510cd140561848ec6a02712f41f283a6a023050445e500f860a3e9a806c3d90bc127be0c389ee8e6f18c433d46938d261a4428747298f221cda37fc7290dfd1ea63d584cb0f521b2279cc4cf1e71402e799866c9ecb132c7b24f499e9210c42178ec6a0130acc33c5007835634827d1c4711f454016044801c882f101420b500380ae03027bec4cf1ef91c7638287910e3a0a7a38cc77f0e3208c2766c4771d993e7e2378f9ea003061c1464f4181f63d027fdc6570cf51d5607d81548dc70a347fd828e800300043aa86e29f4718f47d146b383161aca213c4090986109a75fc4cd060e3afa7ffc1c517dd3ff620280f508313fee01c81a29ff31944154866c9feb12cc0a084cd1fea3fde3ab87018f561c047d7c4cd1f5d3fd623384dc9fe7115c09a474b8ec21d2a7f8c5711b091bbe39486ee8e731eac39c42f78d2a0bdc31886bc9fdf00ac0474feb8996193c7f54ef183163bc27f6c305053d3fae2d985e10d9a3dcc3bc4fe9891a12040aa4f9f88123e7a7f3c40508c603ec30a84b70831108e20484229e4f1024793477d8efe1df279bc4471e6d3f9632c85610ced3f8e26284ac9f3f18bc7cf4fa38812130c7d14fdf822613540b88169027604dc04f8fde8b9f37cc0e285ce9be306ac6f84fe1898a1afa7efc1011f6d0a7e0d5829e830b0fac0c24fdd8f623f6e3bf87189fb310247d1479f8cd21e763cf879c9d8f132c7634fd79f7219a27eac60d0d793f4e34282e90c223cf27e8c38709593f3e314850e9e6b119c76086151e693f36082801c9f4f131c25886851f4d1d1e25a87469f971bd40ab4fc981f612dc30a8f408f3f1e7c3c64fc78dfa1d843d247478d0a193c20284630c1e1d1a763cec702c13f1623881369d87134c7614fc3892e126416d4fc1880a183c20c4fbd899e3ef27dfc3bf015d3ef623b84e69f77018c76d4fa5899e3e923a3c4190e8e1d2c3cf87610f1a1eb43d286650d8e17543524fb99dae1e327dbc05f00b600727dac23906613cf6263846709623cf27d9cf0705391c6e3d5871a9e0f3c1c38d4fb19ee61e2a7d4c3510e9f1eac3a7843c9ed3196c32e850e93eb12347b5442788e2109a4bfc2511a1524863d8873d8efe1cf2410c92113ea05cc4bf88211ed13b0e34786d493f318f426186bc93eb2484761897f13ea3ea422e8141099a3ec24fac9f91eb627d245ec4cd060e22f24fcc92110430504266882113f2119c7d8c4b309ba1d5c3d587011f5f0c0c75f4fad855e04ca7d5c467096613727adc4cf1eb53ea623b89f49f4f1b247bb84dc9f4b1004274431182260c42761c11313d90c4626a83111d853e8e08484269f4311a47c8c5530cd93e3e26583091ec9136623283d909b13d0e20684ac9d8b3af400e49fd8b9a2cfa4fdc6851ed527de262876985e63e3a391c72309de1ddc3b445918b221a4c35c49ef8a4a06824f6c4d51f4120864908f4713fa132c7d1897f060e050441089fb117b1a147c88ebe904324847d1897f028227b415a8f4713fa) (ReplayFast.packedGroup 6 0x390675e908899d33904724824f049a092c7388ce9227a36da8cccc2b1b12078c6a05125a24a19b28cbc1ab1c05402e0de8d909c7b119c2aa900b09b9358e6b1824b1a1d38467088e3d03ba369a8cac0150215464e75e8117011d46467c2810aa31f463c8c88dbd04ce33428c8c26504c633ba8c7ce7519d609bc6dc4fc988c63f22812c6152049463629581a0a31700cc085415b8a861dd20a8c1510906056a8c4c53b0cbd18e601d801c8b37130c2cd86390d71461e1dc918588fe136a8c1c0390855460632889aea2ff00e401e8424a2fb13fc28285ca8db719742a186daa23f043c3288467060e447c8bdd0ff09b9410623383d920823e428bcc77d0bbd45de1758156a2eb0b5c16d814b03a945ce0c6818b05ad1336383873d0e0a133404c8351087a12141db448989120ed28b8c60522df149c321516d8642139a8b5c49709320b72875c30721d63afa8b4c7091d7d459e2a281b0a2cb1bc42015099871a00721c1c1d50b0215f42fb4117806600dc212409f822e027a0b6c2dd21320b5a04fc09f0233045c0b7816d02320e0a898c035226132a61818ca89e8b1a6c7a2516382823fdc76050ed821e050418390ed02c1458625383a6a2bf3bb480e515d888e115c1bf40a586b602941e1515b8a06191a8acc6531f4d045e0a1811702d5455e30c8782a0bb12bc82e515584aa0a7286cd0d9032d454e1ff80e68f3b19a43ce86aca2a3091416d508788c6421a2d1c5a30d7d453e11e81cd05ad453604b80bca2970524122509d8b561afa84ac60904890fe625e83f89ea316e4648430f861e139c22284471ea10c3e24c8497061e425418786d49f5313247d44473897a42721fec47307fa13aa812c463204a10621fcc3f909d141ee342907aa2931c2438f5147813a441e88381669ebf3d7c20c4fd78ca23f5a8a2c6110c1e29e28a1d143228a38540f28c46a28b07640ed8c50a28736ac61881df1b3545060ec81dd1ca144fe7298c5903be387289ec039227714bc0d351398d9a3ddc26d51378a7a14ec22d5135895e1062899c1d91c3d1ea63d484daa26314ac10581a6a25f27541838aca97872ef43518bc2a25b409c797512b8c2a238a894c6111f631a147d886c8a24f19a4892cf3309b5448e16d858305ad448600281d483fb07f4778511f8906120476347218e421ed27ebc4630c1e12d47eb511d87be137a873c10f21cd1ea63d487569db33b647f3511b898a16841d351198c1e19a288bc4790ace0de2793c1411e4d445675f87090f664452824c60d2091445618386532029444e7668a44a22300d4047510f80e60072886ced7221610623b0c0730ec1439618090e4a21718344fb51098d0a3d62782c57d1e0911d623a8f7ca20f423c1dd51058d2a0bcc7ab510380da0752880cec121ff420c3ab50fd87ce0f1287dc5ef0cf143e619c84aca1ef3ccc76050f580ae02fa7c0c3091f0143ce25784daa1e317041e050ef9dda1d5c3b550ed8d323b02875c2d90d99403e329900ea1d3152c2f050e786063e02872c7571dda41122c2c58500ee07524fac71f1f2a1c243d789f4a1c700d40d350e18c9e19a286fc5270aee143a3a8c7510e66065a851c09921460ee286ec09902bd436e8118820a1b31c9c38845c59cba104c67445c38b8a170c2874ebf82823afa84fc5b10d0a3dcc84f86cb01220c040b750d78282058286ac35f08b53d6e23b8f5a9f733ee433250c58e6a1ca421e866d06de043415190c4a1a7186407d82e919f1434627e8642a19f11dc7be50cd889619ea76ac1551daa1372865c6030c85432608a8064a18f01a404750c580a604ea861c353078143063ad90bf8e6a405e1539016a0a71bdc7ae905282ab05040aa50bd8ebe137a85dc44508b204d285cc459026d42de25483aca16b029400e505da0ba1062859c34d0a520eb2858c5591ff13b2e1f38eca8d871b0c2c750af8d1e42b632b86d2a157110c22b8138a153194c82b4f7f81223dfc1e450a7870e0f22768c28b1da20a4a852c4590275428e245815ea1430cec20b509f9ee61ce434285b10d8e10dc1dd509d87ee13a2789c46b1e25426e19d860d1f093f5e7eb8418a133182475c5097876a2484363509588b205aa849c09702bd422e327908aa1231a6c36a508f8e7a1c1a7fec60d1ff9423634286c6a11716c436350898066023a843cfe70c2a3f5a842c4890d8d420e7768f7313eb27d475f50818d0a41fe32786c6a0fb025c184816505b21b2283dc3050d9141e603986b2a0d30c1c8348f6aa0ef193c36450758b721b32839cfe50d261af2838c38b075141be3278fa6a0db149c2d6506b871212b2834c7b320cf1c240b25065895e183c7608ed90829418e25984dd028241863ab8eed02bd417e796815ea0bb3b5c3ac84dca0b70eec49086ca8f03105c76b875909b51b9e3738780a0b3193c82bc6850d9141560a38168a0a73fa43544fab82823eaa828c09101bd192e1c383c08c8b192c27a8644a09f122c1db504d895e183c26d8ed90831412e2a181b0a093162435d400180021d4280ac5b30d993c9e327868520291bc62368f268dbb1b743785047807a14c40d350419e660cf2818c4890d5540b622a867e9fdb16cc18286cc9f570c0c0b04f538d0a3e3a7a0c35306f13c4e25d84e69deb00b401884249de7012c22d482386923e123d5c45506f1131e01c84288757))) (q (q (ReplayFast.packedGroup 6 0x8d419289fc8303150c0d740c780462e2c26884d504660c6419280af162608ac59d402397162bac0638aef23b2091c26884d3046a173401181810e222e5c5a9860b176607148e28af28c1714fc0d8801309a2134c2e68189093a126c0cd82030ad6161c7bd860b23c11c460638aeb048e4764577802309a2134c11a85cd0e222c648f48b5a8e23091c8ec8aef15d6008c11586e58446163e5b6831d1661060612391d915de008c26884d3046a17340c78ae30302163c37281c104462dba2c7d1d909a2134c11a85cd030214fc0d880490b1e06fc372c22316d5163e1118ae8830306045cb402389a2134c11a85cd03ae07bc0f981f100462e5c5a98181838206fc5d991f315e5008e5ac8181172a008c5814181838206fc0c08049036214fc5838023176106065708af10047008c2ba851903021c44372858e95c72c7458a81c1037e2c848f98ae295d7031c8ec84d109a62bac11a85cd16352d6e589831d163d2c6e58d8b5b16462d9410d8b7096b72d6c114821d16312d6e58b822316b52c6e0f78b1b16ce08a458e81b316292c6e5b28b9703662d4a575c0c723b22c6c5bc8b5d03762e04114821b170e472c5b440c7a3b2134426a8091015e08cc5bc8aeb16ba06e4063460b893a1144120860a95d72c9458d40c795d6031c5994b7f8a7e06ba592c04d03592bbe5c58aef09a213541198b2495df2f0c5778bac8b1b15d42c64aef95de1344269822b046a476a577cbc315de2dfc10f8b6895df2f0c8df91c116ba08945bf4ae795ce07140df8b4e95cf2bbc0e08ae69787479c5e191f523b147de02481b0a3eb46e418e8b37165a07040d981bf23ed46e68dc8b4916f2152c0d981bf23ea2d728fbd1f5165d471602481ac97872f0c1018b8a978747dc24f849d238a2f0a8fbc1ef171547d657a8049036214fc5db51f3809247c629f81b097872f0c5d351eb96922e040db8b5ca3b32e2c8f584d109aa08cc11a831d015e47c48ec8b12a3e3134426985cd09aa02bc46788ab118623242d9809d1645479626884d323c947be26884d3146616e450c51e58b6a47928f6d11f121d47ae26984d523a62eb28ecc4d109aa47628f4c221043e2c8a39bc2b10e6d479e18d8b42a37f2e1c8df8b7ea3cb16cc50e51e388ca45ea8f0c1b10026143a8efc6851e91412e024904aa3bb134426a80c9015d476e2e68bbe95fb470457e51d9812e026c4c251d789a2134c2e651d58a6615728e9c305060626428dfc22716ba46fc1158b1aa3a3134426985e70b992c960578b24a39f031405751cd8b32143a8e0c4d109a616048e051cb89a2134c2c085390ba147260a084b302a5471e18082dca38b09ec16f51c38cfe19ec2b08f7aa1e7117c87951c18a8617428dfc4d109aa01cc02680b2a37346e45bc51bd88fa19fa8ddc25f04c6374a8dccb8103822d228d7c57d03e63c52386c51903261c342c641938046064a8d6c7270dd133ae8d68ceb04d236e28d6c25304a2334a8d2c47702f63e628d0c5b90d9545e623b817d026d402e233846515453cc630282449df3333468e82631ad516fe23784c30c5e3e121acc5bf06b20f021bac4c1070e0f9c2ce8349074d00c61ba852300620d32076c465079a136a038c0ed00e20072761c4650679392e32885590cd5389e238805f020e04d2626c46507b21ea2619cc511b5607a472849f98aaa154c507486f8fc2154c3eb483783560c146fd470185e61c043478fe0905721ec43f882b0eff155415481ab1bf91c062628e27189a141400c85ab03aa16ac34782f30d7a1c0477c82d68e0316ac34782f31c4e313476186bd0b12002c282801909ee197438088370efe0caa41bc08f01aa0ca43bfc77f05ad1c0634782f31eae134c7138c4d06723b0c22584ad0d7a0cd4282801b09ee392c32e865b08b2111436b8f3107520f2c41b8c3322861dfc122832b13f209f406d870107ca172a380c147027e16bc09c80530e0221bc3e388710fc612bc22f807f235d21be233900b10de1f843e290f300fe46b2380c8070fbe1f0c03f80c10e021baa805c46720160cf241dc77d0eb920de7138c4d1d861a3c179801b0dae16bc32d84451e6220ec41e91a5048a27e441b87d51e72118c25b883909b6402e8bc875c8013002400b808e9c4f062c179818d05ad3886294852d0d7538664ab85551249374649685531249368e503855313fd2fc66d181c3036e2fc2626c68f05e631246264da19b4239526d1d00b17d536866db81e518b536767278db103b2386262ece4f18aa07946d84c49898a169c35f4c339866317471081e5189131760ec81db18b930ce6ce8dbb03be30ca635cc6b1b4a313c0f28e2898d731ac0ef81d9188131ae8d08dd4989b0bcc761868f0dae46e47b44c4b989a31ac62581dd186d31ae0f18da0989b31ac6e881db1c4d30fe61f81df03ca368a61fcc4d03b230fa8dcc5770b0245ac35f51b7a2d61af28dac52b0d7546ce06280d7078545d671981d91bc542760db8daa8bcb179478f4e4b847a0bcc3478e4b1caf3f0c35f4e4b8d1e1b5c2bb82f3047a42748ba4dad9b5a395c0f38e4aa36314ac0d1509d85e61a3c84e82f3047a3f0a8d7c4db235b03048d5c6ef0ec546a60b9816aa34f0aa471e51a585e60b5a8d1c3e509c5468663681db1c513ce60be8f38a33f14bc0d0519d982607646074da183d236828cdc035033d) (ReplayFast.packedGroup 6 0x451631d9145150d4866328879ca42f014c099463b848e451430a8abc8c5718ec315850ea4071554333509b8d3a12b2787c3371e1d3b7e28781d11dbd3fae3089202839f073c109466f86123faa1b6c7350e5219bc84d836ca42b16d465b52138526149c5d452118c1e1aa2907c30920b1483627c850b0c85482e07383bf01b9434627890d0a4133a0c1348dc699d733ac6e08e7304ae33ca903c4f70a12190a902c4f709fe15aa2b4c4f709fe15a2901c60f15012d9627f83370a0a0ce45b25069a0d21b02900c0470151454e0319152a3ff13cc27d856aa3fb00e40d2429d93ea0c1c14e51fb8072473a32fc06901511806300864309e2197a027c1ad035e013c2a251f983fa1afa8fac78b23df3dcc72250b9863235da5dfced5177d139e18690b909cd174e2e985551b4509ce077827304893f062318fc0a3d308d419851e789e6140c32151e581320eda5c9c6851725478627985030c814776297820115d92e4e5c99058a3b7110425650758c0a41d28ecc5270a5210aa8e8c46308d22a628e7c52b034d42d605090b4a39708e419751c7839e0b728e0c52f034944a63279128a37f0c0c65551bb9dda439a8d8c5270c8146a618d8d74a34f0c3476751a38f363dcc4fd515b8322375289ec235065116562ca850ea2370c341955117861a0ca287fc6850f5142e62229090a1330d4c1c650758a5e190a772c4d30d363b9416e506989e6456a832c1870515413630a8418a097162430686c09c3b12340b14a4b8aa6155446048d79346292c04c88d69c3301b400e4dd19b66450470d40879c3215646e840818102021c00e423f847e03ca62ccdb51cd6077470e4c0b98b2104c6054ff389e613ec2b740f3822203ca729c4452171393608a805099c73934729841319c52e762218ff296bf018c5ce8b5ea027011c01580649ff71f6c3ee801c8ccf199c217866e9fdb205440b801c9fc7045402e81349f23196c1224f7b88861392386c1e90e19392e1548e4a9ef319448d34f5f88ca3e4279cc10f20d13b568f291ee9c8b194c7f64b9f84ce46ea2ffc45f20c905562598154880f101c2ff46ad85fa2e7a296c52d0d59179629c85e49c2712f48d14bc3822646a25dec02f033d1d4e01287528e8f132c3a3478188be12bc3c0469782261a5a5dcc4771e710c3e0bb830e97670a2489e4ba181f62e821e3c3c7078a0d6c84c4bb189b20f643ae877d0bc51e7e0be8f128d2f05cc4f643b58cba196c34b8f790dad0dc61e6835107690d7e327879f1e5d012e025837106bd2ea6149828b0c0a19025d1c14709aa1a547f1414582e2044c09d81451f6d2e86257845f1da92e7e31886ba972f2e5c424860f10a12e7627f84f70ade2d842b54b978c2a18444394b958c323d7a5c9c7ad1eba1a925c3c3350672404a5c2c46b09763e125c0c23305f60cc25b8c2b50cae46f2594c3f516512dbe19a850909ee11c42128f850212190a5b6c2b508fa3fea5b5c11d08b52da68c78cf50496335a5b3c45302752d962e483c896c716d42dc888a96c30ffc5944b5f866a0cdc5aec47b06fd2d6e8ae8eda96a710ec0b04b5185fe08cc1984b2f87f62cba5a7c18f1896079c61f4b4b859e12b25a2c24b1677384c0ee8e4496731a5435f4b3187ce2cbe19a833922352ca619a83371647018c23d837a96430fbc19c833721e12c7e5f88bf91b6206d46f94b1d866a0cdc88b4b1b88de109258bc2b51ed92c56661825919750e36050838d07852c4e1f58f408d5b10841a6457f8a7215fc28746a78d4e12043564b0b8b16177a584c46720992c1e259917a95fb05048ef4af989be1a640b14af7a1fe137a572c70b0f6a41d2570cb7d169207645b446e596fa2d240f38b848a872ca45d18413173912765c5822b893e127411591c70a85163e00180050165150e115858f0a862b84372831d15ca2c6c5894ae595ca2be40ef8b3895cb008c5898b3723ba2b9441081c503722cf478b8b2e8dcb134426a86e495c3150c26884d506321b9658f80af01962cea2a1c5430456008c57b86e515c12bde2a1822b23a22c1a570cb711742077c0ec81e116162d4c5808bb88a8708ac0118ae10632150c5df822316e9150e26884d30b9a17a44108af70a86086c5b581bb16dd2bde581904b0c15150e5b384d109a6150c57b4ae184562b845b64af7836217440018af295c3088c10d8ba903022d82115c023161208ac8d7857d23a207540068ae1163e2ea411481ad16c12b861158ba7163a008c2be81d5000a46c40368ae1161d08ae5d38bbd15ee2c8458e802303d6079c1154af796422c7401184d109aa01cc78a80b3163613cc00181a305e908ae1158b1515ee1e242a38b17044e2c8a115c22b044a2cc42a38afc96632d4c3c48b6496432c245d64b1d80460c0c26984d5060a268a584c31d16852c1604b809b13950bd617a8b0515f6079c5844b1b89a213548e741fd80da07f258cc4fb03a92c1e5d38b7503c22ef2581cb03160e2d3c0d98b62960f06ec0e08b4496072d7c5c981b716952c0601a91b095e713cc0d14af188be45ea577c52515db00d40d14aeb96ea076c5874ae996022b8e5718b4895cf00340ea4ae383ca2df2570c1e516b127f62928711805e068a17ac2f503d207945cf460b95ce2d2c57681c317250bd65a681eb16a1008e17a8022818f09e416f402389a2134c01180c71716)) (q (ReplayFast.packedGroup 6 0x1bc41fa803f06f6040c787808320e104de09b90c902650a76329829c81ff03fc379834099e333c413182571ced33c667b824b19e14b2e0da8df6a593333412b8d5ea44f30041b48e9484fb09f475c4fe38006003c0858fe2a0c3050483084dea393194438e4667902e1fec40982a70ccd44960bc80630466489a82fc467224919b60a0905f2391199e23384b109b61d6c39a866d0cce18448c052c789664724962c6f70eb2137a961cefb034a14941bf52c188ce418a57cc14115f14afe17883309f5b05e40318faca35746ac05e51ada35a065a95ec46308ce29e292bc12924ad4aee233855309b23ccc332407188fa0ad4023c13b026e011c0168070a57300bc7e7c5250349368e0d58a049867103c204810a8ba7174c6d1855914d51ae673385d91cc1166e261859b1f9e1ae2144c28923f91b7661986dc9fb311c47ec4e838f4e3cba73ace831b7a39e412e8e749d074ae46e9824b1d054ae612482511b8d0cf6233833ca56f1ce47b9847ea56b11c42608f18a56706ac11852b18afa15e416e435b87820f141ad80a8a55f11f433d46438c922c6c3215055850647020fac1f504fe067a669ccd304b6371a619d05518ae0794619505583ce07a462846dd9b6630c40f58c3281fb1b7407e4f4187c63d02680cd011d1a098c6f44ec388121034324448b82ea044c82a447f87760ee421b90848873147c2b743bd87aa428c3ab8ec308fd05960b28163087210ec245848d077a248436746d38d361b4a00fc01f0a224ab61b48196a17b42f47224cf399e633d41358cd29fbf0ad48de4145898618bc3b441439fbe050c0a24f4f885e3d3a955c57d1e29474625984dca30f425c24290c4a1471ce477690a28e831c1c8c3873d085a0eea23fc4df067a11fc3a051938962137a847c3d5209f413c3ab908e904718cc23788229c9711a4725513588be44d287ec45f21f9404e23391d08187030c8094fe388f63f8a862c469218920ae902882a9eff02e47bf43ab895e0eaa674c4092325161e1238ce8899b0f4426643898712161a8f2c62f084540b63028648886b0c2421a4ec7888640b270ec10f1d8d10d67768e1d0869423e04c83d50f320cf4241847f085a058c84791e48e8310c43a04e1d812e3872761c48309bd1d0604c874107711c6604b81ab0e321c1a5a9c3db1d851e661ea84df209e1d5a1dbc3d5013211943b583510eae0edc39c87988d973bb47b986cb0d9a12345a94f818aae2ec221acf731dda0c2421a8f80a553186408b4b958962117c5ca52a78eae137a952d0e70d32137a2b1c5630cfd4a8e5d991fb0d814a862938648a53f1a9413086aaa53b1a14355529b8d061aa2833c30920cd4686207840d0489419e34291a120ce1ecc218875f243d419e8d087b3013a419a763c6531d8d4a662c586aaa52f11bc7c650bda17a1eca94ac01300320cdc05483c2a09f1ce4776809902ca058c21c904ea5270ac4194504d88ce4132948d2550039457623d915d027143e620590f8a51f077c70f528d87be0cf2945c3af07620e1c201528989623cba943c40d0c8d41960c69064a50b017476e52838b561b02940c615202d4136257904ca4ff1cfc35546f38de61cc287ec4af08290dd61c390fc86b31024268838707ce0d641ba4fd189a23f421a5c34b08493d0e7428e8b03c23892765c4d1070e0f9c1ac8ecb0b3a164c7a1527d846a445a853c09d11e10d3e04885af069e429a93dc55d032e49e6396876ca14702648515277812e16d4851d0a308720eea93ac58b0bc546ee3078664a30b0e1c1f190c2876f1c1c776873d0eae46141db509ba3761d5a117c163045e3f6c383437586ea426a7a1c50f0d3a3d0a8c3c7071dda1cf43ab9186a1e30e1c1f390f0a4e70f647fbc14109663fdc26d52718aa62ec2937ced721413ee67dc84189e433c847dd4ec5889a04547624ed99db23b02936c2a706d949ae16c8166a4d300ec1bd526783223722852c4452149499632882a9248d04d608881010269498e2598f78a4c3119c58343b5876a1b5292fc1dd1a6914b601d852ca4bb07a46a6525b87b20cf2806c5532019496601c819ea4af2f9c68e81b51a5908fe080823ea4ab0284769403f88f6041c01f525390761782928c0f90001489e1fa9226a49f053c61542378b4a08dc10b524d814a3c2a925c30902c5492615485550ca23fe43c5871b248f043c181829ea48b14a42938f848e3b043c181871d1f5d490e2338ff7243d49063089016a47f0f3c1a3c351013a0d1a3a0c7410e16057a91ec467243e48ee8af8756a47313ec2d65237a46e1e52914c2ab245127ce82c89f31f8148de3af922a822f0b9c08b523586020b8c19352338f4a1d7c26c511988c64462858c469216148c61fd80e6a45f183c80c423f829208fa859d0b307512bce01a806d03ee2bcc0ea408180b60204071522d87f60ec2373c38707d20eb2200c47708010d1e2da86e6822f162c353403f868e3bd408b917f007d48ae233921e9f8312d47e052298ab2199a810c4230686018c1fa90209ccb033473252278116039a7bdc4bd07ca3dec325522587ca1392911cf0b0959488603480e686931914253849721960d2429383a6a43f12c426e512788ce449a373c5e10dce0eea78cc4251e323e2a90ec77d0f450db62a984690e6a0db421b8fa088031004275521b8c223632901c2ab2405) (ReplayFast.packedGroup 6 0x34dc28b855f1a7e075c9888d35006a2bbc13086a30346067c69c8d2f09e2198c30f8cbf04f234c42fe861b0f0e1ccc14b8d1f032e00848fb8bd48c3f2bbc69c80270c3d157e0eb86e90a5e14c40d18035262114d629a855e867f009c19f45318a620a140138cbe8e5b1c9c68286e183ae1d9a310c4c11fb1157e2af876d0e5a4c82298c285050e32fc69f8621067d007e2988bd50e4e34142c481d70ece34dc010801f1a7214944f78aef03464c4401c8287197e34fc3108770803f14c45ea87271a0a075c3b38d370b120da400f80391766067c69f8285050234d469986a3038a1aec509401f8a622f543938d0503ae1d9c69b8369004234bc2c48cbf0c3e4c44609801f0dc2001c310919f034234fc27a84130f0a299e12d82451a611e1653387318982168a310c2870c411b863b38d37033e4c24310cd3f08261b8230fc7671a6e145c01a91dd033e34fc1238413067e1cc43c286e11a6a1a8c310861f0cc617f469982711a611b8613b827f1a621b846995321804232b2298c5311a5d4c7e01384130ea71b843b845318e4e34140eb802f0b122ef4388852f0a6234fc69b931d2622304c13b828504fe1d4a98ec0d11e3546b6006808e9e3730fc047406980d23c6a393c1dd1a811ba60eb919e80b31c9c37480588087010c8d68058a6234c4460d8c1303c2309298dcd051a2e07846865319882635ea92fd31903ce497a98ccd3b03b235c23a9ccbf1a6234cc20980250dc21d4a98bc65504894c5698a8d0503ca34d298ac1df03b63432989c5030c914c469888d3b03be35c2988c1eb03c634d2987cd8d261b36143318d6aa617226430888a6a6130a1c89d53079a9a078c69752098b6a362a8c1c767085111fe38587b50e0e1cf404c85b108fd3e3e97a82d91f1d168e01e918285ff0bfc2d15085821e194c183920887a30d441e883baa0b716e482d46cb8b721b2c8794fb1895e12c453f437188c6183c3278fb081db03b42dc87570e723dcc8428370a60b12cc03f92f0a0bb183c82e53038cae4242789c17f1e254c0631b9296a5ff12f41f283a8a5fb130c256416b828e044c0b8816aa5f711f41598138a26b13142d59134a5f3026c95b52f782f613aa1bbc37723792e061578b80a5eb025c92552f385ae0b740a48f30a5e346ac26f52ef82fa0abc177911aa2ef01fc8bb52ad80fe03027c8c1111ed90efe1df85cc851314bc14482d722d609ec3028efb0c8532c6297828886e7116c1b9813a995f3d1419582af1f2132b628992ac8bd732bc2f58cb6979f32c46568369179d1b6e36d81aea5db13041a183a6a5cb3a84714821d1c094b4e8d08eb90c1212b291cc11102024b4a895d141225548262668166a38f45044d7512ba25626c2427cb97109d45068a089e70c32274a8a0c6110c2a2752895c60f135143562ab88e89de704547794dc19b82341a773c1e31b353b1627892389b8334bc0ed8c1490e33b9c6e084be909f21c44278619111939ce0888ec49b83183c8954cf39b56450470a453b88de130c29d4b6da04e3f0247cce851baa06cc70248f79d46198c74e477799e61ddc90448f584d636e2479c2551ce9236e46d824f04ca36ea46dcdc104b239ca462c30d0e01018602e80611163007478591c6913f3f7c2908b6c8eab016c031812121a9146625b875483ff07fc5de41938a3207a40c9471f8c9e4aea25fd2e311ea1c7c46d84bf11f20c3438088f70c8a18447528697060622c225fc71f11b64b8c47a84bf05c60bcc47b889f0d0a184425c86a90f361a5c7b9920f116112fe38f88db25c623d446292e525c623d425f889f11e6119c34b8b0711614b960b492e4918b23dc32286111d460ba444f471fa5c623d434b88b1118a227c0a0871f11f23d14975c64d25d30aa438e471f855e0bbc38f92e906554b96479869711624b8c88f88f48e3f231434b88b125c623d418688f924ca4b9438f52e98d2e22c497188f502fa447c4795225897a489294cc4b905d64a62971d2e311b63d1c47c86971162227c0a088bd11ee4b9e26282f6a5cb1c2475f889ea5c71a5c4588f4711f2194c4fa92df11894b86278853f0c9219f296fc2a5248d4b760be89f0a28f195475c4eff86a2451a356c6ad0c623bfc29d407180e205ba96dc10b02712eae5d5804f1c0d4b6696c83150626392296cce87063e39628f7d1ef0ead41be233906ea5af41ac28752d58cae1b4a969c2b31ed91b2e95b87568d2716cc365453b8d7a19e433d853b0d254b4673d8dd504960ad474252cf822a017476d52cd9d3e37540ee8e28a26b1a5417c86bea1931d7c3b24fbd8b3a143a77fc635011b147c33c4085810a023400e475186661d4273cc3a30855187630e8cc71ae6099c6b0461d8c3a33141308cca8c3b097c1368d688a37146c30e4dd386ce065a275c47709d51876209833f1dfe18822ebc413067e3bfc30e43e18bae0ecc1f04dbd84ae096c68d4d4f8b4a0ec2677c1410e39312e6a78c870452348261fc00d000a0192617cc4b185e30fc135825119dd312e6258dbd1ba6096c6dd4dbd84a609b46de4c4b99a2335412a8cd6987f30bc676825919f130be137826904ae39e228acc4b187e07ac0f08c2e832b14540ca4f0f9aea35dc18a8d528adf148c2b746f388f63c3c00e805d06f50d0607a913482d305f47de40a3822a05c40518168807f018c23d84c10686)))) (q (q (q (ReplayFast.packedGroup 6 0x2da61e683d30fae2f843f04b4f96d2463c127825919a514565a7851491eb39d460e88f511b5307673a826111b530661318d54982f0cd4005801b0032004c40185bf1fd9304e3fe83cd0f512f965f287df097212dc4334857866a215c2df885c97cb12c45f24c07a34a1eda5f2c4b3095e21925f0c3ff163921a619a88770b7e2242433c335110616fc4364865866a002c00d801900263fec2df87e48fff1a543ff48638c6e29f2423c47108491ffe26a814721f11f663ec8867118a21a45f088650d2e2ee43ff911f10c51f6642387571dda1f6434b901d0ffd211e3ec8be110ca211c3b2886290c3119c82e48478fb21a5c3ff8141108e4bbc45e8868908f2f8435084bb0a1213dc320886510c2183c23b800b0036211c08582e901f60a9c67a8cf9097a45b225dc4bb16dd29f62388a7c96d3463c5b4824d04ae371a5f0cbe1180e002c284801b09ee2f94431810b056a2ee48bc86491e6d2f965f28f4710d12f966038861095e117c8bd8be49823497c98d4be197c24b9c4334c07866a16fc4338be19e8e21a45f08be58d2e1ffa5f0c6851ed61ecc8b487d88f23118430c879095fb0c2457e4bdfa356136a5edc6951cad2f660c88da88b3f130c7c245958b3e1652142c039050a067a5eacedb08f6406a532c039034529862308553237519de82a867694bf0abc52dc1091f89146e28d83350b7d294e90f842f20ad146e237851a94930a0c8da81a28dc740043714a45854a499a4d0d12303aa140c12249418ca20aa482f48d5a3ea408a420cbb902e912261a883cf0b62122483f483f8366390a271c2d925e90d1e2e68e6e82eb29841a3817514b6138c76043478d2e26845298a65148a25040a0817514b612cc3788103020e03d42608343068e2354420883f14be137c963875700f63bb45ea83e31492043c86e4a5f868e23540ba8a5b108220fc1e583df07aa1bcc52f8a4902963b2a5ead0710de52f4608486f094cb0d1c46a817514b629945a94a7d821210a2532c4e314c31a5c4d044e38eae3bb41a390e711a90d1e4a0817514b60d1c522846509c64744530875b0e6a42c44104347907e25041a3803f14a5138e34b89a102ea296c2598a7d0eae420c7a38a64868f1a5c4d0817522c6296a0bad113097a11dc271817513424b7453083cb07ee0f9452f8553068e29220bac1751eb52f16087809720c529f696e8a5b107e3b0426e8a5308ca00fc5224a6782124c02361c5df0d161a343614a219ac6356223fc5b108fe02640b244e9897a0f94274497f88c6183c90c4787813242120b4c4bd02d11e168bf913a82c305040aa8f2d02c11dc632a92ae827b04f4170476f896a175a13ec60504f91db669381c11a051d4e32c85610cfd0a1e143919e8e67196432a85fb21be17e2393c1ab0e4d1cb63488f088e4f2f6c8e28d248c7335544bf8d608c3f05e47da461b80c63eec9678133022218e22fec3cf1dfd175e23084188b4705e48e5455f82be1d5c2adc43109b50d6626083588a3716fc31784c31c4241ca276d2472292439a1adc141203d087e07d821e84ef46348cf86ba843f12dc8124137a33e168c0cf40eb85760af478840d386b602ba00fc7271a3a007c3708d7a803f007c0f1872703ae13b406980eb1a3a09fc4f78efd184503ae3938d1d026e034c276801f03c603ac6119217050a3bf2075c137004213b428b801f03c6075c292839f01fe30244f78247050e09dc61480eb182d03fe0eb8aee81d7104c07580fe826f034c276801f03c61c9c0eb855b0a3604dc5e28aef17c104de0eb89fd005e352c6b2930903fe360c142827719924c7c6ad40d389da0cec00f81e30e4e075c10f836106d20d9406981370ab7156c13f8efd033e00bc5e2455b863e341a069c0d31a0e303c5e9855b00663c6a069c03917660a142af8c1517ae3524069808f07360054085812b1f09157e1428bb3007207fc5e28bdf0ab6023c1cd801502160cfe2388f84826f087c1b4836109da007c0f18727026e32ec5e88cc51812330401781ff01a2019413b804919860a5c65e41378e4e347410f836909da0cec00f81e3026e1ba419f84130abe3bf460a455f867e152c0ff8bdb0cc6099c2af867914f9157e260842a867f35440ff8be4826f087c1b4836109da007c0f181d7050e04dc6a88be5067e30a209bc21f06d20d8400f81e303ae04dc5ed8d4518320cfe017931c826f104c2768277004e087c1b2836906c2007c0f1833f026e1d4c60b41378cc6104c01a855b263e2f640328137009204547b684710abe348a2adc0d101ae2f7a19fc413004e1d4c6a1421f89da007c0f1872703ae087c6838c15006a3bf49848247050a09fc6a88cc1067e351210fc4ed003e146c0f1821f0a630bbc77e433f8cc60cfa10fc21f062a307210fc2190442087c6088c2702b6301a28dc7271a39016602c8cac89db14c400f433f804e145c19f851b0bae1ccc2c584ed0ede156a2afc1bb144114c60f08d74803f1c9c2c481d71a0a007c1b0872d1a6e14c4699855f262200d4697861f033e0a0465f455f8a6234cc3968d37003e1c9c68281d704fe1ba469f827f033e06840018007007200bc27884f50a4a32fc5ea8d390826299c2af81bd0362347a2afc423140514c63968d370a2e007c1b087271a0a075c151855f0a62067c0d0802f0a4a2d6a2afc5890e4e341400f83610e5a) (ReplayFast.packedGroup 6 0x390a21ec1bb03722fe2205c43d081636a40dd8db0887b36446f681c11be5102e0db883e88030a6c6dc43bb89e64c4a08cc18b000a00640398118876f095c60c41f58356248a0bdc4f5206905962598af8819705ec20040b38216007408a879680fb12dc03e80f902a502ae05581f5081605940a080cb076e1f6408780b3087a447c65c92c081670edc055840b02ba1f64282801909fe004c0bc80b30ba206c41dd823918950eee33084ff09ee2d8c5af856b077502ae1db816501561d943ab8eed203a102a055c30d03ea032c1db86611106469c05581790b960abc903921b109902ae20581f5061a05743ec8019002602ac3e18099237d10f644188bd110d0ff608785ea879b321444143bb904e3aba0fac509019613dc1db866103ea12ec32041f59d9a0cd45c2840b02ca050406583b70016142400d817d077621cc45e88770d360c3427392ef1e8a126441c8849021609147298ccb1f86357417081f51b790eee0b287d9076e102c06584c9080a118c1dd8351079a1944087874f087a1d143828fe71d7e21449778890879b33241db43bb88c6050442e901f108a4bbc45e885e82cb032c3f281650fbe0edc20586610fb2002c284801b003213dc0098c230c823fec30783bb16521f5c1e6809d07fa08e41fd8e5e87fb198443785691d56399465943bb876e032c3f280130032006c0058ffb0c1e142433084f70c82102c0ae87d9015632b43db416581961f9420583b70fb212f43e487e102fa301c8d283f109ce02641dd40cba20a2314065850509fe171c205815d0fb2006400980b316c60ff2065c1790196102c46281650fb102f603f80bc8197141427f88c50b8e1cf40658bb9110d1cf65dc887a81971f642d8840b02ba006400988590156032c737416582ca1f2c5b183bc82cb33040b245eb813a4b021ddc7e70fae16c41dd43f79d6e17ac75443bb86a242043d8873d07760f441e783f70f891cee39d87af0911102e34b840a90cf09e413d842a9073142400d8b970d2a0bcc8a84667882630322f5c41319fd102e41c881f0816231440b440b8fb2102c403866710ce20e440f801300320edc23384b109b61d6c39a92410ff602cc18691a70b5e0abc17785a306521efc04d85ea90cf0f541e687bf16c21ff241cc3b70ca2199c205880708ce1f64882881709621a1418287a918260f545b087be8ccf1f642058807101e0f4c1db88390cce207c2d884670f9a12cc92984da90af0bcc35d4667901e20e423386510f9a12cc26d875b0e6a231440b84670cc20cd433386650c1a183c53e8802907315543f6440b88162ee440b440b8816200c1db86610d4212ea205cbb90816205a3e4c4bd1f4a0fda205c3b70822142433084f70d42190466443b782d20eda1fec09d192105fe0bf83fc82c705040b143b7876e102c3e48f47110d1f261db87c90d2e201c80887de8f930edc34b88070816219c44187df02824b9c4268ebf0e061bdc28c82e5226a20e23e3c01f1a991d0695b92a686ff018c1bf44df85e208d49494165813a16e4184874102c90ede20583b70f8e0cd426f87c90b7e4b8c34b87bf0fb202747a391050f96330436544df8f8e1a5c3df87d920ce3d1c3e543b78fb2102c26b8f4709be2f9443487e70abe222c42b885f021e0eda434c4df0fb216e41de44df89ae1a5c7a387d907aa207c434880f0b622f9426f92f90ead21a642b87fd08ca0f5404d85b907a21ce43ab90f3243e305a432c3d50606413a42bc3f31639210e04e924a8f8f3d1c26b87d917ca22244218b690fce0c1c32988570d0a1ea423287c690af135c5f28af110c9210e4448f47165e215c4488869098a0bdc89a885510860b945d0485782820c1c5838f6f08ca2ca442b4b2f9112135c5f28f470fb2419c60e810f013a4182444c4d717ca3d1c34b87d9103e194c4448685165e203c5f082390ffa11941e687a9060220f2597c5b1211a1ecc3af84d916521ff2444c81f0f9a1f6419a800b0a0a006c27f8817182e16fc2628b2f05ee171c40787fb021616c407d8cfe90b7130458d483d82f20ad419747c796521f5a205c7c71916204c0b887c70fb20cd42058c27111245f4904440b9916204c3e387d910b6102c1fc887e8817006428281d5107a004c27f81b10672102c5d184f7003e33d45e785ac99eb34ec694821b191e03146a64bcf87f62f3a42dc7c706721f6419a885b07f60ea425e887f179f33d46bf485b8f8e322c40980190a0a075441e801309fe06c419c840b174622343ec833509ee22242d6917d0b6a162c1d88e091c6a39a41fa80cd0436036442d8569179d322e3e391a510fe1f64594885b079a11947fb87e28f8f1f6434b8c8b102621fc3f184b30f8e0f5404c810f20c1157e259814107aa02643a090a30abd322e3e386971026004c00c80ab02fa1f6404c850509fe322c44785d11ea1322e181830d191533d61ea83cd0f8e2d8442d4cd388f60cd419b920506f13326307817d1b193216307886c90b3027465b482d9906321410e8c90904f209c2a985591059209e42c8555104d222e2da888a99830f541e987c4997b05c40898fba997302643e54cad813232e2613c3fb0116353a611c4c116dd11ae1f985a525d90fde19a800b0672006425e8f7d1d9a0fdc23590b3074e169404740bf813602fa60ec3cd07a6217c5f0888a8b97141427f91cb0b95)) (q (ReplayFast.packedGroup 6 0xb7a695cdb71a5647cc72481b31bed34be6db8d2b97f606fc7244d239caa44cc6db43c1866e0ce41e080aa99e733cc6918db303c2366a691ccf303ce3742348d121034518a626186910c521af262acdef03b237aa629c33718a602aa59cc2f31671310e1848abe97932f2462181bd18a933c620492fc99b33bf40cf802f01b9314e1f783c296d704ac6198b6a988f02ac04f4b3b967636a22cfc4710b3d0a160cf828519fd0ffe2fa83ff1fe530c6683925d1829167e26190470f0a167a5c6c4c308552de66918db696ef314c5bb81e91dcd2dde61881dd188d03c60788f1095f72e345bb8afa96d333c45b48cd896ef2de41258b76971b2de45a4824b03d22e32693ceed25e9349600a8007011d348e70f81db18b5347e7368d1b83d2316a500c3d51401345600291949a03098c6ed4caf9a0232bc132826719b132be67b826f1b9123261328dda8edb14bc87144eb9b120c8c73642838506467a1dfcf47061a15ac780865d0db108761868d7683270f7c23390231e660cf20b2c1650eda34920b2c1651aca06cc68a4165836e06ec68540bb8176064c17d832b061a05941198235043a233c2758caf1322025c64980af077e3dea10ec0bb1ad6064c17d832b046608d468d88c9043a0c2c4c54d1b82ca08d42d98d8b09d217320b2c19305f602ec1958301046608d40b288c9119e231c2d98653202a1ecc3af8ec1097e296c0898d1a82cb064c17d80bb06560c0411a8d1f146628b41ef8caf1322025c0b289329a3f02ec6b5819305f60cac18082350ca6087468f830b131626244c190151eee2d4a68fc19305f602ec1958d6b043a08d4185898b131216cc1ef8d8b1afe0f8c2e6421d8ca60c0404b90e719261c2c59287b51a5a1b3414b821d1abe0b246a04d1b912a233c87588aa9a1f426c9154c9187be178a503c109026520b650382291059281e69e8d2b0436324231cc14705b9064e7ad8193195e0c5405d8233046a187450388bf1302248c50286390e4b025c08788488c3b098468787250c3a001c7984d0f84c23ae413e84f523fa09aa682c6530d0a217e087907c8c730f741ef89ff07e22812130c6391a0a355c42f825d04c234246588d5c9a0b092c1278249049a35cc6868cb1198d18e66b08d550c72094c12a8cc5196235a2657c30b0325217e6aa8d5704be330a392c61d238209a2387c2d7212a0b72134c2691ac234341318cc684d31c3c685826919891c3e12e825f197509ae7cd870f04d60984685470f9ad2097468d42ed8d2a09462629282844f1e9437e8150834b13d40d2419381760bc419540bba1720abc18c831f046635d434b91d30d361b6c05d8d2d043208946a08c9303de217c68e8caf04a2357a05dc233117e0c6418f823503ae35d46bb8d2d0432089c1128d411b16324c0f981ef03e2362468e8c2b03261c3c39282ed199a04a45f380bb1afe0efc1888fbe99ff05e402f813299eb04549424cc9898211bc7c2407182e6044c038904299830e3449343b58d360ed265cc47b207d32ce1e083c30b5e024493586ce995b08e49184c8b80fe400a642c33b21f91bae3ad87350eb23b5c23290fd06d219922adc6eb0dda3bb43ae855b02bd315e34d82e098a736cc70d81db18ad31468bf819e94a73dcc3af8a529897317c6df81db1c453076125824f1bd10dfe22a844506fd30660ea8585029612b260bc1411f91304e9838c148537340c687829b1a1130366068c131c7e092c6da4c1384ca093c6d34c0d9c8e36a412c8e3a98170c2c603c2ef06552fe625c90528b1b0c846a941978baa1632012c517004a065a5fbc4c507592f9600f8c251a76076c68b4be189823f425e7c4c120792e8e292856a973f13141d4439f88f20dea104c52b04120e7a5cbc4b3258a05425c3c6111d492e1683685ad0a562112266c4cd21b92da66e4824d1b7d2d962b88e9c8147028c81d4b63866e02ac3ec87770b820f225b0c1ab054a380a5afc4670c2248dc80b4af9888e2be479b4b4b8a4614847c24b3188ca49ca597ceed0eae4742594c46708be2b1a590c4550db12c760038064960312cc3b54af98a4219fa578c4711e3129f6130825f0f05294635a906c9477128424983ae85db053c1764921889a10fc09c48f589420eba2aed2790ab923ce204840f089a10fc96d48db8c321844528489f947e183c51d4891806630ca437c6b510dd222e2508409092642ca444c43f23b50f8605c83e090f721ec4448c4703c23142444c1eb03c6385243dcc571c36077c728487382821a147c7486f8a4e3b0a434c4f109e617223bbc013003202a2368c4550da20f023a1c7770e862e7c66a826519f1211642288db1ce9217e00780150151211647988f48e871ddc5cf825d04c2335a397c2d116950f8642283670e5e1d0c1f0485d9816314a42cc097214d21467bb9080909312cc83048458a2e374a32bc657113d20fe0fc8f048e7b0ce439e483996ca02aa413c20b1601208e26088228fb32c8405547cb970e02aa3e2cb3101550f5e1eb92768f87118c7dc429d821e0a723dbc14b1dc908de04582368e9f118c940473da52a02aa2f5c46524b51746363892107a1173e2f0883b21e514fe32c853f2379172e0a091768b8b044c713809e8ad3043c0b044c980720a040cf425784ae096c6f4434b89820d2a25dc5c51ce110f621e85cf1bda10f621e8bf7037a) (ReplayFast.packedGroup 6 0x21ac55d486d957a29e417484b90d2e273c33091450c8a0c0c752830d157e468c79742d985b2441455e8697139e0abc177911b14490b668828697139e050443582d9157521ae8828abd0d2e273c7a38a2485b305e425f8abd0d2e273c16c8abf061a1a6c36a92eb143d0b6697a82d9241d18b62f5896110da21ac55c8915140629e451184c5118a1a541798abf0b66293c55d847d056a44d45268b390ed2312417285970c5a3e4c75085390cfd293e4628697139e310c55f81410c9e40543d787b30e6a1c2408782a702ce3e84048809d15323b4c5544a238bd6258448a8a0314f22ae434b89cf157a288c55d8f47157e3d4c3d78f950ca64b7c50f4a238bd6258448a8a0314f22af41748ab90cc245143228a23149a0bc47514a23822e1e8439a9203143d280e55c8697139e280c26288c505ee2afc55d864f1915280e1578697139e0c0c55e82ef15720cc410e8abf0d0a21cc4fd84bf0f5a08cc7ae8a22922b17ac55c89610d2e273c0a08179097e293c53c8915118a2afc7c7843509021bd465c91351499245653c8179097e2ae434b89cf02822af4174891510e62afc7a38a03157524561788323064229342c5891500fe39b43418c5b0b0e2e245c582c11e21293e0bc84bf0bd62ae44b08697139e050452784c5118a0bdc55f8abb0c9e310c271c4e32029293e0bc84bf0bd62ae44b08697139e2af45278873157d293e2f589610d2e273c0a08f4715763ebc3828f9524ca287a512d011157d288e94c8a4c940719148a28ea293534a6490e8b0a933339544c3c31d1d2524a62d885d0922b12e494c8fc722ed21de1ee8f9c900742d476947db87be4a923ccc4b322391a6624b84a7075115be2b785fa85f708d417d45eb8bd61e644b18697122a1f6c4b28467100612fc87386992519200e3ed8697122a0c0c0bc887712d22314186880312ce25944a38645170d21de3ed89650f32258c2338e450f5e1cd481189288fbb152c1fa8bd48fb71a5c48a83030f32258c3ed87dd1e8e0ad44b485b31c8a1ebc3d887b31f2a3f6c3af870921ce12fc0bc887712ce12c426c895300c60fd47dd8457073e24a430d81ab0106414411848779e8e25a432984c505ee251c96f89288f3344144b384b10d2e2454181887712d20c348d385c112b61e6425f82391cb121de34b8915220a259c4fd87af0f663e5438490e7097e21dc4b29265125121de11c82b514fe20f417782f1056e161c4a342fb85f60ca243ad0ef25e90be62c98fbc83bb387c6db81dd1cd90bb617c82ec90931494297867c846f309c77d8236900307f4691472584be09b487045eb8d2e17ac400872513ae1a5c46289d50d360c344e98b5f13520abc4c386db03560aa47014803855e301a392c5eb021e212443a84bf10ee200c3924877a34e16bc2e083bd10062aaa43ac179090d1c9656083df0e4921267fa8ac89007025c96045a3861a168a400c6971002274c2338803201e2752401c69713a644144e891ef0ec920062598141100245ec45e8b2890034414259865322f6447c8758465158216bc2d88a9b230a2aaa2f5c6971e8e280c40089d7159621245628803047e48ec43a88770bd6464c54f83cb07be0f4c25f8aaf1f5a0e1c92a80a51f99200e7a3869713ae200c54048499e8e1a5c4eb810f10ea21dc15a84b313322a041778a7f097e407404b870320c6212437b84650796172c54f8df314a926667a3869713ae200e80e87051dda3e543ab91d1085e4b7c51248019002280c34b880313aa274434286530966391418287ad189a3d744db9299133242f41ef83d3097e270c0bc8063011608cc905918490072004501814109660c247a48685222a2b0a400ca03056a1a5c2598a2305de29fc25f8deb13aa2004401900f149e119417589b713320fcc6f9c5671e9608d46f7c7330cf137ae259814106123d248478685155a194c8bd90eb08ca16bc8c28a9c9447280c15a86970966288c4ea89a905d2293e342900f060a119485489b70f5a159c7ae8f3b0cf1288e50184b302820c247a486850ca627d45114a039e8e0ad434b84c5220a0bcc89a8b3905ee165c5278a0314aa2a041728e85054a2892527c9a913320b9474282a5130d280e17982f70ed21a542598309140612fc527807f1bd60b945d38d751d262e94636831d18321db46914deb9b8e29ea527cdc7149d280e23e82b502f22d045a18d6b04ee013c30e8d1d1a5a06cc5014a7f856a187a511ca7f25be288a6f0c6f70eb2474257ec4b315f9374e04190049ba345dc24692989b9f47bc9464dc787be42f26dcc07f02a132e603f82e502ad1a4e1848692991716cc8754c798ec61bbc645448786060872242c487090931a60318cb8987b31e46348dcf03d630f2634c1e703d231a263ccc791bc2079474d4db38e7616c41a89186890b121484b4d83820e33fa6b2c6850ca6043c1838f6b0f5a1ebc7ae8f950d4a1aac94f91549ac70d44184809d20b52ade2d985b5156d35861c18d2291b700d47e7489f91b6227a6adcc011baa070c74e4d5998da3a7c0f18e289aaf34ac2054ce199c2391c12d8e3a9a9f1a5469887689a93333c1368db48eab04c43aa4c1d983a39dc6df82651cfd307660e8dc904b23a326a2cb25238a037269ec443088a152269dcf0b05bd34e634a82de9a6b39549478c5a98a70ce46294d33892a126403c4d318932))) (q (q (ReplayFast.packedGroup 6 0xfc26083fb1542072c6b9878d0dee3d740ac86a701ea1624578842509fa15ba0e5c61100f632b40298a2d03220aac91485590f261c540e54abf8c2212e44438885028232e43bd8fc90df21bfc5688abf013138765448ad515ae184425c8887110a050404581791f92240404c8cb90ef61be437f8ad1157f1cd43d386a70b122afc5508d7388d2405a55fcaa9157d2a560be89f1177211dc3cf8d73152a2a4c8d28feb11ca1dec7be8a8e9ae72ee43cf8645013205f407d8c531c3a35cc72b91a51219395e8d2890b120e3f9c81392a89ae702640658d729c3b075c05a807f199630a428ccd2523150bfe0b4869713bd011e023816e81170bfc0b48519147a297404590111c3a05d407d814501313886554859a8a3305a404585191c41391e0bc83309c4344d4713451985fe05a40458e211c8e395c0a285189caf4454728d011159d146628c80989c8f0bc411a8e549c7700fc5504e21856a0bc474282a514590bfe0b4808b05fe388452e4e3585e636ca710ca59147a0c1c1538c4902ea0bcc60bce351d090bfe17f809902d2022c60b8a850a322b5260bc651182e2a241838ebf1c4e1c2c88287b5202a2a0a613cc491d0e0aac51542ff811605a417f4b919722013c2b88df91d0227e453c42ff9c420bc461384c30d2a0bfc71d9115150538ee1848e351d0a0a9c88a8acc9c6b46a47494c279c42057455c8c271c4d2c4e2388b129c4f2a7c5434c278612050462482a7184d388656a8a89054e05047104b1396263e2a710d1c914591c863298e450e424b7a70ec1411c36420c37a8fe89c370c1c70e4519828237cc28c4e15a346073a704c64f18d137ce84186f49bd740440ba4db386123a4a6b9c90b1adb19446344d51886a1bd26a1c61b06f534861838c488e773a14242c3251ae9022e0458bb9226a322a1a8c64f0b621cec1a884848e77193c26585530e760d448624cc78aa61f0a045c08b02d2322e34b899a990b1bc40324c538c32185456f46ab8c32073e25c8f2e8117314c1788697100a26ac4ee880713be12e4342830521521eb43d88f5d0efa3cbc355860d0c2218642c489db01320ad44cc91e913b24a5c5548103190a22cc119808b039e02ca642c423137216cc1ee85e10aae2622634c2a7210d314e178817d1ae9312625c86111ec5311e25c8611060a3d8a621d06f132103861c383e9014a0382613d1c91455029e05580a718a620e2603c4c119d12f660278df68393156402b81c8975700145d546138d0a4a62000c613000112261e785530911020604080e4936f118c30789b6975b06ac4c7477b8b161dec2e54bab871642ca3bcc2f9074d12262d885e10ef21ce47b984888b8b05c42e2427f84fe067a594cb29238d0f1e1e083c6832f14440cb4b87863e16321f0c02107c112fe15784be95f3116457c4b8184f641d2554c471155116f62de85bb0b8202ac28740cd819a3efa030d17300c10dce23d8372949313f4970462f975a2eaa29dc62f0a7509fe13f8a4892ff12d44bf461b866a186a5b1c4531ce51e4617487909653198489545cb8972172a589c60515e12b2e37b9176959309d416b4ac5812e026c4e44ac385a612b2070cdd301c12b062d08abf87e62af4976474187aa16e43a04abd87161bc41a183f302061bca521c6f114852ae656a89db20222b4a557c65b25692ab6852867c8b2318bc2c8459b9e162a722c8c46f1fca130c2c885a10d2a166a12ccd431aa209646834aab8b824b52554c10706951e1616b914b05b916a626083890b521e1254fd01115110e6e2dc839a953b102441184c10d3a4b5a54dc6591f261a748354a998b9a026c90a4a81843638a253cc1ab144d15ee1e180aa898f411c2634345868a10a214ec57b0b5908f611e829c94ab12647cb464b8c960a32527cc85075d236e0e888da949b3e4c8e14a2583d2306a511c1ab1459287e2b38b129407194c87549ed822a016c09d49d7898a3e22325cffd05150f961f2864a93ab4044455496981f625a24e9c54b2379274680888b2939f19ec786867e938712dc30c8f4f221126de89684188163194c2658ebf021e02c24b4c61917f1259e30c8ad292cb0f7487a45a98b5247324b1c0a7188d25866638d6d082635ca4adcd211a9606f45eb439b81364aca1c8c391073612b246dc20f11b6084a4a9c33916c524a67b0921e922b06ac6fb486d809e3482435c0d907611dee7e386a68d5b03ec8ab43d18b6a026c1e844e382820c2427143b98bbe1de43bd87391eba40c41dc464985e244f22add14d012e156a316c54b18d117468af86f489cf0a945ec44cda442039225fc10519fd122e0bc8b8088ff129c25482da85fb0bf426286ac88e70bbc1588fb485b319e432a864881330b6425e886d09ce0fc42398099234a11dc5dc8697097e139423f89d113ae26dc4ea83dd07ca154c265864f0d0a36cc4e1447f88e60fc44f884bd09ce2b1c5608ac913a62a6c34289ed0916111c04886531f32139425f83e512522aaa04cc2d917720b64436847307e227c425e84e7234a11dc25f84e507960f9423f896312ce25944b4895312b62454342864f0132174223fc4bf10d611fc3168ac688ff05040ae84cd20222b0c897847f155913362348651155e043c26649158b5e16c47bd895a90db05f416c486b953e404454e462da0222b2216cc5eb12c218b488282d910da) (ReplayFast.packedGroup 6 0x15bc51582ab144d15be0c882a51b850f760eb83dc88370c541848ddb1d0e099420d448983ae15ba20dc2a51c2a28aa1dcca45131104de0e783510396022c09b81d70d2e0ee42cf80991c12276c882841b15990ee688283b90132382424443b9a20a0ee4244cacd0d2e276c20dc72114510ee626186970d2a0bcc88283b90836122437d91f91a451bee18c8db28913130c20482f309121dbc6364489a20a1a5434b84c31c6a106e5548409100a201c4ec803f0a3226e424489c4877311c420482a720422e4209bc79103960d440e7869707721e5c3c380990836022c0eb84c1184604dc37d83071b9606445158c4914511bee260840903ae1e8c18c8d23174e1bea3d1c1790df231b23c8c1cb06a2073c34b83b90f0e026420d808b03ae130409b87910f460c7c1838e588f471e1c04c8c230f2e05e437c830918e11e5e43e8d2111011e466118aa9098210240bc8313056e0aec15e8b69183a040c90680b30df20e2c58784ac8f0f194c634830713862b4a20dc1cb039e1a5c1dc808b03ae1024260841b026e1e1c6d9876f86321dba3c3c17906560c04787476f80f6075c57191430df71614397441b83960d4434b83b90116075c260813708360a8c18392d8883711c420d83090c5e376c7438c27036628a225ec1110f2d106e0eb82b7062a161a1dcc35103961bec4ee41cf86a2072c04581cf097a05041dc82b50ede0bcc426884b11ba01fc0f6841a8edf073c1dc808b03ae051404c80fb05e61a5467d84c50ed24a8c311853b9d724b421dcc4bd02820d440e5808b0772237403f8e1b210612047e543b9897a073c1a881cb01160bcc1dc853b11f91aae4cc8d748a770c1c1538c16897b073c29d83510116075c3558145013203ec34b88b300fe0bcc25e471788e2026229dc3510a760d443a3808b03960d440e7807f098a075c34b89db0c9e31a404c82f30d2a11c409b898903222d346038c368d631a5c4ee46ab86a21d1a0e7c3510396022c0e78a870ede23fa0e7c3510396073c355815d13a11aae35881ce8a771a5c45941cf8a760d440e5808b0e8e073c04c86ab22121e6c2178716839f194c0e7879b0e2f3dcc83d41cf83ae130409b82b5039e183494b8f29183a040c98b453b86a2072c29d88fd11ba23fc624830906a214ec46e871711fd14ee1a881cb011614ec543876f8d2e0ee44ee453b8116072c29d83510e2e1d1e34b89aa8e2f0d440e586970df7311c4ed441b813212dc20d46b18116072c29dcd510b9514661f48387249a3f42272c30915ca210a25ecc6d0a3233ea1a8c1cb01162ee429d817d13e21ac40be8477097a46941f8922509ca0f2c37d871714de29d41a88a908e2f1a1494c879b0f4a3dcc37e85cb11c2422c46c46fb82fa11dc91283f11efa46943588141151629ac46f8a7308d21e1a358c6b102fa11dc25e84e5079648941f891a505560ee448488f106a223aa358c4771efa469435883b912091ac60be8477097a13941e5922507e23df48d286850772239c6b188ec8a772ee43cf817d08ee12f44f883f1244a13941e5853b0e2e1bec34b86b08e2f14ec23b8f7d0d2e26b229dc17d08ee12f427283cb244a0fc44f88099096e03ec29d87170d2e2ca44f389bf0c9e331a38bc0fb22121aac3a384610f3626f454b8113213d14ee0be847707e23df44f8853b01f612dc88489b708c22a8a37dca9114de122453a46b18d0a4a643d1877d135249d42d889c90aa626d229dc69713c5106e6f98156877305048418e1b0dea120465c42ff81de462a155c4b90b1635920e5c08b03ae0bfc54a8a8903960bcc516827722b507b6411853a8397072c15a847d1512022c56b84b9055607b404c80fb0c320ee448086b115a24aa43d2874b08361dbc19d8aa100c60fd479043b982820d6c4b484310e06424a0f6c2ab15ae12e40e5808b03da0ad444388850d621be456b8ad10b16221401f8aa11552208c44381d70df62ac41e7809d0b6a0ee237dc4c1081213441f48387014a2f3c785829c8df3020c3cb8111022a374a358c2b51512075c53f856f8472472c1eec2b70b0d07b620482ab15ae072c15a847d110e2214544808b03ae240403f85cb0df61c5c41184c115520f74568858b0ef607b41328d6a87bb1d4c6158b43011e1a7475e42ab95ae12e40e582b508fa2a240a0808b02f224042e586f90dfe1d243d382ab013203ec30c92a90f22106c5688aa106763d2c2b383f30f550aae56b808b02f224042e586ff0f4e1bec376807f0972072c15a847d110e2214544882315520aac568877b0c1a108c55083dd22990aae0eb81a70ea60aac6ea8ba718da3a14603826525350aae0eb83230d3a316c5c58c0683972a2456a81cb1ada02620e5c08b15122b540e582ab220a2b442b7890115aa2b44442803f1542154c1798b648adf050405a807f1f92026423884c30ade183421380f50d62108c55046b182a21be423883dd24d915be26181d7168635d46158d8d0d6233a2155c08b02f2240456a81cb03ae05045448fc9013211c4261807f05e62e9c636869519d1072e56a8a890282022c0eb8ad70972184470e8abf1202072c04c864501f63f9c3a687490dfe1e840ac92a90d4e01ec568858903d248b411c90471b69072e5448ad515ae1844442808b03962b4408b87a10e6a35cc71d41cb847211c45448ad515ae184425c88850116)) (q (ReplayFast.packedGroup 6 0x2f63b2875d0efa1d8c37787571ee60f7c05e8550832f1d943ad87350eb23d7423384b30bfe183c0c091190cca1a940cb82950a66144c2ba8773080e1b7a600c46f18011b0e23387650c1a43022a8cf9d0b6615442a686c320fd309e2d28f7494930f642a9905e9343013c0d7840914911c3e4d0870e983f1d9c1494c1b87aa286a604cc7b18c6198c63f48f791ee3a120a8c07f05d60542600c75311ce2a725ebc09b07aa4c120cbc2eb24561d6c39a87591eba119c259860f0d4a065c3324485890a39521ccc4b1073118d601a8634957b0ce455e4ac18f8a2b02371c2ef0dc5098e12e8262979f0bbc04548e78caa239a148c2ef05210a3e177828e85270bbc149428d85de0a32145c2ef051521be177886e91230bbc44841ff85de07fa54dc2ef20c91276177849c84570bbc11545a989f616a2399c44b15351876123861c8ce319c43994abd95522af2560caa91581192e177864a96d700b45b5469f85de3362142c2ef050904f634f813c949319645244ba985de484a5c8c2ef1da12db61778ba887370c141cd4b6598aa36425a6c2f31a9d2c8625c917696333f749594b0b85323812577cf4d0c252b9e259807f07be2f7a572c2b118152b8e17c8b76808f044c02390428bd728642f54acb9d0e18bc0d98dda957f28dc46785d112652ac60d78d56955b36dc68d84ea9547347c6db4a81855e0cba529c79b14a61e92523c5af0789286622f900e930f3c0c856492999ca396c2098e6a91870c0c6f848c1822244da41dc4af0b1649fc76046d3896224a21afc38706bd1b46879883b1615173e1e985b50b9d17762c585dc86bf17041af86d10da51886306860f0c4121a623d915300c64b3c09a8dd286a312e41a847a385523922310c6210131174625c922b15961d622aec3231b190e6693f922a86d7007c6c4434588da0d121afc5c1164243c21a8c7990eb21bdc7ae8dd084df183c7384229999a4c646c642259bd6291a08fc34d06a1012e025811e844703d45b686a6844317440ab421b9b7a35741378d0884332f5c6a581c31a0d04de2048136830b184490c4181896a4842090c4b50c1e118c1af40c59802048410c8e55018a08e42f385f10bde08d47508e991d3a0dac0c08821030a46bc3d18e291baa076c10d41859d42329c05c83b302b5060672a8121018a17bc11a821912d2356a0adc8c1030a230a062ce5504322e9c5d2812103e638a40c0815b1e2e1e8c7508dd51ab60314110823a818b03141198c6d03b620820c0c121174a2e9c10c8e5503e6060471441f38afa07cc55185ad098a1e5a0c0cca70446060410c421b8aba31b210cc1211c0a086472a85e70435086670281211caa086410dc2291d410866090821b235e086210dc121194e0e6410d82251c5226640fe81f301be08ea1cccba7174a04841cc886915011e8e101896883f315f40fc87a290fb34cc7db457b866e0ce42bd47978afa1a5460c47878ace0192311c6230e590236293808c8e1b4c5460d412190fa04844c387891ca9048672a887d030221f44c38dd51d3e3a842ba8aad02421e5c74e85d5156228cc2dc8a190e1a07c43c387610b0a035c1e24ab1846a08e441087870e751e5e5bf887c8e7707a4636470d8e1a31b2090cdd50e7621f2024c04902421e5a110c0bb0442266239dc73b037e07045584987930e3952558ce9d23e630024c3c87d030238a47508d750442261a556c181234d2a8e27884f315ce06c254bc00323592a560eb81d494eb131459c47878a22151c7718ea1006e00ac3c34a6b80da07dc8884a458402444243ec87d1ca9221601791c08ce719c4339902b110928960eb808e93a303cc7db487d9c0a35d4192887d1331173638889fd0a5e19e2201c3c908050f0e2c285cd1e4a41e41e149c38342067c27991208743126485b4395872a0e822a0c843234d0f0e2a083c2936f0c7460849a984c636ec1268cd484c7092c1318cec92d306bc0d684f10006068a4afc1e918c923c60d681af001a2c62476ce971b9a07a463348eb856a0cc208fc12f023e116a473c6251e5122762608b4a8c6b2bbc0cf81a3056218d433c46778cee19fa1f2c3e50886384a442c06508fa3bca355c18b0d39086671482190d5521a62bb85e703e6306434a869b10d216b2440c1ef047521f614c8e849087160440242298452329c8d792e48abb14cc600839d07463a6474a92270bb2144c2ae932090470c64742478798021e1c74a480583e2440a3d5c1d703451e9e2be87a38a561a423c3d227264249e43c347978262459a3c8c4f103611e1e2ea91d48edf14ac10187108447088c75045878b66161a37dc5b30b6a2ac22cfc097013a22722c3c9770b6a257a2b7c1db18d9131e6048c1f082630a2244c4f50a0616b220dd16107620e9c2508e4087bb12dc7e0874d0e921bfc3d08159091a48421dccd71144a34321a8c3b1075212a414e41cb857e161a09bd2450539022e1ee8351026e1a5c4d581cb0116075c1dc8a0508362a1423e82b5174e2e9413b804f11f1106e1548e850df639521eec69705e60ee609b83511c4e26aa155cbbd033e00e409941cfa33e131c0cf4137839e022c09b82ab02f20ad423e81d70772467c5de89ef15590ee615a92d11d0a375413282631d4609f467d42ab826e073c1a881cb01160bcc15a869702f2075c14283b90912106c179830707ba) (ReplayFast.packedGroup 6 0x15c42b98e4e838f3b24151899f0322194c2d983051c8a06ac62491390f5e26f41e98713139218b40e341598ca620440bc85b3060a44e41e583d307b227244de925506a6018c23d8d4281db026407080fb010202840bc845f0d2e12cc3228b2908321d3476b87490dfe1e343ac87a109b60f2c0768f59091a0d04174815905e208cc67c807b066204a40734341a02e278408b899e81db2e8c4f340e1813202040508697135e26b407088c5136619844c040e18d2e46044d7809902f212cc5948ba325763244031912513260bac2c5897f0d4e0a8c1a087a48143020404c845f0d2e3d1c0508239220a29fc23e82b505e21d4c0d782851aae26044c89109131d02867a3808101321a5c05082f302f211f415a8b51065627b43118301035a0aac07080fb01da0b945b0882081db14ec67d40e1936626b44c989810b6639140d588f90f6236647ed81d9045902867a380810132117c34b84b302f20ad407089e5103626cc4f580fb05d218647ac8419091a1d3476b87490dfe1d643d0815909b6136405086a700f60f2c4e0861b2051038615a847d0d2e12cc07089b113c603ec329845f0b660c1472291390f5a0f2c1e983d91dae272c4df841700c60d4c19d839e81c305e422f86970966442434289ad0ca616cc18289a72271020607080810132117c34b84b301da23147a2864d09ba1d5c3ad8eed0e6a407445b88b90c2e22aa076c09922c603b2111cafd121103b604c8081044603841778697116e22ec0768f67117103b634b87bd0f7203b20cbcb07121503861118081055a08e417780e1055e445a076d06f0d0a193c22f84b309ba065c42840e1a20a08e417780990d2e1a1c15784bf02f208fc27c8327060203844f586970c1e117c4c890f72031038622f86970966193c837881701c2007407684cd00a6263c154872681db0f2c1f791390b72272a070c81700b64b3c4df80ed01c2272a343c69713d217ac4f3461785524462111c09922c602041118697116a22dc93188aa8447020430b809922c60bbc34b82af02f2088c4f089e5061a1a6c462832713c608cc4c586db133a0aa40d582eb1bf1088e11f8179097e0abc177809908be1a5c25986870ca2088c34488c51036207c4c89023055215543ca905f14921d7c1e589c10142186c37946898ca220544f5898f102e06ac186869b0552155436d905f1492173c6fe83cb137e272c1df852321321bca111c65102f20abc17786970966183c19892bb04663de4307898310423eb4175858b04451a1e0bc8697223627a230bc61721da026230bc0810132117c34b84b3055e12fc11f86170d0e262c0bc82a903561a2496781ad1c051a262b985711d111a1e22f84bf0c2e194c33087eb097e117c34340e1a16a0382343c6c523a61fb42d9913907a60f644c288031305198622f88d48c2f194c4f08813102216cc182913907a60f644e488031379159e20785188a9f0bac0624081813202042a7845f22c63d1c34b88bb201e441445c454f81020bbc53f43ab9e96159c6f74081813202048b1869707564b9c45c43ab9e8e1a5c50c88ba85fb11f415882fc810302648b18080855b458c04c408185623d1c04c845f0d2e12cc23e80810756153c156881f05fa27aa2a7c2b1075611f440782fd13c50eae40a863118a90ab632982b102f211f44f69239097e16cc182913907960f4c1ec8bd1003a0ab40319255214a1cdc4e542ad85620bf44df4081856205e423e89ed247212fc1778f470cc2091c22f8697096602044f2881d1036206440f801d01421d647ae83ab13460bac2c592991d0a1a9c34386890c2e1b244e08f8117620ab42a787228d93018c06243ab82f208cc4c881ad200d028626c84db13820f4c92a89cc810305e44f684bf08be1a5c25986850ca61fc4405880f003a0c1436487a90f5a1ecc1e58ed71eba1d7c1d58233010213340508063138e03b44dd43ab897e1a5c407880b003a12cc4ce82eb25124a7430685891ba60e2c1d583b101ea307a3f8c6530d0a05e44f684bf08be1a5c25985b3060a391489c8c4d0f5a1ec41e583d31dae3d747ed8bd10c261fc43258233198d192e0c681870c95331e00e80810122028495989848fe31fc44ca9291132d187e157861e974735b44d8474b9962221409943418e960d040994b9197462e425a8c17916a132466b689a4934f0f2c3fb8c4d07a626944d3806306a649546a14c7987be4bc2634d2bb209249c2352c0fb0d492f4627f85050b920f02560c30520ed05c62d9913882272c6472240a3822605c40514a61a3de1362235cbd108d5274e3288a608d970f5404d86ca8e83026c3a045998b1202342cc8c911f26274a55ec3d501362f7a3c0c07b029e0ec419d878088d711ec56083f309820d0c2118abd07520d242358c0698cf03dc928477987e613041a18423157a18943bc4c659dde14b41464c55831a061c1464c4989b20f642ab925292c72e1c242416f82e6044c0b784bf12c5311e25983db18f21daa61bc3051aee0c646a94c29855235aa5a0cd6b1abe0a5c69643739ad634b45a081bb1b0a15c40bd918906e5292e52590d48167000c00780b2984f32c477d803923212f869278ccc8a172f3463181c518f513e60c684f9030e142c320828c8ee7111432d8f188e5b0914798872c8dbf08d46138a128d4b0b946dc457588122f82203cb5f02e9))))) (q (q (q (ReplayFast.packedGroup 6 0x117c04082ad00ae231426e87590dee1d5c7b9869505de00043c1860d008227844f28053091a2b02029c6970966054c03f8251133901060408099096600043c1860d0d2e0ab402b88c50d2a0bbc288804105da12cc34b8081055a144404c845f09ba1d6476b84170666015c35089a30fde13ba020c7830c1a12cc22f84dd0eb23b5c20b84b300fe31e422f84dd0ec61bbc1ef80c1008200843ae877d0eb61cd426286c1204619442c4805324e20162029c6652096178a000c09909661a5c22f8081055a015c46284dd0eb23b5c3ad87350d420abc00081d705da183487e833300a6065c4f040538d2e12cc26e87571ee61d743be875b0e6a144481189910fd2137a000c0f701f203d422f84b309ba1d8c37787571ee61a5c02989e1101220344ce89e50ca201fc3658305138e41dc366868d0d1616bc2db918513760f6c9568bdf00aa1bac049800080a712cc26e875d0efa1d5c7b986970a22014c4d187ef0fe6137a029c3df0d2e12cc26e875d0efa1d8c377807f18f2030404880532156371c5eb89cd070e3b4c7bf855304a914466e389e889df0f7c25984dd0eba1df43ab8f730aa1137e1ef8550855b0ab4882805686df003c58e42ad80ae026415680fb22161e0a156c2ad0d2e020402b88c509664b9c14cc36f1359015e34b80990102015c12380fb0532136c26f84ef0c8a02d4288830d234e16bc2e0855f015e216455a86151951144607d845f096613743c18757086a314a277cb290f05137e04c845f01022f1426d8697102a205c14c809900ae03ec123808108be12cc26e87830eb2183423e82b50dee1d4c33d86790d4a19542b281750b2a143c11a82f111b5136e04c86ad00ad0a6615680990966015c07d80810d5a1e0c34b91411e8e028202bc09908be12cc04084dd0eae3bb402b86970532439c4d842998132117c259808109ba426c04c845f096613743ad873500ae1a5c2f589b3061a3d1c32289af165246047a2886122323a9422284590cba03d41518299027247dc70744d98fb62a3220cc435151d0fae539869314ed0dbe6e389b280af020404c845f0d2e12cc17782af00ae0dbc186869b1e8e0fac88b86d5046a469c32681750b5e170403f84190282157c55a92e91435106655e89ca87d7026422f8081178a0dbc7a380570d2e12cc4f189e71ef2263a1e8c30d05de0abc19440258bbe178428884ef18ce1cac20b802502a50dbe04c845f0102015c05f869709660d3c4f5830506de0abc4f383d1131e1e8c18e8c2887a33a1c154898e873f1694107436f8d2e0abc23e875306de263c0d781ab1bee0c74696436f975a18ba05fc69709660d3c0504057855e0bbc040809908be12cc02b836f061a1a6c7a3911b222e1b6c26e87571dda439c04c845f096608d426e875b0e6a1a5c05f82eb104248bc4cf436f855a015c04c845f0d2e12cc26e875b0e6a0dbc80789e90c1e40644c8436f8132117c157869708fa1d4c1b784df046a0c040d79159122a26421b7c09908be12cc04084dd0eb23d7437b82ef016a1a5c1a9807f05d62c840628c6d091a2a5c01586a90f0e18348044353a01e268a05fce851616266202bc2ad0132117c259869700ae3d1c26e875b0e6a02fc4f0860f032f40644c540bf8132117c25980810d2e015c7a384dd0eba1df43b186ef0eb61cd434d830d07be0e7c23d8197017e0d4c30785ff0ca20cec332854b1e810d4e1a9847b047e0bbc4098061230a0f8c2d790e9070102fe7a3869b061a08fc15782ef08be02ac03080bf10c2183c2ff865101ea0cec1b78664817f02d405783df13922b1405f85cf131a1b6c0d581c51939065e22f8196873f02041ef809908be12cc34b8f4709ba1d743be87630dde1d6c39a87570e720e7c1e889d30ae617842d783871e8e0f7c18686d908aa0f2404890f513190f4622f83ea873f0e7c1e883eb937a408c4c1439f9392274c4da436f8a96457202bc2ad00ad0d3e84d84dc832f12cc26e875b0e6a1a5c1a890db133d015e25986970132117c04084dd0eb61cd402b81971b8e27a4811899080af12cc34b809908be020426e87591dae0abc325875d0efa0bbc0cb83df06a2015c12a8dc7103e268c1a7859907c63b4c74c80910f024bc21a7c0b5015e2a644e6405781021a5c04c845f096613740cb87570e720f4480789cd13220f6c25984dd0ec61bbc3ad872900ae155c87a8c49069e0dba12ac9c11b8e26ea0e4c3eb0755071e15481ab0391065e80789e481db371c4c840a193c6371c4f540818132020405080ed038e09541cf88c508be3b640cb439f8132020405080ed038e231412a834191c2447c47242558d2e22bc76c88b6838f03b40508081013221c47aa809901020284076887108be238c470922b0eb61cd480c88be81db03b40508081013212cc0e380fb17421e0c53e860d04aa0ad49578cf7228e39da0e3cf4708be45ec4724159a2f62432076c0a10d2e026404088af0d5a22e417986951eae02640408697014222bc07d8f4711761eec3df845f096622d488488b905e611f415a865301da1e0c30686bb14aa19ec958808d1f2503b622f8301202a44343d640e18d262a4a050c09922c6020434b80a101c244143228b29047239c2070c0a1013203840768d6d118a1a5c25989e113d20564172899f224a29844de415988be0bcc4f088c513d205640e38233224a) (q (ReplayFast.packedGroup 6 0x24744898467083108de8e98434833b148c219894f12f21c840ce823712e9148e4a8897d12f6184423392651e0e4062276ca2b0906281221bcec9132226047e9898e886b24cc49789311246119c89444338d0a3dac32987af1f2a491a1f5c08b086a022c67783eb085e10dc21980b115ad0d6e1ad896c89bf12cc011815889070ba40454481945a26244959011145510ee8f6893287d70ba454f435b922e25bc2af89711f2a1ebc907434f8eca1d6c39a87571dda12cc2338159069e10ec7d5434f88ce19a4308835a82b30d3c0ac435b88ce2c1c27688e4833b119c0ce82ed923e403c48e419d8ca2119c0bd875b0e6a19a4276930a82f7119c26e922b0906120470d897c829b067404c41258d2e0c3417883eb05da0c34848865b05e23d1c0a68235065a049415792b4829b0abc0a68f4705e205ec51a8a09125e0ba4242417b85e20c347a3814d0d361b6c36b90910cba196c3c28ee103a20bb40d2817b0c9a0d6c19288050546148c92b80f885db0abc18682f105da0fae11984de85db3d1c3228099061a4244326814d05e20a8c1768235065a04941f58025125e148e45284ed12350bb6186869b0db605347a382ec89df28a4012892e87d725b456990d315090bb613982ec81ef006407b41a588e206921adc4710d36134c260857506b61dcc0a48129184e2c7a0d2c3eb034903de0068005002a03da1adcaa906b62c7c8e081a486b72aa4238840902523bcc642417b9e8e15c4236817a85db28a417689da84e7026401284af114a25cc3ed891a829b1a5c0a6419d833a15320a6c2af04e60264231814d033a28144c4892b06b628aa0cec02512462d7c498414d861a1a6c17890910cb61e143268455088a1b6c13984ef013245cc1518523046a254c1da832d025a031429d9145043e152c2ac8bf1033a07dc9618bc9137225540a6871c843f118c335878b0e36157c10f92471355157e93289168a7702640128f35122613b444c4523861a1a6c17890910cb61e140e886db1e8e191404c84630a7645142918e0f1d6215462aa8a788a470c34848864d0d361b5c2d786db1e8e152c1df85230bca19ac3c9877d1c1e29e42f08e71079620141d8453b8c9a02640128f350a76252a2a6ca051ada24aa29dc4af1c7913be119830d05e2137e0bc832c84e71a5c139443593560ba44ee4273855e0bc418691731e8e09cc11a8953076a0cb427a8125256909ce178847102f610d4157848b04e627644f18b5f1359122e4c7898116be2622139c5551b0a0c94733417b9e8e0c340bd80e1077e09cc7e18b4a886b0c341578f47090e0494557909088330c1489444178ca249041818fb287d73bec65891c1084a001c7988fc2834b11c477d833f08523f0c08381a51d710f5e3bb883886db0bc4194434588de061c77d8b1b0852126431991c1000e002c7988ede85f7091442242ad8ba62824545855714d909460f78288832f008c0cb82af004a042454d84710d2e02f431f8251061a254c1da4251804a11c408482af004602f43068a67032e2a6c0a0869704a20ab411582fb08ce48ac3ab875b1dda1cd4822901923a50bee23582fa84a30abc0128109028212cc11c8250855b299c1778109153611c40a080bd0c1a0d14233922b0eb61cd445e82ac868b050445e890b146e298c62382eb16fa0db217dc141021e22f44858aa7012e11948314023804a04241578197046a299c1779117068a008c54d814105f60c049218141096622f4822890b1dda1d5c3b5836d88d62a9a17dc2af05f6065a060c10908e20a4c060828e868b0abc0128109028212cc128c1791f5a296c540810d0602477c86b8eed0eae48ac90f8465154d065e1578025021211c40a98a67032e0db401280bd0c1a48f411d82511042232c1a28a2e86db0c341578109153608fc23882ef081212fc0bc8a07150227b406c80c90af6007426087b6868b0bac3bd4197804a0abc53382ef02120d14180819702f2281c19880d101f10d1601282af14ce0bbc19581790606065a156d019157e208205ec293017a0a3a0a9c153055a48f412ac233004a299c2598255061a1a6c36d82ed83560c0c70342ad82a60abc177833102f248f415640e18ae20efc27880e0855b009453384b304a2095651787db11950946186869b0db6230a0a9c02514ce0504259848b15fa054a0cbc1410966477c0a9d24315b61f6c48540f997c235d207bd173116103861df8f1d0689030613c8f8c817b09e48c140959a120934685409387b20db202cc2ef0c3d015623286d280a70aa4743402580ae4414000c001118a015a000c09908be12cc04084dd0eb23b5c3ab8001055a1a5c01280531fce10644d6405393c210d456d40258132117c259808109ba1d8c37787591dae1d5c39c8eed0002015c35083df0d2a0bcc0298fe7004a015404b83d7229a2b9c1f5807b148209442d584c5070e183452740558102026422f84b309ba015c350800100a600940a08d270ead009622f84b309ba1d6476b8fe707be1d743be86f70eae3dcc34b87f90fea26cc05e864f0b663e7404a80930d8e40342a6848d0d1a1a2c012405380ae026404082ad00020bcc34a845f096613743ac86f70eae014c07080fb0d4a1e0c306843504a2298a029c081055a12cc34b85108003020404c845f096613743ab8eed21ce0002020d17b14c5000625986970132) (ReplayFast.packedGroup 6 0xf7c0d59201158a459465040e1861a1a6c36d82a901c1056604c860f0f8603d45c88139240232d2070c125232d01860a7830d0d361b6c07c80e100ae05ec1548125053e0c3434d86db105608fc6f68a790aaa390c1df8571033601846d481b517fd053e186869b0db602ec07c812502b23d14222865b0f0a07c40f788f91596053c15482a5060626ba0a7ce031b92318c0da814f17fe048c67b4159861a1a6c36d829f01f2038402b864502b205ee46189da82b3015c154821e82a703e4092830d0d360a7c36d8193004a11c4070825111f23d14565865d02b2030478e815304aa22da0a9c1250eca0dc43ab81530e3615420acc30302b103862388409061a45cc14f869b09a604940bd80c1021218fc070843d081606641448b8103a23f0c16d8b6f1e163da477941939166177c47e417b853e0c340928471034a09cc20540f981f205f405d40f9817605cc0c9812502f611f407c82350ea606bc48a40f9838e0bb407c8917123a24642588dc681f334144ba809701f10bb60e388a709ea10ca0bdc17b06e6246a0bdc35b08ce0bb4181817a838f071c4be423d9bc63a240df8c02832702ec0be80bb02e63d1c14f823d114e25d44bc819312dd0a7e092927c847b1a6c1868f47024a1b6c11e89170bbe25b211ec4b1047a133c48d423d8bbe0a7a118c3270655067646689d5119d044e182830313bd03e618285b3022502ee17880f9017610ea07cc0f913e20672116c0970b5506761788231045a03e40ce812511fe47a45678f4715ae16cc35883050e323afa0cec12523d2009434b8f4714ce0e6c25980a109b20a94130823d03390e6e45c890d120a1c84471423185e2157c07c822d1e8e1a5c09291e90462277c4ec88b31c8a16cc182839a8463050445e890114462b44181809721ce1c1c3768fdb046216bc37d918512ca2a821cdc1ab0f623f6c3be839b046227140488ed31372155c43b455f81f208b40128a671e8e04948f486970972157c808857b115e05648174599854a35aa2cac2370fb60a94547457b8c3a0a622afc61d136623943ed8a8e845b08b417888a7024a47a44ba855f12fa39143d9870921ce1a5c48e455f9e8e03e221dc12506610a8623e874b0cf219ec95c90a4845b03e409282f10d2e3d1c8f4822d0602071c34284331a0a245c150891888671a1444988a11146194c4fd84b10b6631343d8889b1fb64acc0488ed30b3d08b67a38697038e1a141168d05122e246418282a189620f7c7b286530f521ebc218845f1f2a1e3c04c82a514ce244a116c89309ea228c08781ab0ca627ec2d987af0f623e547ed82a1229e08b20e3c8a912e2247c0e3897687e330fc90043eb809e177a193c2e3179d0a7e452897912da25cc0e3c4b10fb5056645c82e9115d03e634b812505e20fc407c8169046a0c9c1808159038e26444c6898f20de26220e3c1c7081211c407c823503562ccc4364159824a0c9c180829f0c3a10ec2408159146e404451a41598966119c26f815920de283214fc125064e0a7c30e8373086640441f5890888672b5456f802315250dce4bd88a51a0a25e214fc30102f605042f0417b886605ec3ab871b0ca2043c154829e81f30bc409283730d2e0fc407c81c708e2178c4f4891b116e278472287b10f663f6c3af839b0f32272491289da89b70aa40d588371bfa15544f240f9824a0bc407c837381760cc207cc3f1038e049417883310bc603e44bd88a512e625e418485b31ea6025c58c40f988e210245a18d6b009e16646968373040206e422b845901f22f9c0848b6a87e30494178911a86e31dfc45a425184a203040d24273913a0efa0e3c69704e6071c48d805702d2276a0e3c27301321a5c0928595046a02ec2bd84db06e227ac45d860f038e0fc44e044db8132118c2f580570abe136a2f5c91911aa247a2bdc099061a1a6c0b486db0af612d430784cf00ae27642aa82a9035637f481b8e00899f246444989170aaa0f7c4a042738d2e133c13945e3824a30a2267c099024a0bc40b48235222e11dc61484cf00ae050456a88bd15a5133e4bd89791ee225b223bc43b00ae1202139c697024a0bc42f183310176121c13984cf07e211dc2b89225015e17ac04b8c8d19122c440dd804f190517ae48188e911de292c91f45e3824a0bc41988c290175178632892e88bbf0aa40d583031bf50dc623182a911aa0c141b889e28ba71a6c78582dc8b6f06b42cc45ab994a328c0d98c988b3334b468e81b31ad503de178830d0d3603da139c27308662b3456988fd10e62b52221c44308ae04ea2cac125257d15ee4ee80251239136e4f589df09b6247a0e3ce4b0f261c540e3457388ce156480b4551a4ca24221cfc18703160e7a10fc099228a087c2a88df48abf23544ec443b925e10ec495421f8ca2087a092d1350249156686487948a772fec9658db68a470c2448944f591260c1c454412582d20492276c4f5048910de0d781ad09fa003c12243eb812e401c5928c86824b1a5c092419d846e27aa092c12505460abc15a819d08660fac276443386b624aa0cec2a305e2049415782b5033a10cc8e98437182e10d457e911f146910d650682e9147110ce15182f1024a0abc15a819d00ae11c411b843303560c14317831b186d10ce4f589b303560ba47028419a38a031211bc1410e3a40742178b2e833b08dc0ce891b123e))) (q (q (ReplayFast.packedGroup 6 0x3e20b8c3df1276250c32983bd067a24f423283d9062205d40a28099095e05c21efc3bd077e27c21dec3bf01360ef41fc893a877b24fc34b891108ce0cf449e924910410cf604d8179077a24fc15a809b220a05d411c91cb06620bbc49a8f470616250c48889fb0ca61ebc7ca833c877b0ef449d910502ea0f7c837894287bf0efc04d83df061a472a1efc3bd127644140ba8b5f055e24d21dfc17901350ef6065809a873f27d419ed2df10410c4625890fe81370cf44a18897077a24ec04d893707b6194c23283050622026425787a9091a21d41cf4311877e24f419e8943060a194c44b83bd1276026c49b83db08ca0c4449f87d50fa60f943d4868507bd0f961df893d077a24ec188893f0faa1f4c25883df8b2205d21dfc33d1286225c1de893b013624dc2328dce867b0c447a3893e81370c4449f8479112e026c3ab8eed21ce0e7a04dc311127e0ef449d809b112e3b0419e809907be0d0c50f893c8623225c188891121ce1c147ca926510410c460b983bf12860f94188891087cb0efc2438942877f0ef449d8f2b223e24421dec17d09d2026a19ed0f323262d4c19e809902ea24dc8f2893e81370ef44a183bf061e0efc49c8897013602bc0be8c92877f24e444b893b0d2e219448843bd9272225c2dc816912760ef41cfc69712210e6e3cf809886bf0f9c1af4373a59a0dcc6f281e11b490dce0ec81e71c6d0dc6041838b17ed0db65ac8bb703862bd20fdc1fb22050d6e1648ae0869f2f3462081c318f50d1626186be85e32bac5ac42ed85da079c0f28c2485db303c0f58d1685b3077c66d84131c2d098e5de819f231a27bc01a8262853f341c0f38d4c85330ab459e427383d639b2131c87b01ba1d844ad425f85ca064468641f1a31a07c211ac23512a10956762851f0ad908d6760873f046909463078619129908d63429289107618644a5423385ce248a117c40909820224911422383c6387a10fc6dd1e4633ca0f8c53118250746011823a8393130492241c7a62a467438641a59bc63a740f28c7a833b162c938419981a20aac0cc819b22de36320cdcd1d1b1207a461541998ae235ac1558d851a3a0994156415182a222d20c9c7f70ff600720bdcd57238a34ba011c2f100450496260833e8047008c11981251c8d05de675826304be09246684159914a009447e41538fce0094443414f804a22620a6c53f035d008e89a8022822725dc4b5911f12e503e67018bf5037e366207bd145150a259c55d40ed854a0aa44d740e1929e015c54340cd85b219fa060cbc1175e104c59540bf897203ec30c85d681770c0c4d540a192a245ec4894061912622a488f88a4809f0a4c077828c8047013c05d8023014224c446680bf145605dc4c7814100c228e43298a030b5e13941f28a1a817f12cc34b8061131e28e457b911f07960f6c36f8a34814302ec0be8697004602fc02780a100c212e411a8125090206741788649004a0e7c1808a6701821fb44c891590e8211944c281c913050306808908f106a10d450e8097018a07241f88ca6817f02ec0b9804f004602840308481033a474c05f8c43131902fe808810f012e4b0451b40a1809e02ec44a80a112661a140b9865310be243a050c0610047013c01188cd126228c405d80a1147202fc0be8a2a817f12cc34b83df15ee263a050cf47009e008c05d8a3502fa013c01188cd126228c4515869707be119c7fb898e804702ec0be80bb014205cc02784b900462624455898b01da3d1c01184b9009e04944c4898b131a009424586510212030430692bb0de2260a011c4b9009e05740a080230902474c8ef88cf0fb628ca011c04f02ba3d1c011869b01ee0c341788141024a02fc7a291a7088a116422a864d0cba196c2d780cd012e0c0c655822f2402073409c81090f0903360ae84b900ae289c514814d0606025c0ac8cab0a9627e490080cd070102fe186812506d9008e46588c716be008c45f40a1809e02ec44a892d125605cc25887db121d0186178829e809f0bc405d817d017605cc02740538cb211e42b1404f80a6013c05d847d00c20c747a3847d022606ac31740619712054a029c04f01f23d1c2598025017611f4092806101c2014c11a831d04a202841818aca80a703e40128a6708fa02ec092817b01f200945338f47096602fc02980a1086210bc18090d70e0a3bb47ca87570f324b7c54640e1817603e40278061004a299c7a3847d024a053c11a80e1173626848cb414f81f20094533847d017604940a7817b91ce1d4c0d78ab1068a048c0838fcf0879053e07c802514ce3d1c0928e4901c312cc152829920221652030c02514ce018445c88e3054a08da030c02514ce3d1c092806105d2038418e8251083223e2070cf4700c20ba472a4061915e2bf4472404f809e05cc05d4053824a0ca2027c06101f202ec092817b063a013c55c811300a5013e05d817b063a08d403080f9024a0094259847104a22b2c02780e1060614444f0404f804a11c43b2875b0e6a119c0128409024a0aa47fc814f1736152c02784da82f7018407c812502f61e8c55c417b81f20094204847102a706ac5c58bd8829f119c26f834e81c3242c11188b680c3054c07c830d0d360a7c8b986db029e01847a291a7088a116432d80e102f6276c0d583030c5d05ee07b8125004a095406081090c7e278440981390b86) (ReplayFast.packedGroup 6 0xad454882a3129e194434b8cef1361020601181790556282c0408a9108fa27b42db408181021a5c4d8408194160aa44a79265046e1c6c543878b02fe42c4537401b801600340594019804601046e48e8503b23892009c31d038d002e05581530986002c0be800b02a62ee43ef88c50fce447c07d400b8156054c26188c501f60cd40d384671f460cfc306800b23a206c43ad90bf10a9002e055815309860cd419f860d1f46069c2598697118a05d407d80810016006c00c8013103e203c0c9864f054e1c7c89387fd0796334a0d8c1a724c203ea0d3c0ab02a63e8c0a988c51772008c020884d033b0b94045417d8ffe1f320bac7c502a7020461180aa814f008c02080a70646066a07dc08102a603ec43f4153804602ac00580191e26023c0d840fb804602043f180fb111a02ac28285090036006434b8813032e4044122888f061a2dbc24c815281f7020407d8bb910fd03ee04087e30d2e12cc4628813111e2bdc50183cb0b5e0f02055c0fb0046141427b81750b5a1f2c05540fb8f9202ae07d87df01f6008c020817d034e02ac2c587e081570674011850509ee05d40d385ad00460104284808109ee05d432080ab0672141419b801903d23ad48d9884f05de07540c0419d8046141427b8175034e16b40be80fb0082002c00c808f09620204055833507620f8c3f187e1033a1f5a0f4c0230082142404084f702ea1904282801918fa3ad442782ef1d3e077c0ea8e36834f05f407d850909ee14340d385bd234d069e04c8a190fcd05f607d81750fc903ee011804102ea015c44182eb010221fc1e680990a1213dc320800b003605f4177810b109a069c7f380fb0e92335c1ee87a103d21a9a0bec023008205d402b888305d6020443f83cd0a1213dc3208ea282eb05f44628175220a2f441f480aa82fb008c00c850505e61a540ea830b0c71054e0ea8c56814f008c55680408103020410a80ab0a0a13fc1f483c11e8e1722040c475015608543ec8081047229fc41e8153057a0aec2ba4081866e02ac10a87d9014e0fbc19c8081100e0c24882817d11061f7c0878685028232ca040c0ab042a02d400584f708fa008c11c910514fe0ad441e82ef057a0aec0d385750102033469587d0844f079c6db422586462f9210ec0250115085610a80ab15561a5c0ba42158d2e3d1c1eb421390f6084c02041b181560cd419c92fe8303395470f81e11cd905f6329888682eb02ac1eb83e70e7905ce10a8515008105c69648d1c82d71a1430a845f095e1eb43d78ed71eba1cd482687250d51026e32787451dae1d247b9878d0f42026c151911881371a1482c9235030101060b4804102d6297434b82268083010415a81730136010401281451e8e05c4180817502824114776875723a211941a1822482eb026c0208025028a05d47a3869702e20c040b989a30ca63e9c2328343132905c604d8041004a05140ba817d0d2e05c44c982e91e8e268c0b99047060a294c74388c9251105c60b9817d208e026c0208025028a05d47a3817105d20c0c2b48d011d0d05f604d804114ce00920b9c0411e8e05a404d81b1004a0c9c52e821d02fa05a404d8025147a01040b982b50c3905ce329809b02d200940b98179133623448828352843b05a404d81b1004a2974187817304390c3e0d8809b004a05a452e822715ca0102113c169013608764cd90110ca60c1c75f81750e1644143da901514ad06c60208a67008216fc0ba809b036205c415a8599104106c60bc804110c601042df817d0d2e05d4260885b199218340d841718d2e05c20d8c09b03620ba40b841b181ea026c5fc875923260f2c0d884d1070e106c1d4858900f6089c35341b197f21d648c981b1115a0f544cb41b189722fe43ac84dd08621c0c0a0815502be1bfc74188d682fb05d40b4809b090628f20b8c993202229020b5cf470083026c0d8804102d608740ba817d090628fc0b88a4082fb08740d8830f0f3e05d40be8645113e3632187c04102d6087404d81b102ea28f4174830d06063a4c1818a3d14b20a9c96c421d918a026c0b580410d42210452c81b1147a2974153864f02821c74410416b808206c404d821d073e0c3c0b58a58861f087404d81b100820e7c1878d6d0736322a187ca3d061e264a1cfc17509061a5c4c9421d80821a844208c8a808306c404d8697004a010410e8993080e130c34a82f31faa15ca10ec09b1fea010604d8697036228fc4cf804102ea0ba41818697133e050445e8a63004a41142b4821d1dda03d40bc875711a62c045214041813606c451f8697008210bc4cf88c5073e298a020c697133e0504259804123a2439438041b1813605a40d88a590d2e00944cf8fa3032e05d20d8c169013606c40ba8fa3004a231452e83bd220a295a1dec0250d2e44544cd435389c6295a0d8c3bd01320d4c115809b0d2e11c420482af02d20f444cd83bf061a06c21e8c10908e20abc05e860d1042119c2ac9018877f1a5c1df4353813605a434b83d106a60efe4cd901114b90d4e233819706a50ef604d81690822009434b899b02e2297404d830d02d2009434b899b055e3d14222844b09a606c61f5882082e3043c793416b861e267a04dc09b12220c0c0b8409b82e20c040b5809a82e30ef47a38171126e0efc1de82b50136018c0998fbb08f227b40298f37104206c45d9833d8356)) (q (ReplayFast.packedGroup 6 0x8240e6826f055206547c3857d1c3d0aa660e8caf05820b0c15f889116ea3c420cac26f07460e740e682090166008c76282ef02ea1ae40ca857d055216b20cace251b4a38bc71881951c650aa61d18397074a0b141638889248a026417480c107ee12b47e884d30b8d09be10480b300460104177816916f215f416282c7057e3e1c2d68c1d0cf214a415484c1013203841378a85004a2532154cb8b1b6e39245c48e5d1cce12b40ca838f1cc107361048023008202cc0e68b7907460e94154812505d3224401182ef231634940bc832f01d6475c8dc8bbe8553008c02081cd16f239e415e42098166008c24482ef208e082415482bd89760262114cc7f0cce31ca102ce3919ba104c71740b380461224177832301664a841029047041208a404c42058046122417780b32542081460e829b9d7232ba102c20505d1065628e802903820d9486c8194840b008c24482ef01664a841918d8d072e0e9417780b300461224950831506460af40468f37040a0a6c0a4918b162d0a6e14c808d05360a7215ec2bd04a10ba617780b300461224950831506460aec2be8f870cf2157498682bd1299094617781690132094407042bd85de05a41718025011645149818a848167008c24482ef098202cc15e91d9055216b4823857d05750af605984c10046010410482bd08e2491409b85ad0afa0bc215ec20901660b1415dc323004605dc02042a588123b14244852722de1074152829c8553130442d916f085502ce17783a300461224059916f024902ce1d184c108120c8c0118ec509120bbc0468b1b040a2d0c0058033098200442cd8e411d7a02ca152c451139d0a6e44490cc85331104228867a84ef0c0412ec02304920102009c3150046004c020425b84b607642b7425b9baa077c6204225844a375462081eb1bc90896112873b1d3d08960f3822484933c3c11bcd1d03b23502117c023041e0102112c1e518f908566ee81e518e9083e17683b883d3096c6b441e3807212640a48c510215072e011804103c6072c70f41db8c76259a0d8c31f195d06ae0118041044a2dda0d3ce11168a36da0c9c3211861062618f8c1c82ff00b4934417d81ea2da20bbcd411a3a076c61540a9a26a010200cc1771351005e1078cf30081004600882f300220064008858d002e20940c381891aad005e00880230082061c0c4818d015205f40c8801706420a6a0bec0a902d220c441487cf0d2e1fac57e8b5f10664c0c41740a9815200440b4802300820c4c0be817f10520c3418587cf10662bf43f5417f830e139a0bec18709ce20c2054c01100330c7c1918189031a2d0200bc187031206340c882a51b8610046c94011a2e600440c58187031a02a418c8017003209741248dbe8153008c020818b030e348a00bc0230082062c0c3818d1baa39ec691824b104500468b98011061a214a008c6c5002205d401180410a0e062c0c381890a02348c18c85c9104a00642d98de703663832008c0230082062c0c380110472348a008c0230082005c00887c122e60c2c3fb80a9012e05f40d5882482fb062c0c381891936327c0ec8c9482eb05d40b48a8282eb1a5c4d6817511be006c0bc8a8d129640442438a8e82eb05d454688c50d2e2a3c4d6911f151605148808a7a82eb1a5c4d68175151e40444a541758d2e26b47a38d0f1515054e24b91608147002c0c5910e8037008c17980a3003603e40a6d18d033e00d410940f98046348c020404d835a35144b4804d19e602ae1ce80e48077018c5de82ad0ae2367200dc69501460bcc00d916b25e61da200dc02300820bcc01d80a3015605e418c82ab0036053407c833d1049053606881c681f3002c01182ab0d2a0bcc09980f9004a18a40838eb91a7503e649181f501f1006e008805b003604ca055c00b02f206240d691c5086e003416b8319016604ca051c03b220a05e405580a300c6016c02f80d90016008c34a88f10b0a062c4628f0b0786054c012814519e215c414c40a380461a54055803b11e244141798179029a028c35988c502a60d140124153929625440fa85b31c19028e005817900460104179803b0156053434a818b11e2270c2c28005002a01b403a82f5014633c40128d15122604cc18181f50632381a0a6c0230b0a3bc400a80750d2a05340998d1508e22d9c678414d8d2a0c6439682da8157008c01d89c3220a0104179817911d602ac0a686dd255603720a6c02311e2270c03688c50d2e075427984fb0ad62c7c07dc9231412283493089808157002c0bc802300820bcc475818b13861614882806300b615c41568c5d00da07f434a81d50dca13141179068807746940bc803b056a008c1798da3029a09dc50280f9234a05e401d847d056a0bcc19880ab0c463ae44f6805f01a20364005802305e6212c0a28d151e1634e4778858517ed02ae00591a502f200ec15a82f306620cac180847d13da4414541884b1e7e2c5c0998cff1ca626ac086845702222be403180d9003a3f7c7818a69071a42bc4a48a710df605042fe403ba34a00ec8828a82807746943a391a5150a00ec534884b007e4af45429249140900ee00584c5234a0d8442588c51292022c34a80ab14e20fa41c380a50076374c04485668077275c07d803b17c102ae1e780aa81f7002c34a84c50a320fa444540ab950a154c54486970cde26aa040c0811416) (ReplayFast.packedGroup 6 0x9e02f804d018a009c06180d70076017c02681790046016423d837d17aa0e0418c8449089e2e741ab800b006e0044785816d00da160c1ca40598076019c02c802301560102061c03b00ce017c026802700b205e401180410186008c020876724b22e745ae80aa81870db41a7825b044a07945f78b571b4a06f40f98d988077017c026802700b205e4011804113de15c48ff803b04b608947c383f50036037c0c891af1b4900ee02c91ff004e008c4f7804d008200ec402837280cf009c011804100ce030c8cd8de28187063c0f391751d5a15f440240678046010463d81eb03ca3ab48c68de280bf0134013805902f2008c02080d100c6017c15782b5177a019c2b881a4813f027c47640b38016174a02fc02701a201340bc80230082017c10787670089017e02c8063016615c4013817900461dbc02f8ec523ee059202fc0270ede016403180b30ae203640bc804d0656017c02d80d10046131444581ad16061e5c00940b380160164013804d00c6017c06c80b3011a11f40688023018609542b684c50a0207b48598bab0942126c4608fb681870164013804d00c60364059847d02f2032406880230cf219fc22c8e530a5a030c2df8a5f09823bac15240c38cf211f433f8e5304fa1144225808d00be018c06184950952161469c811e8187002c33c806308fa19fc729852d011a2e7c1d485ad019a141c2be923910f902ce01185cd01a20894020409f842a079c0f58c3a806303640688045075a1304018404d82f2009c18f802305de0aac0268089867a2dfc043c23d010e07040e18bfe810f3ffc6e4404d804e0c7c02c804d05e602ca026c02701a2008c0bc831f05de0aac053404988fa4294099813b255e0444340404581a221aa013c02705e6002c01180e5055e021c8c680270626016400882b502f212248b7804501120e8c04f81250092002c041808902f21a6c7a2820902923edc08590ba8093008c02080e1039a0122022c04500b2039415a8027010e0abc011848922de01048c68b790afa16b42948125039a0c4c1628bc301c201260c88ddb04a237a2022c00b010e039415782b500460164244916f231a05e401381690626011400880410d361b5c36a8577088a3da429481c906fe02640248191018601346f140c3804601040c8800103b636d2043c0230082021c551817900b2039415782b5004e008c022869f177a0684278877517f637dc0de8e66810f021c0318059004e14c4011817901ca0abc15a8045008201240c88db6810f05e407282af004e01642988023056a011410c4049855a399a022c01113de15c4031803f1fc647c429d402781ca0ad402c8179008a15c4031802700760fd407340278046009c07282af008a27bc02086dd00da016415a91ff03a9011601380e5055e008c4e1800b004e03941578011056a01640118041010e01b402286e50186018c7db840f009203741568191015642746ca40dd9c9e36c40f38e62818705e410c40ab855a0b940264087804e039415a82af00b205e4011804118ba019c58f876101b9019e03182ad04be013604389730aae2562022c00b004e0394157801102f201b4026805b00be3edc785840f066e0b54121804523d603c2022c3a3026204a415a82af00b2008c020804523ee12442788ec5084a191c00d80990322150c5aa826d164d01360118b1f0ec202aa013c0230082009c0bc804c808b002c157801100b601242078dd2804f008c02080e5055e053402c82b52286005c013803b9e3e15c41aa83a3073a2c8a013c0e5055e008c0a6804116ca060c00b9143056a01646ce8b1f036e427403181290076030c6cd82e50746333c19c8c971b5e094c0138527008a019c1998da71e6218140748647082203f20bdc023220503960bc80e5066101368e2804c81cb008c142817a80b3016407240f9833e163c34f40e581ca07c4131823901f1039611c817907f60a840728b2504720a840f8853a85430c3c0f8826300220a8411c817900b606b41618335064e0c4c0bd4335804601042f287c68587002c0418fb7081e022402d8f0b07f608e420591eb066e17ec16180f0864f08e403183fb054217e419384390bed0c9e005823907f60c3c03185f90022020c7db8111081e0a840bc84f1206614f419781311716116a187c1f104c60c3a0f8c263047205e4011804103e20532131c23902f2008c020833504c60cd41508326868b148c4a8421d80460104175821c867335246d543278472008c19c81fd00da151c19381d4867308e40118da10081094604c8b2904a20c1c6294337801604a44e84335854208e40bc8023066a0cdc778807307f6038a19bc02313862a8c020433583f601b40fe8547064f0ffc1c1430f804601040bc82391b810a8611c8179056a11cc150847d0ea62ac2184c457088e40e20cec24703390c160f381eb18690bd600b8023136e010203bc00b08a611342568b6300ee05ca04ac2f5076e025217accc3198a092c65d42f18a4e40b2174c78312550aa65cd8b5904962e3a137c47d0cf903de177816901ed08d6919861281c302640e6802300820bbc0b482e301c208d44a441cd85c60732104c44b08a23c420e6c025179d065600580b30046122402082ef00220654437852722de2944950846f0aee15e42be84c10b522de41d18643171615e401180eb107a39020cac0b30046)))) (q (q (q (ReplayFast.packedGroup 6 0x15c0bc84ef144e27e47f8405f8016009c5dc882900ae008c02082fd003606743478b710cae261a01dc0271052015c513817908f6018c65e8fbb0266110c4c480f50076285c92a83ed1a8500ee0a08303021a12dc04e85b5220e058c216870324de0c22009c00b004e01140188bb91052015c513892b00b605e401180410796017c23d8063197a3eec9678bd5026600ec221837b1312114c088817f0ece131430d83030216374c92a8371099a0bbc17e8a170f2e17942da80131bb238ac0ec8e9080bf0f2c01380571772289c50783cf142e0e1c052805f118a28b202fc00b098a009c5dc882900460104362819d003612fc11f8dd321650116005805700b60004013803117721f3c02f801b05fa13bc328892d097e0bcc04c84af08be05e4634892508f6018c7d692cf088604d407a801d24aa011449390f30b9e1d642a58ed721422d6a02fc03105e6008c0bc824705560984135827d04d1016e01881791f46006c02d802300820b946ba82f30061016e01888c50106009c0188bb91256015c4968fa30036130c2388933028a24bc1538e450f5e024c023c03f124900c60058057004e05e402d803100e63c4c2388083008e00fc03c8925125a24c4499892b121e11941ec805e80f305e4018805b0462002c013805700b601cc0418d8302f211c44f68031008e01e402b80270106008c020803f010228cc50a8b311321020604080892022262a044c4b904690206808898280f3002c5188a39131e05047858a031c3616c43418575143501ce018805b00e605a402b8001004e008c02080a3144e28ac4148613043a1e6c0b78f7323a642a2039c05b00ae009c0bc8023008224cc8d28697121e0c1c0394031a34a0c0402d8057004e05e4011804100e600c40518001144e28ac57790a88063002c0118179004e015c02d840908e227b40418d831e1600c40e484c101023b5414e40318016360c041817908e227b403c8023008200c418a86f91545020e00881091535020600584c1155205e423889ed00ae008c37c8f0b010204dc8eb8b3e8103015c01886e7062a0d1a039c92d126224ac4998e450b6612c434286530f6231343be89250bba018c3ee405b80ae3d1c186805b02f2008c020832b1e8a0bbc22c90a50cb63eec0cc405b82f20c34197405780ae168c005805707f608e4157801100b611c418683b50b3a22742fd405ba20a009c039805b126101ce0658027056a13bc04c82af220a020202dc0990196009c15a84ef08c60abc8828645054608e402b81790046248c34b830d06be3f5c487832d01f2095c087841680af02240659105004e008c02080730132028c02b82a3055e0ad4277821d0466048202bc17900ae0c048e540578016008c0bc805b055602240139105019601cc05186850996027c04c84b5080a0fec11c808309de29fc8e583ab05c60adc34b809b00ae283c502898908c202fc3298141021e1d147768f73091e3ea40b186cf070a285c0488a46813724ac491817d1729020e04c9059043a24ac0b5892280b7002c0139105019601cc051809f0112026425a83fb047205e425f8a8110d211cc18084ef0c42404c5c9809b13e6162420a80f5067604cc1d8805b010608fc00e40a39266015c516409fa20a05e400882af08e613e2039c073031a061c00882af02120a2a039c00b08e20fec11c8179004601cc37c8083055e073c04f80231ac2010204fc00b02f201cc37c83130b8a009c11c91d31cb101ce00584c1155211c420483fb220a08e40bc8023008232b4071805b013e01cc1578129039e3e34589860106924344785851901e61d540518ae906260b82039c179195a016c1fd823901c62aa4011804100f237040058073097a028a04fc00b08e208e40bc8023008211cc53f82b50ea6472c47382ab05722b8a044c0cb220a009c5158831147224c402b84b30d2e00fc4c791e31425020602b854c80f311c40bc8023055612fc08480bd0c7e068a03bc3010491019e233818480bf0c1c32983108063391c005817900be019c01880d701a204cc22180f50202007497b80788063002c033805f02f201dc07a8101003a00c422191a500f308e40138023008201e4000854f145501e604c802700460104498892d125601143688b090b6613bc7a38932808b0f2c1e98cc08063002c03b8239004e008c0208063025603640648143234a0e2c0228031074201e47778c65013e30f41648081125a24941ec892a8103008c02080011312289c51585db05d60c0c747407782f204cc7d680771dde011203bc179045d019e005805f02f2008c50384710212297c06880bd02223c2c31f801d0e220a2c0b982d5098201da02fc00b02f2008c155805f01a204cc0338103003a3c2c03682f502d9019e0bc80d10266469407a80230556009c04c810b05fe044409d847d0c8a13bc422808110c2281202fc17900460104155820e804f008c02f8027056a05e423e8133214a019c044404d815601340198059018707ac6e28d9703722fb2055c1e701562ff40d98bf2815706fc0da8dfe809b002c061804d0372371418281e10156367a026c00b1b2e07ac0f0804d0156363a061c00b17da07ac0f0804d17d202ae0c58e1880cf21245324059809a079c5e581bf18c101365e38c2d037230d201dc43f089a04ea013c1790046009c157805f011204cc13c89691681) (ReplayFast.packedGroup 6 0xb8c3698f3d08ca26bc4d282b500a6022206ec2ef05e626c410e891281af0bbc0b489ab01ae009448940d789a60bbc00088af00460bcc4d8816913560b8c23884c1042e3d1c34d891303da26bc2e880a7091a16241cc4091827a06fa03ec52b0f5603a2033c51306ca14cc93d405580fa01544bb806701321a5c880891880cf015403386971231019e03e805512ee194c26b830702260004451814512ea1a147d3908f1e7211944ae80911da6255a02ac07d0046009434b805505ca0bac0ba80671f46278a033c02300aa0b940ba82eb00fa00947d18add14ce037202ac05500ce05d403e802509ae3e8c0cb80d715ba037688f8ad880ab019c0ba807d0d2e00944f2810900a9019e03e869700ce040c4f28055804a008c0008471116a01fc02a89e305e61a5406e40558d0a0152081c06700fa0094011810302a22b7400089070b961bdc3ac86f116a62a920a8c1410966008c84190110dea32e40008904820701f4033802509863e7c0818b0708ba402c1a18424820701f40128f9f15b61b0c213406780fa009407a8067020615a40aa83070dee1d640a2876515b5040e033807d0d2e0094011800108e222d4179869500fe03765d381ed18d9019e03e80f5048e004434b8025004603744f289e302a23f4c30689e108de0ad408192af11ce0a641228659183a078c03340dd80fa008c00080dc82a301f434b802313ca278c94487a50dfa00040a840df83ae037a047c1d7011d02fe0eb80be843f075c14141e383ae078a0a6c1d7029908660eb919a842f075c628404183ae087a005c00b008102f60eb80bc8047008c020421583ae1c3a108c1d71fdd08360eb89c28013075c004420b83ae2a5a104c1d70f2d081e0eb8aec8407075c4b4420183ae23c20fbc1d7091107ce0eb925883e3075c31a41ef83ae42220f6c1d7180d076e0eb829c83ab075c77841cf83ae1a420e4c1d71c81070e0eb876c8383075c88841bf83ae30620d2c1d71a49068e0eb8f868343075c5c2419f83ae13220cec1d7255506660eb828680d3075c034418f83ae1c420c2c1d7208d060e0eb89ee82ff075c2c2417d83ae41b20bcc1d7239d05be0eb91fa82db075c4fe416b83ae431a0b1c1d7177905860eb918c82bf075c1c1414983ae2eca0a1c1d70dc504de0eb8f14826b075c2a3413183ae1382095c1d70b0504a60eb8eba8243082c020411f8406010208bc207008104360fb80408203080402040fd83de010207cc1d7034103ce0eb819e81e3075c11d40e98b4a0102073c21700810396108804081c7083402040e183ae16b203ec16900f9037e84488911a2a130475e407d92d601f434b89d880fb01f456780230082407438186f70002172c47d409f84f609e404f40b185de1da413a832880fb25ac4628ad1098a037c17b8acd10f2000434b8fa311f6276404c8463080a02c425b81410c9e13148418e1b14061e2c37a87450a6e1a34345807d0ed2183420a86650a260d8c3a840df804601040ba896b05ca231404540dd821e0504172816102aa0c1c37a86f7120e3bb43ac90dd02be2c0455980911da62a9206bca670132035c012845f095e45ec4bb40d98046010421480c881af25ac7288ad0811f2a5c047803100da0b72066c195014d01562608f8b0de2183402a89ba81972dcc5bd81d9168d02fe0688fee814b03340658023014a14bc8cf8aed0e2218f43188ee9017e0bcc02080c501ae077c6a08e251c460c7414a8e2c81af30ac6318c5f063a0a5463840cd85e6008c052919f0c7a18c4774852f0e22031406581a3000a2bb4778802300822f6c18e8c2b03d63622065ca7500460294179852f0346001457680411de234d2052c0a500461d9c42b852b034600e45c68005104e0bcc02080991de2027a052c0230ece215c29581a300722e3441382f300821a5404c80cb014a0c748db40cb80461e9c42b40c98132028e0518ce2817f008c1798283017e463435d40bf804609fc011828305e6001435d8ef104e2008c1418b4c814b258426381df1a6e32fc2098d3e813f44fc04f8ce2814724a40f5885c813f0b6442e409b8046270c0a640938046469c2dd81d4810b160400e400b80160212044c00b0ef1020e0058c008103002c355407980162932039c00b1c4101c6005873280cf002c54e406380160be202fc00b1f25016e005807080af002c1da4047801619c2022c00b0c5500fe00583588077002c2bf403180163c2a013c00b0d390076005850e8037002c00e401385d6022a000c057004e000401d892d118a24cc722803b004e000400982af00360ad4497803100ae24b4328801105461ebc39a874f1ebe011c04c403b8002004c157801b004601041728962800300c400982b5055e015c0138023008200ec0008a3505d6258a000c02700ae004c1578031000228c45af8174800300c402b802700260abc15a803b0002004415180450ca2410401f8a12808b015c018802700260abc15a803b000200441518023008201143289041007e27fa022c611022e43243d2403b8546008c020892d1262248c49782e70b1612c40334031a34a00c400982af00220ad41518057004e008c020892b144e28145148a2b0b160b9c3288611097225fc3ce809908d200fc507403180260abc013802300822ee400d892b118a0672009c0311772009c02d804512560264009803b00be)) (q (ReplayFast.packedGroup 6 0x17400584a1092605841d7405d801604841f984a1092603041d782ef00ba034c0e38b7303be2c3202ec52b00ba2dcc2be81ce8183002c07f8121073a031c177800b01822bcc0b840c1806a0bbc251844b092610fc8ee86c10cee2e94157840917762e645da8bc10182198c3518ac6818f0bbc005812107e60fd4063810d073a03c40b8410d84f20a0400581490942124c1d7852b0285031e005812107ea12842498a6b01460eba02ecaff03be2dea005c4a10926002c1d7811f1711002e0c38409081e113401a800b00ba031c76e905501820262063c10d022e12942518409081e031c8c5412189421124249843f074e0ea41bd837902da04820a5c1b103fa052a0d8c03f10de22440d841c7804603143b78c6a813f0bbc04f80e283772c3410441b396ae2d6425641a991ee30240f28dc91bd2198c6f1414f9b4200fc077c2bf1839013e07c804f01de21140094119861604620a6c291185e004a0a5cba516e607645ab412d84ee0caa084c109108d03ee29390cb1e2103e61498743002503ce1658f1081db375c63781e51d1d030e5828859117102ee6b38d290176030c0d9816d1a2d034e052883e817702ec6b340c39ace34a40dc8be2817734a40dd8d80816b344c6be81e71add028e29580390f5502860bf872e8127078463e404b8afa07b2009d0cf0176024c34b8023029e02d401f80c305ae10dc06c80ed0c120b74254814b002630442f885e701a606a46964013812600fc06182d701da182416e814b093e053c34b86071e8a181412184fd0046036421b91a122d602d400883250d7a4abc07d837300260cf42f885e7014602840978ef524020f1c02540ed81e6008c01f809301860b5c34b80110f0a3ae4076869b0d2a009c19280f9256a088207cc47d0ea503ce011803f0126030c16b80d90b3a0dca076c03f0126030c16b8245004603640a780b5034a071a06cc0f301f2001c27640c38126008c01f831d0186058410c931081870c74180809304b902ee01f80930136008a051c33f0141026e0a68d228127026c06c80c3056a1a5c011814f016a00fc04980a3100a3b8c2a08503000e00cc1228fc317b62bc411040a38046030c049820d064a036401f820e812703640618023007e024c0c2821f043207cc05140938136008c06c8697007e039c6d6806d012602ec011814f016a28941a28aa90049026e01180d9018600fc18d83191caa026c14f40d981860ad434b801101da036407d80578b3a015a076c0c3004605842be831b063205ec011803f02b9036601182010046030c0b080d9025a0c9429d40d98046030c0b081fd007e12140fa8c2a81871a5c011803f01b208041068231042a15f40ea85e7235e00540a591a7018603ec11689b301da20da116c22d029d03ee07d8a04842b0854011820d007e0892118c0d9063a085401180d9041a08040bf803f041e46bc011814f007e17c42f385ef078a05940aa8a011409085601180d9041a00fc0fe8215063a06aa117c02b006604ca10ac06d0046036404981fd0d2e053c05a803f1dc6001c10a849916722aa4110c0a100250366011820d0441028e01180a30e2e0362110c03f045e0b4488b8f570046004c34b8023029e02d401f823104420282118c023007e3682117c03f065108860fe8aa90081028604c80251f62117c05040dd8a4e0e8c06e40c38bde179c00890fb011a3b1c798805f05b6152401340ab9caa09cc62d405980b202ac061408b8116345a0fac023029e01fc0f281f51a05087611b8d74843717cc2f680e6829f00040a740139292004c543414f829e1a5c457414f8436238c462821d0436238c01f80110682146c0a7421b8436087686788dc8437086c47291a71e8e1704470889907fa236210dcafd113106ae6ba8d8903ce34720d4c1a91059019e2ec806682e706ac0b9421782fe008a0f8c1f1004502160c5808481cb2ddc07241ed952a008a0f1cc55002101c6228807083af161c02a40e39a6a038a073c6dd01cd027656288ef013a22da0cbc4971a6105c65b98b7b03c22e0a0b3cb4716f6079c5c1415d982a351c0f28d0682af0acc03c40858a720212048c2c5012105566b78c2103ca344a0a8cf3104fa3e420a2cb2d166e092c59a413f983a00fa089cb69007d040e10d8b15199503a604a803e81bb181432140d7804e0b82045cd191a2232045e983e11a2502260b8803f82d20bbc01f82f3150e0b8c4a48697011626ac7a38a8501ae05740b4803f05de469c4a485c1017605040878a71013a059c3828f9524ca281201fc2ef01ba00fc0008898807f0bbc17980dd129e00fc7a3894d24561d5c776869721ce022206ec00105c6008c34b8089007e134c34d802501ba0c341778011098203a47a28057088a167410b80a681d30b8c0118697011200fc269869b004a037417980e912c60652074c4c100460bbc0b480a7030a085c236928a81bb0504259807b03da055c22e8de0807f000434b808905e60bbc00880dd129e25441a28899220222f406b908f128e04fc01f894481bb1a5c04482f305de050406e88e5117a238a06ec69701120504259802305c601fc11040d780460bcc17782e302ea162c4b1819509d5022601182ef02d226ac17182f3000226c445780d713661a1406e847112260d4403f8175011218342118f8d134a03d41ed8b9681130bbc0b489ab0022) (ReplayFast.packedGroup 6 0x8c105802f06460c5c19082f3014e00fc048807b074a0e8c2ce8033012a3bdc86880d6807f008c00382ef0386061407b8e70805f14c401181a5000e00bc01f82ef00a607bc8c5806f00d611c426080650276114c9698c1d00e202e203dc03f05de02446578b69074a0372029c02300c600fc177836b2262019477c402f970e01ec03182ef002200fc0118053161e318c0178c4102e609941258c7f18961ad4160917105e2020c0ca402f80a6008c0ff802f0111014e01182ef02c6014c05cc06300460244191836a80a72e1c1d283a300a6025601f8caf03963072029c39d00462e1c1778011007e149c43786b5032a164c0298095055203ac05c80df03de12ac1a480831a2902e606791ca8123018c0ee407b8046024403d806305762de204ac2ef22e202e48164053807e0bbc0298b69017245c2048c02f00f607fc011808985de05e4039c0631cda088c62d407185de1ad443780fa80a3014402a406380c6008a028c0511ccd018e038803f057e01cc031818880e70bbc17982bf00e20c7c1918199000e191420482c7007e051404a841f012101c603881fd011201cc03882bf05de00fc0b08b6881730bbc00880b88113033400380888173239c23780b8819b01c435b86b50ed102260668b8b0111033603882ef02de01cc322814e80e701c4177803f064201cc0b780cd056a0bcc15f864504b103361908b33011301c42608409058e15f40df4073857e01c4177816106420222038c00700e20664551807105de0bcc8f381fa80e3018c15f803f00e2064c606407180c60afc01f8233169e0c840814063970e018a032c31f1aa5018e1778023057e00fc03181f302e9018e15f803f064607a41778023030a04a41168a9480a700fc1778b69205a32ba028ce6d0baa39ba024c0510425011e1738930807715f4070402da2ce0cf2007c21501f1001e1798001027e0bbc0168f310222001c007827d08fa00ec33a815102721e1c0538022807704fc177802d1e62001c8e08111057e09f4302801100462c5c7ef80a7034a0c8c32c806301c900b615a8001007604fc177802d00460bcc37480490776011c08983231a2a42940f78a95237a17bc5f2404788fa00ec3a982ef009206bc09f80230dd200b47a3860d008e044a024c2ef027e008c374802d08fa00ec3a980110c4a18cc00e802700c6014c09c81150091014e204802305de0044083841f00a60c8c18a813b08a60454018813c80a700fc02981d3012207bc57d405381ca384459d81c904962d22024c2ef002211f401d8753005a04e4229813f0c4a01ca023c0f5004600fc0b48099039a0ba40c88da903722faa016c2ef027e22147a3803f008e044c0918697062a00b48e98a20805b0bbc09f888508fa00ec3a991f70226048c0b282ef027e2214089802d1866048c08e803f028a19ca023c2ef027e221401f8b6900760bbc09f801100923d2c1f9804680930bbc0168c33024611f401d8753027e2214008836f187e042c319841f004e012401181ef01223702024c145007d00ee032847d00460bcc05390a50276114c8de8af9088604cc177813f0dd206540088169009201c4117816b144a037c0378603004e00ec0a98053080501c617980cc80cb008c17980a705de04fc44280e905de04fc179819500ca221417980a7032a066a032c13f05de004401581a504160844018806500de462c319841f25da01c41bb413f85de008c15a867903064abc32a803f05360bbc0118679030604fa01dc52100750326064802284771e44103409f804608dc04f8098846f1304433423587aa249a0dcc1b91b2108c60369070845b049468a41e983d208b4665824d1ab908b612782671985035e01880d68443144c11041e99aaa07a466241cb85de0cfc17f41a788124a1a0bac23119c103be0098174814f03bc0e5822d064600fc1908113034e08b40e580a7046701b400081ee81df03bc0e5822d06460afc17780e50002069479840ef839600fc19080ef0642072c1168323007e316459d82651b6d08c61188267049a38fa118cce7049e337a0e5c233046208b41908323007e072c275423385de086207bc125007e026407b86190c2a00944bc42318646316a116c321032908861b48534842b32bc01f409185720afc048416d85664bec0b68292840b1164222821103de04e205cc7530039006600c828b0025022e04581e71b0e34a46bc80b9191d07d65e98bdd03ce2f8a05bcc93016e30aa0eccddf03ca31da0adc1e11c7238cc331815a838f013c17d8012836b004c798801882b707843518205158d02e605c8367076606d40ad41b186ba39320b8ce8b03d6318a076c0ed02e207ac0f38c3882e3257c6e54157840e048603681ef01f1047e23e8156822f0a340094101800a1eaa068c8f7018e078471940c79e86030675a86631d59006600c8cea80d32bfc5bd81e5168d01462c085f48017002c034805101a230fc522405180d200d4060892111e609e40284069801610247778a3b023e028c060876f124101460808035030e1294251840f0892113444882df018e1e2403684f30036063c0348050818303042988101043209c401a87ab09e6031e25284a3100a0b7a060c0c7018204360b0811e818f129425182ef04e203040fc82de8183124c204800b1dde23d2005c00b0dc2008a02ec5250285002e005805d0432))) (q (q (ReplayFast.packedGroup 6 0x35c1d740078046001c29287ab0056001402580ff00a5001e015800b005e0084003807d000a012a010c0d300920ac401180a90cf20c3429787ab000a00842c08050800f01241588023000e19e4010852f020100be579802b8046002c0f8801f006a026c05a400b805e007c015800b00ba034c011888100a501760118035016900ae011882714d600ac011802f01e101260118219009100be00f80230dc200bc2958161104e028c03e800b00ba050c39883250579017601788270046007c05281f901ce00d618e80ea805f007c0528023005e14bc103803501d20c740734035804600bc29786e9040e02945c0801f0dc2073c8f0810901ae0c74029402f804600bc0158a6b00a500be867801f00461b840528187064a0c7402e8219006a03fc53581c10416023c11d80b5013e054c13c8237006e0fcc61f80910126056c017405d803e0c7419280230dc20124005828f00ba02d43c48123015d00860f680e8803f008400f80230dc2354c8cc800b01fa03c42f883a90d3212a405c402183f2008c00f86e10762029c05880ab0f1208340788c0b05920f9c1f985f3017a050c04484f303da30fc01040bd803e008c370852f031e02be0108090814f008c370819f043e002c10b83af0982032418c80d6803f008c10384f302f605a4011882701fe081c2978219055e02bc0f8801e813f027c07a401f8406007a04fc0c70126027c053401f8046007c9878036815f008c41387c6813f198c068408585d6075a031c0c3156e32da005c04904f627dc02482710016008c03182c9016209ec13c8085025e1b8405e80990452027c06084131d6a07ac05740c181aa07ac753409f819a07ac67e408580461b8404880010046002c02980630f12012413883b103a217cc010400b809209c413c852b010a08ac3b7803d013e02c406f800a813f0c74099408584e202a416482cb059a2e245c58393013d00f6295857d0109002e00584a9018209ec7ec803c8183008c1d480db0be203c201ec27104f2061c01e834d19ea00c2005c52b01be002c01180c103b6129c2f886e10751026e024827b04e209e401186791e6e05b2035c6790bde01aa024c02301b2026c086809b0046058c0488183030a012403187890041012604d80230632083405a4007800e0122064c0070191034600380d08223001c09640c7800e031a00cc007003101a60038068821f001c0d4410b800e06d2083c00702a9040e003815c81db001c07640fd800e065a07dc0071fc1032e00380ca81f3001c0d0408f800e023a059c007016503de003835a8083001c02040f5800e23da079c00708fd03ae0038d3481d3001c10940e7800e0a22072c00701cd038e003917281bf001c8b540dd800e038a06bc0071f8503560038e94802f001c00b40cf800e2e9a066c00719f503160038ba48183001c16e40bb800e0b6a05cc00705bd02d600382d68163001c19540af800e3a8a054c007065101ee03d8a8705d6252204dc007004602a40bc80050096026a056c0071ae9007e00f80ba8157001c19840a9800e02ac01140a783c238e2049c0071e850226003867911ee0222031c00700c6356203bc00700ee08740544077800e02a4635800700ee13143b4809306362b22049c007098a01dc04987690d2a1274054809d014e032c07980b0814f024c05485a101aa03c204ec00705160b5c18e8072812f0c9404ac007043901de054809313ee1abc0038d2300ee4bca049c00706e602a203bc31d00ed01d60038c6a8087001c63581d500ea05fc26286950366079458781ba807f306c515402f980a3ab40de8e0a8043008c0b880210a1607ac01f8c048043008c01081eb1c1600bc374827b052e39f2010cc7318fa31ec5e68c450a2e0da401080428123001c062408b800e3952044c007015e02746534085839e03f2041c0071b4101fe210841f046101ce00381491b42001c0a4880080e3001c691406f800e0dcc09a8224806f008c51480370472232c497869709de12cc03f898d0282025c087855b0cda0f6c07a86f1142100de011800101e100ae00381808037001c00d8224804f001c42281168037001c00d8041000e013c036801b00660534372816705aa0b4c1c8815e8037001c027806d00de006c2f98843100a05fc7f990c300e20c947718003006e00ac09880ad018a001c013406f800e0dcc039806e8103001c0d5407380e601c203dc2e505ce25ba039c007064a06aa038c007024101be09a85f48037006c158806a8037001c03782b501f2006c8a3826e80df001c00982b5108901ae00d8678809f001c1b940399bce079c759402783ea022c05a401b800e00e407f801b002e15842b2808102ce0a64035828d05a6090404283910bed006e003803901fe03e4019804f03c615842b285e900d6009c036801b000e11f40ab80d513d901ae0038771038d009e0f1811f004e0e2201cc06f000e01ac2b285f30436084c3d5818300720b24147406f80de001c2b285e90426039c2c081ce80df01ac2fb831d000e0ec4370820e80d7001c19485f300ca1b841d84065800e0892031c0631c6e07ac627406383be024a029c007015500be6028ea71d5a382c0608220800f000403182ef000e00bc011832316f202240398199030a05bc39882bc807f0714756402f800e018c17780231aa60dac0868176800f001c03182ef0022) (ReplayFast.packedGroup 5 0x2600e8076800b00240038023000a02c40068077098a010c06280cf0141003600280ab001a17bc2f385f10162000c0048007004601d402582c905a20b3c10080210032009c24e807f236210341c98010801b00140e880aa800b002400f81d10012005400f800d235e15f418e80e3000a000c00380230b3a17c42f385ef06ea2a540078091010e076401282eb112a08d44954025807e2332007c49d024630fc2358b6c800b0024003802300ea000c00a802522e2002400f8007004615f416a82d30052003c2f78a950246043c002822d006e30cc30583928053002400a857d000600948b88007004607dc0d180e1021e14a40928159053603bc4a68a8506a22a42012c009002a007c18e8003000e008c05a857d0042068c0be80f9021e03bc4a68a8515220d4447040218afa008c00c80270be22a5403f8d14803f001c0418022802b000c00385a70b2e01dc2628769002a085c00f81a7004202a45c5872e80431a54262807700460c7405d849f037d007e03b818b0b2e1a54011849d008a0a2c03981230236049c082831d026e02ec25280310a8a06c200ac4c50ed2001c03b8015093a008c004801d8412010c0624015800e01dc0118605048a00540ea400d801a002600e800703fa008c004801f0169002600481690006001c0fe807707460e940119171034a09140fb833f2316003a00ec023000e07f404a4009800e07f40048095004500260b481fd000e000c03b83a3074a00240848ba8801305a40fe8003000e0e8c1d280230012082c34b81230236049c084801d003f0c74038401d8066127403b8023015202cc0a5802d08ed005e04582271cd900466bf8d851a5a35ec6c58d1d036e00a4033400d800e01d401140038006008c0788003000e008c006801100d203945c580a90046023405084c500750046006847d000e008c036820503de28941a581fd01520b24168817b0cf60a2c07d83ba801b001c03880228007001c01180030152002c07b82c905960b3406580171e220372005c019004e01cc07280330081000e005808d0b2617bc001801100be46f2001c02300d6189c00585ef0bce164c0468007003e01e400e8d3d040206b4001800d144a01d200fc00b004601ac003818d03160274088400ba20a008c003801f00160c2c02d401f831600240b9400b800e002c03280228017002c0038023017e01b4027400b804601ac7a380070122002c10581a5035a007c31b833d0132008c010802505d628aa010c9311266243c7b8892a803f042c009804d05ca011a005c0911e8e05cc011820100b2474c176831d01d9001e01186e1003e002c0158007063a07c404d803d01e6)) (q (ReplayFast.packedGroup 3 0x14003802303fa0202005c0070336008a004c023000a002c003800d098a002402180ce801b008c002800b000e066a005c69503fa03ea002c0070006008c04b80708007001c0118005009e001c011800f000602a4164800a8007008c0b4800f02fe0014003801b001a000c032806d100a07bc09591e123ce0064204849d09822b0a007c005000e008c007830d00de3b3a007c00d001e0014003802300ca005c036884303de084485580910072082c02a817f0cbe0f240428062801f008c18580a901e205a418580a9028e008c26a800d00060014003801b02fe01940368805025647842048f82801b29d4002c1690009) (ReplayFast.packedGroup 2 0x800300120c9400380230106000c0048325000e008c00b81fd00090026004800d000e008c07881028013001c00680230016040c2f88107000a062c001831900ae05a405681d50232067400482af056a004c03d80b705ca0182005c00b001b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27104 : (runProg 6 (evenMask 217) (s27104,get4 s27104 0) p27104).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1.H3 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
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
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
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
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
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
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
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
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h24 h27 h64 h76 h78 h84 h87 h93 h96 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u32 := (R u96 Z1625 96)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s27104 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4230,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1133,(R Z5345 u84 84),Z1133,Z1133⟩,⟨Z2095,(R (R Z6855 u64 64) u128 128),Z2095,Z2095⟩,⟨(R u113 Z2921 113),Z7529,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z276,Z4702,Z276,Z276⟩,⟨Z1347,Z5642,Z1347,Z1347⟩,⟨(R u45 Z2300 45),(R Z7053 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3104 u128 128),Z7736,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u76 Z488 76),Z4897,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1572,(R Z6056 u24 24),Z1572,Z1572⟩,⟨(R u113 Z2514 113),(R (R Z7292 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3460⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5195 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1888,(R Z6476 u24 24),Z1888,Z1888⟩,⟨(R u113 Z2720 113),(R Z7388 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4254 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u23 Z1163 23),(R Z5405 u84 84),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2201,(R Z6926 u16 16),Z2201,Z2201⟩,⟨Z2972,Z7579,Z2972,Z2972⟩⟩,⟨⟨Z330,(R Z4763 u78 78),Z330,Z330⟩,⟨(R u27 Z1386 27),Z5810,(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u109 Z2322 109),Z7089,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3158,(R (R Z7795 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z5073 u78 78) u84 84),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u96 Z1663 96),Z6152,(R u96 Z1663 96),(R u96 Z1663 96)⟩,⟨(R u113 Z2550 113),(R (R Z7308 u16 16) u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3579⟩,⟨⟨(R Z931 u84 84),Z5220,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u102 Z1987 102),Z6592,(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨(R u102 Z2774 102),Z7414,(R u102 Z2774 102),(R u102 Z2774 102)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4364,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1287 93),Z5442,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u107 Z2227 107),(R (R Z6945 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2993,(R (R (R Z7642 u24 24) u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4790 u84 84),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1498 93),Z5857,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z7176 u16 16) u24 24),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3209⟩,⟨⟨(R u45 Z622 45),(R Z5100 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1756 u38 38),(R (R (R Z6290 u16 16) u64 64) u128 128),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2613 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3688⟩,⟨⟨Z1004,Z5284,Z1004,Z1004⟩,⟨Z2043,(R (R Z6710 u64 64) u128 128),Z2043,Z2043⟩,⟨Z2821,Z7444,Z2821,Z2821⟩,Z3998⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4652,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1320,Z5506,Z1320,Z1320⟩,⟨(R u43 Z2244 43),Z6997,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3052,(R (R (R Z7677 u24 24) u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z402,Z4835,Z402,Z402⟩,⟨(R u93 Z1518 93),Z5956,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7228 u24 24),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3324⟩,⟨⟨(R Z747 u16 16),(R Z5178 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1837,Z6372,Z1837,Z1837⟩,⟨Z2659,(R Z7353 u16 16),Z2659,Z2659⟩,Z3763⟩,⟨⟨Z1104,Z5307,Z1104,Z1104⟩,⟨(R Z2072 u38 38),(R Z6774 u16 16),(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨(R (R Z2865 u24 24) u64 64),Z7479,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,(R Z4176 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4237,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1139,(R Z5349 u84 84),Z1139,Z1139⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6901 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2937 113),Z7561,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u102 Z286 102),Z4712,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1353,Z5646,Z1353,Z1353⟩,⟨(R u45 Z2309 45),(R Z7058 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 Z3113 45),(R (R Z7762 u64 64) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u76 Z501 76),Z4901,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u23 Z1592 23),Z6088,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2518 113),(R Z7296 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3465⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5203 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 (R u102 Z1924 102) 109),(R (R (R Z6490 u24 24) u64 64) u128 128),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2734,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2734,Z2734⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4294 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u23 Z1167 23),(R Z5409 u84 84),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2205,(R Z6930 u16 16),Z2205,Z2205⟩,⟨Z2978,(R (R Z7604 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R Z347 u87 87),(R Z4767 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u27 Z1422 27),Z5838,(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨(R u109 Z2326 109),Z7150,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3181 u64 64),(R (R Z7831 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z5082 u78 78) u84 84),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R (R u96 Z1673 96) u128 128),Z6200,(R (R u96 Z1673 96) u128 128),(R (R u96 Z1673 96) u128 128)⟩,⟨(R u113 Z2554 113),(R Z7316 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3620⟩,⟨⟨Z936,Z5241,Z936,Z936⟩,⟨(R u102 Z1991 102),Z6620,(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨(R u102 Z2779 102),(R Z7424 u24 24),(R u102 Z2779 102),(R u102 Z2779 102)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4448,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1308,Z5492,Z1308,Z1308⟩,⟨(R u107 Z2232 107),Z6960,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2997,(R (R (R Z7651 u24 24) u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨Z385,(R Z4795 u84 84),Z385,Z385⟩,⟨(R u93 Z1503 93),Z5861,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7183 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5122 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u102 Z1774 102),(R Z6304 u24 24),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨Z2626,(R (R Z7337 u16 16) u24 24),Z2626,Z2626⟩,Z3710⟩,⟨⟨(R Z1014 u24 24),Z5295,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z2048,(R Z6719 u24 24),Z2048,Z2048⟩,⟨(R Z2835 u87 87),(R (R Z7452 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩,Z4044⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4672,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1324,Z5620,Z1324,Z1324⟩,⟨(R u43 Z2250 43),Z7004,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3075 u64 64),(R Z7682 u24 24),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z406,Z4873,Z406,Z406⟩,⟨Z1538,Z5980,Z1538,Z1538⟩,⟨(R Z2485 u128 128),(R (R (R Z7237 u24 24) u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3359⟩,⟨⟨Z772,(R Z5182 u78 78),Z772,Z772⟩,⟨Z1853,(R Z6404 u24 24),Z1853,Z1853⟩,⟨Z2675,(R Z7360 u16 16),Z2675,Z2675⟩,Z3771⟩,⟨⟨Z1114,Z5311,Z1114,Z1114⟩,⟨(R u102 Z2079 102),Z6780,(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z2873,(R (R Z7488 u64 64) u128 128),Z2873,Z2873⟩,(R Z4189 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4242,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1144,(R Z5387 u84 84),Z1144,Z1144⟩,⟨Z2155,(R Z6918 u16 16),Z2155,Z2155⟩,⟨Z2959,(R Z7567 u24 24),Z2959,Z2959⟩⟩,⟨⟨Z300,Z4732,Z300,Z300⟩,⟨Z1358,Z5650,Z1358,Z1358⟩,⟨(R u109 Z2313 109),(R Z7065 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3137 109),Z7773,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z5058 u78 78),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u93 Z1614 93),(R Z6106 u16 16),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2523 49),(R Z7300 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3496⟩,⟨⟨Z894,(R Z5207 u84 84),Z894,Z894⟩,⟨(R u102 Z1973 102),Z6536,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2762,(R Z7399 u24 24),Z2762,Z2762⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4306 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u23 Z1173 23) u24 24),(R Z5413 u84 84),(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨(R u43 Z2214 43),(R Z6934 u24 24),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2985,(R (R Z7622 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R Z351 u87 87),Z4778,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u96 Z1452 96),Z5846,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u45 Z2332 45),Z7164,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3191,(R (R Z7848 u64 64) u128 128),Z3191,Z3191⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z5086 u78 78) u84 84),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R (R u96 Z1677 96) u128 128),(R Z6244 u16 16),(R (R u96 Z1677 96) u128 128),(R (R u96 Z1677 96) u128 128)⟩,⟨(R u113 Z2558 113),(R Z7321 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3637⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z5245,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u102 Z1995 102),Z6676,(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨Z2795,(R Z7429 u24 24),Z2795,Z2795⟩,Z3884⟩⟩,⟨⟨⟨Z139,Z4464,Z139,Z139⟩,⟨Z1312,Z5496,Z1312,Z1312⟩,⟨(R u107 Z2236 107),(R Z6973 u24 24),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 (R u27 Z3009 27) 43),(R Z7656 u24 24),(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨Z391,Z4808,Z391,Z391⟩,⟨(R u93 Z1507 93),Z5865,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7191,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3255⟩,⟨⟨(R Z692 u16 16),(R Z5126 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u43 Z1789 43),Z6336,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2639,(R (R Z7341 u16 16) u24 24),Z2639,Z2639⟩,Z3719⟩,⟨⟨(R u93 Z1077 93),Z5299,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2056,(R Z6748 u16 16),Z2056,Z2056⟩,⟨(R Z2839 u87 87),Z7457,(R Z2839 u87 87),(R Z2839 u87 87)⟩,(R (R Z4128 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4684,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1335,Z5633,Z1335,Z1335⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (R Z7015 u64 64) u128 128),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z3080,(R (R (R Z7687 u24 24) u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z449 65),Z4887,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 (R u93 Z1547 93) 96),Z6016,(R u96 (R u93 Z1547 93) 96),(R u96 (R u93 Z1547 93) 96)⟩,⟨(R u113 Z2506 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3412⟩,⟨⟨(R u76 Z808 76),(R Z5186 u78 78),(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1867,Z6440,Z1867,Z1867⟩,⟨(R Z2679 u84 84),(R Z7366 u16 16),(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3810⟩,⟨⟨Z1124,(R Z5320 u84 84),Z1124,Z1124⟩,⟨(R u102 Z2086 102),(R Z6794 u24 24),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2882,(R Z7504 u24 24),Z2882,Z2882⟩,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4249,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u23 Z1159 23),(R Z5399 u84 84),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2178,(R Z6922 u16 16),Z2178,Z2178⟩,⟨Z2965,(R Z7573 u24 24),Z2965,Z2965⟩⟩,⟨⟨Z309,(R Z4755 u78 78),Z309,Z309⟩,⟨(R u27 Z1365 27),Z5802,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u109 Z2317 109),(R (R Z7081 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3145 109),(R (R Z7786 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u107 Z556 107),(R Z5069 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u96 Z1656 96),Z6120,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u49 Z2529 49),(R Z7304 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3540⟩,⟨⟨Z926,Z5216,Z926,Z926⟩,⟨(R u102 Z1983 102),(R (R Z6566 u64 64) u128 128),(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨(R u102 Z2770 102),(R (R Z7410 u64 64) u128 128),(R u102 Z2770 102),(R u102 Z2770 102)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4352,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 Z1247 96),(R Z5417 u84 84),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u43 Z2223 43),Z6938,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2989,(R (R Z7632 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z360,Z4782,Z360,Z360⟩,⟨(R u93 Z1494 93),Z5853,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2339 45),(R (R Z7172 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u76 Z615 76),(R Z5095 u78 78),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6260 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2602 113),(R Z7327 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3680⟩,⟨⟨Z997,Z5280,Z997,Z997⟩,⟨Z2020,Z6692,Z2020,Z2020⟩,⟨(R u23 Z2807 23),Z7434,(R u23 Z2807 23),(R u23 Z2807 23)⟩,Z3981⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4608,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1316,Z5500,Z1316,Z1316⟩,⟨(R u107 Z2240 107),(R Z6980 u24 24),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3033 107),(R (R (R Z7666 u24 24) u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z398,Z4831,Z398,Z398⟩,⟨(R u93 Z1514 93),Z5869,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R Z2456 u64 64),(R (R Z7201 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3262 u128 128)⟩,⟨⟨Z696,(R Z5162 u78 78),Z696,Z696⟩,⟨(R u107 Z1827 107),(R (R Z6348 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2648,(R Z7345 u16 16),Z2648,Z2648⟩,Z3759⟩,⟨⟨Z1100,Z5303,Z1100,Z1100⟩,⟨Z2066,(R Z6768 u16 16),Z2066,Z2066⟩,⟨Z2846,Z7465,Z2846,Z2846⟩,(R Z4164 u78 78)⟩⟩,⟨⟨⟨Z244,Z4693,Z244,Z244⟩,⟨Z1341,Z5638,Z1341,Z1341⟩,⟨(R u107 Z2276 107),Z7027,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3100 u128 128),Z7703,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z477,Z4893,Z477,Z477⟩,⟨(R u93 Z1554 93),(R Z6040 u16 16),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u113 Z2510 113),Z7263,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3454⟩,⟨⟨(R u96 (R u76 Z820 76) 96),(R Z5190 u78 78),(R u96 (R u76 Z820 76) 96),(R u96 (R u76 Z820 76) 96)⟩,⟨Z1884,(R Z6456 u24 24),Z1884,Z1884⟩,⟨(R u113 Z2712 113),(R Z7379 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3826⟩,⟨⟨Z1128,(R Z5324 u84 84),Z1128,Z1128⟩,⟨(R u102 Z2090 102),(R Z6824 u24 24),(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨(R Z2891 u128 128),Z7522,(R Z2891 u128 128),(R Z2891 u128 128)⟩,Z4203⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4232,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1134,(R Z5346 u84 84),Z1134,Z1134⟩,⟨Z2100,(R (R Z6877 u64 64) u128 128),Z2100,Z2100⟩,⟨(R u113 Z2924 113),(R (R Z7530 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u102 Z277 102),Z4704,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1348,Z5643,Z1348,Z1348⟩,⟨(R u45 Z2301 45),(R Z7054 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3105,Z7739,Z3105,Z3105⟩⟩,⟨⟨(R u76 Z489 76),Z4898,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u27 (R u23 Z1589 23) 27),Z6064,(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,⟨(R u113 Z2515 113),(R Z7293 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3462⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5199 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1889,(R Z6478 u24 24),Z1889,Z1889⟩,⟨(R u113 Z2725 113),(R Z7390 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4256 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u23 Z1164 23),(R Z5406 u84 84),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2202,(R Z6927 u16 16),Z2202,Z2202⟩,⟨Z2973,(R (R Z7587 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨Z331,(R Z4764 u78 78),Z331,Z331⟩,⟨Z1413,Z5811,Z1413,Z1413⟩,⟨(R u109 Z2323 109),(R (R Z7094 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3176,(R (R Z7796 u64 64) u128 128),Z3176,Z3176⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z5075 u78 78) u84 84),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u96 Z1665 96),Z6160,(R u96 Z1665 96),(R u96 Z1665 96)⟩,⟨(R u113 Z2551 113),(R Z7309 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3585⟩,⟨⟨(R Z932 u84 84),Z5221,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u102 Z1988 102),Z6596,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2775,Z7419,Z2775,Z2775⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4368,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1299 93),Z5478,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u107 Z2228 107),(R Z6947 u24 24),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2994,(R Z7647 u24 24),Z2994,Z2994⟩⟩,⟨⟨Z380,(R Z4792 u84 84),Z380,Z380⟩,⟨(R u93 Z1499 93),Z5858,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2361 109),(R Z7177 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u109 Z657 109),(R Z5101 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u102 Z1768 102),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2614 113),(R (R Z7332 u16 16) u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3691⟩,⟨⟨Z1005,Z5292,Z1005,Z1005⟩,⟨Z2044,(R (R Z6712 u64 64) u128 128),Z2044,Z2044⟩,⟨Z2827,Z7445,Z2827,Z2827⟩,Z4032⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4656,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1321,Z5507,Z1321,Z1321⟩,⟨(R u43 Z2245 43),(R (R Z7000 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3067,(R Z7678 u24 24),Z3067,Z3067⟩⟩,⟨⟨Z403,Z4836,Z403,Z403⟩,⟨Z1519,Z5960,Z1519,Z1519⟩,⟨(R Z2482 u128 128),(R Z7229 u24 24),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3325⟩,⟨⟨(R Z748 u16 16),(R Z5179 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1840,Z6384,Z1840,Z1840⟩,⟨Z2662,(R Z7354 u16 16),Z2662,Z2662⟩,Z3764⟩,⟨⟨Z1105,Z5308,Z1105,Z1105⟩,⟨(R u102 Z2076 102),(R Z6775 u16 16),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7482 u64 64) u128 128),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,(R Z4180 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4238,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1140,(R Z5350 u84 84),Z1140,Z1140⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6905 u24 24),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2942,(R (R Z7563 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u102 Z289 102),Z4720,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1354,Z5647,Z1354,Z1354⟩,⟨(R u45 Z2310 45),(R Z7060 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u45 Z3117 45),(R (R Z7765 u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z510 u78 78),Z4902,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u96 (R u93 Z1601 93) 96),Z6092,(R u96 (R u93 Z1601 93) 96),(R u96 (R u93 Z1601 93) 96)⟩,⟨(R u113 Z2519 113),(R Z7297 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3467⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5204 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 (R u102 Z1925 102) 109),(R (R (R Z6492 u24 24) u64 64) u128 128),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2749,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2749,Z2749⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4296 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u23 Z1168 23),(R Z5410 u84 84),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2206,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2206,Z2206⟩,⟨Z2979,Z7609,Z2979,Z2979⟩⟩,⟨⟨Z348,(R Z4768 u84 84),Z348,Z348⟩,⟨Z1428,Z5840,Z1428,Z1428⟩,⟨(R u109 Z2327 109),(R (R Z7151 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3182 u64 64),Z7835,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u76 Z606 76),(R (R Z5083 u78 78) u84 84),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R (R u96 Z1674 96) u128 128),(R (R Z6230 u64 64) u128 128),(R (R u96 Z1674 96) u128 128),(R (R u96 Z1674 96) u128 128)⟩,⟨(R u113 Z2555 113),(R Z7317 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3632⟩,⟨⟨(R u27 (R u23 Z941 23) 27),Z5242,(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨(R u102 Z1992 102),(R (R Z6626 u64 64) u128 128),(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨(R u102 Z2780 102),(R Z7425 u24 24),(R u102 Z2780 102),(R u102 Z2780 102)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4450,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1309,Z5493,Z1309,Z1309⟩,⟨(R u107 Z2233 107),Z6962,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2998,(R Z7652 u24 24),Z2998,Z2998⟩⟩,⟨⟨Z387,(R Z4796 u84 84),Z387,Z387⟩,⟨(R u93 Z1504 93),Z5862,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7186 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5123 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u102 Z1775 102),Z6312,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨Z2628,(R (R Z7338 u16 16) u24 24),Z2628,Z2628⟩,Z3713⟩,⟨⟨(R Z1015 u24 24),Z5296,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z2049,Z6727,Z2049,Z2049⟩,⟨(R Z2836 u87 87),Z7453,(R Z2836 u87 87),(R Z2836 u87 87)⟩,Z4048⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4674,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1325,Z5621,Z1325,Z1325⟩,⟨(R u107 Z2269 107),Z7005,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3076,(R Z7683 u24 24),Z3076,Z3076⟩⟩,⟨⟨(R u1 Z414 1),Z4874,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1539,(R Z5984 u24 24),Z1539,Z1539⟩,⟨(R Z2486 u128 128),Z7238,(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3392⟩,⟨⟨Z773,(R Z5183 u78 78),Z773,Z773⟩,⟨Z1856,Z6412,Z1856,Z1856⟩,⟨(R Z2676 u84 84),(R (R (R Z7361 u16 16) u64 64) u128 128),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3773⟩,⟨⟨Z1115,Z5312,Z1115,Z1115⟩,⟨Z2081,(R Z6781 u24 24),Z2081,Z2081⟩,⟨Z2876,(R Z7489 u24 24),Z2876,Z2876⟩,(R Z4190 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4244,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1145,(R Z5388 u84 84),Z1145,Z1145⟩,⟨Z2175,(R Z6919 u16 16),Z2175,Z2175⟩,⟨Z2960,(R Z7568 u24 24),Z2960,Z2960⟩⟩,⟨⟨(R u23 Z303 23),(R Z4751 u78 78),(R u23 Z303 23),(R u23 Z303 23)⟩,⟨Z1359,Z5651,Z1359,Z1359⟩,⟨(R u109 Z2314 109),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3139 109),(R (R Z7775 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R Z5060 u78 78),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u96 Z1652 96),(R Z6108 u16 16),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u49 Z2525 49),(R Z7301 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3510⟩,⟨⟨Z906,Z5209,Z906,Z906⟩,⟨(R u102 Z1975 102),Z6552,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 Z2763 102),Z7401,(R u102 Z2763 102),(R u102 Z2763 102)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4310 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 Z1241 96),(R Z5414 u84 84),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u43 Z2217 43),Z6935,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2986,(R (R Z7626 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R Z352 u87 87),Z4779,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u76 Z1455 76),Z5849,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u45 Z2333 45),Z7165,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3193,(R (R Z7850 u64 64) u128 128),Z3193,Z3193⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z5087 u78 78) u84 84),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6248 u16 16) u24 24),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2576 49),(R Z7322 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3639⟩,⟨⟨Z991,Z5246,Z991,Z991⟩,⟨Z2006,Z6680,Z2006,Z2006⟩,⟨(R u23 Z2796 23),(R Z7430 u24 24),(R u23 Z2796 23),(R u23 Z2796 23)⟩,Z3885⟩⟩,⟨⟨⟨Z141,Z4466,Z141,Z141⟩,⟨Z1313,Z5497,Z1313,Z1313⟩,⟨(R u107 Z2237 107),(R Z6975 u24 24),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R Z7658 u24 24),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨Z392,Z4810,Z392,Z392⟩,⟨(R u93 Z1509 93),Z5866,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7192,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z693 u16 16),(R Z5159 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u107 Z1815 107),Z6340,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2645,(R (R (R (R Z7342 u16 16) u24 24) u64 64) u128 128),Z2645,Z2645⟩,Z3733⟩,⟨⟨(R u93 Z1088 93),Z5300,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2057,(R Z6764 u16 16),Z2057,Z2057⟩,⟨Z2840,Z7459,Z2840,Z2840⟩,(R Z4130 u78 78)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4688,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1336,Z5634,Z1336,Z1336⟩,⟨(R u107 Z2273 107),(R (R Z7021 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3092,Z7688,Z3092,Z3092⟩⟩,⟨⟨Z455,Z4889,Z455,Z455⟩,⟨(R u96 (R u93 Z1549 93) 96),Z6020,(R u96 (R u93 Z1549 93) 96),(R u96 (R u93 Z1549 93) 96)⟩,⟨(R u113 Z2507 113),Z7248,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3417⟩,⟨⟨(R u96 (R u76 Z809 76) 96),(R Z5187 u78 78),(R u96 (R u76 Z809 76) 96),(R u96 (R u76 Z809 76) 96)⟩,⟨Z1873,(R (R Z6446 u64 64) u128 128),Z1873,Z1873⟩,⟨(R Z2680 u84 84),(R Z7368 u16 16),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3813⟩,⟨⟨Z1125,(R Z5321 u84 84),Z1125,Z1125⟩,⟨(R u102 Z2087 102),Z6802,(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2885,(R Z7507 u24 24),Z2885,Z2885⟩,Z4195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4250,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u23 Z1160 23),(R Z5401 u84 84),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2180,(R Z6923 u16 16),Z2180,Z2180⟩,⟨Z2968,(R Z7574 u24 24),Z2968,Z2968⟩⟩,⟨⟨(R u23 Z310 23),(R Z4759 u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u27 Z1371 27),Z5804,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u109 Z2319 109),Z7082,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7787,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u76 Z592 76),(R Z5070 u78 78),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u96 Z1657 96),(R Z6124 u24 24),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u49 Z2530 49),(R Z7305 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3572⟩,⟨⟨Z927,Z5217,Z927,Z927⟩,⟨(R u102 Z1984 102),(R (R Z6568 u64 64) u128 128),(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨Z2771,(R Z7411 u24 24),Z2771,Z2771⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4356,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1250 u84 84) u87 87),Z5437,(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,⟨(R u43 Z2224 43),Z6940,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2990,(R Z7633 u24 24),Z2990,Z2990⟩⟩,⟨⟨Z366,Z4783,Z366,Z366⟩,⟨(R u93 Z1495 93),Z5854,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2356 109),(R Z7173 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u76 Z616 76),(R Z5097 u78 78),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1731,(R Z6264 u16 16),Z1731,Z1731⟩,⟨(R u113 Z2603 113),(R Z7328 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3683⟩,⟨⟨Z998,Z5281,Z998,Z998⟩,⟨Z2021,(R (R Z6698 u64 64) u128 128),Z2021,Z2021⟩,⟨Z2815,Z7435,Z2815,Z2815⟩,Z3982⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4612,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1317,Z5501,Z1317,Z1317⟩,⟨(R u107 Z2241 107),(R (R (R Z6981 u24 24) u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3037 107),(R Z7669 u24 24),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z399,Z4832,Z399,Z399⟩,⟨(R u93 Z1515 93),Z5870,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R Z2457 u16 16),(R Z7215 u24 24),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3263⟩,⟨⟨(R Z697 u16 16),(R Z5172 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u107 Z1828 107),Z6352,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2649,(R Z7348 u16 16),Z2649,Z2649⟩,Z3760⟩,⟨⟨Z1101,Z5304,Z1101,Z1101⟩,⟨Z2067,(R Z6769 u16 16),Z2067,Z2067⟩,⟨Z2852,(R (R Z7467 u64 64) u128 128),Z2852,Z2852⟩,(R Z4166 u78 78)⟩⟩,⟨⟨⟨Z247,Z4696,Z247,Z247⟩,⟨Z1342,Z5639,Z1342,Z1342⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R Z7030 u64 64) u128 128),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R Z3101 u128 128),(R (R Z7704 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z478,Z4894,Z478,Z478⟩,⟨(R u96 Z1556 96),Z6044,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u113 Z2511 113),(R (R Z7264 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3455⟩,⟨⟨(R u76 Z821 76),(R Z5191 u78 78),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1885,(R Z6458 u24 24),Z1885,Z1885⟩,⟨(R u113 Z2713 113),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3827⟩,⟨⟨Z1129,(R Z5325 u84 84),Z1129,Z1129⟩,⟨(R u102 Z2091 102),(R (R (R Z6828 u24 24) u64 64) u128 128),(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨(R Z2892 u128 128),Z7523,(R Z2892 u128 128),(R Z2892 u128 128)⟩,Z4204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4234,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1136,(R Z5347 u84 84),Z1136,Z1136⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6880 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2928 113),(R (R Z7538 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u102 Z283 102),Z4706,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1350,Z5644,Z1350,Z1350⟩,⟨(R u45 Z2306 45),(R Z7055 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 Z3108 45),(R (R Z7740 u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u76 Z499 76),Z4899,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u27 (R u23 Z1590 23) 27),Z6068,(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R u113 Z2516 113),(R Z7294 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3463⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5201 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1890,(R Z6480 u24 24),Z1890,Z1890⟩,⟨(R u113 Z2726 113),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4262 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u23 Z1165 23),(R Z5407 u84 84),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2203,(R Z6928 u16 16),Z2203,Z2203⟩,⟨Z2975,(R (R Z7596 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨Z333,(R Z4765 u78 78),Z333,Z333⟩,⟨(R u27 Z1415 27),Z5813,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u109 Z2324 109),(R (R Z7136 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3179 u64 64),(R (R Z7817 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z5079 u78 78) u84 84),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u96 Z1668 96),(R (R Z6168 u64 64) u128 128),(R u96 Z1668 96),(R u96 Z1668 96)⟩,⟨(R u113 Z2552 113),(R Z7310 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3602⟩,⟨⟨(R Z933 u84 84),Z5238,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u102 Z1989 102),(R (R Z6598 u64 64) u128 128),(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨(R u102 Z2776 102),(R (R Z7422 u64 64) u128 128),(R u102 Z2776 102),(R u102 Z2776 102)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4436,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1304 u91 91),Z5479,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u107 Z2229 107),(R (R Z6958 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2995,(R Z7648 u24 24),Z2995,Z2995⟩⟩,⟨⟨Z382,(R Z4793 u84 84),Z382,Z382⟩,⟨(R u93 Z1500 93),Z5859,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z7178 u16 16),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3211⟩,⟨⟨(R u109 Z659 109),(R Z5120 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1771,Z6296,Z1771,Z1771⟩,⟨(R u113 Z2616 113),(R (R Z7333 u16 16) u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3707⟩,⟨⟨Z1009,Z5293,Z1009,Z1009⟩,⟨Z2046,(R Z6715 u16 16),Z2046,Z2046⟩,⟨Z2830,Z7449,Z2830,Z2830⟩,Z4036⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4664,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1322,Z5508,Z1322,Z1322⟩,⟨(R u43 Z2247 43),Z7001,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3073 u64 64),(R Z7680 u24 24),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z404,Z4837,Z404,Z404⟩,⟨Z1536,(R Z5968 u16 16),Z1536,Z1536⟩,⟨Z2483,(R Z7234 u24 24),Z2483,Z2483⟩,Z3328⟩,⟨⟨(R Z749 u16 16),(R Z5180 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1849,Z6392,Z1849,Z1849⟩,⟨Z2665,(R Z7357 u16 16),Z2665,Z2665⟩,Z3765⟩,⟨⟨Z1112,Z5309,Z1112,Z1112⟩,⟨(R u102 Z2077 102),(R Z6777 u16 16),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2867,(R (R Z7485 u64 64) u128 128),Z2867,Z2867⟩,(R Z4184 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4239,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1142,(R Z5351 u84 84),Z1142,Z1142⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6916 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2946,(R (R Z7565 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u102 Z292 102),Z4724,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1355,Z5648,Z1355,Z1355⟩,⟨(R u45 Z2311 45),(R Z7063 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u45 Z3119 45),(R (R Z7768 u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z512,Z4903,Z512,Z512⟩,⟨(R u96 (R u93 Z1602 93) 96),(R (R Z6098 u64 64) u128 128),(R u96 (R u93 Z1602 93) 96),(R u96 (R u93 Z1602 93) 96)⟩,⟨(R u113 Z2520 113),(R Z7298 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3491⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5205 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1931 109),Z6520,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2757 u38 38),(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z2757 u38 38),(R Z2757 u38 38)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4300 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u23 Z1170 23) u24 24),(R Z5411 u84 84),(R (R u23 Z1170 23) u24 24),(R (R u23 Z1170 23) u24 24)⟩,⟨(R u43 Z2212 43),Z6932,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2983,(R (R Z7611 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R Z349 u87 87),Z4769,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R (R Z1439 u12 12) u32 32),Z5841,(R (R Z1439 u12 12) u32 32),(R (R Z1439 u12 12) u32 32)⟩,⟨(R u109 Z2328 109),Z7155,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3184 u64 64),(R (R Z7845 u64 64) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z5084 u78 78) u84 84),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R (R u96 Z1675 96) u128 128),(R Z6236 u16 16),(R (R u96 Z1675 96) u128 128),(R (R u96 Z1675 96) u128 128)⟩,⟨(R u113 Z2556 113),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3633⟩,⟨⟨(R (R (R Z983 u84 84) u87 87) u91 91),Z5243,(R (R (R Z983 u84 84) u87 87) u91 91),(R (R (R Z983 u84 84) u87 87) u91 91)⟩,⟨(R u102 Z1993 102),(R (R Z6628 u64 64) u128 128),(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨Z2782,(R Z7426 u24 24),Z2782,Z2782⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4452,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1310,Z5494,Z1310,Z1310⟩,⟨(R u107 Z2234 107),Z6967,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2999,(R Z7653 u24 24),Z2999,Z2999⟩⟩,⟨⟨Z389,(R Z4797 u84 84),Z389,Z389⟩,⟨(R u93 Z1505 93),Z5863,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3236 u64 64)⟩,⟨⟨Z679,(R Z5124 u78 78),Z679,Z679⟩,⟨Z1781,Z6316,Z1781,Z1781⟩,⟨Z2633,(R (R Z7339 u16 16) u24 24),Z2633,Z2633⟩,Z3715⟩,⟨⟨Z1042,Z5297,Z1042,Z1042⟩,⟨Z2054,(R (R Z6730 u64 64) u128 128),Z2054,Z2054⟩,⟨(R Z2837 u87 87),Z7455,(R Z2837 u87 87),(R Z2837 u87 87)⟩,(R Z4124 u78 78)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4676,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1326,Z5622,Z1326,Z1326⟩,⟨(R u107 Z2270 107),(R (R Z7008 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3077 u64 64),(R (R (R Z7684 u24 24) u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u65 Z437 65),Z4885,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1540 u29 29) u32 32),Z5992,(R (R Z1540 u29 29) u32 32),(R (R Z1540 u29 29) u32 32)⟩,⟨(R u49 Z2496 49),Z7239,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3395⟩,⟨⟨Z774,(R Z5184 u78 78),Z774,Z774⟩,⟨Z1858,Z6420,Z1858,Z1858⟩,⟨(R Z2677 u84 84),(R Z7363 u16 16),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3794⟩,⟨⟨(R Z1121 u24 24),(R Z5314 u84 84),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2082,Z6789,Z2082,Z2082⟩,⟨Z2878,(R Z7502 u24 24),Z2878,Z2878⟩,(R Z4192 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4246,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1146,(R Z5389 u84 84),Z1146,Z1146⟩,⟨Z2176,(R (R Z6920 u16 16) u24 24),Z2176,Z2176⟩,⟨Z2962,(R Z7569 u24 24),Z2962,Z2962⟩⟩,⟨⟨(R u23 Z306 23),(R (R Z4752 u78 78) u84 84),(R u23 Z306 23),(R u23 Z306 23)⟩,⟨(R u27 Z1361 27),Z5652,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u109 Z2315 109),Z7068,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7781 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R Z5067 u78 78),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u96 Z1653 96),Z6112,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u49 Z2526 49),(R Z7302 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3512⟩,⟨⟨Z907,Z5213,Z907,Z907⟩,⟨(R u102 Z1976 102),Z6556,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2764,Z7402,Z2764,Z2764⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4312 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1242 96),(R Z5415 u84 84),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u43 Z2221 43),Z6936,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2987,Z7627,Z2987,Z2987⟩⟩,⟨⟨Z353,Z4780,Z353,Z353⟩,⟨(R u96 (R u76 Z1458 76) 96),Z5850,(R u96 (R u76 Z1458 76) 96),(R u96 (R u76 Z1458 76) 96)⟩,⟨(R u45 Z2335 45),(R (R Z7166 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3202,(R (R Z7851 u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨(R u76 Z613 76),(R Z5089 u78 78),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6252 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2579 49),(R Z7323 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3641⟩,⟨⟨Z992,Z5278,Z992,Z992⟩,⟨Z2017,(R (R Z6686 u64 64) u128 128),Z2017,Z2017⟩,⟨(R u23 Z2797 23),(R Z7432 u24 24),(R u23 Z2797 23),(R u23 Z2797 23)⟩,Z3886⟩⟩,⟨⟨⟨Z148,Z4468,Z148,Z148⟩,⟨Z1314,Z5498,Z1314,Z1314⟩,⟨(R u107 Z2238 107),(R Z6977 u24 24),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3028 107),(R (R (R Z7659 u24 24) u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z393,Z4811,Z393,Z393⟩,⟨(R u93 Z1510 93),Z5867,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7193,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z694 u16 16),(R Z5160 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u107 Z1818 107),Z6344,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2646,(R Z7343 u16 16),Z2646,Z2646⟩,Z3756⟩,⟨⟨(R Z1091 u87 87),Z5301,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2058,(R Z6766 u16 16),Z2058,Z2058⟩,⟨Z2841,(R (R Z7460 u64 64) u128 128),Z2841,Z2841⟩,(R Z4132 u78 78)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4690,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1337,Z5636,Z1337,Z1337⟩,⟨(R u107 Z2274 107),Z7023,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3093,Z7695,Z3093,Z3093⟩⟩,⟨⟨Z459,Z4891,Z459,Z459⟩,⟨(R u93 Z1550 93),(R (R Z6028 u64 64) u128 128),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u113 Z2508 113),Z7255,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3451⟩,⟨⟨(R u76 Z810 76),(R Z5188 u78 78),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1879,(R (R Z6448 u64 64) u128 128),Z1879,Z1879⟩,⟨(R u49 Z2682 49),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3817⟩,⟨⟨Z1126,(R Z5322 u84 84),Z1126,Z1126⟩,⟨(R u102 Z2088 102),(R (R Z6805 u64 64) u128 128),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R Z2888 u128 128),(R Z7510 u24 24),(R Z2888 u128 128),(R Z2888 u128 128)⟩,Z4201⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4251,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u23 Z1161 23),(R Z5402 u84 84),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2197,(R Z6924 u16 16),Z2197,Z2197⟩,⟨Z2970,(R Z7576 u24 24),Z2970,Z2970⟩⟩,⟨⟨(R u23 Z320 23),(R Z4761 u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u27 Z1383 27),Z5805,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u109 Z2320 109),Z7085,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7790 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z593 76),(R Z5071 u78 78),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u96 Z1659 96),Z6132,(R u96 Z1659 96),(R u96 Z1659 96)⟩,⟨(R u49 Z2532 49),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3575⟩,⟨⟨Z928,Z5218,Z928,Z928⟩,⟨(R u102 Z1985 102),Z6576,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u102 Z2772 102),Z7412,(R u102 Z2772 102),(R u102 Z2772 102)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4360,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1254,Z5438,Z1254,Z1254⟩,⟨(R u43 Z2225 43),Z6941,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2991,(R Z7639 u24 24),Z2991,Z2991⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4784 u84 84),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1496 93),Z5855,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z7174 u16 16),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u76 Z617 76),(R Z5098 u78 78),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R Z1754 u38 38),(R Z6276 u16 16),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2604 113),(R Z7329 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3684⟩,⟨⟨Z999,Z5282,Z999,Z999⟩,⟨Z2022,(R (R Z6700 u64 64) u128 128),Z2022,Z2022⟩,⟨Z2818,Z7442,Z2818,Z2818⟩,Z3983⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4616,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1318,Z5502,Z1318,Z1318⟩,⟨Z2242,Z6983,Z2242,Z2242⟩,⟨(R u107 Z3042 107),(R (R (R Z7672 u24 24) u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z400,Z4833,Z400,Z400⟩,⟨(R u93 Z1516 93),Z5871,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7226 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3317⟩,⟨⟨Z724,(R Z5174 u78 78),Z724,Z724⟩,⟨(R u107 Z1830 107),(R Z6356 u24 24),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2651,(R Z7351 u16 16),Z2651,Z2651⟩,Z3761⟩,⟨⟨Z1102,Z5305,Z1102,Z1102⟩,⟨Z2068,(R Z6770 u16 16),Z2068,Z2068⟩,⟨(R (R Z2862 u24 24) u64 64),Z7475,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,(R Z4168 u78 78)⟩⟩,⟨⟨⟨Z258,Z4698,Z258,Z258⟩,⟨Z1343,Z5640,Z1343,Z1343⟩,⟨(R u107 (R u76 Z2278 76) 107),(R (R Z7033 u64 64) u128 128),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z3102,(R (R Z7729 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R Z481 u12 12),Z4895,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u96 Z1558 96),Z6048,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u113 Z2512 113),(R (R Z7289 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3456⟩,⟨⟨(R u96 (R u76 Z822 76) 96),(R Z5192 u78 78),(R u96 (R u76 Z822 76) 96),(R u96 (R u76 Z822 76) 96)⟩,⟨Z1886,(R Z6460 u24 24),Z1886,Z1886⟩,⟨(R u113 Z2714 113),(R Z7384 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3829⟩,⟨⟨Z1131,(R Z5326 u84 84),Z1131,Z1131⟩,⟨Z2093,Z6844,Z2093,Z2093⟩,⟨(R u49 Z2902 49),Z7526,(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z4220⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4236,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1138,(R Z5348 u84 84),Z1138,Z1138⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6885 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u113 Z2934 113),(R (R Z7545 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z285,Z4708,Z285,Z285⟩,⟨Z1351,Z5645,Z1351,Z1351⟩,⟨(R u45 Z2307 45),(R (R Z7056 u16 16) u24 24),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u45 Z3111 45),(R (R Z7747 u64 64) u128 128),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u76 Z500 76),Z4900,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u27 Z1591 27),Z6084,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2517 113),(R (R Z7295 u16 16) u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3464⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5202 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z6484 u24 24),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2731,(R Z7392 u16 16),Z2731,Z2731⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4280 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 Z1166 23),(R Z5408 u84 84),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2204,(R Z6929 u16 16),Z2204,Z2204⟩,⟨Z2976,Z7601,Z2976,Z2976⟩⟩,⟨⟨Z335,(R Z4766 u78 78),Z335,Z335⟩,⟨(R u27 Z1417 27),Z5815,(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u109 Z2325 109),(R (R Z7144 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3180 u64 64),(R (R Z7829 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u76 Z604 76),(R (R Z5081 u78 78) u84 84),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u96 Z1672 96),Z6176,(R u96 Z1672 96),(R u96 Z1672 96)⟩,⟨(R u113 Z2553 113),(R Z7315 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3613⟩,⟨⟨Z934,Z5240,Z934,Z934⟩,⟨(R u102 Z1990 102),(R (R Z6600 u64 64) u128 128),(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨(R u102 Z2777 102),(R Z7423 u24 24),(R u102 Z2777 102),(R u102 Z2777 102)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4444,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1307,Z5480,Z1307,Z1307⟩,⟨(R u107 Z2230 107),(R Z6959 u24 24),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2996,(R Z7650 u24 24),Z2996,Z2996⟩⟩,⟨⟨Z384,(R Z4794 u84 84),Z384,Z384⟩,⟨(R u93 Z1501 93),Z5860,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7179 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5121 u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1772,(R Z6302 u24 24),Z1772,Z1772⟩,⟨(R u113 Z2617 113),(R (R Z7334 u16 16) u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3708⟩,⟨⟨(R Z1011 u24 24),Z5294,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z2047,Z6716,Z2047,Z2047⟩,⟨Z2834,Z7451,Z2834,Z2834⟩,Z4040⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4668,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1323,Z5619,Z1323,Z1323⟩,⟨(R u43 Z2248 43),Z7003,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3074 u64 64),(R (R (R Z7681 u24 24) u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z405,Z4872,Z405,Z405⟩,⟨Z1537,Z5972,Z1537,Z1537⟩,⟨(R Z2484 u128 128),(R Z7236 u24 24),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3337⟩,⟨⟨Z750,(R Z5181 u78 78),Z750,Z750⟩,⟨Z1850,(R (R Z6400 u64 64) u128 128),Z1850,Z1850⟩,⟨Z2671,(R Z7358 u16 16),Z2671,Z2671⟩,Z3769⟩,⟨⟨Z1113,Z5310,Z1113,Z1113⟩,⟨(R u102 Z2078 102),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2870,(R (R Z7487 u64 64) u128 128),Z2870,Z2870⟩,(R Z4188 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4240,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1143,(R Z5385 u84 84),Z1143,Z1143⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6917 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2958,(R (R Z7566 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R Z294 u78 78),Z4728,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1356,Z5649,Z1356,Z1356⟩,⟨(R u45 Z2312 45),(R Z7064 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3134 109),Z7772,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z5057 u78 78) u84 84),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u96 Z1608 96),(R (R Z6100 u64 64) u128 128),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2521 113),(R Z7299 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3493⟩,⟨⟨Z883,(R Z5206 u84 84),Z883,Z883⟩,⟨(R u102 Z1972 102),(R (R Z6532 u64 64) u128 128),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R Z2759 u38 38),Z7398,(R Z2759 u38 38),(R Z2759 u38 38)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4302 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u23 Z1172 23) u24 24),(R Z5412 u84 84),(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨(R u43 Z2213 43),Z6933,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2984,(R (R Z7617 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R Z350 u87 87),Z4771,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u96 (R u76 Z1451 76) 96),Z5842,(R u96 (R u76 Z1451 76) 96),(R u96 (R u76 Z1451 76) 96)⟩,⟨(R u45 Z2330 45),(R (R Z7162 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3189,(R (R Z7847 u64 64) u128 128),Z3189,Z3189⟩⟩,⟨⟨(R u76 Z609 76),(R (R Z5085 u78 78) u84 84),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R (R u96 Z1676 96) u128 128),(R Z6240 u16 16),(R (R u96 Z1676 96) u128 128),(R (R u96 Z1676 96) u128 128)⟩,⟨(R u113 Z2557 113),(R (R Z7320 u16 16) u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3635⟩,⟨⟨(R (R (R Z984 u84 84) u87 87) u91 91),Z5244,(R (R (R Z984 u84 84) u87 87) u91 91),(R (R (R Z984 u84 84) u87 87) u91 91)⟩,⟨(R u102 Z1994 102),(R (R Z6650 u64 64) u128 128),(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨Z2787,(R Z7427 u24 24),Z2787,Z2787⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4460,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1311,Z5495,Z1311,Z1311⟩,⟨(R u107 Z2235 107),(R (R Z6970 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3005 43),(R Z7655 u24 24),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z390,(R Z4798 u84 84),Z390,Z390⟩,⟨(R u93 Z1506 93),Z5864,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7190 u24 24),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3237⟩,⟨⟨Z688,(R Z5125 u78 78),Z688,Z688⟩,⟨Z1784,Z6332,Z1784,Z1784⟩,⟨Z2634,(R (R Z7340 u16 16) u24 24),Z2634,Z2634⟩,Z3716⟩,⟨⟨(R u93 Z1076 93),Z5298,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2055,Z6745,Z2055,Z2055⟩,⟨(R Z2838 u87 87),Z7456,(R Z2838 u87 87),(R Z2838 u87 87)⟩,(R (R Z4126 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4680,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1327,Z5623,Z1327,Z1327⟩,⟨(R u107 Z2271 107),Z7012,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3078 u64 64),(R (R (R Z7686 u24 24) u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4886,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 (R u93 Z1546 93) 96),Z6012,(R u96 (R u93 Z1546 93) 96),(R u96 (R u93 Z1546 93) 96)⟩,⟨(R u49 Z2505 49),Z7246,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3399⟩,⟨⟨Z775,(R Z5185 u78 78),Z775,Z775⟩,⟨Z1862,Z6432,Z1862,Z1862⟩,⟨(R Z2678 u84 84),(R Z7364 u16 16),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3799⟩,⟨⟨Z1122,(R Z5318 u84 84),Z1122,Z1122⟩,⟨Z2085,(R (R Z6792 u64 64) u128 128),Z2085,Z2085⟩,⟨Z2879,(R Z7503 u24 24),Z2879,Z2879⟩,Z4193⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4248,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1147,(R Z5398 u84 84),Z1147,Z1147⟩,⟨Z2177,(R Z6921 u16 16),Z2177,Z2177⟩,⟨Z2963,(R Z7571 u24 24),Z2963,Z2963⟩⟩,⟨⟨(R u23 Z308 23),(R Z4753 u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u27 Z1362 27),Z5799,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 Z2316 109),(R Z7070 u24 24),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3143 109),Z7783,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u107 Z551 107),(R Z5068 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u96 Z1654 96),Z6116,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u49 Z2528 49),(R Z7303 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3531⟩,⟨⟨Z908,Z5215,Z908,Z908⟩,⟨(R u102 Z1979 102),Z6560,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u102 Z2768 102),Z7407,(R u102 Z2768 102),(R u102 Z2768 102)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4348,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1243,(R Z5416 u84 84),Z1243,Z1243⟩,⟨(R u43 Z2222 43),Z6937,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2988,(R (R Z7629 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨Z357,Z4781,Z357,Z357⟩,⟨(R u93 Z1493 93),Z5852,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2336 45),(R (R Z7171 u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3204,(R (R Z7852 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u76 Z614 76),(R Z5093 u78 78),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6256 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2587 49),(R Z7325 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3654⟩,⟨⟨Z993,Z5279,Z993,Z993⟩,⟨Z2018,(R (R Z6688 u64 64) u128 128),Z2018,Z2018⟩,⟨(R u23 Z2805 23),(R (R (R Z7433 u24 24) u64 64) u128 128),(R u23 Z2805 23),(R u23 Z2805 23)⟩,(R Z3980 u78 78)⟩⟩,⟨⟨⟨Z160,Z4600,Z160,Z160⟩,⟨Z1315,Z5499,Z1315,Z1315⟩,⟨(R u107 Z2239 107),(R Z6978 u24 24),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3031 107),(R Z7663 u24 24),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z395,Z4812,Z395,Z395⟩,⟨(R u93 Z1513 93),Z5868,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨Z2435,Z7200,Z2435,Z2435⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z695 u16 16),(R Z5161 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u107 Z1819 107),(R (R Z6346 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2647,(R Z7344 u16 16),Z2647,Z2647⟩,Z3758⟩,⟨⟨Z1095,Z5302,Z1095,Z1095⟩,⟨Z2059,(R (R Z6767 u16 16) u24 24),Z2059,Z2059⟩,⟨Z2843,Z7464,Z2843,Z2843⟩,(R Z4156 u78 78)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4692,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1338,Z5637,Z1338,Z1338⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (R Z7026 u64 64) u128 128),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R Z3099 u128 128),(R (R Z7696 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z466,Z4892,Z466,Z466⟩,⟨(R u93 Z1552 93),Z6032,(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u113 Z2509 113),(R (R Z7256 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3452⟩,⟨⟨(R u96 Z813 96),(R Z5189 u78 78),(R u96 Z813 96),(R u96 Z813 96)⟩,⟨Z1882,(R Z6452 u24 24),Z1882,Z1882⟩,⟨(R u113 Z2708 113),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3823⟩,⟨⟨Z1127,(R Z5323 u84 84),Z1127,Z1127⟩,⟨(R u102 Z2089 102),(R Z6819 u24 24),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨(R Z2890 u128 128),(R (R (R Z7511 u24 24) u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩,Z4202⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4252,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u23 Z1162 23),(R Z5403 u84 84),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2200,(R Z6925 u16 16),Z2200,Z2200⟩,⟨Z2971,(R (R (R Z7577 u24 24) u64 64) u128 128),Z2971,Z2971⟩⟩,⟨⟨Z328,(R Z4762 u78 78),Z328,Z328⟩,⟨(R u27 Z1385 27),Z5806,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u109 Z2321 109),Z7086,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7793 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z596 76),(R Z5072 u78 78),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u96 Z1662 96),Z6140,(R u96 Z1662 96),(R u96 Z1662 96)⟩,⟨(R u113 Z2549 113),(R Z7307 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3578⟩,⟨⟨(R Z930 u84 84),Z5219,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u102 Z1986 102),Z6588,(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨Z2773,Z7413,Z2773,Z2773⟩,Z3875⟩⟩,⟨⟨⟨Z87,Z4362,Z87,Z87⟩,⟨(R u93 Z1286 93),Z5440,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u107 Z2226 107),Z6942,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2992,(R Z7641 u24 24),Z2992,Z2992⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4786 u84 84),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1497 93),Z5856,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2358 109),(R Z7175 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3208 u128 128)⟩,⟨⟨Z618,(R Z5099 u78 78),Z618,Z618⟩,⟨Z1755,(R Z6284 u16 16),Z1755,Z1755⟩,⟨(R u113 Z2605 113),(R Z7330 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3686⟩,⟨⟨Z1003,Z5283,Z1003,Z1003⟩,⟨Z2032,(R (R Z6708 u64 64) u128 128),Z2032,Z2032⟩,⟨Z2819,(R (R Z7443 u64 64) u128 128),Z2819,Z2819⟩,Z3984⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4620,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1319,Z5504,Z1319,Z1319⟩,⟨(R u43 Z2243 43),(R (R Z6991 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3047 u91 91),(R Z7676 u24 24),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨Z401,Z4834,Z401,Z401⟩,⟨(R u93 Z1517 93),Z5872,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7227 u24 24),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3322⟩,⟨⟨(R Z746 u16 16),(R Z5177 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1833,Z6364,Z1833,Z1833⟩,⟨Z2652,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2652,Z2652⟩,Z3762⟩,⟨⟨Z1103,Z5306,Z1103,Z1103⟩,⟨Z2069,(R Z6773 u16 16),Z2069,Z2069⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7478 u64 64) u128 128),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,(R Z4172 u78 78)⟩⟩,⟨⟨⟨Z261,Z4700,Z261,Z261⟩,⟨Z1344,Z5641,Z1344,Z1344⟩,⟨(R u45 Z2299 45),(R (R Z7036 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3103 u128 128),(R (R Z7732 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z483 u12 12),Z4896,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u96 Z1560 96),(R Z6054 u24 24),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u113 Z2513 113),(R (R Z7291 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3458⟩,⟨⟨(R u96 Z823 96),(R Z5193 u84 84),(R u96 Z823 96),(R u96 Z823 96)⟩,⟨Z1887,(R Z6464 u24 24),Z1887,Z1887⟩,⟨(R u113 Z2718 113),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3830⟩,⟨⟨Z1132,(R Z5343 u84 84),Z1132,Z1132⟩,⟨Z2094,(R (R Z6847 u64 64) u128 128),Z2094,Z2094⟩,⟨Z2916,Z7527,Z2916,Z2916⟩,Z4228⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27104 ok27104)
