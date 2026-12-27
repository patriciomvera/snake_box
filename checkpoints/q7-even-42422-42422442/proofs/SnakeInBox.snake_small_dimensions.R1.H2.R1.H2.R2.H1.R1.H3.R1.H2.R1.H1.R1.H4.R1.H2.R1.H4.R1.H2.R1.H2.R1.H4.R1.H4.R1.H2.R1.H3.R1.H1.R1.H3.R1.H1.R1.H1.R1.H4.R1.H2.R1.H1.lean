import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s34039 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293515) (lf 936852087995236394) (lf 57349)) (node (lf 97318121824393) (lf 900825483422728208) (lf 97318121824393) (lf 97318121824393)) (node (lf 1062963874826322060) (lf 7600959383852160712768) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 13429788193594314408036) (lf 129751768203276) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13490266249) (lf 3506557) (lf 12617973816) (lf 13490266249)) (node (lf 4362477585) (lf 1117015860944044060) (lf 4362477585) (lf 4362477585)) (node (lf 974919) (lf 116011094540324) (lf 974919) (lf 974919)) (node (lf 16846332147) (lf 6789203541226405904404) (lf 16846332147) (lf 16846332147))) (node (node (lf 46732801122323) (lf 13087703092) (lf 46732801122323) (lf 46732801122323)) (node (lf 106115288703145) (lf 8264952085320225423400) (lf 106115288703145) (lf 106115288703145)) (node (lf 6241820701) (lf 765699906710355976) (lf 6241820701) (lf 6241820701)) (node (lf 1121530463204868280) (lf 855781796473192498) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 105014166282383) (lf 1117024662070427760) (lf 105014166282383) (lf 105014166282383)) (node (lf 97926681115941660810297348) (lf 9372080995515052818484) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 828750301762093068) (lf 16443547845) (lf 16443547845)) (node (lf 3326223) (lf 8707664933691781955620) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597587) (lf 3391835) (lf 9002812845468741419056) (lf 1597587)) (node (lf 8560081976655523119240) (lf 1135039055815114768) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8191291231262545068174) (lf 9150512912042392404040) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192090831) (lf 846773496498749454) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1155085) (lf 1597456) (lf 1062963873886077008) (lf 1155085)) (node (lf 98968060313746) (lf 9150395795362336374814) (lf 98968060313746) (lf 98968060313746)) (node (lf 1630359) (lf 950367285326413872) (lf 1630359) (lf 1630359)) (node (lf 112434676543674628493180980) (lf 104463537258516) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 2080563219) (lf 12885426211) (lf 2080563219) (lf 2080563219)) (node (lf 11585104749883086422042) (lf 9150449844055423057960) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1843297) (lf 90169080578056) (lf 1843297) (lf 1843297)) (node (lf 1711436586065690716) (lf 129754989854828) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1368227) (lf 139646432673808) (lf 1368227) (lf 1368227)) (node (lf 57729796874309) (lf 138551351017536) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642313) (lf 7674584201973245181964) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522845) (lf 8560145024297365651492) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221568645) (lf 3211625) (lf 104465416306736) (lf 13221568645)) (node (lf 7315267597) (lf 864783491727163420) (lf 7315267597) (lf 7315267597)) (node (lf 14027448521) (lf 9298276037806919712880) (lf 14027448521) (lf 14027448521)) (node (lf 62129856946281) (lf 792721505279934484) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892706443) (lf 107214463729692) (lf 129755526299716) (lf 13892706443)) (node (lf 11363716797751741415444) (lf 1116979577060016158) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1843417) (lf 1099000916973879352) (lf 1843417) (lf 1843417)) (node (lf 139104664330421) (lf 1071946882005975076) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12416360585) (lf 16107724912) (lf 12416360585) (lf 12416360585)) (node (lf 17114325151) (lf 139650057355316) (lf 17114325151) (lf 17114325151)) (node (lf 1925349) (lf 8560117987306438590472) (lf 1925349) (lf 1925349)) (node (lf 14093884496544902529118) (lf 1099008062188847212) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10847144904496058220550) (lf 900812289282998288) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128106595131529) (lf 136353669906516) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803301) (lf 6567833600744187363340) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195179) (lf 846777896155938854) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11208417415) (lf 3277173) (lf 882808893003563058) (lf 11208417415)) (node (lf 16040583339) (lf 16912449564) (lf 16040583339) (lf 16040583339)) (node (lf 64327135043605) (lf 116011094360078) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107217) (lf 9002749779680795328532) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10035244958226898321416) (lf 900809546275553310) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 134702859460773) (lf 9150539910550412492830) (lf 134702859460773) (lf 134702859460773)) (node (lf 2056413) (lf 720652915320127496) (lf 2056413) (lf 2056413)) (node (lf 2039929) (lf 882798996190953514) (lf 2039929) (lf 2039929))) (node (node (lf 3959676955) (lf 138549404860474) (lf 3959676955) (lf 3959676955)) (node (lf 106115557171377) (lf 9298059832039456702516) (lf 106115557171377) (lf 106115557171377)) (node (lf 7315726437) (lf 130851011411976) (lf 7315726437) (lf 7315726437)) (node (lf 3227907) (lf 8560054952304818077732) (lf 3227907) (lf 3227907))) (node (node (lf 57727112241161) (lf 475152) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893197963) (lf 927851479636181050) (lf 13893197963) (lf 13893197963)) (node (lf 7315742763) (lf 9002839847275296391180) (lf 7315742763) (lf 7315742763)) (node (lf 3440961) (lf 7010555475006696325162) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 12617859114) (lf 1138821)) (node (lf 101716705222821) (lf 1116998268757737488) (lf 101716705222821) (lf 101716705222821)) (node (lf 1695823) (lf 9371846814931498893376) (lf 1695823) (lf 1695823)) (node (lf 139104396091621) (lf 765699907113009166) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2885787659) (lf 3408255) (lf 129754720993336) (lf 2885787659)) (node (lf 62126769446953) (lf 1144052852273938460) (lf 62126769446953) (lf 62126769446953)) (node (lf 1777875) (lf 1099000915631702052) (lf 1777875) (lf 1777875)) (node (lf 9224480056519836713138) (lf 9002812830075578630164) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182836931262867980292) (lf 1008913530995081268) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 136901614280873) (lf 11274764328) (lf 136901614280873) (lf 136901614280873)) (node (lf 16980386013) (lf 103364831543304) (lf 16980386013) (lf 16980386013)) (node (lf 8523833403) (lf 1098976176351641650) (lf 8523833403) (lf 8523833403))) (node (node (lf 8191210140627843072142) (lf 1135043458626453624) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15369674949) (lf 14227767354) (lf 15369674949) (lf 15369674949)) (node (lf 7047274535) (lf 936836692819181580) (lf 7047274535) (lf 7047274535)) (node (lf 3490065) (lf 7010591500505180471332) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409359877) (lf 3408225) (lf 8707691961886615994416) (lf 1409359877)) (node (lf 1400875) (lf 1144052852273938448) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 9150666034429723279432) (lf 1712209) (lf 1712209)) (node (lf 16175194343) (lf 882808890587643918) (lf 16175194343) (lf 16175194343))) (node (node (lf 15944059559941) (lf 109964249595920) (lf 1071984267280367720) (lf 15944059559941)) (node (lf 133052920774802) (lf 109961766567966) (lf 133052920774802) (lf 133052920774802)) (node (lf 6510288981) (lf 1098994319367241776) (lf 6510288981) (lf 6510288981)) (node (lf 136905641320629) (lf 134150351650836) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1237127) (lf 13423370312) (lf 1237127) (lf 1237127)) (node (lf 138551351550132) (lf 9150539916047970631720) (lf 138551351550132) (lf 138551351550132)) (node (lf 1585320401457348688) (lf 91268592222216) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 139105067245757) (lf 1098982773421408318) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 2751766533) (lf 86865311154192) (lf 2751766533) (lf 2751766533)) (node (lf 57729796874249) (lf 131954818023496) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751488355205487820872) (lf 6494001588452941152268) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3490079) (lf 114360215797796) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074183301) (lf 3178861) (lf 107763951239216) (lf 11074183301)) (node (lf 11879669903) (lf 864790088797028380) (lf 11879669903) (lf 11879669903)) (node (lf 132505178595529) (lf 1004399483054063624) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856913457) (lf 936836693356052500) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13892837519) (lf 13086703644) (lf 134154378182736) (lf 13892837519)) (node (lf 103915996995749) (lf 7600923336363444011038) (lf 103915996995749) (lf 103915996995749)) (node (lf 761931) (lf 116012436914256) (lf 761931) (lf 761931)) (node (lf 9298276040563618382004) (lf 792724804620124198) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14563942537) (lf 16644595832) (lf 14563942537) (lf 14563942537)) (node (lf 1441187619047669808) (lf 7379562419573154644020) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925351) (lf 936852085713534984) (lf 1925351) (lf 1925351)) (node (lf 115457101795695841518534718) (lf 6272640672762163413028) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15503532199) (lf 1134999473395925008) (lf 15503532199) (lf 15503532199)) (node (lf 8560262142083443769540) (lf 136354475212896) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108474212521) (lf 7231916387398939181068) (lf 128108474212521) (lf 128108474212521)) (node (lf 3162419) (lf 882808892198256678) (lf 3162419) (lf 3162419)))) (node (node (node (lf 40134926016521) (lf 3408249) (lf 8707718984583891894322) (lf 40134926016521)) (node (lf 16040386703) (lf 131948912001052) (lf 16040386703) (lf 16040386703)) (node (lf 134704738771141) (lf 122606553661476) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507057856721) (lf 6567806583544469602324) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10035389090457605734408) (lf 1008913529518686238) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 9002857885867424759972) (lf 9150593953745941037086) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1826971) (lf 6789032397843495747592) (lf 1826971) (lf 1826971)) (node (lf 13872496543863466033208) (lf 11409817642) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1279038238836817932) (lf 1008916280780783688) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7121298999747529801888) (lf 8855392017465150701620) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7315693637) (lf 6051198665889813790732) (lf 7315693637) (lf 7315693637)) (node (lf 3326211) (lf 6567833613938326896676) (lf 3326211) (lf 3326211))) (node (node (lf 31338833158153) (lf 14227767312) (lf 31338833158153) (lf 31338833158153)) (node (lf 15906463885) (lf 1117005965339246650) (lf 15906463885) (lf 15906463885)) (node (lf 16846266603) (lf 936852085981970444) (lf 16846266603) (lf 16846266603)) (node (lf 3547567) (lf 6789203553321033809962) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3342673) (lf 107763548586026) (lf 1138823)) (node (lf 128105521160357) (lf 1135017065582231568) (lf 128105521160357) (lf 128105521160357)) (node (lf 100949364644900102929465414) (lf 9150539929242110165056) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135039063399416036) (lf 1098966279539032078) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10403029131) (lf 3539327) (lf 1062953978281427006) (lf 10403029131)) (node (lf 12953460905) (lf 7084306415907579953182) (lf 12953460905) (lf 12953460905)) (node (lf 1777815) (lf 1004403883382341674) (lf 1777815) (lf 1777815)) (node (lf 64329148440629) (lf 9002839851673342902292) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 14295408787) (lf 1135006073083625524) (lf 14295408787) (lf 14295408787)) (node (lf 16711688377) (lf 131952670539816) (lf 16711688377) (lf 16711688377)) (node (lf 794719) (lf 1098966279136378888) (lf 794719) (lf 794719)) (node (lf 16980599019) (lf 936849888300892216) (lf 16980599019) (lf 16980599019))) (node (node (lf 123708011454623) (lf 3892543504) (lf 123708011454623) (lf 123708011454623)) (node (lf 5302198343) (lf 16912449594) (lf 5302198343) (lf 5302198343)) (node (lf 15638257863) (lf 10738565132) (lf 15638257863) (lf 15638257863)) (node (lf 3277077) (lf 101166076067876) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 936852088397889584) (lf 2483134469)) (node (lf 3288686629) (lf 954849988058529820) (lf 3288686629) (lf 3288686629)) (node (lf 62128917192783) (lf 9150666037728258162766) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203773485263) (lf 1071960074937548814) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 9463480452) (lf 131954482479120) (lf 1099008064067895404) (lf 9463480452)) (node (lf 64325255864371) (lf 131951999451166) (lf 64325255864371) (lf 64325255864371)) (node (lf 8120967257) (lf 1004403883919212594) (lf 8120967257) (lf 8120967257)) (node (lf 139104933028069) (lf 801730904363253796) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10134659209) (lf 14228676692) (lf 10134659209) (lf 10134659209)) (node (lf 1564735) (lf 105565196386356) (lf 1564735) (lf 1564735)) (node (lf 1013431976714764448) (lf 846773496096096264) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 139104127525053) (lf 1044949473497514064) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 810740302977712260) (lf 1008893184392282128) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 99135754527527676485877768) (lf 116562057658446) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751488355205487591464) (lf 6567806579146423091212) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3326245) (lf 130852890460196) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 9003074054247129382960) (lf 2617319431)) (node (lf 16040468647) (lf 475164) (lf 16040468647) (lf 16040468647)) (node (lf 132506252353737) (lf 116009215295500) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722499121) (lf 10738630676) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 44531361898509) (lf 131952334995484) (lf 134156257230956) (lf 44531361898509)) (node (lf 134702322573477) (lf 9298023791147809767454) (lf 134702322573477) (lf 134702322573477)) (node (lf 1007699) (lf 134154580099188) (lf 1007699) (lf 1007699)) (node (lf 2023543) (lf 1044926383753330726) (lf 2023543) (lf 2023543))) (node (node (lf 972865490509791368) (lf 17047249022) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1441187619047669808) (lf 8855301945472603127860) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990891) (lf 1098981672299167752) (lf 1990891) (lf 1990891)) (node (lf 1148555360443678942) (lf 7010510435711887654948) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 31338833174565) (lf 864790088797028368) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443769480) (lf 138554572243056) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835670185) (lf 96766418878476) (lf 136904835670185) (lf 136904835670185)) (node (lf 3277113) (lf 1098981674312433702) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9740205152082650513412) (lf 3506553) (lf 134152364916786) (lf 9740205152082650513412)) (node (lf 1071953479747289230) (lf 1080969471201902620) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 9003002018649834406036) (lf 1728672) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1085498367919587536) (lf 93468420816916) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10134659219) (lf 810740302842593320) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 9298275992726942973982) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056395) (lf 76974940848136) (lf 2056395) (lf 2056395)) (node (lf 136905775456441) (lf 882802294725836848) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1279072873654419468) (lf 1144024269602144328) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 565315) (lf 9150593965840568942644) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 7231790286609372577804) (lf 6778560549) (lf 6778560549)) (node (lf 3227913) (lf 8560081973902582349860) (lf 3227913) (lf 3227913))) (node (node (lf 57728186064937) (lf 16912449552) (lf 57728186064937) (lf 57728186064937)) (node (lf 14832771213) (lf 1117009263874179130) (lf 14832771213) (lf 14832771213)) (node (lf 16040943819) (lf 1098981672567603212) (lf 16040943819) (lf 16040943819)) (node (lf 3260741) (lf 9002812842170206535722) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204363) (lf 3539285) (lf 134151828045866) (lf 1204363)) (node (lf 128104984289417) (lf 1117015860944044048) (lf 128104984289417) (lf 128104984289417)) (node (lf 100949364644899552838074382) (lf 9150593972437638709312) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826572574799) (lf 846767998940528654) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11476787339) (lf 107214463729680) (lf 1062957276816310340) (lf 11476787339)) (node (lf 131954281685160) (lf 7379508364282998194206) (lf 131954281685160) (lf 131954281685160)) (node (lf 1827015) (lf 1004403883784994864) (lf 1827015) (lf 1827015)) (node (lf 68727329300565) (lf 1044938477575929876) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 14295670933) (lf 475171) (lf 14295670933) (lf 14295670933)) (node (lf 11584834533905444192282) (lf 864783491727310888) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1843423) (lf 846766899026231304) (lf 1843423) (lf 1843423)) (node (lf 2072701) (lf 104466222415934) (lf 2072701) (lf 2072701))) (node (node (lf 319523) (lf 123151744991248) (lf 319523) (lf 319523)) (node (lf 15503843527) (lf 116561118134336) (lf 15503843527) (lf 15503843527)) (node (lf 15503777959) (lf 6789140486433576091660) (lf 15503777959) (lf 15503777959)) (node (lf 3391773) (lf 1062952877159186468) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630814725) (lf 3228003) (lf 12617908272) (lf 4630814725)) (node (lf 7315218469) (lf 1134993975837704220) (lf 7315218469) (lf 7315218469)) (node (lf 53331750363153) (lf 9371954912317672259668) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040911055) (lf 104463134605326) (lf 16040911055) (lf 16040911055))) (node (node (lf 43432789811215) (lf 139648916504592) (lf 114361960628286) (lf 43432789811215)) (node (lf 31339638464533) (lf 864777994169171998) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711885013) (lf 14161428530) (lf 16711885013) (lf 16711885013)) (node (lf 136905641205941) (lf 882795697656070180) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12416376969) (lf 15033983072) (lf 12416376969) (lf 12416376969)) (node (lf 69823216705567) (lf 123157382692916) (lf 69823216705567) (lf 69823216705567)) (node (lf 876645) (lf 8560081958509419560968) (lf 876645) (lf 876645)) (node (lf 1139548160517701820) (lf 1062977066146562152) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1026919682161262724) (lf 1144001175226662928) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128106595147913) (lf 138552290541646) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404841) (lf 7231889365801174908940) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260711) (lf 846773498109362214) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13355786375) (lf 3457393) (lf 846777896961245234) (lf 13355786375)) (node (lf 12819194023) (lf 14227767324) (lf 12819194023) (lf 12819194023)) (node (lf 1728707) (lf 950363984375562252) (lf 1728707) (lf 1728707)) (node (lf 13577312605488510795824) (lf 6789140490831622602772) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 26939175837705) (lf 10940039198) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702859493557) (lf 9298059819944828796958) (lf 134702859493557) (lf 134702859493557)) (node (lf 104576584825608356753915930) (lf 14161526846) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16712130791) (lf 792727003643379754) (lf 16712130791) (lf 16712130791))) (node (node (lf 972878685320413320) (lf 131952334995514) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 106115691421857) (lf 7600959377255090946100) (lf 106115691421857) (lf 106115691421857)) (node (lf 1990819) (lf 104462731952136) (lf 1990819) (lf 1990819)) (node (lf 9408965512754617893054) (lf 6567806592340562624548) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 26940786663433) (lf 1080962874132037648) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695947) (lf 139654889193596) (lf 1695947) (lf 1695947)) (node (lf 9150634525732254580904) (lf 97865930522636) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3522875) (lf 129753513033766) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13490004103) (lf 3391869) (lf 1044938479991849016) (lf 13490004103)) (node (lf 1450033) (lf 1080977167783411740) (lf 1450033) (lf 1450033)) (node (lf 974937) (lf 950357388916310052) (lf 974937) (lf 974937)) (node (lf 1085497268139327664) (lf 7010555462912068419604) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12013756563) (lf 864783498371137576) (lf 12013756563) (lf 12013756563)) (node (lf 66524279119913) (lf 810740295796162600) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510321749) (lf 6493920521460625080328) (lf 6510321749) (lf 6510321749)) (node (lf 1121531563521933496) (lf 1098975076840013872) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10551960982613777399822) (lf 1080987068958376032) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1663171) (lf 9298239976024551850036) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 747685508469276684) (lf 15638241445) (lf 15638241445)) (node (lf 3195149) (lf 6789203550022498926628) (lf 3195149) (lf 3195149))) (node (node (lf 101716168335525) (lf 131948912001040) (lf 101716168335525) (lf 101716168335525)) (node (lf 15906414733) (lf 1135039055815114810) (lf 15906414733) (lf 15906414733)) (node (lf 9224444023324234301610) (lf 107761535320076) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424585) (lf 8707691958588081111082) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 155655) (lf 3342667) (lf 1044938479052324906) (lf 155655)) (node (lf 128104984289447) (lf 927847081589604368) (lf 128104984289447) (lf 128104984289447)) (node (lf 1062970472298791052) (lf 7822320312737077985344) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 139104396091627) (lf 134149814779916) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 900812293645844612) (lf 3539325) (lf 104465953177656) (lf 900812293645844612)) (node (lf 7583834161) (lf 1135039055815114780) (lf 7583834161) (lf 7583834161)) (node (lf 581655) (lf 950363985986175012) (lf 581655) (lf 581655)) (node (lf 16443662515) (lf 846774596413046804) (lf 16443662515) (lf 16443662515))) (node (node (lf 29139004465157) (lf 927840490224205876) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953526453) (lf 8855247895680004816936) (lf 12953526453) (lf 12953526453)) (node (lf 8389369885) (lf 792721504474628104) (lf 8389369885) (lf 8389369885)) (node (lf 2056315) (lf 936846589766008882) (lf 2056315) (lf 2056315))) (node (node (lf 8191075032088930599054) (lf 1135039058432458864) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11953940565910645915652) (lf 12885426234) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443547813) (lf 103364831576076) (lf 16443547813) (lf 16443547813)) (node (lf 3375377) (lf 9002812838871671652388) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 97868346441776) (lf 7158066364012550996100)) (node (lf 8560118005452542083208) (lf 1144046255204073488) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8781650092566125297806) (lf 9371873840927309676616) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194347) (lf 846774596010393614) (lf 16175194347) (lf 16175194347))) (node (node (lf 15944059559947) (lf 10939219984) (lf 1071971073140834384) (lf 15944059559947)) (node (lf 133052988022946) (lf 9371756724247253647390) (lf 133052988022946) (lf 133052988022946)) (node (lf 2023575) (lf 950373882396278832) (lf 2023575) (lf 2023575)) (node (lf 112434676557187076642734132) (lf 107762072190996) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 2080563207) (lf 12886237248) (lf 2080563207) (lf 2080563207)) (node (lf 94905178124557991190806554) (lf 9371810772940340330536) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12986944728738600517712) (lf 6494001586253917896712) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050675347548) (lf 130854501482606) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1400995) (lf 756691601501437968) (lf 1400995) (lf 1400995)) (node (lf 44535120437257) (lf 139650862661696) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642281) (lf 8707601870102859120652) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359007) (lf 8707718976887310499876) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000375941) (lf 3228009) (lf 7674728336952530599984) (lf 10000375941)) (node (lf 7315169293) (lf 927833887449874460) (lf 7315169293) (lf 7315169293)) (node (lf 15101206735) (lf 9372081028500401651824) (lf 15101206735) (lf 15101206735)) (node (lf 62129856946257) (lf 801728704534691860) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671480967) (lf 1335324) (lf 130855037943876) (lf 10671480967)) (node (lf 103916265447603) (lf 1134993975837933598) (lf 103916265447603) (lf 103916265447603)) (node (lf 16711885001) (lf 14161477688) (lf 16711885001) (lf 16711885001)) (node (lf 134705544077493) (lf 1098968479770247204) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14563844233) (lf 16643981347) (lf 14563844233) (lf 14563844233)) (node (lf 139650863194270) (lf 1008905279020417076) (lf 139650863194270) (lf 139650863194270)) (node (lf 1990885) (lf 101164197019656) (lf 1990885) (lf 1990885)) (node (lf 14093884496544902398014) (lf 15839002732) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10847144904496058220550) (lf 1008898681950502928) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128107668971721) (lf 138552693194836) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789388489) (lf 6789194529629104635916) (lf 132506789388489) (lf 132506789388489)) (node (lf 3178801) (lf 8560118003799113007142) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13356032135) (lf 3342709) (lf 1044938479589195826) (lf 13356032135)) (node (lf 16040419471) (lf 17046683676) (lf 16040419471) (lf 16040419471)) (node (lf 102762974726248130400632900) (lf 122608164126734) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107185) (lf 90169885884436) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10035389073414974177288) (lf 900827138461597726) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134702859460757) (lf 9298113863140357341214) (lf 134702859460757) (lf 134702859460757)) (node (lf 1810587) (lf 6051162634893771505672) (lf 1810587) (lf 1810587)) (node (lf 66528306077753) (lf 1044928582776586282) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10671579283) (lf 139648916504634) (lf 10671579283) (lf 10671579283)) (node (lf 106115557171361) (lf 8265069185507607035956) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047258181) (lf 134149546344456) (lf 7047258181) (lf 7047258181)) (node (lf 3252619) (lf 8707628904894762926116) (lf 3252619) (lf 3252619))) (node (node (lf 31339370061861) (lf 12885426192) (lf 31339370061861) (lf 31339370061861)) (node (lf 15906513099) (lf 954873077803057210) (lf 15906513099) (lf 15906513099)) (node (lf 7449960523) (lf 101164465455116) (lf 7449960523) (lf 7449960523)) (node (lf 3473729) (lf 7231916403891613597738) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204357) (lf 3539279) (lf 8707718980185845383210) (lf 1204357)) (node (lf 97318121808009) (lf 1135012667535654928) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535523139599) (lf 8265069192104676802624) (lf 44535523139599) (lf 44535523139599)) (node (lf 16175177957) (lf 792721504877281294) (lf 16175177957) (lf 16175177957))) (node (node (lf 2885804043) (lf 3441023) (lf 134152767569976) (lf 2885804043)) (node (lf 62125695639569) (lf 6641584558137745408030) (lf 62125695639569) (lf 62125695639569)) (node (lf 1827033) (lf 14161313828) (lf 1827033) (lf 1827033)) (node (lf 2007157) (lf 97866467393556) (lf 2007157) (lf 2007157))) (node (node (lf 10182981059645083369476) (lf 1080962877555081268) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16711622837) (lf 105564391079976) (lf 16711622837) (lf 16711622837)) (node (lf 1810645) (lf 936836692550746120) (lf 1810645) (lf 1810645)) (node (lf 8255332411) (lf 11946688562) (lf 8255332411) (lf 8255332411))) (node (node (lf 8191210140077751713934) (lf 86863432089616) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14295801989) (lf 15033172026) (lf 14295801989) (lf 14295801989)) (node (lf 7449927719) (lf 1044923083876270092) (lf 7449927719) (lf 7449927719)) (node (lf 3522833) (lf 8560118002699601379364) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483101701) (lf 3440993) (lf 9002839867066505691184) (lf 2483101701)) (node (lf 10994736881380117200906) (lf 756691601501437980) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 53331750412361) (lf 9372026963314640552008) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203907735759) (lf 936852086116188174) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1140957189) (lf 113260637044752) (lf 1099005865044639848) (lf 1140957189)) (node (lf 1482805) (lf 113260301500446) (lf 1482805) (lf 1482805)) (node (lf 5973385289) (lf 14161412144) (lf 5973385289) (lf 5973385289)) (node (lf 139104664576213) (lf 747687708834709540) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10671546515) (lf 13825761358) (lf 10671546515) (lf 10671546515)) (node (lf 16913006781) (lf 9371954888128416448552) (lf 16913006781) (lf 16913006781)) (node (lf 1585320401457315920) (lf 6789167505832317108232) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 139105067180221) (lf 12751994942) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 88255274414891845003001860) (lf 864777994168942608) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 99135754527527676485877828) (lf 136352864600136) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751488355205487820840) (lf 846767998806310924) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522847) (lf 127554355527716) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221666949) (lf 3195245) (lf 8560226095687728234544) (lf 13221666949)) (node (lf 16040468651) (lf 1008905279020367900) (lf 16040468651) (lf 16040468651)) (node (lf 15101206729) (lf 1004403881100640264) (lf 15101206729) (lf 15101206729)) (node (lf 62129856716849) (lf 1044923084413141012) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 927828394254614662) (lf 116559171977244) (lf 129757942218856) (lf 927828394254614662)) (node (lf 103915996995733) (lf 7822284265248361283614) (lf 103915996995733) (lf 103915996995733)) (node (lf 1007709) (lf 122609506680912) (lf 1007709) (lf 1007709)) (node (lf 9150688575524852891828) (lf 801732003874881574) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14564139169) (lf 16912769148) (lf 14564139169) (lf 14564139169)) (node (lf 1441187619047669808) (lf 7600923348458071916596) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990887) (lf 1044938476770623496) (lf 1990887) (lf 1990887)) (node (lf 140204578889919) (lf 6494001601647080685604) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1035920284480454790) (lf 1144006672784883728) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7969930299079227113608) (lf 138553498501216) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803273) (lf 7674638245168773726220) (lf 136905372803273) (lf 136905372803273)) (node (lf 3309875) (lf 936852087726800934) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9740061023700435124228) (lf 3424633) (lf 104465550524466) (lf 9740061023700435124228)) (node (lf 16040583311) (lf 136347495383068) (lf 16040583311) (lf 16040583311)) (node (lf 134704470204565) (lf 122606956314666) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057856689) (lf 6789167512429386874900) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1204243) (lf 1080971123556745246) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759956) (lf 9298167906335885885470) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728715) (lf 846753704886501384) (lf 1728715) (lf 1728715)) (node (lf 13872496543862660726840) (lf 801737501433020464) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10478164980977407000588) (lf 1080973874818842696) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 869299194305118384) (lf 9150539922645040398388) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315693605) (lf 6272559594774731063308) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 6789194542823244169252) (lf 3350935) (lf 3350935))) (node (node (lf 57728185999397) (lf 15033171984) (lf 57728185999397) (lf 57728185999397)) (node (lf 15906513093) (lf 1135020364117164090) (lf 15906513093) (lf 15906513093)) (node (lf 15906726091) (lf 1044938477039058956) (lf 15906726091) (lf 15906726091)) (node (lf 3178821) (lf 846774597889441834) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 127554758180906) (lf 1204359)) (node (lf 128104447385737) (lf 1144024264971190288) (lf 128104447385737) (lf 128104447385737)) (node (lf 100948774286038799349235726) (lf 9298113881832055013440) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 6493992582353198022670) (lf 1957999) (lf 1957999))) (node (node (lf 11476770955) (lf 89620801110032) (lf 12752224318) (lf 11476770955)) (node (lf 16174686377) (lf 98966650126366) (lf 16174686377) (lf 16174686377)) (node (lf 1728711) (lf 1004407181917274154) (lf 1728711) (lf 1728711)) (node (lf 68727597867093) (lf 101165002326036) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 117110136283283) (lf 1135014320561684532) (lf 117110136283283) (lf 117110136283283)) (node (lf 16711622825) (lf 136350717116456) (lf 16711622825) (lf 16711622825)) (node (lf 778319) (lf 10738532360) (lf 778319) (lf 778319)) (node (lf 17114816755) (lf 1044936279357980728) (lf 17114816755) (lf 17114816755))) (node (node (lf 15101075617) (lf 105557411463184) (lf 15101075617) (lf 15101075617)) (node (lf 13893181639) (lf 17046683706) (lf 13893181639) (lf 13893181639)) (node (lf 15638257831) (lf 6272631652368769122316) (lf 15638257831) (lf 15638257831)) (node (lf 3293461) (lf 855787294299766820) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630618117) (lf 3539297) (lf 1044938479454978096) (lf 4630618117)) (node (lf 3288686605) (lf 1008893184392282140) (lf 3288686605) (lf 3288686605)) (node (lf 53331750412305) (lf 9298239990318203011150) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114718443) (lf 1098981672701820942) (lf 17114718443) (lf 17114718443))) (node (node (lf 1171471) (lf 136350381572112) (lf 15839232108) (lf 1171471)) (node (lf 29140480991253) (lf 136350046027806) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120901705) (lf 116011094655026) (lf 8120901705) (lf 8120901705)) (node (lf 139104933028053) (lf 828752502127525924) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12416376981) (lf 15033172003) (lf 12416376981) (lf 12416376981)) (node (lf 35738356244511) (lf 109963242962996) (lf 35738356244511) (lf 35738356244511)) (node (lf 1013431976714698912) (lf 7010555456314998652936) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1139548161054703836) (lf 1071971071261786192) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1026919682362613922) (lf 1080950779503951888) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 99135754527527676485861384) (lf 123159127523406) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751488355205353373736) (lf 6789167508031340363788) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3162407) (lf 134151425392676) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617368583) (lf 3342703) (lf 129754184122416) (lf 2617368583)) (node (lf 12819243151) (lf 12885426204) (lf 12819243151) (lf 12819243151)) (node (lf 1080987069898670280) (lf 122606285062156) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129454063665) (lf 6272631656766815633428) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 26939175854089) (lf 138551552344092) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702322573461) (lf 7600959365160463040542) (lf 134702322573461) (lf 134702322573461)) (node (lf 1007691) (lf 1728700) (lf 1007691) (lf 1007691)) (node (lf 8523817079) (lf 1062940782262845478) (lf 8523817079) (lf 8523817079))) (node (node (lf 972878685320429716) (lf 116559171977274) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 175926222979120) (lf 9150449850652492824628) (lf 175926222979120) (lf 175926222979120)) (node (lf 1925315) (lf 12617580552) (lf 1925315) (lf 1925315)) (node (lf 1148555360443547838) (lf 8560036937906308562980) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 22542605918217) (lf 900818886352863248) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443753096) (lf 139654083887216) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150666052579048063176) (lf 846774595876175884) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359035) (lf 12617826342) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740205152083120300038) (lf 3187075) (lf 855787295641944120) (lf 9740205152083120300038)) (node (lf 1071961176731369614) (lf 1116998268757737500) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 9002984002601856041108) (lf 1004396186398179364) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1085498367919587504) (lf 6567833605142233874452) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10403094675) (lf 878300894658461736) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 9372062969021915398174) (lf 1515577) (lf 1515577)) (node (lf 1663131) (lf 720654014831771656) (lf 1663131) (lf 1663131)) (node (lf 136905641238713) (lf 936845490254381104) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1302559) (lf 1008922877850550356) (lf 1302559) (lf 1302559)) (node (lf 614467) (lf 9298167918430513791028) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 8707529812508821061644) (lf 15906709733) (lf 15906709733)) (node (lf 3293449) (lf 8707655926492527198244) (lf 3293449) (lf 3293449))) (node (node (lf 57727649128457) (lf 17046683664) (lf 57727649128457) (lf 57727649128457)) (node (lf 15906513037) (lf 1080987063388209210) (lf 15906513037) (lf 15906513037)) (node (lf 16040943787) (lf 12617613324) (lf 16040943787) (lf 16040943787)) (node (lf 3293509) (lf 97867943788586) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335435) (lf 3359063) (lf 6789203556619568693296) (lf 1335435)) (node (lf 128105521160329) (lf 1135030259721961488) (lf 128105521160329) (lf 128105521160329)) (node (lf 131405666967751) (lf 9372026958916594040896) (lf 131405666967751) (lf 131405666967751)) (node (lf 13503584177088541573222) (lf 7010510423617259749390) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 11476885643) (lf 286736) (lf 1071964476071067716) (lf 11476885643)) (node (lf 1466419) (lf 7822230222052832739358) (lf 1466419) (lf 1466419)) (node (lf 2023647) (lf 116011094638640) (lf 2023647) (lf 2023647)) (node (lf 68727329169461) (lf 1062952876085444628) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117110136283269) (lf 1335354) (lf 117110136283269) (lf 117110136283269)) (node (lf 11585104751532957909034) (lf 1116985074618155048) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1827023) (lf 7010501413119470108680) (lf 1827023) (lf 1827023)) (node (lf 14020088513050675347548) (lf 107764757299268) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 352291) (lf 131948911755280) (lf 352291) (lf 352291)) (node (lf 13893165191) (lf 123158187999296) (lf 13893165191) (lf 13893165191)) (node (lf 9076870068535266164902) (lf 846766899294666764) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440925) (lf 1071960076413943844) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9463472261) (lf 3309923) (lf 7231979457584931782704) (lf 9463472261)) (node (lf 7315218445) (lf 1144001175226662940) (lf 7315218445) (lf 7315218445)) (node (lf 62127843385361) (lf 9150666041026793046100) (lf 62127843385361) (lf 62127843385361)) (node (lf 17114718415) (lf 738678309751390228) (lf 17114718415) (lf 17114718415))) (node (node (lf 9961593089371192508422) (lf 139651063988240) (lf 127556100358206) (lf 9961593089371192508422)) (node (lf 64325255864357) (lf 954849988058759198) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777877) (lf 14966734898) (lf 1777877) (lf 1777877)) (node (lf 136905641074869) (lf 936838893184614436) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10805747849) (lf 16107044899) (lf 10805747849) (lf 10805747849)) (node (lf 12953575583) (lf 131953475846196) (lf 12953575583) (lf 12953575583)) (node (lf 942183) (lf 96766150443016) (lf 942183) (lf 942183)) (node (lf 9335178535360133824700) (lf 1099005863165591656) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1368103) (lf 810740295393411088) (lf 1368103) (lf 1368103)) (node (lf 128107132035269) (lf 139651802185806) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835915977) (lf 8707628891700623392780) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309863) (lf 8560081975002093977638) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10134610055) (lf 3482023) (lf 8707691962986127622194) (lf 10134610055)) (node (lf 11476983951) (lf 15033171996) (lf 11476983951) (lf 11476983951)) (node (lf 1990867) (lf 1004407179904008204) (lf 1990867) (lf 1990867)) (node (lf 13577312605488242360368) (lf 846766899831537684) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 44531361882121) (lf 13087522846) (lf 44531361882121) (lf 44531361882121)) (node (lf 101716973625493) (lf 9371846796239801221150) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827037) (lf 14966833214) (lf 1827037) (lf 1827037)) (node (lf 17114783987) (lf 801734202898137130) (lf 17114783987) (lf 17114783987))) (node (node (lf 1269787) (lf 131954482479162) (lf 1269787) (lf 1269787)) (node (lf 106115691389105) (lf 7822320306140008218676) (lf 106115691389105) (lf 106115691389105)) (node (lf 1597603) (lf 114358336749576) (lf 1597603) (lf 1597603)) (node (lf 3162371) (lf 6789167521225479897124) (lf 3162371) (lf 3162371))) (node (node (lf 57727649128487) (lf 1116991671687872528) (lf 57727649128487) (lf 57727649128487)) (node (lf 1925323) (lf 900825483422728250) (lf 1925323) (lf 1925323)) (node (lf 9150666052579047833768) (lf 846777894411108364) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3350935) (lf 6567833617236861780010) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110512261111943) (lf 3416479) (lf 1062952878501363768) (lf 110512261111943)) (node (lf 4362477609) (lf 1135020364117164060) (lf 4362477609) (lf 4362477609)) (node (lf 729111) (lf 1004400584444756004) (lf 729111) (lf 729111)) (node (lf 1990771) (lf 8707655917696434176020) (lf 1990771) (lf 1990771))) (node (node (lf 7748434236364146507923) (lf 878307491728326696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023593) (lf 7379508369780556333096) (lf 66524816023593) (lf 66524816023593)) (node (lf 8389402717) (lf 846758102933078024) (lf 8389402717) (lf 8389402717)) (node (lf 1121531563521802424) (lf 11812470832) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10551960982613777367054) (lf 1117015865977405536) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1613893) (lf 9372026952319524274228) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 765699906978791436) (lf 16443613413) (lf 16443613413)) (node (lf 3244301) (lf 846774597486788644) (lf 3244301) (lf 3244301))) (node (node (lf 92919941079177) (lf 136347495383056) (lf 92919941079177) (lf 92919941079177)) (node (lf 15906611341) (lf 1144046255204073530) (lf 15906611341) (lf 15906611341)) (node (lf 1941613) (lf 8707800028486463782924) (lf 1941613) (lf 1941613)) (node (lf 3457353) (lf 9002839863767970807850) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359055) (lf 1062952877561839658) (lf 77978150488493595035746308)) (node (lf 128105521160359) (lf 1008911876090232848) (lf 128105521160359) (lf 128105521160359)) (node (lf 1062970471896088716) (lf 8265042170506912530496) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16175177963) (lf 720657313769357326) (lf 16175177963) (lf 16175177963))) (node (node (lf 1138699) (lf 3359103) (lf 127555697705016) (lf 1138699)) (node (lf 7583703057) (lf 1135043453861691420) (lf 7583703057) (lf 7583703057)) (node (lf 974871) (lf 1004407181514620964) (lf 974871) (lf 974871)) (node (lf 16577880243) (lf 7010564470111323176980) (lf 16577880243) (lf 16577880243))) (node (node (lf 46731190509573) (lf 954870335466537012) (lf 46731190509573) (lf 46731190509573)) (node (lf 136902151184565) (lf 9297969753449839362088) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101305045) (lf 801728703729385480) (lf 15101305045) (lf 15101305045)) (node (lf 8523849851) (lf 1044932980823097394) (lf 8523849851) (lf 8523849851))) (node (node (lf 8191210140627843104918) (lf 1135039060579942512) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14295834821) (lf 13422362682) (lf 14295834821) (lf 14295834821)) (node (lf 15369543845) (lf 855771899526365196) (lf 15369543845) (lf 15369543845)) (node (lf 3408145) (lf 97867541135396) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1089541) (lf 3318163) (lf 846777896827027504) (lf 1089541)) (node (lf 8560118009301034123400) (lf 1135043453861691408) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8781650092566125265038) (lf 8265096218100487585864) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735783) (lf 846777894545326094) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1140957195) (lf 13086703632) (lf 13960183888) (lf 1140957195)) (node (lf 1089970077883973778) (lf 10603675678) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 9076798002143725928598) (lf 1044951123838697520) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139104933028083) (lf 9003074038853966594068) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1237139) (lf 12885450816) (lf 1237139) (lf 1237139)) (node (lf 139101174472885) (lf 9371846801737359360040) (lf 139101174472885) (lf 139101174472885)) (node (lf 12986944728738600517712) (lf 846767998537875464) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1711436585663037532) (lf 134153036365940) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1466531) (lf 810734797835190288) (lf 1466531) (lf 1466531)) (node (lf 48933166948361) (lf 113263120072776) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129453998121) (lf 9002749775282748817420) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408159) (lf 104464611000356) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074117765) (lf 3309929) (lf 8560172052492199690288) (lf 11074117765)) (node (lf 11879669927) (lf 1116985074618007580) (lf 11879669927) (lf 11879669927)) (node (lf 16174948559) (lf 9372081032898448162936) (lf 16174948559) (lf 16174948559)) (node (lf 62129856946225) (lf 828750302298963988) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 113810124955783) (lf 1597468) (lf 127557308317776) (lf 113810124955783)) (node (lf 101716973740197) (lf 1144001175226892318) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777865) (lf 14966784056) (lf 1777865) (lf 1777865)) (node (lf 9298276040563618513108) (lf 11007164452) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14564139157) (lf 16644333688) (lf 14564139157) (lf 14564139157)) (node (lf 1581121) (lf 1116991671687921716) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 855787292420718600) (lf 1876163) (lf 1876163)) (node (lf 14093884496544365527102) (lf 1099009161700474990) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1324114368157466630) (lf 1080956277062172688) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 128107132035209) (lf 139652204838996) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835899593) (lf 846773496364531724) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244337) (lf 101166210285606) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7305658333200028598407) (lf 3252619) (lf 1098981675117740082) (lf 7305658333200028598407)) (node (lf 12819161231) (lf 109955995090972) (lf 12819161231) (lf 12819161231)) (node (lf 102762089264516544363790356) (lf 116011094409236) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192074417) (lf 846767999343181844) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10035389090457605750796) (lf 954870333990141982) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 134702322458773) (lf 9371900839435329765406) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827019) (lf 6124949611188743929864) (lf 1827019) (lf 1827019)) (node (lf 13872496543863466164312) (lf 1062942981286101034) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10671579275) (lf 139651063988282) (lf 10671579275) (lf 10671579275)) (node (lf 106115557105825) (lf 9298086853637220974644) (lf 106115557105825) (lf 106115557105825)) (node (lf 7047258149) (lf 846754804666581004) (lf 7047258149) (lf 7047258149)) (node (lf 3293443) (lf 9002776810074652622884) (lf 3293443) (lf 3293443))) (node (node (lf 26940786647049) (lf 13422362640) (lf 26940786647049) (lf 26940786647049)) (node (lf 15906463941) (lf 1008916274136809530) (lf 15906463941) (lf 15906463941)) (node (lf 7449960491) (lf 855787292689154060) (lf 7449960491) (lf 7449960491)) (node (lf 3506497) (lf 9002803834970951778346) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 104465013653546) (lf 1335429)) (node (lf 128104984289445) (lf 1144019866924613648) (lf 128104984289445) (lf 128104984289445)) (node (lf 61028331806735) (lf 8855365002464456196160) (lf 61028331806735) (lf 61028331806735)) (node (lf 16980517101) (lf 828750301896310798) (lf 16980517101) (lf 16980517101))) (node (node (lf 5033287691) (lf 3473791) (lf 882809993186279486) (lf 5033287691)) (node (lf 62126769446929) (lf 92369580261406) (lf 62126769446929) (lf 62126769446929)) (node (lf 1777863) (lf 14966620196) (lf 1777863) (lf 1777863)) (node (lf 68727597867123) (lf 846777894947979284) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10182981059645553156100) (lf 1116991674574110772) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12953526441) (lf 116559507521576) (lf 12953526441) (lf 12953526441)) (node (lf 16980353237) (lf 1044923083607834632) (lf 16980353237) (lf 16980353237)) (node (lf 17114833147) (lf 103366442352696) (lf 17114833147) (lf 17114833147))) (node (node (lf 12953329823) (lf 98959536390160) (lf 12953329823) (lf 12953329823)) (node (lf 8412670170696942895236) (lf 16107044922) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040927463) (lf 1062937482385784844) (lf 16040927463) (lf 16040927463)) (node (lf 3178773) (lf 8707691955289546227748) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630585349) (lf 3473761) (lf 101166881374256) (lf 4630585349)) (node (lf 15771984011) (lf 810734797835190300) (lf 15771984011) (lf 15771984011)) (node (lf 62127843434569) (lf 9298276015816687157320) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114734831) (lf 1044938477173276686) (lf 17114734831) (lf 17114734831))) (node (node (lf 1946296333) (lf 123158389325840) (lf 15570796648) (lf 1946296333)) (node (lf 31339638579237) (lf 116558836432926) (lf 31339638579237) (lf 31339638579237)) (node (lf 8120901717) (lf 14966718512) (lf 8120901717) (lf 8120901717)) (node (lf 139104664576181) (lf 765702107344224292) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10671546503) (lf 13826023502) (lf 10671546503) (lf 10671546503)) (node (lf 16912982196) (lf 9372026945722454507560) (lf 16912982196) (lf 16912982196)) (node (lf 1013431976714764496) (lf 846770197561163784) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 139104664527037) (lf 1062957274937262148) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 99517145063557) (lf 900806791724777488) (lf 99517145063557) (lf 99517145063557)) (node (lf 99135164195684672269221896) (lf 138551887888456) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807456308923179341512744) (lf 8560036924712169029644) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178789) (lf 9003074047650059616292) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221798021) (lf 3162479) (lf 114361021104176) (lf 13221798021)) (node (lf 12819243175) (lf 1116991671687872540) (lf 12819243175) (lf 12819243175)) (node (lf 16174948553) (lf 116011094310920) (lf 16174948553) (lf 16174948553)) (node (lf 62129722695761) (lf 1062937482922655764) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9346855575561) (lf 116561319460892) (lf 130857453863016) (lf 9346855575561)) (node (lf 134702859460787) (lf 8855301933377975222302) (lf 134702859460787) (lf 134702859460787)) (node (lf 761883) (lf 127557510332520) (lf 761883) (lf 761883)) (node (lf 9298262528114529304756) (lf 828753601639153702) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14564139145) (lf 16913031292) (lf 14564139145) (lf 14564139145)) (node (lf 175926223028280) (lf 7822284277342989189172) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892547) (lf 1062952875280138248) (lf 1892547) (lf 1892547)) (node (lf 140204578824383) (lf 6789149506826970382372) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1384489) (lf 12080021520) (lf 1384489) (lf 1384489)) (node (lf 8560226109437932765320) (lf 139653010145376) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803241) (lf 8560081960708442816524) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506485) (lf 1044938478783889446) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9740205138888510980100) (lf 3449251) (lf 9003074055346641010738) (lf 9740205138888510980100)) (node (lf 855780697633505422) (lf 138546787074076) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 9003002018649834406084) (lf 122607358967856) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057660081) (lf 8707628896098669903892) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1543675923) (lf 1135014319085289502) (lf 1543675923) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 9150666011339979096094) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056403) (lf 8559919828922833928200) (lf 2056403) (lf 2056403)) (node (lf 13872496542763149099064) (lf 828759099197292592) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1279072873654468628) (lf 1117002671837872200) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 869299194305118368) (lf 9371900851529957670964) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7852564549) (lf 6493920523659648335884) (lf 7852564549) (lf 7852564549)) (node (lf 3178761) (lf 846773497975144484) (lf 3178761) (lf 3178761))) (node (node (lf 57727112224777) (lf 16107044880) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027366541) (lf 1144027563506122810) (lf 14027366541) (lf 14027366541)) (node (lf 15906726059) (lf 1062952875548573708) (lf 15906726059) (lf 15906726059)) (node (lf 3195205) (lf 7010564482205951082538) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335431) (lf 3424597) (lf 9003074050948594499626) (lf 1335431)) (node (lf 101716705222793) (lf 1135020364117164048) (lf 101716705222793) (lf 101716705222793)) (node (lf 100949364644900102929465358) (lf 9371900858127027437632) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826572574827) (lf 846766899428884494) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 13624254603) (lf 107212987154448) (lf 936856487249707076) (lf 13624254603)) (node (lf 16174817457) (lf 810734798238023710) (lf 16174817457) (lf 16174817457)) (node (lf 2023635) (lf 14161362986) (lf 2023635) (lf 2023635)) (node (lf 68727597867061) (lf 882808890990297108) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12147925125) (lf 1144013272338382900) (lf 12147925125) (lf 12147925125)) (node (lf 1116998273120764072) (lf 138549740404776) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1040479) (lf 6125057697579801018376) (lf 1040479) (lf 1040479)) (node (lf 17114816747) (lf 1098979474886524984) (lf 17114816747) (lf 17114816747))) (node (node (lf 123158188531870) (lf 109955994845200) (lf 123158188531870) (lf 123158188531870)) (node (lf 15503794375) (lf 109964048269376) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 6493992581253686394892) (lf 16040911047) (lf 16040911047)) (node (lf 3326229) (lf 936852087592583204) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483200005) (lf 3162467) (lf 1062952877964492848) (lf 2483200005)) (node (lf 7315267627) (lf 1080950779503951900) (lf 7315267627) (lf 7315267627)) (node (lf 62127843434513) (lf 9298276019115222040654) (lf 62127843434513) (lf 62127843434513)) (node (lf 140203773452495) (lf 12617629710) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 17043571204107) (lf 136352529055760) (lf 15973449838) (lf 17043571204107)) (node (lf 64324987412517) (lf 138549069316126) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101272277) (lf 1098994319501459506) (lf 15101272277) (lf 15101272277)) (node (lf 139104933028021) (lf 103365100175396) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10805764233) (lf 15033720928) (lf 10805764233) (lf 10805764233)) (node (lf 69823350956091) (lf 113261777895476) (lf 69823350956091) (lf 69823350956091)) (node (lf 1013431976446263456) (lf 7231916385199915925512) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1139548161054703804) (lf 1098992669026058320) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1026913085091496068) (lf 1116979577059786768) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 128106595147973) (lf 131955220676686) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803303) (lf 846770197829599244) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211559) (lf 846770199574429734) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9597689991) (lf 3375473) (lf 130853695766576) (lf 9597689991)) (node (lf 16040583345) (lf 13422362652) (lf 16040583345) (lf 16040583345)) (node (lf 696403) (lf 950360685840629772) (lf 696403) (lf 696403)) (node (lf 13577312605488510992432) (lf 6493992585651732906004) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 44531361898505) (lf 810737553727979550) (lf 44531361898505) (lf 44531361898505)) (node (lf 103916265447589) (lf 8855337962174994251806) (lf 103916265447589) (lf 103916265447589)) (node (lf 614427) (lf 1827004) (lf 614427) (lf 614427)) (node (lf 16712130803) (lf 1098969579281874982) (lf 16712130803) (lf 16712130803))) (node (node (lf 972878684649324680) (lf 123156241842234) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 106115691421881) (lf 9298023803242437673012) (lf 106115691421881) (lf 106115691421881)) (node (lf 1925283) (lf 8560145008904202862600) (lf 1925283) (lf 1925283)) (node (lf 1148555359906676926) (lf 91270471270436) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 57727112241189) (lf 927840484519739408) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 138555109113976) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063144) (lf 7010564465713276665868) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3391803) (lf 107763280150566) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740205152083120300036) (lf 3219847) (lf 882808893406216248) (lf 9740205152083120300036)) (node (lf 1071961176731336846) (lf 1144019866924613660) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 9003002017000365523092) (lf 950356289404665892) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367919390896) (lf 6789194534027151147028) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12013707411) (lf 11275624488) (lf 12013707411) (lf 12013707411)) (node (lf 35737953542185) (lf 9372080983420424912926) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056347) (lf 846754804398145544) (lf 2056347) (lf 2056347)) (node (lf 136904835801273) (lf 1044931881311469616) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10551960965571011592206) (lf 1080980469741125716) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1614019) (lf 9371954894725486215220) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 81373255860236) (lf 16443580645) (lf 16443580645)) (node (lf 3326217) (lf 9002803831672416895012) (lf 3326217) (lf 3326217))) (node (node (lf 57728185999369) (lf 113254932627472) (lf 57728185999369) (lf 57728185999369)) (node (lf 15906611397) (lf 1117015860944044090) (lf 15906611397) (lf 15906611397)) (node (lf 16846250155) (lf 8707718963693170966540) (lf 16846250155) (lf 16846250155)) (node (lf 3342661) (lf 846777896424374314) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597579) (lf 3424599) (lf 7010564485504485965872) (lf 1597579)) (node (lf 6789194545579406164104) (lf 1144037459110920208) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 131405666967695) (lf 9298276011418640646208) (lf 131405666967695) (lf 131405666967695)) (node (lf 13503521126143666995278) (lf 846770197963816974) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 13624500363) (lf 1335312) (lf 13154877508) (lf 13624500363)) (node (lf 11289668610479358230546) (lf 8264952079822667284510) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1826967) (lf 950363986791481392) (lf 1826967) (lf 1826967)) (node (lf 112434676557187077582389300) (lf 1098981673104474132) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 954862087049461892) (lf 548922) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11585104751532957909018) (lf 8265006128515753967656) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2089183) (lf 8560027915313891016712) (lf 2089183) (lf 2089183)) (node (lf 1711436586065756268) (lf 114361827065936) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 417827) (lf 136347495137296) (lf 417827) (lf 417827)) (node (lf 8486430125394151096454) (lf 131954281152576) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 7010501415318493364236) (lf 1908841) (lf 1908841)) (node (lf 3473693) (lf 1098981674178215972) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10000343173) (lf 3342691) (lf 8707718983484380266544) (lf 10000343173)) (node (lf 3288637453) (lf 810740295393411100) (lf 3288637453) (lf 3288637453)) (node (lf 62128917192721) (lf 9298239993616737894484) (lf 62128917192721) (lf 62128917192721)) (node (lf 9372026984762366017742) (lf 747685509006147604) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10671480971) (lf 107212987154460) (lf 129755123646526) (lf 10671480971)) (node (lf 64325255864341) (lf 1008893184392511518) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101272265) (lf 116011094704184) (lf 15101272265) (lf 15101272265)) (node (lf 139104664461525) (lf 1044925284241702948) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12416458901) (lf 16107462768) (lf 12416458901) (lf 12416458901)) (node (lf 17114341567) (lf 136351522422836) (lf 17114341567) (lf 17114341567)) (node (lf 106994141370981130044981282) (lf 846774595607740424) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1139544861982818492) (lf 15570567272) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1324080283297005574) (lf 11274616848) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 114912455598217) (lf 123159530176596) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835915945) (lf 9002776796880513089548) (lf 136904835915945) (lf 136904835915945)) (node (lf 3326247) (lf 96768163708966) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208351879) (lf 3506545) (lf 9002839868166017318962) (lf 11208351879)) (node (lf 16040419495) (lf 16107044892) (lf 16040419495) (lf 16040419495)) (node (lf 1728659) (lf 1098994316951322636) (lf 1728659) (lf 1728659)) (node (lf 13577312604388730732592) (lf 7010501419716539875348) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 44533509398541) (lf 89620801339422) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702591025317) (lf 9150512888952648220702) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810643) (lf 15839518828) (lf 1810643) (lf 1810643)) (node (lf 17114783975) (lf 828755800662409258) (lf 17114783975) (lf 17114783975))) (node (node (lf 2080612379) (lf 136350381572154) (lf 2080612379) (lf 2080612379)) (node (lf 106115691389089) (lf 8265042163909842763828) (lf 106115691389089) (lf 106115691389089)) (node (lf 8929278100447367282850) (lf 127552476479496) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 846770199440212004) (lf 3187075) (lf 3187075))) (node (node (lf 31338833174537) (lf 1135006070465789968) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663115) (lf 927847081589604410) (lf 1663115) (lf 1663115)) (node (lf 9150666052578913616040) (lf 8560117989505461846028) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3375425) (lf 6789194546121779052586) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11342520453) (lf 3441021) (lf 1071960077756121144) (lf 11342520453)) (node (lf 3288670225) (lf 1008922871206674460) (lf 3288670225) (lf 3288670225)) (node (lf 679959) (lf 950360687451242532) (lf 679959) (lf 679959)) (node (lf 7852679219) (lf 9002803822876323872788) (lf 7852679219) (lf 7852679219))) (node (node (lf 1220629) (lf 954870334661230632) (lf 1220629) (lf 1220629)) (node (lf 1405158271937314856) (lf 7600869298665473605672) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 6510321693) (lf 738678308946083848) (lf 6510321693) (lf 6510321693)) (node (lf 9187586568371679461560) (lf 828760198708920370) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 105014166282395) (lf 1135030264486920288) (lf 105014166282395) (lf 105014166282395)) (node (lf 11953940565910847266882) (lf 9298276004821570879540) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15906676933) (lf 792721504743063564) (lf 15906676933) (lf 15906676933)) (node (lf 3162383) (lf 7010564478907416199204) (lf 3162383) (lf 3162383))) (node (node (lf 128104447402149) (lf 138546787074064) (lf 128104447402149) (lf 128104447402149)) (node (lf 1062970472298791108) (lf 1135043453861691450) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 68727060930667) (lf 127552744914956) (lf 68727060930667) (lf 68727060930667)) (node (lf 3490121) (lf 101166478721066) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 1106053) (lf 3440975) (lf 1071960076816597034) (lf 1106053)) (node (lf 128104447402121) (lf 1080969471201902608) (lf 128104447402121) (lf 128104447402121)) (node (lf 1062970472298741900) (lf 8855337980866691924032) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16980484331) (lf 738678309348737038) (lf 16980484331) (lf 16980484331))) (node (node (lf 1006739467) (lf 3383707) (lf 9003074058645175894072) (lf 1006739467)) (node (lf 35737416572945) (lf 1144050653250650140) (lf 35737416572945) (lf 35737416572945)) (node (lf 103367511432038938879508502) (lf 1098994318561935396) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846315699) (lf 8707664924895688933396) (lf 16846315699) (lf 16846315699))) (node (node (lf 46732801187861) (lf 1008905283517022260) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622761) (lf 9371756729744811786280) (lf 12416622761) (lf 12416622761)) (node (lf 1843421) (lf 828750301493657608) (lf 1843421) (lf 1843421)) (node (lf 8389615675) (lf 1062947379332612146) (lf 8389615675) (lf 8389615675))) (node (node (lf 8191210140627843104910) (lf 1144046259834699888) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125908377215173) (lf 13825065018) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449944167) (lf 882793497290637324) (lf 7449944167) (lf 7449944167)) (node (lf 3457297) (lf 846777896021721124) (lf 3457297) (lf 3457297)))) (node (node (node (lf 872488965) (lf 3375457) (lf 8560118009296671146032) (lf 872488965)) (node (lf 8560118009301034107016) (lf 1144050653250650128) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8781650092016033906830) (lf 8855392028460266979400) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192058063) (lf 7010591488410552565774) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1946263563) (lf 107215269134352) (lf 1062977068025610344) (lf 1946263563)) (node (lf 1089970077883973778) (lf 105563719991326) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1777753) (lf 1044957720908464176) (lf 1777753) (lf 1777753)) (node (lf 136905641320661) (lf 129752305074196) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1302679) (lf 13087801408) (lf 1302679) (lf 1302679)) (node (lf 12886450356) (lf 8855364989270316662824) (lf 12886450356) (lf 12886450356)) (node (lf 1585320401457348696) (lf 8560036922513145774088) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 139105067245805) (lf 1540256) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3557105701) (lf 10603446288) (lf 3557105701) (lf 3557105701)) (node (lf 57729259970569) (lf 123158724870216) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 90169349013516) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473695) (lf 107763145932836) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221601413) (lf 3342697) (lf 8707746005082144538672) (lf 13221601413)) (node (lf 12819243179) (lf 12080021532) (lf 12819243179) (lf 12819243179)) (node (lf 123709085573321) (lf 1004392885984198664) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856913489) (lf 103364831641620) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13892706439) (lf 10939219996) (lf 130855843250256) (lf 13892706439)) (node (lf 134702591025331) (lf 7379562407478526738462) (lf 134702591025331) (lf 134702591025331)) (node (lf 2040025) (lf 116011631607876) (lf 2040025) (lf 2040025)) (node (lf 9298276040563618513076) (lf 765703206855852070) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12416458889) (lf 16643981379) (lf 12416458889) (lf 12416458889)) (node (lf 35738356228145) (lf 1144013269854797876) (lf 35738356228145) (lf 35738356228145)) (node (lf 1876131) (lf 882808890184990728) (lf 1876131) (lf 1876131)) (node (lf 14093884494345342271550) (lf 16375873652) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 11342766215) (lf 1116985074618007568) (lf 11342766215) (lf 11342766215)) (node (lf 128107668906121) (lf 131956428636256) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835899561) (lf 7010555458514021908492) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309873) (lf 855787294433984550) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122313) (lf 3375481) (lf 12617924658) (lf 1122313)) (node (lf 16040583335) (lf 123151745237020) (lf 16040583335) (lf 16040583335)) (node (lf 102762974726248130400632852) (lf 116009483894820) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507191877809) (lf 6494019607249497178132) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10035389090457605750792) (lf 1008895937332641822) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 6936804533563976614036) (lf 8855446048566051340318) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056415) (lf 6493884492663606050824) (lf 2056415) (lf 2056415)) (node (lf 13872496543863466164280) (lf 1098971778305130538) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 86871821664394) (lf 1008913531800387648) (lf 86871821664394) (lf 86871821664394)) (node (lf 106115288670369) (lf 8265096207105371308084) (lf 106115288670369) (lf 106115288670369)) (node (lf 7852630117) (lf 720657313635139596) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 93469494558756) (lf 3318163) (lf 3318163))) (node (node (lf 57727649128485) (lf 13825064976) (lf 57727649128485) (lf 57727649128485)) (node (lf 13624713357) (lf 1117002666804314170) (lf 13624713357) (lf 13624713357)) (node (lf 16040960235) (lf 882808890453426188) (lf 16040960235) (lf 16040960235)) (node (lf 3522881) (lf 96768432144426) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3293521) (lf 8707746001783609655338) (lf 1597573)) (node (lf 101716168319113) (lf 1117002666804314128) (lf 101716168319113) (lf 101716168319113)) (node (lf 61028197556295) (lf 9371873836529263165504) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980484325) (lf 1062937482520002574) (lf 16980484325) (lf 16980484325))) (node (node (lf 9597722763) (lf 3506559) (lf 1044939579771912254) (lf 9597722763)) (node (lf 11216124835161333628944) (lf 756691602709479454) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 2023641) (lf 116011094556710) (lf 2023641) (lf 2023641)) (node (lf 68727329415253) (lf 8707691946493453205524) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12147925139) (lf 1116999922052169780) (lf 12147925139) (lf 12147925139)) (node (lf 136902151184553) (lf 123156577386536) (lf 136902151184553) (lf 136902151184553)) (node (lf 2072797) (lf 1062937482117349384) (lf 2072797) (lf 2072797)) (node (lf 16980599027) (lf 855785095008075832) (lf 16980599027) (lf 16980599027))) (node (node (lf 15100813471) (lf 229392) (lf 15100813471) (lf 15100813471)) (node (lf 1630279) (lf 16643981370) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 1098966279404814348) (lf 16577798375) (lf 16577798375)) (node (lf 3195157) (lf 9002839860469435924516) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409392645) (lf 3490145) (lf 882808892869345328) (lf 1409392645)) (node (lf 128654337392778) (lf 10603446300) (lf 128654337392778) (lf 128654337392778)) (node (lf 44535523123217) (lf 8855392031758801862734) (lf 44535523123217) (lf 44535523123217)) (node (lf 16175194319) (lf 1062952875682791438) (lf 16175194319) (lf 16175194319))) (node (node (lf 9887580933094851559428) (lf 131952334995472) (lf 1071986466303623276) (lf 9887580933094851559428)) (node (lf 31339638579221) (lf 123155906297886) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510288969) (lf 950360688390766642) (lf 6510288969) (lf 6510288969)) (node (lf 134706483601589) (lf 792723705108496420) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10805764245) (lf 14228414548) (lf 10805764245) (lf 10805764245)) (node (lf 138551351550132) (lf 12080070708) (lf 138551351550132) (lf 138551351550132)) (node (lf 8302034753247350751392) (lf 6567833598545164107784) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 139104664395965) (lf 13154648132) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 125906229469349) (lf 927828389891653648) (lf 125906229469349) (lf 125906229469349)) (node (lf 99135754527523827993837576) (lf 139651399532616) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 108807751456828358694338600) (lf 91268860657676) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195173) (lf 129753378816036) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1006706695) (lf 3244399) (lf 127555160834096) (lf 1006706695)) (node (lf 11879637135) (lf 1144013269854748700) (lf 11879637135) (lf 11879637135)) (node (lf 16175079633) (lf 122608164077576) (lf 16175079633) (lf 16175079633)) (node (lf 62129722695729) (lf 1098966279941685268) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 26939175854093) (lf 123158389325852) (lf 134155988795496) (lf 26939175854093)) (node (lf 99517816152213) (lf 9150449838557864919070) (lf 99517816152213) (lf 99517816152213)) (node (lf 680011) (lf 129756533588076) (lf 680011) (lf 680011)) (node (lf 9298276040562678857908) (lf 103365234393126) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 828750302433935496) (lf 17046986878) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 175926223028272) (lf 8265006135112823734324) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892515) (lf 1071960074534895624) (lf 1892515) (lf 1892515)) (node (lf 140204310388927) (lf 846768000416923684) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 26940786663461) (lf 98959939239952) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262138234951729288) (lf 136355548954736) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789159081) (lf 9002803818478277361676) (lf 132506789159081) (lf 132506789159081)) (node (lf 3178809) (lf 1071960076548161574) (lf 3178809) (lf 3178809)))) (node (node (node (lf 79791760605864921497911300) (lf 3473785) (lf 129754318340146) (lf 79791760605864921497911300)) (node (lf 1071961176731369638) (lf 139646432919580) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 8117540287063797563540) (lf 14161510560) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132506789224625) (lf 9002776801278559600660) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3422724115) (lf 1144021518340046878) (lf 3422724115) (lf 3422724115)) (node (lf 9002857884217955877012) (lf 9298239963929923944478) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728667) (lf 8707493781512778776584) (lf 1728667) (lf 1728667)) (node (lf 136905775554793) (lf 103365905481776) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1279072873654468620) (lf 1135017070347386952) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 869299194036617376) (lf 8855446060660679245876) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7852564517) (lf 846758103201513484) (lf 7852564517) (lf 7852564517)) (node (lf 3211529) (lf 7010555471708161441828) (lf 3211529) (lf 3211529))) (node (node (lf 31339370061833) (lf 16643981328) (lf 31339370061833) (lf 31339370061833)) (node (lf 15906611409) (lf 1008922871206674490) (lf 15906611409) (lf 15906611409)) (node (lf 16846282987) (lf 1071960074803331084) (lf 16846282987) (lf 16846282987)) (node (lf 3227973) (lf 8707664936990316838954) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597575) (lf 3490133) (lf 129753781469226) (lf 1597575)) (node (lf 128105521225897) (lf 1117009263874179088) (lf 128105521225897) (lf 128105521225897)) (node (lf 100949364644900102929432590) (lf 8855446067257749012544) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826572574823) (lf 7010501416418004992014) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10403045515) (lf 98966985670672) (lf 1044942878306795588) (lf 10403045515)) (node (lf 132504104607913) (lf 7084360459103108497438) (lf 132504104607913) (lf 132504104607913)) (node (lf 1728663) (lf 950360688256548912) (lf 1728663) (lf 1728663)) (node (lf 66528305913909) (lf 936852086518841364) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14295408773) (lf 1144021519816441908) (lf 14295408773) (lf 14295408773)) (node (lf 34638576115755) (lf 139649252048936) (lf 34638576115755) (lf 34638576115755)) (node (lf 778271) (lf 6493992579054663139336) (lf 778271) (lf 778271)) (node (lf 1144052860663513322) (lf 12349341752) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 303139) (lf 113254932381712) (lf 303139) (lf 303139)) (node (lf 13490512007) (lf 113262583201856) (lf 13490512007) (lf 13490512007)) (node (lf 16577781927) (lf 6567779557548658819084) (lf 16577781927) (lf 16577781927)) (node (lf 3375389) (lf 1044938478649671716) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630683653) (lf 3195235) (lf 1098981674983522352) (lf 4630683653)) (node (lf 2885984269) (lf 1116979577059786780) (lf 2885984269) (lf 2885984269)) (node (lf 62128917192777) (lf 9298167936022699835476) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718439) (lf 8707718964792682594318) (lf 17114718439) (lf 17114718439))) (node (node (lf 17043571204103) (lf 138551552344080) (lf 16376103028) (lf 17043571204103)) (node (lf 64324987412501) (lf 139648580960286) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564368585) (lf 1099000916571226162) (lf 14564368585) (lf 14564368585)) (node (lf 136905641205973) (lf 855774099891798052) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12416458903) (lf 15033172035) (lf 12416458903) (lf 12416458903)) (node (lf 69823350956063) (lf 116560312827956) (lf 69823350956063) (lf 69823350956063)) (node (lf 843877) (lf 7674638242969750470664) (lf 843877) (lf 843877)) (node (lf 1139548161054572732) (lf 13959954512) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 8412526037914533249156) (lf 1134993975837704208) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128107132035271) (lf 136353267253326) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789404873) (lf 7010528436916257636364) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227943) (lf 6789194543922755797030) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208302727) (lf 3408241) (lf 134152230699056) (lf 11208302727)) (node (lf 16040468623) (lf 13825064988) (lf 16040468623) (lf 16040468623)) (node (lf 1745107) (lf 1004403881369075724) (lf 1745107) (lf 1745107)) (node (lf 111225344864161882050265136) (lf 6567779561946705330196) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 44533509398543) (lf 878300893987373086) (lf 44533509398543) (lf 44533509398543)) (node (lf 103916265447573) (lf 9150485867354883948574) (lf 103916265447573) (lf 103916265447573)) (node (lf 1007643) (lf 1062972120357503038) (lf 1007643) (lf 1007643)) (node (lf 17114800375) (lf 11141382182) (lf 17114800375) (lf 17114800375))) (node (node (lf 972878685320429704) (lf 123158389325882) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 106115691421873) (lf 9371810779537410097204) (lf 106115691421873) (lf 106115691421873)) (node (lf 1990851) (lf 8707718961494147710984) (lf 1990851) (lf 1990851)) (node (lf 1148553160883421374) (lf 6494019616045590200356) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 31339370061863) (lf 1008905279020367888) (lf 31339370061863) (lf 31339370061863)) (node (lf 12175328513094792527882) (lf 139654620758136) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8855486620552901755048) (lf 8707664920497642422284) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3506491) (lf 127554489745446) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11342520455) (lf 3375485) (lf 936852088934760504) (lf 11342520455)) (node (lf 1071961176328683662) (lf 1008919572671741980) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 729159) (lf 1004399484933111844) (lf 729159) (lf 729159)) (node (lf 1085498367650955440) (lf 846773496901402644) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12013723795) (lf 13087604776) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023605) (lf 98967321215016) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956932425629850) (lf 720657313366704136) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1121531563521933528) (lf 1062946279820984368) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10551960982613777399830) (lf 1080980471888609364) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630403) (lf 9150666023434607001652) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 738678309214519308) (lf 15638241477) (lf 15638241477)) (node (lf 3178765) (lf 96768029491236) (lf 3178765) (lf 3178765))) (node (node (lf 97318121824421) (lf 123151745237008) (lf 97318121824421) (lf 97318121824421)) (node (lf 14832672909) (lf 1117024657037197370) (lf 14832672909) (lf 14832672909)) (node (lf 15772246187) (lf 104463000387596) (lf 15772246187) (lf 15772246187)) (node (lf 3408201) (lf 8560118005998136262698) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1335443) (lf 3359067) (lf 8707664940288851722288) (lf 1335443)) (node (lf 8560118009301034123428) (lf 1117024657037197328) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8781650092566125297862) (lf 8855365006862502707272) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735787) (lf 6567833601843698991118) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7453250302387237781643) (lf 548880) (lf 1044949475376562256) (lf 7453250302387237781643)) (node (lf 11289920812058490978322) (lf 8855247890182446678046) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 2023623) (lf 1004407182319927344) (lf 2023623) (lf 2023623)) (node (lf 112434528969722038816768052) (lf 12617678868) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1237015) (lf 1597498) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957843482) (lf 8855301938875533361192) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1826975) (lf 8707601867903835865096) (lf 1826975) (lf 1826975)) (node (lf 1711436586065756252) (lf 127555966599272) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1351843) (lf 138546786828304) (lf 1351843) (lf 1351843)) (node (lf 1646665) (lf 136352327729216) (lf 1646665) (lf 1646665)) (node (lf 62129454227529) (lf 7231862344203410636812) (lf 62129454227529) (lf 62129454227529)) (node (lf 3490077) (lf 12617809956) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074084997) (lf 3178857) (lf 9002866888664269963312) (lf 11074084997)) (node (lf 7315267621) (lf 11274616860) (lf 7315267621) (lf 7315267621)) (node (lf 12396716465226540187664) (lf 9298276022413756923988) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1974385) (lf 765699907515662356) (lf 1974385) (lf 1974385))) (node (node (lf 113810124955787) (lf 107213658325020) (lf 134153170223166) (lf 113810124955787)) (node (lf 64324987297813) (lf 1080950779504181278) (lf 64324987297813) (lf 64324987297813)) (node (lf 16711950553) (lf 1098994319904112696) (lf 16711950553) (lf 16711950553)) (node (lf 139104664461493) (lf 1062939682751217700) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14563942549) (lf 16107044931) (lf 14563942549) (lf 14563942549)) (node (lf 140200686117023) (lf 138550545711156) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892581) (lf 846777894142672904) (lf 1892581) (lf 1892581)) (node (lf 2089087) (lf 1071986464424575084) (lf 2089087) (lf 2089087))) (node (node (lf 1324114368224616482) (lf 864783491727163408) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 128107668906181) (lf 131955623329876) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108608430249) (lf 93467883945996) (lf 128108608430249) (lf 128108608430249)) (node (lf 3162411) (lf 846774597621006374) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355835527) (lf 3539313) (lf 101167015591986) (lf 13355835527)) (node (lf 12819193999) (lf 16643981340) (lf 12819193999) (lf 12819193999)) (node (lf 1744981) (lf 14161117196) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 7231862348601457147924) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 44533509398537) (lf 107212987383838) (lf 44533509398537) (lf 44533509398537)) (node (lf 103915996881045) (lf 8265096195010743402526) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810635) (lf 16376389748) (lf 1810635) (lf 1810635)) (node (lf 1144050661371822310) (lf 103365502828586) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 3959660571) (lf 136352529055802) (lf 3959660571) (lf 3959660571)) (node (lf 106115691323553) (lf 8855337974269622157364) (lf 106115691323553) (lf 106115691323553)) (node (lf 1876069) (lf 129751499767816) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 7010528450110397169700) (lf 3195139) (lf 3195139))) (node (node (lf 57728185999399) (lf 1144013269854748688) (lf 57728185999399) (lf 57728185999399)) (node (lf 15772278987) (lf 1144019866924613690) (lf 15772278987) (lf 15772278987)) (node (lf 7449976939) (lf 8707691942095406694412) (lf 7449976939) (lf 7449976939)) (node (lf 3408193) (lf 846773498377797674) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13490004101) (lf 3473789) (lf 1098981675520393272) (lf 13490004101)) (node (lf 7583703081) (lf 1117009263874179100) (lf 7583703081) (lf 7583703081)) (node (lf 778263) (lf 1004403882979688484) (lf 778263) (lf 778263)) (node (lf 16577896691) (lf 96766955749396) (lf 16577896691) (lf 16577896691))) (node (node (lf 46731190509587) (lf 12080930868) (lf 46731190509587) (lf 46731190509587)) (node (lf 1405189058262892584) (lf 7822230227550390878248) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 8389369941) (lf 747685508200841224) (lf 8389369941) (lf 8389369941)) (node (lf 1121531562716496056) (lf 103366039699506) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 88521357582479) (lf 1117024659922944112) (lf 88521357582479) (lf 88521357582479)) (node (lf 11953940559313576148996) (lf 9372062981116543303732) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676901) (lf 801728703997820940) (lf 15906676901) (lf 15906676901)) (node (lf 3293455) (lf 8560090981101837107236) (lf 3293455) (lf 3293455))) (node (node (lf 101716705222823) (lf 139646432919568) (lf 101716705222823) (lf 101716705222823)) (node (lf 990906280788394124) (lf 1144052852273938490) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 8389533805) (lf 9003074034455920082956) (lf 8389533805) (lf 8389533805)) (node (lf 3244363) (lf 882808892466692138) (lf 3244363) (lf 3244363)))))))
set_option maxRecDepth 524288 in
private def p34039 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x204a918c1070a021a5c8be522f90f621a2916c79f10622202409c7050da611542568693102548ae38392298d2a1c7a8fcd1f90dc943ae8758176a44f12ec0a9520f8a3a483a912c4550d26119a911c6d3066a466a8b2d16506a1458e8b1834ea443033c1a7521f81fa05b290ec4bb23b9204e2338813102e21ec41888691112220437287410c821c6a90dc5b310d1486628884b109f645da3eac87b0fa9485e31992149037221c40d8486a42b1b6c36e855c88e312ec23852138a32114425e852c8fcf1fa43f35211911a202642d8808a41f1c343a9520d851a0d4a905c6950dd1482625884fd0a4d481e3a191a30a4d481608c8470a40712cc900c5a10dd5148e25784370a4547fe2c985d6a3fb435401151fb8e1e1cda8fcc481076147de283844f0a5947d62e091f10ab947ce19d836ca3e3180c3888732a3df15e40d9518182ba1c1419c915b82da456c8c051ed895e10e429251eb8a1a11c28e1c7dd0fca221c41887a3105e470c0bb514388ae450a3d5c7e90f5547a67868f2505763ad28f3c4f50e6d479636c86d50ab9459e8b38176a2c7458c44251e38a3a0cfc0c284f50ea546be8d787a2a3c31c54389855ca3bf116c3898688a3bb115c2858470a3b7115c238446d870a11b28ecc5730c21475e22b846ca3ab20c441751d381ea0a828e8c15f02d9473e198834ea39b14741a091cb8c5a1d5a8e4c51d06821d4a8bac5c122e9471e3d18887238b1f741a7476b8b1a15cc3b551c388f6149a8e0d0671f3e3a7c15691bf827a42028dec6a70d6e46ee31986370ab946e635486b90ab946de3168750a36b1c0c38f517d88aa45f28d9c5750d991896383871e8c3f187c312855ca363131c0a951ad8a2a46b28d7c887104d460628a9180a35b149c413888723031e8c4429180a33314548cc51838a06460a8cec519233946ae86b91a9869a469e41788310fc9469626185cb0dfd468e41391a1910e22128cfc50f0c1a1ce28c1c3372305467625c85050a61466e3a18885110e1f741a6519989f645848c3887908f221ec4148526a2ff14648bf519790f621e28cac517066605840bb519390fa205423351919052435a8c7c71f231b43f486b517b898e0c448bd481590da20528c5c501231311542548467220a435a8c3c5150e0a45843a1918590f221ec44451838a2a1c148b0887910f61e94444918182ee12143a1517f897e45b28bec467102a21b43cd816ca2f706340938152a2f316343a851778e3e149c87ed0fd10f145d636b851d0b6a157438a861f0ea117c622b86b70be215728b9c6a50d6215723d4c8310f5145c687f816ca2df21ec3cc516d8a1214c28b5c6e922d320bc4188870a2cf0d348b2c7a322c7221c3ee51618e0a1c7a8afc16d22bb1e8c8adc8870f2d456636b86bb22af12e437d515582ca06128a9c50b070a11ba3d9c06f0f6621cc3b645998b32165c25240638342166403151518ae617528a5c1a32295453e33a85d4a29b17b48a5c093045d06fe2c581bea293128c0aa51478cd615cc2c982030ba90b4e0d282d2a28b160436342d381ea0b4c15351438a0a11c20dfc19703a206fa1c1c37107051fce41287f2a283449c3d6513f87d20fec27b513d872e008a89dc37108c20e0289cc3331525434e0d290d290c7012c235811c8ed7197c2eb406380c6072a380c76b10c51be637c848f0e01210e4328842a26f179c308477990ea1de289ac50f0e6d1d6e3ad80048ebf1d7c00251338afe1842891d123051d44c61b8856d08c20e0a897c19f00920b7c0dc47c987ea0f9427b473d90e61f2239ac73509c21cf2896c05f09491a861b883830d4244ae3f8886190a221823aec0ef0cfa06743f5875d0f920a7a894c19f008a06c288ec19f2239449e43987b28f6f067c0268585036d1d8e3b187b6907b14f43b5883ca24b17a42f584f6a2471ecc43987c2a23f067c88f47c190ea1f0214ec0ef05391efe3e488730f9d1e4e1ba804d0b0a0e323b3c589033206fa203c10b0ece1e4a1e9c8730f7d000e0ce81df07a6000c14f4401880e137c20051218ef61fbe43287ee8bef067c0268585036902762fb809d045d0a9e34182a6a23f160c34182a7001606e241cc763107214f288ec2a10546002c2a181b88383066c02981c0a237221c3d151198afa1cca618caed143e02e46184a1793b6285c34d8a248ff701441e945dd90b61fea2edc5dd0a7e176a88bc51908ae12d42524d1d83b6073c68e51158a3212fc29851138a3610927a4c199032e066c7a443bf812602c21dac3bf076a1292888cc5918b61292887c5f10c794436872818b2217059401143d38b12070a1e6c3d3091a0f322f8c5f10bde13da884c4c502a9441e2628156a20b20a42d9c87b102516c62d985370b61027e0b2809ea20705ac40a886d0f35440627e816b0a4a43fe3cc90fd90f620a287dc3e1084d3bc675c82091de143e66bb82091af943de28e84a50e9613da87ac3070232055223fc48508fe1d0a879c51b07260f642208420884b0e4c21250f18a32112c283852ca1df0f641fe50ed8a2e0584384817921d71d0c3d48831111d05660af831c829f0564248814ea1d3026c11750e78b0e179430e50e58256058c0c550e38aea174a870c2f70699437e30390dd8c1e157286dc081079d43663238643214d435e28884a909f2149a86ac091012a13da869c0f50549) (ReplayFast.packedGroup 6 0x62a944c765103d49d62818624a387470c37252098eb61e328f6c04d0b0a06e28e1c4810755463e88d88270a5546263868750a303127c37e510d810e1d6c3e751018c32104287ac0fd23b943b601e804108dd016602c84a49a3b0e248eb48878a0a14b22f8c6a70be121ee26392bc90eb13ec95848738a0249d2436c4fb231d21ae281918090cb14448e146a18ada1a823aec2b10eb9216e28f910c90a71444880485182c24a22426c4f92311212e19c90ec908f14448f6483b8a22482241bc569070520c60ec8d1c853b067414e47fb83c21fea3f4c4bb21e905e628b8178837b06640de452b8a2214aa14fc19d053d07160cc81c48457066c115437f86e20dfa1c0c37107010df61b8837c8827144c209446788aa119a231c45508c514a628885288e8714543a141758a2e05d20bdc51702f51d1628a87448e8314543a047498a2a1d2220cc5130831105e28984168823144c20844158a2610520d5c19703551f663f487d88f1320c43c4479f90621e7a3fec8310ff91d8643287608ee321943b8481d90ea20723afc8750ebd1fb643a87ec8f1f21d43c747af90ea1eba41ac87510951e1e42d8786890f21b4243480390da21aa400c87b10011f6e44388028fa7221c3e947698fb61da2412c7db10a5208e3ed884690231f6c40847f58fb61fd21ebc82507ad203e412880e8eff20943bf4773904a1dca3e8c8510fa11e4642887908a7b21cc29e475b90e61d6a410c87310991df6439877c8a7b20d429e481f907614f240ec8370a79136641184d89007207c26c480190421362243c81d090d0f5e40083d68fff1ffc1eb476990060f5a002c76900091d863b08004a5bf1b4c91fc70902c248fa96ec589038706640e145238a22148a0bbc51702ed14962888524a5b70064152446d896e142c23652d9824e06123a3c5150e8d45e628e9178884b112421252d78e1a496a8aac51f22a9474e0d291d2a2db14748b65131806e44c2153c1a5054d447e168911ea1f7146c87d41b9833e06e20dbc19f036d0e361ba838c8d13116c34450e9834643a207dc45d01f506ce0cf81b2836b067c0da41b1833e06c20e5c1a1039514ce28c85328a631464298452f8a3214ba296c5190a5911d622b847488df115c237447388ae11ca210c51b084114d628c8534873b0ddc1ce422f834608ba211c51b0845107e28d841e884f146c21347598a3a1d623a8c51d0ea11d5628e87548553069415442a5834a0a92150c1a505410a8e0d282a28313147c0c441838a3e060a0c2c51f0309061e28f81868ea714743a947578a3a1d5a964c4bd2591493e386924ea3bf1b6c8ef514d8346453204ec1a3013943c625e90f0a1cb147c87251f58df61be492a86d523e9062e28f818aa397147419891caa5ab0e5425252d387b2100a968c54b0ba945e636e9178a59f180c90a52cd857a0afc7c352cb8faa1e928c9c69b23254b2628c8507089614ba963c28b0cb54b1628191d0a5771a6c95d519388aa140c8c952c3902e22028fbc51923ed4b060ae816ca57f1c14281871ea2ef14448bb51938e3e041c8c952bd8dae0c2c37d86ff0d5245d295dc50324e9149e2888526a56312c495852b98e0e486295bc3d90a0e110c1fe52b58da61c14281869525614ace36987050a0612b434992b18dd221a443cc87b10f21c7a957c8690dc9195e37b87330b3a17ec32b52ad885649fa955c4370cb547be0cf91eea5531ad437d52498a224922953c0fd23b54a9607e815286a30ccc8b3847b06a14a8e388870f0ab91fe643687f8a4e749cc37c52a1a5060d2294fc83323a21e863f487a0884b18bc212526f8e1a49ba94ec70d236d4a1e3869286a5370b64171815285af0b5c19352238a2a1c249114885910e14544428742a53314648b652878a3a18b494351b78a3a46da94bc6d3252b45a437552938a3a1b5c8db517d8a0212ac8be529189fa1c24947c15f067246b68d690eb88f611e4875528d8d6a4a2e18586f8a51312c438483392359481625d9204a50f0d043aa52858a3e138c1a08184884b147c064842488cb115423247a38a3e1424260818f0a610d4628b83510fba1f84443886d0f4621ac0bb84850dd54a0e8b787dea503179c90a527f87220ec28f5c4b923d549f6280917ca4f7067c17452798dfe164425252778dae1bea936c10702d90bae174926d05d549d6083917c8ecb00144128764a40b1b04902447188ae143423852738cbe1cd2938c1f51a411e66414887b0f3205ba937c33124b549b602481b4a4d745bc3c248179062205a3c5c7e90f1520164438804a4d30a1c8165267a1aa499601d80b0a4b7147492d526389ae132c0b65261856e05b28f5c45723d5497e22a84ad020e1a5c280846688db115c236515388ae454a92ec5a7096601a41c8842f0761469e2889209234e438292dc62d0ea9216642d8858a4b3124425186faa4af143c3068732a4ab1b642da86f6a4a7143c39952518fc20d4a927c51d0dae1d4a926c735249a1bea8f5c6b323d5481622b850d24094936304860323c9492e2878738a4934824417c82f10621f941a95247850e0d4a8b3c51722cd491622b9204a45f48bc43c5243853240e2920d1970fbd48fe19c90eb8a2a43aa91ed21b0dd1466e28a919aa4771c1491cc695243148de14a836aa46b0f6427b52338d561572903c51109f61c14903481389fe)) (q (ReplayFast.packedGroup 6 0x3d64a378239046e375aa37cf810476365a7accfef1eb2090c6d8505da0ba51bc80f82311f0151be11a82391ed151b600c811ca0bb3fbc7ed823f1eb13e0e251848f036200fc02481509d134354a2080b09d03475c08e4e579d023a247c182bd1cad3a2615d82b91d113a0682e8e81057e3de2a35c32528923c2aa34c01f00424852a33c57f03655196021811ca8c70034007921482e302b44fb416982d213340b854618b1e1b7aa2fc4b10a4d182628686090d7a1ccaa2ec4c90a49516e07e84b6a8b31d543ab86dd23c1515e345846ca8ab012423a54538092013423745b98b7218a433b545189f61492a27c4b50a0a14c2a26c4d30821512e4019202a8930a8c34386850ea5511e2858474a88b1434907870d091e1d548ed86330d7a4852a21c5cf07a1454e31687570eaa123c36e84e108de476c2c091e0896f12dc8a954418086011c237510b8b4243320c3c573044104b60958189030e04b4885543fa42a1d5aa1ed1e128771d4c90bd2170ea950e62a182a2800b00142d654018e125002a1bc4f107f9124624884a1079d50d611f8f5ea86704ac15054318aa21b2aa17ceff1c8e0acc75a542da5960c72095c16302560612a15c69b10991ec63d8837ea853140461b50dd8bce4372a13c5ad00de50963b98844a47b12b491e5423895a48c29cfd20f0e1a1b6c39b939f0e7144061c89100a8432f5434d8b3ca83f507c298848f0922478aa0fc4e309c20cfc994833f0ea5507619d8188a83718b433953f38a0e4fca228c4bd08a214d2a0cc33d0ead505e34a92b8a81f503c6e782371fc92d9e34a869316cd5046a089419282e3f7aa0cc231047a36d2a0bc2371b8950467b694111eb95056118823f2009504e11c9034a82308cc6cd540f846208f46de540d8092502e2c181b8876f0f0c1db84a4a81316442c784a4a80f13e42335405a436119a31cc6390845500e85b9067056a3e7a9fad3f51e4950069f48524a7ff15fc0dc53fd8da627ca9fdd2c322c14fe634b89dca7ef47542925169a2d214929faceff056a3ad29f9c44f0a654fc60af850302dd4fbe21e8528a7db12c49bc52c189fa4b029e4c4fd279220ea9f5c15f02dd43be30690eea30b1c1419c9275230a1d0a9f4c885104d4f9e2da86f8a7cb1e7c3eb53e3a2de46429f0c50f0c1a0ff29efc4c30b960f229eec5012792435a9edc6930e3d4f6602280b0a7af20e43ff53d58d6a1be29e9c59d04f219729e8c3d9279f032421353cd8e0a464a97dd2fb0b5d14f629e87eaa79717b489953c9905245bc96053c7a7821cd29e2c4450ce94f0e157831ca78319ac37c53bf86f213da9dec30104494eee3168756800b208c00253b989f214929dbc62b083d4ed62e386f8a7671a6c31253b18b3a196a9d7c25106d54eb619e863b0ead4eae2c691e0a7531d4c3ab92770dfe1c54389858d0aea15729d3c16106721c248d653a58afe4e8e02281b88b931b4c37445bf8b7e17242ae53a1838e08729cfc57b0d954e762f3855ca7370cf43a95399903e1fcc1bf533781724cdc20a53978ba21bfa9cac0b902e94e4e148836aa723465c27f871ea71f06d42c9800703954e360f2902c8f631fd43d8538ba092118473f46358b9a1be2318c6350c6215729c4c165017e060a999c6190e0a4684999874501660cc40c4536f82ba05da243d21b0dc90ec640187f9090e1bac1d8811f05e64dba99dd33b02e94e1e86a80b0a70b11841d953838aea438c2a586c6a7030c743ec8882a6ff12b4349927ca6fb0f74202537ba5824de687f8526a6ef475429353758d021b1a9b9c12901054dc604780b0a6df019c0ab536d8726107a9b5d0df26d34a8c39952e7a2de465c97351c38a164774237868b06f6470a9b3c8030ff2470a9b2c63b21f54b3e30492cea6c7123c2518150a6c3128c0a9535f808e16041c6535d817205e29adc4c70b9a0c4c37f53598b9a0c4c37c5357871a15f4201535583164d4e05e80c300454d4622283d925e943be22290eea3f301a42d391f8a69f20fc2d5534d87420e9c6ad534b838e01929a4c70d268f1b5c3a8417d8a3e127c249817ca68b105c069865a82fb1d640be84f68ed31da400253438b8e15729a0c4a302ad4cfe404882ca67b049c0ab533b8906104a99cc619082e1054241933789aa05d299ac3310ea54cce8d088050e0a18643a08481082d4cc631b863322e54cbe1bd868b23ad4c4e25b850d0c1a11348a983852625212e05c884aa65b10449088740a65718b43ac5329894606121d6c7f907594c9e2788404870f12dc35b838723ad4c960508404a64702cc0c551c98e1a4722990c705262f1b4c98b531f90121e9a98ed2a309ed4c6e3828740a633121437453178c321d0298ac49f0dfd4c4e1fe840107ba4c4602180b0a47b497c34b923ca61f134c3a0530d89ae1d0a443c4b5110d18862ae83df0c42107a985c6d30e814c262a586c4a60f118437253058e124c0e3698742a54f1a2c9535301a4aa4bfe9518736a40f1b4c90352fd8722104a97dc81d10814be62bd8610a5ef12fc29652f58c5e108a8d1d1a30a4d4bce27c869722094bc623285b325df20a429252e3a5c61d62976c6d325d71c143a152e989e6109a973d2630e3d4b961a0924ea5c7184c20b5181a3020f3a970c59d0df91b3e1ec841e8d931b3c2a186c8a57b135420951058a4a441423352b18662) (ReplayFast.packedGroup 6 0x1bec2da91b8a77312a49dc54af8f3214a2a56c5190a3e0652a55c8230f7952a62608530a94f131c37f54a585723e726aad4a503d607a46aa54a59f4207d468d54a385d211ac173512180660dfc89080aea94301bca4fc7f50ee9463e05c8433231e05e2a4cc4b1095e30a2a4ac2b9055e3da2a28d45105720abc7c054519f1a0acc82d53939ca23b1415c8f168c4f12e428686b323ad02fe3138399083d027e05f809ea63b143c98e533f878215dc020838ca303130c8c052178ae615ec37b520f895e10ac292409781e6025c01151a9895e514281ac4af0a553fae25985a126cd104621886191fd61d0423c84810a4a4cfc2084feb911a223c40491d5082211dc2924d4189fa46a4293495b9b8a3db41219034802b143c00a486f85520bba2f9c5f303a207a469345f39a82074c7e140158e1a485c4ad920f0a8a1d542f9870d10de485c4ad8737001e151400a81b9036a0b749c94015a42e256c007801d016221bc90b895b241e008400a86db05523faaa40c00d28f3006c05852178346067c006801b034a005443780b11fd5256e437870d242e256a9cfc57d0b021cd257dcb030b422bea691cd2303ce076c0f98d149a474e7c0f681d51a454b3e9679038a73f51e468b52cf9f3e08f46f952178a1e183c39c4feb9ef63fac11b8dd2a1bb52047cf50059f2a08dc6f44de585e203d4154495ba41e1c3490b43018602256c6da82391b35256e11d939e860337b47cc823720090056907870d0eaa527c18080150c1e525200ad24f0e1a1d5490786dd293e0c04a4b8015259e21bc36d8fcd1bca256c4ae895f21b9379618080151611256e31686dd0db6168c4ad895921b90c0643794631bc900563868755293e179c9678de510de483c36e94a1002a17cca4c830103955286a4f886f1bca0a6c35f857f06060ba2a4fc86f275f1c34925430186024ebaa4cd4991f69525636e81cb0c660052967c70d10de37949078755292a4b3c39a86bf0be618cca49891b123e4852967cde510de483c36e870d0eaa493c967949728c70c049c952cf8e1a1d54a4a886f1bca483c36e86db259e0c041b5824b2926246c48f90dca59f483c3868755292a21bc9279463049642b4a4992cea8c7518ca4f52cfa59e2c22a31d20f0e1a1d54a4a85e728c621bca5086dd0db6528c47a90dca94707540ed8f6ca943151447b891f0be607540ed83171ead4b3e48d891f171e4b3c2d18b8ca93f21bc819886f0e1a483c3aa85e728c63e5c4378231047a400c8a68deaa92f197c8a845f3834617cca4b822e92d325ec2d08968802b005400b9214a8c715fca3181b4a93b00fca4dc57f036935c601a8039006235c2a4cc3171f8d525e00e9214a20b12a4882549590de424aa49c3172011524684783172005522e3c58832a8e306340c25281967a2bdc2d18b3a9bcb483c386875510de522c28794711bca4024386875510de1ce42f381a3045e0074940548b8a1e247c48d9280a90b110c29654819be651d611b9008a123064c94c4fad8b0606ca7c9cf951bd208f48184de5862e379411d823721223eb47c9539f84863d72940c86f241e123c3868755249e4e7c39c9119250151c6437920f092a123c386924f0a3a143c744939ea89329ac05689fa9f5b179c2bf946303713d9686a931090df0c94a24886f06c60d947b28fad28d7408c81682b1055e0ab482b8e7f281a3dda88cc50d0d7a44648eb4fad90de3eb4a358285032627aaa35c86f1f5a4b5c0c98bc6a5df057c4394fada8d612c47d6870d0eaa51c4a3a84fd015a18b45c6815f0c7605bc5da916f08664bbaa38c70d0eaa51c4a3ac62d14b951c62588f65241e1b6c386875513da22844f0889d0c3e057c304923113d151ae7d6870d0eaa493ca3a4fada49e3eb414289ee9f5b3eb4142898e9f5b12c47b284fd0a4e20a48b785b324be3eb40af828513c13eb60b6816f01fa0a14119823d288a22847d65445833e068c7b34fada88a27a27b2c32525ae2cec7b2828513993e0e8b885269ecb0c94907886f06ca1c343aa9449092a1474597902320820c5c7f3850f290936967b28fad046a3dd2438cda51f5a09047ba486f90e251c4a35920f091e4a64192870d0eaa184c36884950a3a522c1b782f31f0652042f9822f2296521400480190c5a18ec28687310e5e0474437948f05660ad4754548f9eee369c1208fae90df2bdc59c8b3b10de2cd2a40d20f064a21c4a458f8328d6523c386875529022c240d38f7704fe18b45c6548b90e251c4a3583250e1a1d541b0824b291e522c89494671b223d0c11d8ee8a917522c58481a705f23e42a45d489062e522aa47cb2f1e56523618b8ee8a917420c1568fa4a9133ff41568f66a90f0c341b75485813a17cca41d0e909ed520680683171fce51fe7b382b5047e40643969016a01b4034a3dd041046208d41198fa5217a4e946fb4871861a51ea437c5a3086212c4375886f10e221648ea865b0a4a09fc27e8a3ca2d345a4375547d80fa01dc011547b85220dbaa3cc1e11e954a5625885a3252a149aa3bc16f24d749ac0725471a49e0c94a35920f0e1a1d54a3894758c5a2f3aa38c4a3091e51c41b0815702a600f459e8b8f28e651d418b824b052209447638ead1dba074458954759e1e0ab475b5473841606c2a38c36f061a3e0c59e8b1304fe069c757546fa0463e1411f906e9eb3))) (q (q (ReplayFast.packedGroup 6 0x2e45d9555385f62c3a1a5d553069556d6033814e986f0aac5b38697186d56ce35f86ad0ab956c617b8161066656c423d9166ab630ccc0b082f721c2459c8a187e0ab5f1d8c3bd5165a2ca05e2223c4bd088e14b2ad6c5a30dcd4906199862524820d32ad5c33725d9450e40193188e371a4c38d4c3d896a450a5b4cc3d16d22de289ec37722792db634a8b6cab531e0c07355a78d561a22997c7790edd1bb640187f90dda4cbc1d555a58b421972318c6310ea1568e1188f9eab431c143838bdeab3f15cc2e9559d866e2f323d9c7fb00a21ecaacdc33317155666178857b2a5d1af635e91daab2f151c2ac86c6ab2b3e1c82c82b31d194e069c08624987b2da434b8c3cab2716640e555918a9a155c36f954aa9ff155c2a9837929fd563e2a2854d0ba52db63498b6cab1b082cab8558b809206daac4c3c50bb50c8e0cd819d0645561e02493fe9bcb37941745585813a13daac1c5ed045d56068d09302aaff2e2c19c8bccaafb1684862557b8c7e168c57d5225895a4892abcc57f036d55de3408716aaeb02e4209557393e60ce44f0471b8e0a1c6aab8c58322211c6e38d92ec8917122c27b4c25895a12cc612556f8b0606daab6c57b0d890e6e1cd842684eb026413a556ba1fa1892ab4c1a71f3d54f61188ec4889302cc224953caacf187c9dd55658d261a5459b5563867a4eeaab0c3392609557e3698bd2aabb24f44a08022aab705d40598426aab3015c04155578b061b1a5b4c6930d2a2da2a18c541286155560cf82e6a1db43b40a8522fa45e1b9aaa9c8590fc527062d085a31381534e1998b92958b534ca958ac4aaa30d348b387df09ae465c914554fa4820d3a1a8c16106a14f4e140835298270584199953096ab08749e98222969b2d5434a869316992d565aa86971825553611785410371552e1bb8459094936966d29549aa9208fc1189014aa93414411c8fe4a01f373c2308d6c9fc73f8c1208233201d3f8e823823b1fc503ee09280faa6c3122424b8152a697123c9b04065825201921cbc3972695551ea3381b30b061cca81bcd731ad208fc6b64e77a05e40dc2308e76a077118481d552b866654aa465c8cb119a008a03ac8c51186008a039c073000201d2373c6e708f21bb287dc2f105ce1a0c15440c1818243eaaa2c8d911b6008aaa1c33313c15506094807902a154fe0408307029d472694c848f239154f63179112aa771c343a9943b091e4462a9cc33514c5153e2a781a10346155431e826eaa570cd455b5201895e4802979c4b125e521b634d886ca20b13e488254a5857a5292a09c23128250f5e1b983d68fff0dcc3ff518382ba460aa93c51d2a55525e19295268637160418d54858b1a525aa38c50729090f860939470813f0f8404f5473807e51caa9bc4bf24ed20de01988369027145440952f1895213e497854f3896a53ca848c4c12121507e0c8941ea81b0b94a0652f78a124bdaa9ac709066a4c0aa96c4ad2a594f7608393dcaa671c1419b91acaa230c743eb87d50f522224a885531a38e05e236ec523086e20b442c865c8db7064ca27461f8dba1b6c8f0861f0ea9145e88d85170e0e46540b0847d0fb554be17882e70d061b12a96d2bb09ae464aa95c45906ee131c36b84a4aa530cf400a55278d6a1cd2a92c1a7291d548e24d84f6a7ef4fdc440471b9112465c38d5521896a14148eb551f8d26433aa8ec4bf0a63141c298551b86221b5ca535519867a0dbaa8bc3750aae151425d846f23ae046436354ff8e2e13daa00c311098e49da748c6d32801398672b8e91055a3982693c20b0369348e27a873892d325a44bc48319a4653fc4188f5303ca349aa8ac37506ee13141e755138922441a802d005200154460b0950f86721d0ca86c48502ed542e0079509803a02c2a83c231047240a2a82c4c506ea0ddc2e790daa6bb0ce49ae53e188520dd41bc93e0aa070dd41bc850f0c1a1012a80cdc31bbe08d46d953b786f20ddc9db54ff9a4634e47b881d31f754f7e1ba837727bd1e6627c8799277153f610694e2a9f712e423754f9824e0c448d854f78d6a131c1859276a9eb08e41218ff52296376aa79c50508dd0c6e235838c86330c6c26b8318a68716f49a145ef8b1a17bc2ae4725897e1b5c9d4471d850a53ca265c71d09961c92a79c5ff0cb145b6260916ca35f14a48d781788c5318a4311855ca9e3099c11247fb83321feaa77c1a3045e154c0114c6d808a526a635cc6918da08c463554e38af2444602281b49933321424c849b093a122c64c9110a99f0d14a67834529c6336aa76c2e30df553ae2bc821329bb00fc0da4207840e5372a74c77300d532661218cd6989708643378298989319ac14c4c479896311c63b81e91891311e0f781e3188d312e64c8c7f03ca312aa73c5930395539602b805504e1538ea68851d0a3e53865538ba329bf0ce45c154dd8b26536e02b81caa1cf103487354d9807a020aa6bc0cd009e01aaa6ad1412985300e2578c02a9a3147ca6894d3866e0cd455254d18a3a147c5c98333156d533e28e851f068553361998b08a51f140c383928ea9970144a5c54c980a2070aa63c649298b161c2d654c380a652e2a60c053037952fe02981c2a97b449c0de54bb8b1a146c28e85e70cbe18f2a5cc58b03854b7602992dca96f057427e816aa96b10cc21e8b26a967209c9dc54b18dfe) (ReplayFast.packedGroup 6 0x5e498f9574901711ec4055697899a14a2405c0b910161052afcc37b0bf659d22c0d5f91065104e1c8841280834cfc020838d0b021bf2b4ac433257940d621c9034ad2710cc29492bd104d19e6305867890f321e43ef4885910a1f723a3d11b23421d143a384d72a190e661cc80c0ad2309046cd568f8db21bfab46c0d10a515a2e2f68610ad135a1481c55fba81657ec0dc56878e0a1c82b42c23f1f3d5a0e22e845b05495a06879825708810e6e1ec839a987f13ec27c8c3eacff12e48ee481f8d1e1a6440f567d8b821be295ec805223602e40bd817909064af2b3dc30506d512460408490acb70c1cb2d45b78b8616da248c4c509220552b3cc4fb245516de2db855ca77f11649df5677887a14aab38d671140210f46035675880a10041ec8452ace73d9c7d7823b1b4d59c621c8437140d59be27d9160acdb183422683fcaaab0694aaa442387b2108ab35d0fd0e4159a61999550accf55945e18697167d1e463c887f0accb13e423156638e0e59862ff8720acbf17fc85941c7887a10cc5da4065838e0192b2ec0b9172d482e17b920aacb70204884523580ce055228dc51b24694cee402911b09ae134c99d438b871611ba99cc0b9267159662d6965786fe59563f68840aca702e499bd3370906105aa2ec5ff0cbb0a1432e536d8c7611061ec844126d9104e3d3911b1012209ca2e8412aca31334292564f81724cea90dcb150b462f42907c69724be486c37343ad88560eb4907561989fa586429246dd8b421b72b22d645111152de27e9379296d121e2438466ac030c1cb0051fd892e04a48fe55ada81217529bdc0fd26f5501625884f90d2e5014ad65341891e4d02b26c2bd02d9592e0508168ac931c34304861eac8f1a2c2e4461f8c3e1d4ab22c7d5063d590e2a182a4ac8308e476f563f9d8a073c76b5629a33658a41a6559fa24e070a8bcd1792b3e438c399431b80960c6ab1ec283069d58ee432834eac7310dc29556378b0a0e32b1ac8250f794aae2d092aaac674ddc3f25631809206c2b17cd131d8a074c76b562da43e476ab15c283207158a63ef916f24c5589e86b8a58ac4b0bdc59c54d3866e534ab11c865069958860ae9166ac3f1a2c61e561d83b2532ab0dc70d24ad17762ee882ca7231c1c9c85619905245bc960561780ba072ab0ac57d0af6475a405c80b0f5605d2b09c57d0c2158462f690e8ac1f22048ea95e8ac1b1554308560b8bf6540411d82411fb9582634992b88cab216432a52cba5960c7ab03c05500454a0e1a7928302dd57f601581aaab57033c0b7542da2c654d28b5c15d24f90d46ad5942d22d6573426095fd06a20c1c1998161069e1f743ef911b22de465408f815314c203f408c816d0a022f0a1a8d16b06a20bec58a4351abfa56aca16916b06a22c542d185a717a211445d655fda85a13048b595f72bf94d5e9ab83feac0b047c8e35603899205bab00c07d022a053aafec28317a150b6a1695bba2d62f2aa16d16b2b560584199942d09fa20ec432882710520d3c88d916f02f205bc06789f0ab5745ac5c8542da2d62982385c70b053d4dfe1998d40a2d7573c8b595ab111e4754af48a5b2b5622443f38889232e45bc382833702ba140c0b7834f04821c82920c1612a21488627f86930c4945ae8b595cf2b9a50b40ae922101fa04649bf8bbca44350b48b595cf2441450e8a1834ca443566c5c595fd13d649045de869324ea21dc441911b0fce4882920c4bb23ba1a2c920542da2d6573c52d516b896213ecae9882922de45ac531815d26cb05bc99ac0ad13e5101e0778406a2d750b425895d310661f9c414919722de209c88d84fb2b9e29449e480fd26ca2e24349871f0e0645ac179934b13c24cd4910516b8962574c414919709f61c7c38188330fce0d348b59334a6cb50b452893c901fa246c48f815d0962574c413911b097656ec17982fb029e054c584811f09420494094807d02ea008c4f080b301724d945c355bba85a29449e480fd09f612c4ae9882910661f9c8cb95cf069a0cc490e868b22d656ec38f55ff8a8a008aafdc38908e950b625895d310661f9c4149197104e1f4c27d81612bf503b607680ef285949062819240abfb1e84441916f0fbe1e5c3e9850302ba57ee1998707063e0d3caefc2350e4149061998625248221dc44082f322361e7caef55f98fce0d3aafbc507089e14ba203c4070f954d760b0935cabeb0a041a7522182ba140c0b7922102f157ce93a80a111021e7c9f855f1a2de57be056816eabdb0cccaf155eb85060d4a8e3d1c702ed50b6a169194853b1cf414e55e98962574a912c4ff2449579e43e88032b59579627f8624abc71c1caa7d54f0e3d578614680b92a61577e0ae817702da047c95255dd888614baaedc20f22510eb61d6882aa2d71b445c584b122d6574aaecc3291e49575e27884e108da0e149ba857b07f957563819218aba713ec29355d18172304aae7c5072951554634a82f7069a1f8440193192aa213348b3531988f64c628a1d14322cd4946ae0828d24a157361a295c8ab970ccc5c8514588de45148ed55c986523c9aae3d22d02dd571642c887eab873bec68981e51d89450e3f0847b228557062d084b310061bb42409202ab7f0a241a955bd895a1a5c0ae8872ab771c0c3a955b986664382ad6c2f92b5930de1998b2e96cf30dc5b38b72ab6f)) (q (ReplayFast.packedGroup 6 0x3e74077906508c2527a832cf4104863b0a7cece3f047639326b8cd711df53a8e77d8d911ae308f46b84e83816219fe04881828b6f0044004808286bb068c25185730bda08bc874801d030648541a14079840e1bc42c7821b0b6e15cc8a885d90cd609c40d185ed06ba0c540a0807f00f253acb7286df0aba51a400e94ee86bb081c2db86f10436163c8a8866b0ae617641ae833d28c219fc342814100fe0c0cabc886f15ee3ad477781cf1d9d21be4378e5b1f3a0adc7bd486f90de3a0c15a8e9c90df0afc15990648b6f1bc42c7821b028216dc2ec85430af215d436f833d062a0bbc154874b8026002c04145b787820f142008207043616dc1388093028221bc1e2874b0a8208ba437c03b0de2163c10d85d90a8615e42ba86df067a0c54177808300260aa23a5c6f10b1e453a2dbc6f104360d6cb718315028216da2fcc037293d00d601a80391d4516de01d858f29d60a64b7286df0e9617e42db80830bb2004c2ba886e8b6f5b94a3c95090b6d5b9633f868505dd5b8e01d83beadc303bc08543c38dea0f0c2ed429f8cfa0a7ab6fc56503555b760e881aa9e573c9c79583571df55b6e27a818aadb315dc2ec44bd897a14b289ec4c5227a008c03c83caadaf03f4a035619867e0052aa0c19329514dce0a99373029d5236795948d1e15527e085879107051a86230867d0d41522ea4582b90566417aa45ce93055a3a2a084c0ef02114a560e981e51f7946be72882b31e1545a67cf8e9f0566419a787cd53074e42721efc3df084d2de634d92ee96e712c48b44b71a2de20a42944b0589625862489c15d235d2446a4580e4921b449c39e94c90a760a7a039c563074e01cc478d49f06fd21d63698b408c3f0634093941f067e00540c284f5149a24345b8848f0da2291c30f8b731226244427e96cf05e60c34582925b252a2de230fd41f1672291c2818b710da22934486861f10ea242c78782f3061a4a544784f0f8962140c0c6934b01fa149c68ed0ff258924167878edd062e3bf243acb71091e29340c68127067e0614271812b002a21d4b67934b001e545c08e48758e0e2dc43688a4d121a0634093833f030a138c00a82f310ea1a4c68e951712093476526890d148e2dc4179830d067e187c281818d024e06140ad9155025612c43688527105220ac8b7880302da1bac07e8afb26c6550403f80228c3f1c1c5b886d1091e2934486818d024e0cfc0c284f509c6005448088ff2d9e187c17988750d163474b3351e3910247549dc4b71831a049c8f14a4d831a049c36b91e2921b049c526818d067e0614271890d283e2dc427a815b24b62ddc4ed8b6b2dab10f40568798ada7131c18896cf82ae054c02a803d012d57fe0cf95ff036d5b362bc81b6aaf7117422b811c96bf0cec1b74afbaaf62bec2d38b5ea18b413c3719056921f243c82786472099243e325864921892436486890f024e063487696d106764554b6796ccada3049c0c6941cad9f004c9a950ed8976045c87656cd8976008c0b1811101f6476cb65c68305455b263178272a467143430492330e65562e172958aad8f013c01380cd00dd5b162b08589075219342d656c38ac65acc3fd56a18fda1ed2b48c4332d41206692f810710321e840b4495b92b65a4213ac275045d491625d9244ad831e8444191608beb17d411756bfa0ca3e74156907e983f10cc60f48858e0a0cdc0ae91c7069e121444256bd896214aab5dc80523421052b0fc50322de465c962961f0c495ae63cb8877258a49d4b0fc0fd2c3d5ade86b90fd24e959f636c86d50aba45ccb3e5697898e1beaab7c6cd29f61b1a72fc2c92d620a9400c954c9b3f0b74ab74d719d5e5a5c75f4d699ae2397c6b480371b3d397e01780331cbd39667b58f8b03b63d326f6ce59056e3e3a4add6b712b608f46f656b7848608fc6e256919f325a444ad5697848235dab27c8052236593a987c50d0e1a1cca908cea921160ae47d9441788ae116c3664415882e1054240930e901708cc0b744198866594c4139697101505ee0bd81790906121426a84d7083248443a45651904e5942b5ac127031e0622b59c7b50fda0dfab58c00b001208bc2a882a4ace3009c2b08c17874e0dfa602d671180a10ec60b56af820e35bab56c311294d5aae0ae91c6ad531b5c9ad56a7851a20bc9f756a588f2461aaadc4fd0a4d43ae0b0833302f10e6e08f84a12ab5031e063839a8b8b4cfc20245bb8b8a16ec8f04c0f82c21c24875852a97db2fb419c8333181d2fb65ee833717d95a8e22685cb0c1a19c2b28c17b02f211ecb285653900a446cb29480b8a5214ac264880aad4313ec29453378172446c40292bd06621d5c309933688ef4af44138476ad3f13ecb3154d38d6e12e468e439780f60e5a562d4d31589496e19e925aa80f12a4a03566589525992612c4b1184955062629540876312cc1d851c38966470a9a2c43526893a2622b8e88a3f312cc8fc553389f654caa35c2ab28d54d9e2599366983f10f421c8c1eac27584c1ff55638dae558ab4ec33d24b618b414a93bb0e2a19d43059214ad3713ec4234c29887230a2b4cc67707d619ca209c4af087202e420945f987b617e2ab5c4fb2ad6574aabac6b308d9543e16886830d9952ce27d966aa62b123498a531f82c2468488d87092a1d13362199695296511de05c84332d2614ac26684c908ee) (q (ReplayFast.packedGroup 6 0x24f44a083530fbe1f948b791d523a2211c07e8ba902aa16ec1dc93470ea6129412a8c96905f20ec17d882ea49327b41438a5d24d62f1c17993c924922f3a9e4c2f313da0a1c52e815f24d62f1c27e830b16760d4c3ef87e522de47548e8926d108e03f4b8f8bbea663244429452c386a6039c1799234a39f02cc06791cf03151c2e52e850324ea48ac34586930e162cea935d285018117ae93593f0818327b40608bc709824cc42f551198c765b9a49dca5d10ee5ae493a8693177d17ae52e80ad14ba24ec5ce8ab12586057414085eb17a2140c94145eb92762e741408ab101822f1c260851d127a25043868509279251dc5df920522323a2419387391b8a095412987511aca127c90a80b90bd6109c5da547794ba057428093a9017251c45da53c98e1a29740ae893d12821d54a9d863b177e2ed428080b92753297414080ad28ed4cc6214893f8a0e14b249dc0c10f972f1c1a8c1932b9d0306558971b06a203023b2c11f28110d4649e8941067a00545e88319179e0d4459d941717190d4652e833d002a2f444a0893d06322f3caf48829232e13f41a8875909c21c0c38f868b0d261c2e9228bbe86a3184c31d8bb5083227b218cc33d0622131c9d440c195622e7406092c301fa297427e815d02da1e5c8b7911b10524dbc23d95d30a4a2f4418c863b038e27b2060cb9d156203045e892c3063218ec5da8a5d09fa5a4c4f643198e1a297427e815d127e24ec9a38bcf1076469c4328b8d104e20a459d911b0fa645bc90293c9069e05bc9b78179177e041407f808702461d943e58233063e1c2c18c4125a6624d22060cb9d15620304961893b14ba13f45ce815d21ae20a48b7816d020a05bc413911b02f2021c49f80ff26de048c3ad87cf10661f9c1a791ab09524aec092971d179d0496370827b05fd03065ce8a5d2e362ac427e852102ba14745df845709760d444f6819525862194b49834d069e2ed417982870c76053c8d88b1100b21284092807d018255721a8c719173a2ac42908bcf032a0d42b8fc4b717515c7634996b717195c6e55886d7179e12c452e84fd02ba556c414916f2e3357bc4f65717adce2ed2318c30509861b5c93b86ff0d721aa42dd863087a3130c1e856e5824e5b92ad6c5792b59562e2c1958aae2b12941dc8156982f158c60b4499893212342508493281208641dc85d6a187070ca5585aa9ac3358486683a721855c4e285838507f95c461a080c90eb213c427a84270942062a3dfc2b10f7d5c3ea27813d18795c36b4190d30d0e13dab85c081220d5c26092810f2db1520e04e85ed29054b1e2d192c6ae0f1ad4b82c3090c695c0e1998b8eabfb0ab4836541582a208540a954138432053a9fcc351134d2b865708aa095c70bdc4f74ae195c62bc434d8ae095c71a5434b8ae2a5870ccc5c6406d8fea1dd403645a58b4a283a02cc12900b131060ea82c298233abc76c82371af9285e50b92c313d12d365a68c1d18221a6c5a9456f8ade57f25b4cb6918822ddc34d8c3aa3fb04948fe52c38d264fe286cc33702ba1c148cd90af890a459a7efcfdf21b2427c32090a09fbf428c854864d215d3e667cc941528263f7a7cccf6d1f3208d47ae52258d2649d49619224ae0342047cf81d11fa55bfe05896fd8a1e4352b7dc00b05514b3685b86e3215941660f481dd1e9d3a369668e8c9ef7416415882bb1ef541667c382b520b14b36966907eadf308348f756f7ad5a15d4a00526d8a0249b2b29c4352ca54e5e2638313272d5bd610294e68f7f0bfc3df829eade7052c09b84a4ade30a5481c55dd8a0e5772b30c5032cc15bbe8cb9662addb058419c9510add71c1c0ac56e9add20d5c1aa902cadd3420c1b09040a40f12c49035633ac660d3a9bbc47926ed4a160c78127250a52a2b73c44308455b960c784c12dca5ad28bad1750e264d1ab72d6cf030956fe17a95bea7031c1c9c056d9861646c2abcd6bb104d468e25891a32a69542685994d59f3e51e611c9008981f303c98f8826a8d30cdc3a391c4a733182c2ae43ad895e0e441d653638ae61be2944c3712731453e36b8756a2570fe423a4f3f8ada3cfa832c5bb0eb13d661d1837e8a6b130429a4f3f88c244ec89586a29ad3118489d912b0d3d31c63218f5886bb0d746b48efb18e23cfc76b4f59881a10fa79fcf3f048a3ae27a4c2b3056e3b0a79fcf271e7e3d0a7a0cec51dd208dc6c84f3f86c23122707c5490bad31c62bc8f3f1d9e31c47074f3f85aa06ca707d147048a15e40d994e305aa35c66c18f2104763b7a638c6f51ae20b5466a8ed70b2631c40304d718af206dc00394e71dad018603181cb00c212926b4ced7040e4d8a03cc25304aa01e21aec217040a3b22161d4d5035501e610386f10b1e086c03c83550586176c2ea9151078a0f042a0835d229610021aec29904e10b0e10d86f1040e01e41aa8141028e0c5416a82d9058635a41e283c106ba09c46248d7104360d541388c491eb23b1401b83711e9215c47ce8f411e0e3b947698f3f1c1e19f407780530b16179404592889f3b08e47744f599eb238ea1aec24706ba19d27acc2711c7e312411c8e4c9ad301e4378821b06aa0c5416182d905aa0aac0a381410b1e1764b6c85b70abe15cc9328d689d733ba411c8ec49ae33ae479682391dc135a66b48d871d72090c7964d699b2235a46b882471eb2) (ReplayFast.packedGroup 6 0x2f4c5e880451db23b7c6a08ee70ace20dc3f987f5108a1dd47048edd0eba393476d83a705923b8c796c579274538260e681f904223b1c7718589074e193c2d648379f3a3ab42fd8bd317a2011476f8d4122623b9a1dccf9d1d5a17ec01f94eb1dc615841dc8bd31db22f443278edf1a823b9c41b81cd03f6083c7638edd0b121b8c2d5883f224e52fc7044837807e350477385f703623b8416482df05aa3b6c71f8edd0eba44c21dccf9d1d5a00fc2fd94731a4e082c2c185851dce3b841ae8d711af60b2416f82d5106d0d762db80b0821b44c401b8461021901e63328078837719941dc835d094a06ec03cc07904ed3c1e394872f270d3b4e10191fe9c9b01c40278e09a6e23822687ceb304723b72478cfad281a160ca0593a3039a0094026803f11e22f4c68796f903ee53947728e4d1e5a3ce4769819b01120dc402880710eda1d6c077911f1e0d539611d8ee11dc63b1c1d3967100a252be3fa877500e123c60e68bd11b1a361c67096f903ee15a46c58d79074e01444788070a31309548c45455ac823c82861c589218520de71f8edb1dba11843ae88369a1f343c11d8d009a4f00fc69353d39dbe08dc75a53c985ba0824a3353a9a95616ba9b4c76d24d7449c3fd5249acae16ba79ccf39074e3cb28e2c6e31db946663718f16a3271b8c771515fa2be35ec1188d76a2bf08f41198eac8f2359542d8410d8f2204326a0c2e128152f4e5e9824104763b625e9cee504663bda5e8cd7d1b1a08d46bd4bcf81720574056828101ca1e0c3c2964f22de580a3d5d35310b51e9e27e815f015a52ba20ac7ab11221e9c40480b90c32105223fc8890f4a1c2423f9194978f0cd46a04bbf809a51525dac337263e47125c6c161238d2ac62638ab0967755e49dc4ab18626055a52ec4f9234527b60ae91c7069e12143ee87df234245bc931874290d713f405693c8823712e435d830524ed03b608d80ec8f971aecb3f474782be57ba375c15d2bdd0606283844307fd03b60899352818329740608bd30f960d140768b3b0e8e2f44281886b178e2ea455895cd13da2e34194815f066a466484981810dd614a441388290fa645bc93096ea97530574a99486b97522efca27874717a203b459d87cb01822f4c52e818f13da21ac5584ba981822f4c3a38bd10e0a1f2c52e850301da2cec8c9869b08f2461c19a8b8c928348b495f486b8a060cdc0ae888521b2460c5ce80cf057a457c0bc474790d61f2c52e89ed01da2cec3a3818f178e25045e782f7107620cc3f393d292831d1c0c78bc712822efc8f580fd0d66297427e89ed08da2ea4423882922de47445c6494194ba27b40768b3b21ae041c414916f127b02b40b447478f960d145588747032924ee26085090a5a1acc313970f2d2e1be436c857707d64da23a3c7cb01822f4c19b89ed249229740ae87cb01822f4c19b874713d914d688d936e82cb1e5c8b791a110521d0c23c852681db29743e58b8d01822f4c384833502be49ac5e384c1127a25044f68535176a2f4428180ed1562049c49d8bcf06165c248d8815701fa04548e893530f2e45bc0c187d323421f7c0b2831f0e8a0d3caae82290c2609e4a72493ba5da468449d4bb58a6a21ae3e589ed171a03045e9833524d62f1c8bf955f179d14d64f6926b178e063c55880ed0a6a2f42076c7cb14ba2e340608bd30e120cd40af926b178e221486c918310d64c7ca88828701da24ec3df45358f9649ac5e3818f156214d452e89ed171a057c2149205177e14045da93a8aabf0a04a164bb58172110c5da5477815a0392935d26b13d9507e263830b02a949ae0608bd30f96297427e8535085214a441987e7171a0cd4afa50b9815a52da29ac0c117a6297429a8bc7217249ac55850b993da14d45e3941f019242e4375c6eb08722ea2a0fc9ed0a6a2f1c0e390b98f9614d45e38a5d09fa14a441987e713da42e419895f4a17303045e987cb171a0cd485c53c985024cc2935d291171914d64f687cb01822f4c52e8535031e2ac419b815d24d61d1e88d874702f2184c05980b92e2d49ae3e580c117a60cdc924c7dd2be946361409282973b057419b816f0f2e446c8d0936f090a4baa3e5cb9d081e1f2a385c14f26960f14a5345bbab8e4582207c40f0e1645bc52e84fd0b765c62588c07d02a9206e35d92448e17297427e882913da211c5d485290dd743cc0e345bb94ba057c5c6440f94ba2e740608bd3171a103c9488ab0881f2e343758bd101822f4c3848a5d02be27b405984fd0a2a24f44a08127031a0cec06480c3017a0f840958bb5038e008c27196d321da2f3c5df84b12abe5af422a8827105220ac3ed96bb0b66200c207925f10362cec2dd8325022a43ec01f814e8dd729744f684fd01822f4c49e894125222ac4093818d067603241f081c709c65b4c2948bcf1052465c38545bb8182557c1798303061a1bac98c8b3b16221a2c34b85a7177e11b45d440c18182049c2dd8b9d031a0cfcb0c941f149a06145c68bd1178e2f3c271960f0e1516ee5c685bb231a27b452e926b178e13f441d8847179e2ea436b9396a31b29740af89ed24d62f1c27e8c97abe220a22ddca5d13da49ac5e38b11050e49244178bcf098e49dc34585bb05ea2ceca7b86bb17a22efc8c695e48b7729749358bc7162227b4143882f179e1b5c26392490dfe13f406081270a3a))))) (q (q (q (ReplayFast.packedGroup 6 0x15a4001823b053a04a40e28d7e82531b8c230804505a23414105808326e6015c09491b109760ee476542d188c200dc2b481c4853b118401b8569000608d477581c58eba0e0a002cf27000608ec11a8f9d06fa00147578d7d008a44a46a082ab05be0b5477c8e410a763bb2002c37d1e4e000c2f0819b1d722ca402291292ae206d415582df05920b5429f8005121a1e5404594db106e1624029829d1c9e00dc5ad81c4853b15a41b8829d006e1cf42d487eb0dc61d6c0778efc853b390c722867d0dc616240ef92fa800b3ae4793837d165244a416a82c905be0aacab880051a0e0b4468840059d723c9c1be8b2922520b5416f82ab2ae200142d88836800b0df475c8b292ae23c9c89482ab05be0b2416a80051c9e0b44722400586fa3ae459495711e4e44a415582df05aa093c3ca804f0006022c128824d005a0b242b4837103360a747848f151e8a03bc0fa86410b0e001214eceb91e4e0df4594912905aa0b2416f82ab0ad20b4439e89051dfa0a743f54b2980063c9c1be8eb90ad208ec2fd8b2911e206c4a3981b31b1e001c0248ce10a7e359c39e87eb224e1fec0e58d7896530aac16f82e105aa359c6c7853b1b010b4637185a919ee390c33e82d0906f3b3471e853b1da91e567088e051c1a14ee37185a886fb3c9c2b4800304763e740e6853b004a00b401b8837177e16243ca8d7719fa38ec10a8d0f01624dc400c8e0703821ed43de87ed10460df42d7845f0dc604741718ec28f2b20dc5df8589039a15a411d82090416350468387951a22070437193a8906f07342b4823b046a3abc6818d4103f620dc1078ef91d923bb437185892752070229dcf27000608ec11a8f9d165214ec2c48cf31d5e35f4764804503f207ec6a08eed1a063be416882ab057a0ac49d18e4119fe3baa679cb290b1214ec793800304763e745df8cf3041207dc7668d79008a350476a82d105560af415893a31c7a3b2c67fc54321a533ce7ce8b290b12161c6794b29839a3c9c2b48003047608d47ce8cff165234047578d7d106e3b24022879503f235047768d7b1df1340667f8b29039a3c9c2b480030476340460b92489a033e7467f8b291c0e093c7554cff839a2d6c7938569000608ec11a8f9d0382595c0e685690b5e16b43208cff1d5e35f4764804503f2350477686e31df133fe60b8cf39d5609447604c17841207dc7668d790dc601146a08ed4977f2efc67f81f719f92efe100820b1d552d6e2b496b2965316c4001823b046a3e743ca8837041635dc703890d80764dc241bceaf1afa382c01f93708f2b33f46708cf3008a4dc234ed127299116c61d3802d2d8516a601b85690e7a3cfc6b487f30bfe14ec42285a88773077c59442d18dc615a401681f506fe1fc43f98861108a1a742ff85b080073b7c1dc8edd00063b842b482d11f3a3ab42fd82d511e21e5410782090422340476c8ee316b638223cacee705aa06c40d980070016012401f853f0a8615e471f8d011dc611845df879503c2072c763479588da2bfa1dcc0031dc215a4168839f1f3a3ab417987951dbe0ee40d881b3007e15e4a8947959dbe07340018ee10ad20b441cf8f9d1d5a17ec1dc879511e25be4a3981f71dce3b8c6808ec70dc6162460b47959f3a3ab40018ee10ad20b441cf83b9039a17ec5e98ed917a201146a08ee7274615e4771864f0dc616c442087ed0e020204680473d806e44ea1dcc79505be00dc71f400385a20e7c7ce8ead0b0a01342fb81b9039a0aac41b8edd07723404a758d2703f63b8c76c8ec70ac2193c2c485ad1dbe20fc6a082c9224e1cf47738edb0cfa000a1dcc8371dba3e74756804d07723b9c6a08ede906f3e74756804d0b0a06e416a8ede87733e74756804d0b0a17dc0e682d1073e17ec1dc8ec703ee07f45e98ed91dc62f4432786e31dbe16c489788451c7e1dcc0148e4c87733e74756804d0b0a06e415585f7039a0b441cf8051077238fc01480710eda1a7c76d82c91dbd1a7e077890c87733e74756858523fd0b467ce8ead0772340434f8837039a07dc7638f3905a23b828ffd12f1dbd0b46026858503720b441c691c58a1649128c9c0ef0f7d0b46155804d0b0a0e3422f831b05a238fc76d802901de5b84486878c9e731a7c7ce8ead106e083477181f71d8e16241dc8561041207342fd8edf1a020e9c0168edd0f2a23c47738d7b8dc6305e2d78b5b90821fb4380479585be0b8471f8ee70f2a44ea41bc69f1f3a3ab42fd85f71dc220dc77185792df2538c0da8d7100920b8471f8ee70f2a44c241bcf9d1d5a20dc02481b105be3b7a41bc3b91a023e7475685f71dc20e9c01685fb1c7e20dc6b88d7b2ce2305c00587951f5a06cc773854308c22d6c5dfc2b7054a3b6a5adcb5b0a162efa3cac2e10f29305e0d88d410f2b1e5477348378bee3b842b480452ae206c4773913b1dbe1e5616482d51db61d7476e469f87723e7475685fb17a62f440228edf0d3e06c416f82d5029d1a7e7ce8ead0bf62f4c5e880451db23b7c6a08ee70ace0ee468081cd0d3e44bc2bc85851dc63b841d3864f0e021fcc4228e09238a16c2380c02d182d1a7e0e68f9d1d5a17ec5e98bd1008a3b7c6a08ee70ace0ee46808e3f005220dc770963707ee117cafd82ab05920b5476d8edd01de19f4085878d0f2a24343808ec70d3e07f48c94837805207347ce8ead0bf6) (ReplayFast.packedGroup 6 0x3c010801d002e551427d8707066605848ca8b8d0f4a1f548cb8ee3abbe0c7a3a1cee1125a3b8c383851f098e049caa58eed0e86209a776c4c70a3e049caa5870721ae3bb43cb8743a3421d0a776c4c71d8e13ec28f81272a961b441ba91d12d2203f445d8335230e1a2c23989309dc73b8c4a64ee7925a14a421984311dbe2882771c4c70a3e049caa586d106ea189c4a889310e120cd49f490d69dc3049ca934edf925a10ac21493e127be25ba76ec37512ee189c4c24edb897e47da76cc43112ed3b5638486190e8938e605c83431c71234e1ba88d28e871b444a883350e85234e4be862712e5232e1ba800f0042007400b88cb0c4e234a768c4531ab53b2e36b91cc9d8f003c010801d002e01d2760c6bb19e53ae625d846e9d5b1414a8b4cf3897633ca730ce571cc20abc1598f8e9d57515475a4e4d89564aea725c4ed09ce129271fc4af255938f671e823d046e3f8271ecdc7046236da488c9110a49348e2718d2281c705bc071815b26453846a2996cc9c1b14348eb4e098a1214b202cc5df00b1381e89291d89c0b012416f81b08adf0aec2b74db3897e1bda6cfc5832a1d363e164954c9b17097c1b54d87841e367a6c0c0cf1c6935fe21e87a69afb22248cb84ff2cc535ee9a2927e9af3370c6cc82311b6535de1818d718232489a2b3c56706ea189a6b4d5d308f24baa2b3c4b90acd0bae93d82ea9acf50e40db4d1183c63ef259dc4310c322cea687c4c12531343638691789a0f0e442168619289a4c2a682c0c926a134060e8902699ff1c249204cfd8da60bdcb144cf78e122d6a679c11908e5338608c87ca982f149c23d919482f710d419b817a977f0cd4a164b6b85e60cc4b72417b8c32105405c817a96b7458c3a24b33866a0d3a594d45328152416365873291e306840cf821e8c43127c36a862082ef0574960915d02ed21869ad85cd052659f430186230ce5212628790ee8e7b13fc39e48379da207ac75544138172104cb4a96508b6b1b642da86fe8fe30b847d64795852a2d7a3c6c70f22691d9e35a93c68ebb143425c86b323e919e614a95188b87170c33c41e79f86079c7db473d8956119a351d0591a491a7e36b914f27561d4a2d5c6d722ea529a18cc6d7063116a62f886f68acf189c359850d273e4c0229dc33f24b6473427a932886fb12ec28f81272da243b4ac8935285ab00740108167277d042e2278886805310a433a40058ae6197c30840039f3a3b140028f2f0a760b5400182351f3a3bec026858503720b242fb81cd1a8244bc11d820d00520df41f68d811b16363c6b3810b1afd0df67988f111e063cd4724810b8dc6464a014c5f703ee08342c28d27009a06e416482ab039a350489785e106fa392c79d8f051a1a3c4c768802901de159c34f805110921db43c6806b0f7e01c4085843b0d2618021bec5f703ee1614693804d03720b240e68d41225e08ec1be8c171c7a3b5476591931d990df63268561039a16240dd8d071a221b8c1be934e837706ecb62453b800a000c11a85fb1ae23c6c77785850bee349c0e6820d03ee342478f8ecf0b1201441f68f1d2d8a567c41f435d805201c216ac005000608ec11a8f9d05aa3ad478d8eef041217da16acec505aa361c87c85f685ab0b549d191290b0a3bc2168c14d2b2504a62c481288597161c2d681bba4d620fa094c5ad2956070202cc6430b16103405d861d104a1e02002c003047608d47ce8f27000a016476282d5025235f47968ef482530b5410496f92252362a036c04f005a15a41d18f5901aa01b202ccf9d1d8a01640028f27000608ec0948d8b008a3504ada912f05be150c8698f131e0a3cec158806706f6544c59983a30a763cc203cc4610ad201e2094c059005a3c9c2b48003047608d42fd8579225e06ec5e88d672df20aac17082c91b1e04a46bf41bb8af244bc0168569008a538c9d18d41041a0aac1648e411df23bac094c46100f303bca4f4059800a3c9c001823b046a3e7402c8eb900f2340c67094fd1a1901e6a75803f1dea3c4c6a094731e760b7c1648e4b05a23c1202cc5a918ce31a47578d7719fa3af41b08215007604e40a68299121a04a4041805700f20162094c14103750016793856906f60dc4001823b0bc208d47ce8005073e0e9c1d082cb02520d742d4c2d50b5244a40d8803f19c116a6104820f1a050d767578d7719fa085401d835c8597066c2d48c6718d23abc6bb8cfd1d76010c058937107e200642db8e07039a2efc02981430b12070c3da881d05960b8c783832c85973b0c8eb867d023a0b2c75845a98092503416f85a91afa340c77980b107e2006408e814323ad16a616f940d009251cc6708d0b0a7702c41f88019023a0ee625d91d6825300141d3839f000608ec11a8f9d025238ec67b8e451ace3904105803f2b1a020c9b98e4f00ae131c3718e3d03be2c4a1bed127039a1d9c5df41299f3a04a4762429da696529a094c005074e15a41bd8003047608d42fd812911e20a74230837d1afa340c77691290dc60af40e681fb1d92162489887f10fe6218442286a30bfe16aa1bec29d0b3a51cc68386e3057a511c37c8b6a853b3be4a398d10825300141d3839f1e4e000c11d823505c204a477c8d11038a363a094c005074e0e7c001823b046a04a46838eed1b020716105803f06b904a62308f27059200dc00283a7073e)) (q (ReplayFast.packedGroup 6 0x3e424bec50f065925ee0d18009003a02640964979836606c42a0896f801208ba482d4f912de026411785ed0aa2150419d812b018653bc2fa8249024e0f8427190ed06de0c0c482832c92e7131403f815092e3372c6d0823f1bf525be19d896d824e06220dec763037925ae1598ed892d32b7c575869315d124c62a192d0922713f4489492d94b223b627e815f13d224b45568333274e21945e288ed069e209c414911b22de56ac875492d93d2057c27e892d178a1c2419a81652bdd24b64f48e3d11e62ec247ec63b2e2123b627e883b0a522f0447e88ed01810ef6202840308a60ef488448fd887a27a2479c63b024e0d0406497110316127c97448ef905245bc05693f091db24bc49886d72d5221ec5868b3705ea472c1a648e5889a172c8d2849f07a123365e09239166d230618884c7031a4cf20b5c79724d902a628080a9020a05aa45fc27b105d22f61ba868b0d2a1a4c4608cf3119922ee2608e08911710d45e74807900e222c68348a985e64a9229dc18d0a7515360ae8178882b10d420a442b81fa48d2209c91f11523b1c21588bf082622f2215c42b2a5224b445f854d09fa12c42188525104e468447287a7117520c628e883091cb1c2498b454d8a9a030245fc93906a210aa45bc79f258920c6b0c8f108a9b3b7449c842b082624b4450854d118a20c419888b7002a22f64a68f072c1224c245bc4fd1dda21444a84831886612c445b84fd0a4a209c95e88311cae3a4447748b79c7212c48c788bc906323b4783960911c9153625888b70856063429d81270a3e104c00780210ab615342a2801707c2389c271815b061a0c0c0db959103960a541be84c5029a176441888bf11fa48c44794929867e0f82480cded120122de19d842b885622dc49c8375001e0de400e850708963982475d45728b6223a45bc92d001e008400e801700ea38f4450488f8a064b143d088830c4910ae44788b70856143c1ba800f06f200742298e609163114c9ab48a988262522215c88f082622dc49688a9085623ac4bd896d187e262421888b1235123ae2ab8545111e104c45b88a90d8a563c475896912fa547c4b948eb911e24b420988b7115210acac788eb1e6a25ba475c92d082622dc44788a9085610c461284fb0a4a20a48cb86250d2624c2215c96b130225e44c2897708564ee43499391105122c6b7788289153142c2099516911f104c45b958f111e03042ab85451dbe3ab4362894912521684454951f126122a676f894c911f104c45b8927125a22a44c089872a6a223c3d48971116223aa454c413115225224b8c5191df922a62a988b70a9a18f4209958f124e24b44b888a91c7223bc19995e1117525c64938553116e153431e84132b1e24b43d188a912e23cd62d0832b215922a630c910b066a22a4146942c91634d744584f2f9f5e380411b9016916f3b7445b4f118e1a0b5276ec375001e0de400e8edc916f24a44968413127210ac2578ec702be13f4295882922de47440b780fd0142540c0568375116a22dc95c96090d16511c4f44f09a01240e411a90b29e0f142ca8b4f05897614342374efd824e1304ac84ef1a9e65034a904ee78e3e465c9574edf8a3a142438687a305a935ee21a84b30b420e446bd4edd8a0e113c730c0b107fd395e386851d0a1e0b5271ec4330f4d386e25c850b08dd37b67308e5705620ad46f64c0f8dae50623a1ce3d1ede3d7c1198d9c88ef3decb5f44138e86249c6078413066224b40078021003a005c49c88a108663b72209ce1b0622303c496800f0042007400b8939114210cc23b96a92a0a389c4a889292a8a0ce42094477925a303c70d8939114210cc1888743001e154c010801d0a9a005c20784772a8a29340c6812712a218f4b85861908a63cca70dc3111dbe3b9c713854d002e23dc0e58e1a9c4f06343ca4e1b9142303c49c892d001e008400e80170196551470d83392ac6254270dc0b90866389c70d969503ba075cad44ee79dbe0c44607892d001e008400e8017066224e445084331dce128c09391a52a8a104c4944ee79dbe22846078939066224b400780171dce020c22693de9dcf10cc18884c7001e008400e801702ae0634aa284131252172ca8a4edf981e24e418884c70e8624b40078021003a005c76f840f11ee228421a828b08ee5514526818d024e4cf40c4895100ce02cc30c96bb2b5111de23b84190672184c8a789509dbf0cc4496800f0042007400b840f114210d476ec4770676551276cc2b91df938e60b0815f1179303e3a18351124d2e3619d83e091971a2c3124743971a1d0c28c88cb1dda0ccc1a2892d003a005c4a6850905aa032c450870d1c712e363a188cb1dda0584199800f0042007400b816700ea2e34a93811f26de459c3d282f3232e54dc3459274971b1c6428c84590a0e53fa3a1c7431271232e3a18b8d1196303c49c4d7daa16540a607cedb01812e3619a8ee112a1232e3a189391dc2063c8bf84c70a3e049caa586d106ea003c010801d002e25444a6807525d6140c8c3868b2a4235f449847438e86003c010801d002e55144968743171a0dd460789510dae549c08f91952236209c86b88cb1dce14a4313929d1db1232e27e88ca981f0ccc4968743171a303c9d384311dbe13e476e4b8d8e0e13ec5c68eed066605848d689509ddb003c010801d002e55125c6d527023e) (q (ReplayFast.packedGroup 6 0x28bc46d88d91566269c28182f70d2a21e4a96888f01822ab407e915281f716144968331070e13d438184e101f644548b340fb8b0a24b41e883870e063c348c7918707a21c0c496870d068a0ca438982a3066216141c38f0d231e057c87b812709ea062c770907301f61b5c34d886d020e393449a8e9d174e4d4c3668575229e4e5c03f826922f1463e52d886d14b145e68bc918791da2ef28bcc86d020e2c3c7328cfb03c23a62786c6d706621c0c786818f0a8a151c5178aad2396269c39285030d3603041798878a0e7131c36b838709c241cc88a8f0d027a1bfc2ba86faa0e716144968331070e13d4381907322cf4b6487bcaad10da2aba839c4c70dae1c4c386813d0dfe46cc37d45858e1a0d14194892d0e260a8c1e8838720e63bfc2c24f97a6861eda2c2c4b9125613848eb837523b63e5c2c293f5027a11da839c92d07a20e1c35b84b91e1a24ac8398ee111b524ae46188d9126a23cc0af892b113a38444149690a0e71adc7cbc3310e2646ec8a74f0d86621c4c2709115031e453c46d88d923753bfeb879536830b049c0c7818490f321e490643d1870e0cc4496870d068a0ca45288aa50a06246c48f871305461c5427a870309c2049c0c2818f17162784436923917122e3c25d86d71c960f448ed8117027a1bf423b93432d990f4648d891f0d161adc38f855d11020e548ea884717090e1e198892d0e261c543818333123e294448d8503070e0bcc17a82f7299a5c0c9a186d7098e1c9437e8b8b0d1621b438f8b8911023bfc35b91d5170a15742948081072a10a41e84387866629440ae891b123e0cc449687130e1a13841c38b851c9a2e2425d8eff17163c348a291db237a453a786c15d0a060ccc48d891f06621c0c27080fd02da1e8444192292e06445409e87249c23140c38184e122de465c708816c9dff140c38184e1095e574c414916f232e4b04708d2a70e3d0e1e199891b123e0cc4389870309c238445c5886d24722e24b8186d7070e3bbe8dd87569c2313140ae850306661c0c27092132a86030490687df22de465c936816d0e3e4a9c5c4492d8e1a384449695cb1dfd384638982a2925b24b426386d70e1a384478686ff12963bbc58a4f0d86262c52777c7130e2a1c344a693429c2324b426386d70e1a0d14194871309ea13c427684e1039a0bd47778f0d20e6529cb4b85750d9a3844aca8f87027604bc69f90f703a6018c7e04eef839a24b426386d70e1a0d1419487130e2a13b4270851d1dde04f409b81472de6552c03186f31f2e3f3469281ed0dee1f447a74f97839a459c496870d068a0ca42708f9703c2075467d8d19020e1edca7d8bc29f2f073436b87130e1a13846a581d30dee3e5c3e8c7b70b0655ba379c6f3281221bc0cf87d09ddf073436b8f1904f63bbc1268ecf22f23c7c3798e4727ea0124b6651798b3a07840ea86f71a12361c75a492d925a1c348bc8ab50e1a572a8bcc70d17aa459c3868345065224b48bc91a70e1a2f2cade870d1786461c26082f70e261c3427091bf2289461e27094a8a2f31c3455a4eff8e1a24b455a4e479dfe391c15b8f24830f15fc0c3439da8120e726fdc7df069d24b61a0917522ce1c341a2832922f21c3427a8127031e062c0598bcb13e224b427e812711e62ee4219918717aa3b2c26380c127de0a34414883322de1f9c3c58dfaa30f0bdc840492d831e1c343898bcb09fa27c40af84e105e6052c09e96a701823b2c5ea84b12462451449651798e1a2e422d4c4b90dae13d4270851d0b2a16a28bac70d2b99459e3868a60a2c71f4c3ee515f850603028aec3372a1a4baa89dc6451e2144d6384833522170d348cd93770fc943e618586fca1df06d4814c0092b05403e244849702a93fe60ed92dc8fa315e42ae47b98fa21ee27e1d6550b593eee22b845d092e122408e81549f6f15940ea85890b593e762b986690bad11662c6845b08b215cc9ce4f8f809e034c0374f7b808655ea20bc72d082d3d8e01d845908ba023cb03448b8912122a406c0d51019016606880589eb7162ca618f59ac6a18727a9c2351b6a44bc6b54f4dac1654041198ff89b77582c8144da39b4608f412082331ec5368e6c98da3046236ea6c9c235047e364a7a5c2bb2bf93d1617d8a8c882f15ec20b4e8d8626529a72dce8d294a396c15d8e9c9dfb009c06d806e80b3014c02c480d9dfa0e8c3f7880d18e1016604380589b93403c6e4452ba96614aa6bccd791e8a3dac1198f5a9e8b08f411b8fdc9823457c6084f3f850a51da1c0c3a707013cee01b8f3e9e733b74b4e4073805a01ca350c2b70d413cd601394d69e23140cb43406580ee019277ec5691eb13bb636b96f69c7b15c471e456f83d215ba6c7c2c91b1d36ce36b8db2800b179c00242c985925ac26c3c03f1b0d3b7e28594d29dbb4edc20946ed89661bb276cc4352671121e25684869d23143cb364e6189fe4eca72cc4af2c71395e19b94de9c7b00e41c14e398db2164ca534dfba3a203f49614dd582c213ecb1d4dcb864a2d026d0c04905b606c2680c2cd01f20a9a679d01d1efa08f46ea438b8a160e2a61fd38b20ad14c62988452984b090c6e84aeb9f1a2b7e1208d9883cf079c56f8e5903ae077c7b841e795d6079c0f181eb1f752bae7a68f4b03e23d4a56fc1cf03aa34024c4c1a3025625eca778017018604b24c3cd4303a6) (ReplayFast.packedGroup 6 0x22dc16082f910d922de2709541126a24e425d81a710db2c3c14b91448f9b22dc3e6472582be508a379d22f24e916a621e85a88d6f3e441578f8482b3101c3a6831901f6056438685ef865a3c9a0acc33d02be1c3438186b708521bcc0ac92392326030421b843d13d217bcaeb8a0e8bdf22742f7415982b21384aa089350bdd1bce35b84e12a821c942f7815902be1c3443686f312a62dda436c43d139917be389870d09c2500477685ef230e1b32392c90b120e10f444b46b789c25504389870d0e4a50042638eed0d9a461c2f7815f0d6d1c96392815989c255045e487130e1a138459c81592a5a1f461e88bbc8e4b13840af85030e261c34294882922de465c0b6862501fa0f44ab2870d09c21c4c07e83d112562cf2379c15f16d24ae45bb91931875056628180fd258a1e8444181588d6f24d42d4c5030a5238444144159a4562f2207dc15922ea45e426386d70e1a0ca43a684070632057c07d87130e2a13b4270851d12460a8c5cd892723262e6435b855d0de6392c7468b0b0e4a496471c85a92e011c96b7981331c8e16a4a1746f38dae16441ca86f7172a1a2c257956a8b53562c3e84159a2ea45e43a68407063203ec0ac80fb063245e48ba89e3098e13842968429222a3a7436b870d06521d340af87130e2a13b428e8331229e0a8c4918aa7124e1c94b79813d026e1bcc20d85a9172e2e6499b816a82b3278c0ac87a509c23a742638aa70a9a51c4b2e415982be140c381916f0faa465c4368158a32712a495d51798e9a101c18c80fb1662140c389870d09c22e7c915952d11021e7c96280fd07a22e628bac0fb166143de8c98476863345d487b831901811ade25c86b6a1ef43dc27095411715451638a84e1067a18b42f8943ea1ef2cbc20387032472558c5c749538b0a20ea18ccb2f22ea1384aa090f70e9a45140ae84070a060c644aa93dd12a612e470888290a5210f44514319a1ee1b5c18c93ad08250c6618c90f68d6f15dc35b86f6a28b03ec8a28b82a2eb03ec5c15145a1ee293487b88df11ba0c6287bc0fb17062cbc203874d0a061c4c38684f50e06138487b89292a822fd455e869502ba1c7c440879f102e497c5f7921f07a143de8ba8b8e91a32b049ee8bf08e9b29448a29179080e291c3a688c5235a0c64ab188d08e9b45e45239145080e1d3460791ac8e9b45e42038a4723364514386874d21ee296c196836d061a297c51f86952bce59e287bc74d22f2466c386831121ed46feb358524a337291c8a28407233646b652f941714b5466e8bc87130e1a1384a00951b0aea1b348c3919b118617ba8cdc33d22f145168a29178a32704f44375083a1060d8c849517981f6294a8bac6952ba917c6b0a85770ce517be389914f2a363bb42f744078e1a298427a8407125245d2203c70d080e03ec5d0870d09c255045e544078e1a101c55a45778aee15d48eb44078be2101c8bc917484e709e41395179867a453c386917922de20a4aad84b117a945e68a787130e1a13840ae92c124da03f41e88bc2a2cf43fc83f45f1a2ea1c4c38684f509c214748b394012a363bb42c686cd22f2461c4a585f0a31f0ae47be518786ea549c09794faa2f30c443a6870d21ed459e3a6917509ea0f848b384070e261c342708bcb09fa2ad45ea815d096248c45e1937b07a145d607d870d1741459e07d870d174245162709540a273030421e89f0a1ef0cb41b6507f89fa211a203c70d167d03ee38680fb080e2cfa839c15f09f657c261bc11702224d52203c0fb186e049c38982a30e1a0d1419484f520ce41cc1a09093031627345978317201203041248406a0e703ec61b84e11d3a2ce476589cd165e291c59e88ef91de20ea74ec18f29513a369a18e8c986f03ec53e870d068a0ca461b8e9d1f2f06547934e9d81f6130452389cd1d3a3c368fb80c09d3b0574726d5e128e22cd261bc0fb152516162c28828952b092c8044a7da27230dc54a4407851a40e214fc0ef005e101c14f45858976384207dc70d068a0ca48ba858501f524b636b84bf2a6e15d437f48cd855e3a7a2c2c6d70e2613b428e84c70546161407e813d025e5a5ca539527281215d48f0819f2381161638982a30dae1c5438684e10b0a2334a5385752ade0dd48b4819f1f2d233638982a30b0a1c3427083130fa245a22c2c4c70dae1c4c38a84ed0a3a1bec37b81372a4e1bca07dc92d0e1a0d1419480fb08be1a6c74e40fb8b0a45d407d892d0e1a0d1419487130e0613844668a5f21021c34381850314fa1c7c440879f1c9a3a7636490b69c9b1c4c38684e107a203f49628b8e94fb0af41588b8f14634b149f296ea919b0bcc09e834d07a21f743ef8bf114fe1f4c8b7919702be0c74281886da4c249d22c2d17501f624b4386834506521c4c38184e105ee554434a834d0fbe465c91484ff0a06420409e814b228a28c453f818f243229f21e8c4bb22890e1ea48906281f70cc4496870d0e2613d438184e1070e0f4407d858525b228bc5598695243254b44478aaf155a03f426091448b0b03ec496833107a20e1c381858510da463c49588cd020e223a466c8cd177924ae34a869b178121b63868345065224b4389871509ea138425d9517125645140888117027a04bc72682f70d2a21b2726d355156521b683f86c72aae15ec7c394f520f5161607d892d06620f441c38703031e)))) (q (q (ReplayFast.packedGroup 6 0x57c19087d70f3e05a411e8243203d31764d1896f0e5a1ca43978365291e322c6468f6492df0d944b78f770a1e3172654c00928d931764b789a319860d941928e850e661c3c38890d318ba0ac47c0905d0482452c6cb4c5d9b4a452c438496f9346330c19282bb19be33144b7823d0a1e3a2c7bd8c5c92df33141b28363064a391c65490d301ea154474587310a1a36944b7811c9d173a2c3994cc586ca0d8c192870f198a434c11f8e469d170d9439594831ab2503a742ccc3064a3a2c6468e849d17321cb418c79856231e2742c72b13460d94a418d591bef369c7bb82331ecd35663958f64998b0c94387872b21a63f72661c36506c6330c7c8902d198a08c49248ffd19331cc43959482934735646fb872d0e521cbc1b28359064a268c64c908293470d8c1b28df70e5a356474583391d0a2f4c056818d13453a2e81b948f057249246e14e8586ca1cb4a924c999d0a1d0c64c968320d135661928df70e5a3fb41b2836320d60ab415c8ea11ab2024c058800b054e3a2a750c22904623a82835cdf70e5e1ca43968fed06ca0d8c645922f1cc63ebc64682af046a51bc7b390699a0256127f6c36506c63a4e924902c9bef0d8c66c4cdb84823e3266cd21119b20aec15e8e6299b33a4c15f8f9097a70c9451a82a100160064915911d1ca60d941ac8a51016249ec3a14a359ca6294493d906b0e5a1ca4397836506b20c948418bd3148e327451a940d24d52f4e835872d0e521cbc1b28359064a33648068cdb217a2f4c120823f0a8237dc9d18fa49efb08f41208fa299e73df4679823f046241a48a68feca17f15e4897506b864a394c528927b06b2291c85f9083056241aa93dc339031a28ba935ce79055e40727b7c3651eed28d6742926b1ede32147d18241146949ae156901d047e41a2924d089047e3e4291cd2391f46402e118900aa47308d4a1a518f8b064e8a742d239231e3a1291cc2ad055e397291ad46b1ffa08c411a82331f2242249d28de2a46300fc0d8522b85460a842a88019045d139e26d84e70e653f767a5905b056a421a750cea10572399c11c8e7a9d43541c7ee4e539dde298a6acce6d1cce08fc7294a2b8c5e4f124c5d091031a262c083850123a21e5c8b7931f1052435c557498b831a0d941b18359064a48c44c58d59145e1c2419c8ea124820abc841498b8d161a5c515898b0672420a6acc13b01fa42441ac884d2456266419c8cdb19b242fc6ac872f0e521cb4a0680d9146b3d946fa4a2b8e121a2c34b82b12dda262e4c58a37050a09f437c8a350b9a28aa918d02d28d6474c917ce7f28d60ae415e8f77223e415a915d091031a28ca8c8c697095a489c92f92ef0b6646444fb5227815a206268fcd1f13b209fc4dd4d1f84fa0a145814cef99de08fc1208ce299df347c11e8cee9beb37d411f8d9ca43f09e4a47823f047a3802789c53f2611277614289dc9d9b3d0c1b290529d7b0b747d648379d7a20dc7664ebda43e3c4c0e88ebca43f07540ef8eb2a42722043cf8168836f01248698543036d47fe21e93f6a39b04ac150948ca397057c9c0515d87c2138c74e51598dae05643a950278a1612e48eb4f71a04e07a40f78f70a04f409c0f28f8a962b140c4428b15173a1e948cb82411e212c560ae915c961b45ec07e93e3258923de546871902e623dc5878b1316122c5495c96090d1647145864dd58d16471247bc8f7147e2c3c584928f162e1b5c6ea928f162e0c148ac8b0d2d6e1a2ca0051938dae37560ac939a91ef464c51f8b0f11ee23d45848b0b0a060ccc9d38dd5162e21ec8af519395ee0aac51f8b0f16122c2c281815d232623b49d38b1702b21b5c27d93470c76104c47a8b09161646f471c82f32d2d2c563708b1523962c3a58acaf7162a2c2451f8a8d0a0648ac440881724be2c3428295412cd22c2a8e5cb1315ee2c5425886952ad62c228e0c50b26f91a1615196cb0d0a5a5a8d6c30d28fa053a435c4fd2bde57d4435815b01664ac28cdc155029e049c0ca5179869e1f743f291a123aa35a28bad2a12bdd453e6ec8f85046e3fca8a2d703156543a627e929f21ad3d7e15682b11f653bbe1ac801497a743a4ac24bd197a62f426dbceef1b6e3d7c11d8d9c9b6f090c11c8db69ddf37d47d1823720153a3651f82fb14bd391e7238e8d20420ab47ba4e8d85760ac47b44e47a0563dac15a901a8d7b143435e4b11860e2c42240c6d109024b8a71cc1610666588a6c6c30f26861be26c4c50325cd34f60c781272db1342e263830b255130ee1b18efa96ef3bcc68580d91b112b6e5098c2301722b6a5b8c1e10f67009c3d94b698006363477282371d7d254e285851a925715e410685d6921715e410685d4920f143c1ff48b7882650f431e486d8afe44ba3e8c4fd16e205a23e6cd451a5a0c5c69e474d8e261c5490a8eee8e4b0c5ca444585add23e94156906a8a6b057c28195c724e911de72d90d308ed101e849949320cd0c660d081a304dd0b063cb847b0a6905663a68407063203ec0ac82c10b0a057c381923923261f34ab189450e4a2f023e6d56312911616203874d063203ec0ac82c12ac6057c59e92b92bd21614ab242c189c203ecaa08b3901f6056427095410e9a1c4c38682c101fa041cab187d08e4b12ec14a9144858303ec0ac956309c255043a68407063224e449a8bc90d2a1f343928bbd0976) (ReplayFast.packedGroup 6 0x32ec8a787311ab106763928fa50e4a0ab48414103a9161adc73140a78e1e4b6c2fa4029814e42447778bcd01e22f4c0af802924da45bc41490911dde464405381a300260d8c1a293b912a227cc5eb843d10c2103a014c0a71dde040c8b78829033a2f1428680a7013a068c00983651dde0d8c1928457097600a409d8111022e087411393a1039215dca7789512456026c11692a309ee157424d95a6805312ec5e984fd014e068c1b28eef06c60c941a291eb08de1af48ed83750e5a1aacb6589d913e62f5c14284b1081e14943148028833b42447778bcc8207029c8488bd301e20d947778363064a040c50e8c39015a143425d816901fa476c394872d05360b4a081c15f1dde13f49b240a7831a424411480f117a6057c009836506c60d6419285150e1206a419c831f0fae1f543ec91d50f3e1ea4444817926de11ec23e84850242048c3a4922b12de067405389eb015a05a415782b31f11029e27e92c10a4a05bc26c8103081a029c1b985e30ed106a60af8aaf134e13f4056816f22de20a483f945f15522acc04085d1044d03c65e9801306ca0d8c19280f1031a06a4190885322de20a427e945f0b31214e9608169015a26a22cccb8f23d61acc8e989e10c6a391c14280c0864303c407e850d06ca0d8c19284bb23b61ca4396829b1986487c91742d386ca0d8c16996cb28a208fc6cc82af1b2d0a6e07e91db07823a24a2082a701622764a288093046a08fc63941a9a1222e2a0b8c3c1054d03c60788107171103c6848818d01e205c45f88bef157627a425890b882e346444688bf481e30d8c1b28013035204ec113818d212217342e88321053616645f989f702e20a140788d948b334f7455f89a9050a3dda190cbef157627a45f1815d015a10e4257885285370c845f28abd053612ac8b54321909a0a6e15d8cc283530d8c1b2829a8027004c0d48b08853739fc66c8e630e5a08fc75341a9802606a413fc325165d06a600981a904fa27820d4c365034e3dda078c36506c63dac63b8325078203c4a3289d91caa0a9c15e8f7481e30c944be836506c612ec74287290e1e391c86991da80273bbc19281a90536004c583827d13bd004e0d48eef162e004c14d81a91ca63bbc1ac818d04fa069c4dc80f113d2041cab98e5c81e3069c13e8eef06c614348f584bb144e476c17c87290e5a31fc7c68e8515bd004e14d81a906ca3bbc1b183210b32004c09d83c1145625c40d3827f04823e343068a22802703c422e801303c6075c0f7813b027e311cac98d148b3306a47778b16864304ec14d81a91ca63bbc1b18321014216644b881a704fe0904511860d19de07bc7c6497181b234840f18d428b3302b44e5432183523bbc1b1829b01fa394c0b4916f10521664192813b1456272c1428b2d06ca25f43068cef1b46037c04e8971080a113c0258321023928ae5158d9903ca33a2515c1e303de338a2ccc29b0352394c1b28eef06c60c947bd804312fa02c408e801b003a12ec848813b025e0c8462396fd0e52475c1c492a30b3250240f3432193962cac14284fd108e2cb49898b24853706a4777829b06422c5a4ecc9d9145639d4159901a94570ae41568e7293b33daca4a8e548783006400580b086430d8c1b2832512fa069c63b8f6b18ea0c8472a82bd292a3dd468082a70e521cb427b801900163dcc04e80b11eae08ec169432186ca0d8c0d38f6b064a25f409d8d1703ea3dc41908e470d0a434c343925712610c861b28363034e31d463b8e531dde1ca47b2933505a736546e182ad05760ae46e08dcf05a635b214dc32503523bbc5a041a986ca06a47bb8321064a0a6c662832506420a6c1ac81a91376347c51e815f0e120d9419c860d14563e8c57e823525964d7214dc32506b20d8c19081a904fe09f414d83391f1207c40eb81ef1f423d4468d805715fe00ec4ec8083016202541e08e9095ff0d646428c8306ca36743a18c991ef90a6e192832104fa06344d241a986421c241b28359064a06a4398872d053632440c68a8b0672324c1188c9d207e327c6ac912b1cf22bfc1fc903a99270c9451e815f229a0284396873106b20c7c64a8c930fae35643cf912b02de140457f4c9183520a6c8a6872b0e620d8c67981e3046207946488c9524ce34aa679c1a905360c841b28cad0e5a1cc41b2832513461cc41928f7b1ab1268e89583f9187e2cda14dc1a90e561cc41b283630536268c6bc81e318af3f9c11b8dd09347268c62accab195a520a4d1c1e3047a315c62a948285370c841928af683530c841b28363064a0a6c4d183391d2606a466281e30d43309482941a986c60d94190829b13463a4c19c832519e633140f481a913460d94192871924a61c3c388914b2a921a840588019054a417418b8fe68d43002c021803b008e0a946978cf90d4234d2679c1e3198b063454549a3a4a60d941ac8711134608f462e8df5146b024c2fa49a3a07a090c11c8dc722963f8214dc32106ca0d64192872f0e523fb4662829b146a33cc4d1818d1d16078c0f48c9d207a34cc12192671b8d3a2e545815f137602b46e38e8515fe14040b7931f0f2d3a1625d8e889b8f37d46e34cf3864a337e19c818d1525335e9f6816e998b0c941b296cb28dd317611f900a9347335c11f8c9e92df33cc80e43218e120d944d180fd12de1cb41698a3518ba3fb4156905d0452)) (q (ReplayFast.packedGroup 6 0x305a318cb89193e3394318952912ea220465c4975a3aa20ec5e0463199ca13f4a00868b2a52337c2938529095e464c4f4843d185e25d44bb8631184d33964f4833d052a18b418c8f3908521e9a671c15924b5337e414919724ea2f0a64fcb89193e27a427e8bc1198b20ec661c82922de1d1a64fc9e9193e049c0c688c10d7a32ee0568d90997313f406096631785327e55692911789327641388290fa645bc649d197053d324690496e091db23b45cc4581851a16049f741e783ae079a642c285266130be21e8433185d320e302939898ef0bdc1a94c758472414a639c50f0d6a47d262ed63d0181316e21384128b8711342e14c599052556a62bc5ff1e213156af784d72cc1311eb3b89e889a30a54a0d44cf89a2133a5f7c31310c10a7e0af96eb0a0649d496293f124c20a7a454c34d11524b125b5cb5b16d60d4a267c4cf26592f8e260818f024e05425e9c2ad11fd2dbe1f68886966f09644b74b2d9aa63e7c0f690ac965737cc8598b2984764022592d17323e92bfe73a902b056e406a57ed0571f6607946b1487190e22aec11f8f4a90e30ab4158887095bf474c550caa120be3e1415d90709577365c7b482411f012336466906695433d7c7c882b521152a6e6ff82b71bad2a669ff940b0e6928ae0288589284d288e89192dc93af1234247859a9397431481649a3874e2dc24c5d0390e871d0c80441e38b26585a0ebc1d703c6081c4c5902d039e3f124c5c1d11a21075e7c88f7703de075c69082071ea925c60f18f911eee07bc69041e392e2350c0f18d3a92e307a49c645398a7218724b7d0092b4640e220fc37706f2107c20948d78422538a46ac093229a17d439c4899860a4f52314c62f082618a244bc6b527cd214642881db03b233b2428cce503e636b23d4cce71b5207846e64743846637ca05fc4f1017e4a8a385c2bd1d851a26b1f8efa88173f9c11f901688073d9c1168f7684ff003400f811c8083131c2da91732cfa5a5a014c7a904fe1d0c0af896f0e1214543448013064a4fcc01489a51132225c4eb833909fa21444ed84c7062216d43ae89e90952102c050897d0c1a47d4345917324fa0f6c07e8403080a4d2c0a7870b0081102e22a84fd02be05bc3cc87970852446c3ed854d07aa102c05992f513a900a60af80ad0052235446b8a9d09fa05bc3cd916f102a20a483f945f15322a842e583112d5a1be43ae934b0d165b5c54d4029815a057c384833900522ce23d4d091064a1a243a1827f12de25c43d48b6e92e30c94344874312de09fc3d483250d1209fc4b78013153a275c19c82851e5525bea948dca91a3024ca774853820e1404881925e8fb3406c7bc823f20b504b69a9812c8faf12ec07847a9a52226946bf8a9e8ed3000c3d487691ded1ea60018ee48ed308c475f4743864a291a35ec03b121a3a0a35bc01318211a2619d86888d5703242094689a1220c9459c827f064a004c34486ab0f4e291a355c32513991a26093818901922cd421989cc8bc74f8c0b7440f807e53aca0586f88323027420240f18a1a47b45948e0c802703c4192801323da3bbc1b181911ca644745c9815f081e503485f86f917ae508c5e284bb1c19103e0af86890bc62f14a11926d17ae1e6c40a840f0d16501c8488bcc881f25440cf86f923de15e42de92a3081e494a2f1d1ed0bc51a268f68107178a178e28684bb1652174628684748b3309047ed44d989b239ac7fd82b71fd1136626c8e6f055e3fc226cc2bd056239a223ece67048235aa190cfe51b7a090480a42d385a608cc11d8e7a85a735b411a8d7285374e8c1e09642833b3d346dd4191832206744f08339031a269a0cec19117a603c4192801323da02b414d82d3212206345c58aa509fa05740b7916f1052067431393dd17110b4e19c80f1064a004c8f6818d13163c14556429b97a602b40c8801306c603f4a0690bf02d21be48b78829033a0ce4848818d155e20ec559419d971e424441d8b8a83232f4c0c880ad21222f4c078819d02be1c24192801323da262c0148bbd0a1a12ec59491d6833b42440c68b8b154a13f40ae816f0f2e45bc88d9695105205e45c3907f016643cc5c2419193c206345e980f1064a004c8f69091131627ac4d389e909fa214431389ee81e30c945e980f1015a2732078c359064a3bbc0098bd316820d9459780f1167a47b4313829b0e12057c59b850102de1e5c3e9947b063d03c60af8b4101e20ce45498191139a2ce405684fd19ad03c64e6870902be02b40149091167100a627e816502dd004e014801306ca0d8c1ac832501e20b4c190819d139a0a14060847d01e20b4c190801306ca0d8c1ac819d0182183491c825b1c2e5b8c0698d1a88fb08fc3068c5d04b65b8c71b80d31aad0c8657f823d0641103e30390df23ca1a22190c2d306ca0d643a18c591b8e316c64c42d380523bbc1928b410537337c597419d843a5b8c0ce422d846208d47d741c9846208f46df41a998ae3dda078c365195606a4078872d0e6200a41b28325195a3ddc7f382371ba235644d141a981e21cac398836518a903c61b2905306ca03c46128f6e81e303c41b28f771fce08e4766419d843a243413640f18126452c2a985490a8202740d18365078232ac656931d031a059a014c029064a474c192802906c65b2c66c4029805203c41b2836306b2040c0ce905d1972) (q (ReplayFast.packedGroup 6 0x4b049b7854d02de03fc082894712860bfc091910c876f017c4798127076d0196032885a876f27bc2808bc90952149c414883322de1f9c3a38be9073b10cc435434b90160c7a1a3d093068e4202176c11516210b961a081730256104c0964173868223f406484a3031103ee3ab875509465b6a02fc05f1db603ea09bcec91dea078468140fb80be0d1407d813729ee1b5c18596970d160d1426396a9294e46940b991b709e20b9443d893512365adc4a542e586ee003c2098edd0c560654334866f2776109c9b9825f05c60b947cc41379d96236c46c887a81f703ec949405f80be0302092c50108be05b40b780fd01421714a0f405f80be0bb409b839d250a14741a280fb0a120b548ac86d70ea209ac12a863b024a23640ae819f034a0a348ac833106961a2c16089030172459470f8bd31c250e76176834506520a348ac86d701f61d4412a9038826f017c176834501f64a1428e81370a120b541ce42c182ba0b021cec34501f62274092413780be0bb409b89f10a0227344f08107146104de176834501f64a1420c88951126049636b84c7073a142497b917f0ea2147409291bb2a6e36cc399845b062604dc1db876a88331b5c1a282ed01f61d448ac832904aa58aa1ced21707390b0693682c110e50e7628486b10e650bb6176828d061654dc354868b0dae131c37f892d29ee4a14280839d0dae10644a5839b0eae4d1c198894d09da057428e91e12c0a502220cc51d2bda246c48f839b0d3e4d1c19884ed23c21d94b55439d851a54dc345892d156a1b5c46c839b0eae4d1c19887032a9d0e6e31d841323750bb62809285061653dc49695370dae131c37f86a9134e27c4450889d13c246ec6b6934705121c549a189bc80bf03041ce834500be0654176839b068a03ec36b850108321d641988580883310f414684a90a02149c4168859098e1b5c309863b0cb6167420c884d0d161bf417996a68833041c59a841915250e6e4d393dd13990bb625485010a4e20cc3f385130a02160419884c70952149c413911b105245bc416885906160a3436b82ed02ba4b0448980fd19725b643ac811f09e24e541cd8b8685db14042c08331098e12a4293882922de465c4168859061653dc21e828d0dae117c46d8ab5154a0bb4312870723a24fac3ac868b0e4203f405084e109e21bf42fd85c5029d144e141834f01c7550c4d3405f873a017c1a280fb024e12a42808527105a2164419878b0fce20a42d9916f098e1b5c97283410eb2184c05e828d087a5a9c32c865b05e617ec2ce86fd0d162134b3280fd06f64b0c0aa80b300ce062c07184e309e64c9205ec4a90a02149c414916f017a0ef60af926d139902f64e7865713f9017e1ce94f706163b8409384a90a02149c416885910661e2c414919722de131c36b834105060ef421e82ed0eb213d4725818b00be02cc05e80e700ce507c07e810f022a474448d802285db32e431991d1034a067c4a580fd11960bb21dec4a90a02149c416885905060d0447994f706163b84093882922de144426386d708aa278444e89e713e2057c8e893eb08621c1c400852b01fa028431983d50bf61d6427083bc873b03041ce8637068a06544f5828d0a26493c9a4863b04d6095470595b7155d18de972851397962e2c59c81070d36223a1cec345073a0654a7b85010a262abc5c58bcb02ba0ccc51891c701fa047cb6c4513851a27aa1ced4f71dc2049c18584c70dae1404479834113d62e2c49a8bcb17660a343838513086a215c319875909ea392c0c5805f01660e74345871f111e220444180fd0f121f9c961439d8dae1d6472584ed0a3a0e72319c6d70c2618dc319865b23724b8242bc70702be049c280845510aa215c42e885f0fb645bc8cb87890fce0f549f891d10e42028407e85fb25860ef4697c4e3239d0e7637e8d2f073935e69368b389973247c48d86d70c2618ec31b8633170e46e465c4d73a45a132a6b6c3331ad70d3cb7787de9ab32f2c9ee8b3e9aaf2abc5498ab50caf041ca15434ba5ee10a49a48613249e0cc4284870d097e1b5ca9b865705e60d2a697c6d70986419437e47ff8ffe1f6a65cc6fd08624ec2518c33302ba05b44478a310f2e45bc88d87df232a0d341a7812105121efa062d389018a008a497c0c1030b06145e046eb8a061baa0c2ccb91a5e27a45c4828d1aae2efc5568bc5031e0d048e488f3082606141a982f3125e5b920c2c18f09820614271852f08525ad405987df0fc645bc3c380e700ce2f8c07e92c51785355e0ae89e9051a2e241998bbf2bc254c45e28bb101664462699c15d06664a0a476cb8911da2ef2697ccef1731324e3ea8c929a570c4426386b5292e4a34aaa9273249a19a420f4d1f8f1e5b8268dc33b22b9137e26f8d1789e21cda366c6f90daa1b3205fc44510924e7c05f4d1599ce0302688c5030d2a3b9a680c5030dd61a54b604cf98982064cafb80c099e74c7c28187970e8d1c76b3095c50e3933be1a88cb899db21dcb304ce98e0e339e2819661245a57ba65cccb9177923368408e9f119a0af415390b699cb13ec38391be99bf5bbc4444cb98c62296264fd31f104e59dc23d8479247d30be8b1831c984f0cd49414c1782564d4c0c4497789fa4fba4bac0ad231918c65c4863111d9244e0af84fd066621941a7897502de0374067891292eb1e5c8b7911b1052) (ReplayFast.packedGroup 6 0x195c551410597b22f3432b8104873b4794a584349817a017c1ce83bd06920bcc185831308a212a421390d7178e20cc3f38353050e2c22213cb41020e341421384331775109e25485010a4a441497888290d160dec8b7842688a30c4c18582f3077a1e8c5e686b10a0211440838b0f050e18ac5c544518a021ffa1a4c05f017a0e7422883bd0f46140434c8739069212a486b882922de16cc3c481072316119434584d28f131e2457b82872c650d2639c84c70a021ac43df87ff020e2c3c143862b06921f7c2d989550b6a143c6be91f5164a1a2c31184672d4612ac5f247ff96022d0c143815f22e91ce62808345179a12a45a081070e724bbc8e8868b0f3645bc37c88151052172c2328525108e0dec219884918451ce64b289630082143c3068711064e1ce23dfcb0f05ea2ce2228c3bd251a172c14087a3024e140422887bf0952435cb19882910660cd48b787e7170a10e443547bf898e24d449c8c728d630cd45c54451877a02b494685cb0f462f345c98baf02be10e43cc43bd88a21e8c1de46998b9a4d6c31a829311e2127c36a86b110c219663148379279e104a228c9f32e0e1e8c280865913d612a4b19827b13790e7605e839d031e5734093818f1d3a138c0c18451098e0c2c69e933d00aa536431a82e31e4d0e7634c80bd0a021efc86b882922de1ffc1ce874717210e763ff87bf21ae20a483990d7105220cc3f3916f024e34141ce8b868fff1efc4f890d71052465c78888270e0a45bc3e985010cb227840af93eb04760c7a3dfc50113d60a245c5476589de062a34cc05f0d322f6425495d3105245bc02f8501082227ca34cc05f179918ae95091d089a70dec213c50f0c1a495c278964b08090ede287936a817b030431580bd00be0edc280828d0d321efc97b87a30852131c14685010eca2a4c083893d0f2e1e748b7880523421e1c3ef8f3f06a656fc05982f3151a1ffc26a84d307aa202c24f86d10e82184c30c84271555202eb4b93970d1645f455447ff885251c42258aab22022aa23dfd2f70f4610a455b8bcf08862eea34cc7a31a162b143688699069e1f748d0930d12e91a66562834f0fbe45bc208c74717250ede315805f076e1efc34c85010b022b142808581066a0cc486b882922de049c2808b2f020e49b4931815b09aa062c20880c9170d1efe34c828d0f7d0bfe0af8709066a0bfa3dfcb8b02be0cd43df834e8d332f3486b882922de1ffa1dbc62b00be140434c883910160c2c1db48398a022f34405cac50b011a6602f862b1016049c14685010d322e2c056815f184d202e0938bcd0d33435c21e8829106645bc3f3886a876f0d140ca828d076e2aba144c15f051118ae05e805f0d32140440587a313e6273431589a690174bdc21487a3068a0c2c9468343158a27840af82832c7a4a0c82087e30532080c625820d10b22d541218fa4877b27ac86b882922de0ef44f047ff9726057c9368b408f7f1f7c8b78d788d33017c4f590d710661f9c4f9963d0cb30cd44f0462b85061efa30ac9df16762752299c33713d90dce444889122de1f9c45440bd817a0302191c18f2bb902f605e805f0a0227c45c8815f17b20a2619a8974817b02f43ff828906460a3444284bf0e0a2a9448f891b024e063c28395dd0a662e1c214861926661f745b54323851a1c1428a850108aa057c19a8cf72bc64a0c1a786150c2e1864347869901461f743e987db06460dcc9eb42898ffe02f44f083350c5614046b582890cb218dc8e880fd134e049c0c78d3d23620c4c4dd46378e0a1e5c3d086368fff1ffc02f8b931003057c67447ff80be27ca3dfc337020e27b23b2c15d066e25d23a2c4430d9d049605692132cc102f602f80bd0182017c5e590d710661f9c5ec89f117220a3459940bd818214043b28657024a1d1405e85810f130cd45974125a1ae20a48cb882723420c2c09292bf0d165a5c24f86d125d64c6c19a8ac50c2618649e88b86824b0c2c86b88330f161f9c414919722de209c28884c70a0211544f9828d0b0210f456281271726057c38391d127d618943ed872101fa1a2c1ea85fb25861be469781248ecb140422a8bcd0a2a1c144f5828d171624dc499815f066a4a0caf18cf7069e028c34786990c2a185c30c87dd10721ffa05ec0bd13d51d5612490088e8b2f3432b8b408e7b0cac78c471f97221c5655a929117951afe1418d6a8cb30cd4382850123064364518924101fe1efa31bd1a1110644ec3a246338342067c10e462b8a021a6cb5293cc8a274fec23344198ae63b4a1dbc33702ba27b48e380fd023e46c2082cb4116722ea46ac405f8a26017c0828419076e05641a2970305821716345852a8a27106428983b7876e18ac3d185c48c571064083805f020a117c319805f020a0d14194862b076d18ce5708af1111e2b02315c45f0d92063ca108f248b8b017c559451382ba49b43cd88150f2e446c083810500be50844f78bd510e61cf423d8bab26da4e545db43b78832144c02f83b727ba2aca295c50f064e1cda289c05f1791106602f810516790bfe617834e820b017c08284c105fe45b40c78ab313de38242149471179e2eda17fc1050982017c2808bd51e1a4a1414191451ad62e3a0b7c6bf0c1e494a082c3b70556017c2808bc90952149c41388291066446c8b787e7228a58cc8d595f504f626d402f850102ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19ca1efc177023e4a7404f851d0a1a1c3416a85810e9e182427e91d10f2e446c559849f21d625144f780b3017248541ef8bb68b032514b24417782ee4a4420d4567895e2eaa299c3dd096e0e142268111227913c604f800d1781139e2a285570cb113569438bd4863b0ddc1bc8c5a823f030404f831d023d10ae3a6943a884b12bc56b441b813e2aca18ec9ef1afe2e3a0bbc09f17ad04ce04f8b8e823f2f2404fc1771db6027a063c5032395027e0bb831d013e031c060811f0266106c146842502f612fc29980fd23d6109ea388bb8884b25445ec894f1275106e4f8889d114224ea099c50510361b5c0998159222a461c77f8751129646f208fc505103612fc08f888708520d241468885076b51c45e78bba869327cc4e6850302ba460c86c83492c99047e281815d0a0a206c36b915902b244548c38eff0ea2221c198868b076a0a34af096ab2bda047c88b841b170d0ed644e91bc818f030446c88db018e24ec55a40c7876a2adc28189a7051a031c345916111061f9c562834e818f0ed455b89a70e0a031a1dac50510361b5c0ac9115230e1d442128efe86930cdc31b8884863b05dc04f800d155a0c740ae84bf13d20304af0947117610c761998b8882ef027c1a4831d085647ac07e83b509aa4814099817709ce253c21344e782662d0226ad20502662a4c46c8427a40a189c35993590f6e0dd425c92550a1a47c48f583450eba183409e923309ce13c427a970d06862b1421343b5a3d603f4359920526b204cc3df8aaf2b3a0ed45e644279e523adc15a8f00863b027c1a4800d063a109c26a91eb01fa159c0bbc33702ed159e09991eb01fa0304960916f105225dc4f944d582661352213c133084d0ed60ae90af2c5104ce31391eb0d6612e422b851d0dae4d2498792770dee0c4c09983b50ed5135655b91eb01fa1c545524427955e56748f580fd01822f3414189ec87171a2c87a43498692027c1a281952b91045e08b838a884b23648de434999c210aa0bbd2c102ee45bc23d8c58838f46e4b82409f813e1e8c04f800d038e0b5e0c7919c838f2f0c76d9285031e049c25f8bc517120cd406083731daa57745d84125815a37ca063cc3d01fa049204fc00d038e0b5c04f842723d603f438a89e123d603f438a86b3024e131c27e9575170a10e483f87d1104e20a4419880522de1f9c0b6862b09aa473c97e8739170e0cc468285810181027e38c88d3069227ac213893523d6044408b8b8b0d6203f41a2809f01820c9c2b3409f8e12057c1468cf7069e184c30c87dd0fbe2ecc3e9916f063e05a411480a1013e031c0114349868a481447642d7838e003416b84fd084e12e40938349084a2e4419a8715226a160407e82f302aa019c06084b71c3634145d6837b075a2ee2212c42709721bf41a48345065218d438284fd12362cbc48f850b084a20a48b79197257e1a2c8ed873901fa474c38f833102d245e488580cf0562388a212c84727de5a445c280c1084a2e1a39cc50b123e246c09384fd23b611b40888117170a4d5483f90ff0c551bf667084268693278431a89f085af071c35889eb17162f2c0af850312e9071e0068345038e0d2416b86fd0d6612e44f9873d17251bf61a2834905ae2f321a4d2e50691071e21581c70dfa12e44f987390e932f6439e868b111e55ac07e84af096e2eba39ec4fd23ba11b407e8baf22ce474239cc42b038e2e4a37ec42b179a071e39e84fd0dae33840ac8ee109723b2c47983410eb2184c0608739038e5a9c14693ef05e620a4416919710b2196c2ce86fd0d1646f44a5862512351ce636b83410eb2338477084b9113a46f476f873923b91cf636b8ce102b23b841a08759126a46f4b3f8edf0e73474c8ef839a8e3f044408b935287ab115c26a83d51c2213da38ac33509fa1c240b291d08d3345bc31546358e0a13f419a8c9d02ca35a464988888c57138c0ad962c8a9b108420944d38342068c13642d7897247ac359850f0e1a49dc16b873688a303f4345967e88570034213c34511d90ef68928610869318c461c431d8c622ef2160c42b01c10a2619a8b8e80bf4684975400d801a0b0402f850105122e3a160c00d13dd09ee57189da84e7138c8f34105ab22008a05ec15d02be2b0202fc05f17ae003605e8edb001a04141a480bd00be140413d8273274e4f74597427384f60cdc0ae8501068a2ce408382c124da1e5c88d87d323420d0c5c5936f0a9a1c2424280b3063e0c743a482290562184c139862a84f70ef455790d710661f9c13d835305ea2a4a1dec3bd156a2a3422f834506264d6c31a868b032a4d2c07e827f231623a443043bd8e32355a006c0bd1db60c2c0828349017a017c1a28343158a109c1de800d0e3d0ef61de8104884f0d2402f8ac5068a0d0c1858105017a109c228800d8d6a342c94688970daa170400644518e2a2b0a213c3450e320d2402f8343158a065439e43bd8a0222145ce8b151112465c1209686820b0d2405e805f077a1404562810505e60c4c4f98b9316822c5c08382870c55041676d81050e7227ca1dec05f017a0d241a2830b077a1ad4685928d112e1b542e08343158a00362878d7d0c1a4dac00d800d033e068c0588db6877b02f476d805f06920ef45628bcd02ba140486b8865069e209c4148b9317b21f4c8cb87071dc50ef61a4805f156d04165e6810515ea) (ReplayFast.packedGroup 6 0xbc046827b0a022e4c0af897505021d1c198916f0fbe0d4c179894f2a565ad435596e484f71e8c572408d811a09ec19b815d051200bc5e1850112ea27c213dc27b09ce2ad213dc08d04f613043828503001a1b4c017833505e63d1455684ad0d260c8c95f8ee701fa22042ce881708c60dec2488aa90b423c3219ac427155909ee260808d005e049c0c78503001a09ec179815301fa0c8c5c49535066a0dca191c4ad0d26144a13dc42707aa2e22085c4ad0b424c1c191408d811a042c4f8408d8216023413d84c123ee1404aa189e10d7e0302146c42d2b4909ee085827b250a269a085c10b051a182629580c082171824085861d02ba572ca9880b3017244645dc461d97b21826085808d001a1a4c26091f7018217162ff8d730dd514ae26091f6821714ac08592851569042e04684c1021647dc0608801154916063648329216d042e0068693005e027c085457799060ff2295c27b17b1139e2838e9c84f70234017800d013e1a4c55b810b8982049c0c78f471e4e4a6c364408d813e00bc04640c7805e027c06383af0119031e00682f7005e027c063827b030a48f408584e7031e269a273d16d27f909ee08584c1018e1e8c704844f1365042e04f802f018e09ec15586c9068a042c0c795d884f70aac50b410b818e00bc00689e90a02497ca11881509ae21f491489b6818f0034017809f244e023626091f7125d00be046802f240a2734063810b02ba02340179205096a09ec1998e4c84f700bc0469205165d031e046802f240a1e8c549408d818e023413d40c7a1e200bc273870d001a0d1413d815d05ee481406395430b8a450a063c27b005e139c38684b5001a042c0ae82f7240a483406387dd0fc2446c40182f7068a51c4295868b2b624c649ca8be089cf43c4006810b04f60bdc2738a1313fe0cccadc96210fc21214a2544e7801a042c17b84e684f715dc13d89a68aef43c4085800d05ee031c13d8aa88a2f186432d8855100a468468344f1872e1eaa273c0c7175d042e08580c0818f10ec06344d58b16187224fc361187511fe016880c888f09046c943818ac60e02213d2b30019106e32390e687ff20bc00643df977e00321eec1e12d890f56911800c876b0ddc27341b7859e06da1d7d5bd00190e3e8d3800c822f12ec08b437d9076003204fc6e1013d0a263828503001a0cdc9768889232e1c84144824111090d260c6837c85ff1314b8a42cb83c20b2a16cc6d90c410a262818b9c82f712748fe4133867211fa091d24505b235c2017c02f289d048625b82e308d9047e26b95ee81c710347ad402f821600ba046c337001a0bdc67e90e12c4203f43f0847b187a200cb23402f8182063c25a802f011a27c455a8bd902f6109a046c02f110e10a40c78505096a0234922868b01c6047c09983b4823f112c281800d156e2aa436987050b4212cc77340e3934e04cc4f9408d910e10a40068505096a023408f8133168251c487882f701c5047e0068887085243c407d80c7155103ee17b8a92811b0d2404640e38266141425a8519018e0bfc61140c7801a141425a9250811b140c00689a513720bdc34a92b522c212cc43b89ad2342111c99089ae805f00340c786e11d5a1414017808d248a1b0c35789f1051a2ad40ae894b2b965784a988bb9016646ecb73408d801a27c414680c702ba2cfc17b8c770fba1f8488d80e317724db431d8745175a0e3c04640e3900603ec9ca8bad28ae4c62063c18f1569023628284b50b4210ec376402f801a063c28284b508be0a24b5c961f10d21fdc1d782ab248a0464345802f051a047c4758aa90b4210ec8e1402f911e14d4017911b0a06269c44d889f01c6465428b90eb018e0484091808d19210ebe006961f0fbe0eb4146811f18ee2a4a1d6c9cd2b72269a191c5a109660eba144c00d0dc23ab42828289248a046436194f306f6278425b828d0d1600345c285a108764d9c3f0834f0662246c215428982b200343708ead0a0a12d428c8457022e0a2425b838508da112c0889597227a0f7486a83fe85130d14194800d0a0a12d428c84570dc22e142d090ad0aee4e0c2e98c3d025e502210dc2f7139903ee28284b5085a5702076c6e70c9e132a006c00d09e102f61a0862d22a603b407d400d801a12d48fb821b013e02f45eb8b8f01820a24384828d16b62ed430c8ab306462eda05ec00d096a47dc04f9471250a02f48a280c1176e578455942ff8172140c0ae920d0fba1f7cb27933b22de0f5443c868b0c5509ee2828e9c8267140c0ae833723061c143458c3d01fa456a08fc3332c3e37ea006c09f17920034318809f171e09ec902850d026612ec08f821b07be11bc1bd92871a0a13f404f8b3d17ae2edc25b83350e1244d438a816517560abc9f583ad01b20bfa13dc09f17aa09ec10d84bb001a18d43a443df813e09ec07e871517ad09ee13d821b0266047c479809f09aa12ec27e809f23ba12dc3458625110247544239691184109ee10d813311e613f404f80fd23a245bc414852908662eda10dc09f13dd05de306844d0a665c4a099c09f171e027c09984bb09fa05dc08c821b136a2bc48ee84b70d162b5c31290fd108d086e04f891313dd05de04f84fd083638e4489827a826704cc04f92050a1a0d140ca84bb023e05dc28e929d0e1a128c16a85810e9e0f7c07e815302a20c5410d860d282a)) (q (ReplayFast.packedGroup 6 0x345cd40ed8966168468840e5a436483a063c69b0d2e311202fc00d1706017c5cc409f8d364afa046c00d174101de0068aa680cb12eca8b96ce80bf4f34730847900be21da017cba3001b031c04f807706fa20ac3fc8803105245bc413911b001a13f4032802f068a065407691d101fa03ec183953f2696053c033817d1226465404689e509061214902929d01ca23b20bec07706fa20a48b784fd01da0194085c747134d03ee006807701da12c407d891326fe0bec4de40fb80ee01945468185134d03b603b837d105245bc27e80fb02ba03b207dc0651549031e03b80c701f6244c94889f281f701dc1be80c702ba20a48b784fd01db57bc4f040c7801a01dc27e8065018e468c55240c780ca2ada05ec68b0d264914497409f80ee0df441987e7001a019404f80bd018e2cbc48983ac81cb042c06040c780ee0df441987e7001a01940178345071e0ebcadc8331158a23b448d891f2a7502f603b837d104e20a48cb916f0fa601940638b2f14fa02f459f40c780ee0df404f88330fce20ac4018829232e0034258806505ee0e3c63b8331158a572c0ac920b018e1b4499580c0813f01dc1be88330fce20a42d9800d00ca027c07d834d06622b1453e94d102b2497c07292d7125e143416a88d92a75039603b837d1052465c032800d154a59e455a40c78d2a03b2046c345032a4fe203bc077011a00bc4f540bd801a488414f408d817a031c046802f2b360d14017920511da14040ae8974811b00bc0328345032a0034b12808d018e2f3459c8b8b075e23b425d850d06660574017800d21c2450c3ee87df0fc21a2c88d916f23b605e407e81692c3611b406880c12b822e9a063c02f00ca2aba05ec00d005e01941a28195011b56ec557406580ca023405e800d09fa468c4f040bd889e02f41be800d1056200c414916f09fa468c25886d3024e00bc1a28b2f123e246c17b838f247a172419888ed0d1612ec2868518817b0df40068829232e13f48d1802f068a2e44382966f240e4f6c345833111da12ec39c408d80ca01de01789eb05020f7c5c5406580ca01dc05e88f306fa20b442c882b0ff220a48b7800d09fa12c4093802f011a031c072928701820a0c4f089e727d6474421880a101fa143cb2d860913c9039605e89e1066e27c2063c0bd001a22fc4de408d817a0df441987e7001a086caf5808d0a5502f61a088f306fa20cc3c587e7105245bc27e812710d60a04af7843308720d4c0ad82f3031602cc16084c5174901de4f9837d10661e2c3f3882922de13f4093886b050257bcafa843308720d4c0ad833105e6062c05980c9058213146114065805e27ac23180c7050202b44798341024e00bc006809f00ee4814943870d125e140405e8bb3171603043a384350f2e1e6c3ce88050ff21e1c42c80e50166019408a82ed2cb6123c5d383730eb101960938341031613cc271818921ca23cc5d9893508261eac032839702fa2e9c1b9c6131af5019647984130682049c03240bd805e00345c5874722de1f7c2734077850202b4017800d068a02f403b8bcb11da2e2c349853480ef0d14017832b060e23cc2098341024e12ec08c87e905da596caaa8077174e216c5e58bb3171610bc05985ea817b0a04017800d068a554c1958373017a490a1b9c281015a00bc1a987df092245bc3a393f1285102f601788f3082624d405e40c788c6056414080ad0a3e00bc006809f068a58942c0928706e60c9c30e892f018e2ce230ec45f0976143407883ff1b06376c6e28d9b028e04f410b81ff19d6476c6b78deb1b5600acb6587fb1ba61ed41598d1e86e70d1414c832706e516060ac83410a3e0d141978753091e37cc1ff8b670b0118261c885a1051a57e41d5452b86820df44149197001a14ac4e689e12cf227c2295c15906fa20a42d9802f001a0d14304925f11da12ec2954609967e0cdc597452b86fa20cc3f3882b100620a48b7800d09fa12c417b920d018218b43ac86d10dd2482c3458b9121ea474228cc62b186e476a28bc4e321d9139eaa99247161d12460178b8a88c700bc5e6444f86fa20cc3f3882922de003445f84fd024e02b4435874702d210e407e8b092cb62e12160c0ad058205a203cc03700f1109e486808f27b208721ffc50b1d110dce1a29553062a409219bc37d105245bc27e91d101fa00348cb802f068a488495c816f11d9061614383fe82df1a2c90e41339d8a0ad478540c790320032046d287018100be063815d005e023419b842713d214041b98283026654c4a3480b30c261864b7389f482670cdc0ae8709026605bc1ef408d818e00341b9863f013e00bc0c2808d084e113caa184c113c2140428490f128e234344f289e70b420a0cb1e904f217634cc3f1824710b2404c11d828c889f27cc213c0c7011a22ec1b9809f005e0614280815d088625d44458333170d0f5622788ba86e7023445d844f01810d2e056832387e637ca13dc19f2821031e30480c7069609ec19189a884f71824063834b013e00bc0c285010e7e2b1413d434b8f46023219ac42d05110c8e14183de8513168428b427b801a25d4afa84d72b021f720b7d16f0faa0d2a063c08d0f46269c13d82890a56023438685090a321e8c16a80c7005e027c4978501011a1e8c0af808d0e1a05bc4ba833111b210aa063c08d0f46031c5494289811a1e8c552427b93e6) (q (ReplayFast.packedGroup 6 0x42485a825d04c609847e98e350b62034c856857929c6235c9d19463068e278a084d09d0ad2354c08490ad03e60e0e78787012caa12d2084c5df0c8a00b42b483710af2538c9d181fd05563f4c0cc961d0b161ed43de883d106a1e3c3f688250c020dfc1c1861b0e321a3c1d2845f09fe42dc2898d9f0212419a25fcd530a0a4b3c81c8f9f03ca00ac1f983f9214a427406f857107460dfc4b787f50eea3e3c0378e3500a212fa295c41b0955146638c820d12565be448581b50bee0e7c15586e10d6a012484e90b71e763a7a242c649090911966f98465216514566f990b3048240e2282d0392d0a42ca241c4831fa5139e3298a2289ab038c71a44cf9aa64274787802d0ac63e3ca1294c689935874b1a84d4897f096c7e944b58c825312259c57f1a4d12ae1278e3489230e841bf448583e603641199009004e0e9c2b194c7145621147e987732d8e120e12d8e3488f3095c71a40898112021c3aa8e3488cb090c7cf446383aa42b2225c6f100c1110e11b8f9e882b294ca9c8a50881f3c3c85643d5846e37ca1d8c2511fa50ebe1289700875b15048a543738a861544308434992f6560a19ad43708020ff42758f6485af140c2dd421ba1662354a3c41a7a29a25ba0bec0031e4105ae2f692f881e307647aa40ed847a336a063c00d1615027e014832c80bf48c40d88049029d00be02f8b3900be027c063817d01e233bc076802f02d62e2a0bec05f167203b40ae805f005e05f45e4957f0da62e2c3849561263e4b7c67f888910ce1e5c23d87d502d20adc9e186e882fb02b44f540ed813e03b402f817d155e0c44093818d118227ac34286bd081e02b46ec8de3055a369a0c2c4bb19dd03b602f89eb00be2ce402f809f01da02b455780c70a1e027c02f8bc9126a2e2c0af833b02560d244298cee82fb027c02f817c818f031c2f7417d812e2a7207dc1a704fa3aba063c05f13d6017c04f80ed018e2f2c017815d013e33bc02f83731671031e02f8bcb01f63b7c08b80ad013e0c44263805f01da140c37587a11106031c59c40fb80be27ac02f809f01da2f2c02f802f1792340459c40ed831a2aba04fc0fb00bf00bc02f9091013e064ca8e80ed0326130428392c92bba14bc2148cf902fa2d845b2821b16f905f6382966110ee22048d0879f0dd6276c98b89d481db33e40c984c10a0e14bc21495dd259203b40be8a25142a086c508417d83261304283852f0852577420a8bb881db064c96487052cc222043cf86eb0e0a27bc07689e4813f424436d81930982141ca8e92c92bba14bc214809f030a0b5c382966110ee05f40c9812726662cd20c2c09f098247dc68d8a9e813f064c26085070a5e10a4aee92c92a3a33bc67c809f020e064c964951d0a022f545d686d30309027e08393cd013e204c255887715ae3084093933285af27745be8b61066a2d920bec9a50e0a598443f88590e3a517430c8add0b422b4a02fc02f05ae017c0be92f708523b6c221800d051303044f1800d082a2e5a0bec05f02fa0f5400683ad166105f602f83d5001a05f44e88b5116a60a1400684b521e251c45a48b4b08760a220bec05f07aa0e5c0068b9f018212d4a3883af02f90b5607a946480bf0b5402f808c865f250437542d7805e003419782d7076245fc97b818f085226ac54b8acb015a140408381690f2e1e6c3ce8805102a1e1c42c8edb159a0a14074844b08862b1c56484ab0722186423283a726890ec616b800d07622a5c5688acb0e0a4f3404f8479095621dc56391a10e82184c76d8acd0c32110456443b19db6063c25f85072bba14bc21483b085af003416b8aa68763063c093800d07620234ad080c10e3a18645cb43b1801a282c5018a070e0a4ccc676432f805e0cbc1d88d0f001a063c54b8acf1356489c565432f876200341978b4d0d923c94006818f152e2b3c568952d1595113e7cd8def046e401a1d8d44f098200340c78acf135602b41d8800d13560f548789471159a2b1c564828506690ec60068acf152e2b4434a8535157100be1d8802f179903c618884c70d6603c43428aa0818f06e41968f9f19aa37cc84083ff057646d2017c02f0326547484884c10db6031c5c08b7f16da277c2e291f716f510560ae80b91e7e1e0c3c2964f22de1324af743b1801a0ec45ba8b571546064ca8e800d16ae2d1c848832d1702049c0c98b7f13be02b420a8cef0d922db49128df101fa1af45f14415801a2d5c48b81270326245428282c087630ec45e643dfad9e06221d8c02f07621b6c677810721220c44196868521023a7c83382b1055a42dca068f9e876300bc063c3b119de42443649091018e0cb485b43b18db600ba160d0ed058105ae0ae816a82fb1b4c0068bdd17da4c7c67f886702fa43c460043af8da6057400684150c32212c9ca8ed92ca611ec40488670f2e2234878931717b6498c2d09203057a1b920b5d31f02d50eb6497815d001a508c5cf4397801a278a1c7c00d172903b636980ec86fb16848e1405f801a395c5c1805f263e5ae21b9c69b128249b21a6c4150c324e5476c84851012223498d43378d161a62176c3671e4d0b560068b3085830cec60b429f801a2e0a10dc6d30c32086c1c884ce84371b4c28a85a1100e0e441d841858d2e1684243417d8966480c2d082b10dc9025e8bd8b8d2da2230406480c3126a00f4209809681f7) (ReplayFast.packedGroup 6 0x354c1f983f9214a427478786470ac63f0c380408580a642b400080e3006612cc6a981f718da17dc6f9909d1e1e02242b19121019a12aa029c00101c600cc2598d530afe42d4a7e820d23de37cc0da85f70112009c024909d1d3e0dc40299009033617940808fd30b16014409a87b52996077484093c9058a42dc833856d010904d60cd83710fda1d7c89880ef216e447c83341018066038c000857f041a4e3a029c03301c600042bf820d21dd00ce07190b500023e7c09a90ad00663f4c0298e350492402411b8df307e60fe424190a5213a1fcc32383a1108a3eda029cf9f026a42b40198fd303aa15940cb80e3216a000402994c30f6a1de43f684831be6022401883c3015e0b0c06890a51e4e0fac84e83711c7a1d7c080813b1d3d120e2b283f307f2429484e8039092100ce85a8135215a3e7c2b280e3000200cc80482371be60fcc1fc90a5213a00e41d0837f0fd6208429543c3a15a354c59680cd090a0ea478783eb214904d67cf80e3216a0004335857309063f4c09a9009046e37cc1f983f9214a42740a48d530932086436782cb2e02243471a840d148505262b8803903a601441d196b3297104d600080e31f3e120c7e9866b216a092471a805309aa37cc0448031026a02bc3bd87770ec61df4a6180bb039a5c040e98409081a354c85283c518960f0c1b38530826b19ac6698cd5019a03446a990a51e4e08641e28f9d189656240a481350b1e0d9c93c44d58002038c1248e35216a0fcc8528423081a295a241c5730cd642d41278ed31c6a0e7c1229009046e022c6f983f307f2429484e840d007215c41bf87eb0efa11fc1038d5288ff013c06a80ba85970a64486835b04ed038e85a80012166177c07182cb2012066c11d82391be63e7ca7e958d041651cc69390ad216e17dc29f855f0b0e42741b8838329b6070c7e94383a13a0dc485990b5215a42dca6d8fd30706014c28942cba166177c165820b29d651cc69382450bee42b42af85831fa642742c38249216e06641b88e3500a60e0c0e1c1df2102368416281c31d3d0e0e0cc86410b0e177ca5c90c30f6a20d440e868d0c010b2e8598f9f04865b8c6f942c780a615ac2ef94b90f6a0b1c84e847f07da190c85242c78fda162c0cb8371007238f440e82c308be1a4433d82ab236642da071d0b52166177c0008d5301c60b1c804819b047637cc02294fd215a15842c38641059642747878347005a4a240e681f52ae206c484090b7058a19f483342cba9fa42b42fb83ed03ee42947e983a905950b1e6a990b30bbe00041228fd3058e42b42b0864103c20d1c23f8df3004e120c71a80cd010e16ea163c001048a3f4c028819929fa15e410691ef1be606d42fb80270092427474f8371049238d40668087015e1dec3b187ef0ec2530c89880ef03ba42dc83382c72101038e6a990b52166177c0008f9f0ad6090c11c8df320120e0c7e981d301c642b432084c9868e11fe1f6824909aa4292071d0b50b16074c85982392012090c6f9802b0ad6177c2418e350586530c3da847f213a0fb4852864301c511fe3f682ab2166090c6f9856b032e177c1b8847f1c7a2074852845f0d2219ec1f890b7043646ca25ac093042e420415c93111d3d120e1248000870742cc7cf8239006640221a3cd53070642720e1d067010b44c433e853c80670914000d039010a132401990a50906160401f857f096a42b432981b5039a07ec1078fd3000242741fc8df30e8603741318e351ff2449c3e1828f04c20d1a000c5890ca6158c1d085ad107e210489387ed038600041bf44b5896a16060d384c8890700cc85284c9010a40e485a81a729d619dc12fc64b0181069e0d392ce80671324042903907d60fcc84e8df30066160401f857f0e8653ac0da90ad03f63f4c12f90b504c638d404380cf09063fe212fc0850b0213242bf803f036a07ec7e981cd07e637cc1f5909d006640e412f8e35010e033c2ddd4c3090756bc057425f810a1604264857f007e06d410783f320721d0c6c5825f09051606264852f87e64b3a289c90d1c6913268599039010a12fe1d296e31e1112d6a758084837b090c6f94109847e40e2042d0391aa612fc0848085214a037c0398df30e8606f485681f30752121471a825b0f663f4a242c027010e5b1c99780ae837b354c81c84bf0212021485280731be6009c3a180df09923f4c02881d9090a42d41318e35010e02bc0de877a890b076402880731be6009c06f864b2c3a1ed43dd91270ef21dcc3e180af1dfa0a3c04383a31c6a427412f85f704220d1a039c0df07f231b484e81cd074612d403990ac810b15fc0cf83eb07e642746f98743005a03642f68085216a19841318e35009e021c057877b0eee1fbc3be8701215a163405d840904c222da042c3f31be603641f5909d005a121485684c91fa658743da8779015e0214ac144c98afe07f487744b5805a07340fe8fd300a20f76037876d0ede449c3f6837f0a6e070a084d039216604241d2c2411be5042685984bf1aa640e478483a5214a042412e82611fa612d485687fb29560f7225ac57929c6235c9d1946309070d1c52941099aa60e9485280df0ca242d42ef81090bee073426490ad0ac20ea425a883f108a449c407961d18e2120a264c1cd01be235c0fe8fd32c3a1324893840d0f8638d4147825f068d0e966a983ed213a)))) (q (q (ReplayFast.packedGroup 6 0x3c22094d509009a4024859823b1be64444003853f039502160cb9033204a07d46984053805a009c6f3401180a612446984007800e0044058404da166013481c808502520e920dbc2111b1504a685990390c025a12042cf09009b0214148804c810b42cc0429039074a021425a90b32d1202160428df3037a42cc0268129165242b48598641049642d2094c001015a0a4c10d4085837a42cc0268085041600ec1df94d4810b42b42b08fd3039a021402293711c6a13240948641036e42d2094c589025216b4804883f0496449ca6190b48993354c78783a907da4292042d0ad1fa63e7c2648641010a42d2264c561039a08e40db9009216a177c26441bda16606f481c83a5037a141425ac6011e1106f6859804d041a3e7c25a81bc8ad710dc50244b59fa6013425a8755009a42cc10685ee896b08347cf82191aa600ac859856b039a38d411c9009049642d425a82c28c3738bc11a8e1c8c13448cb0e460181264f62248c491206116461d387910e0112fe3be876c8437266c0068a06809b01347e9821b215a164481c84bf216516466a98505070717dc242421b809a086a1a3c37f297a1faa10dd03921660166120823f1be6538c7cf404d809a016410d8346809b164402c8001001a086c6f990b304863e7c0268609137e18041c14609815a00022c8c059043616441a3c6091be642cc00085f7015a27142ff834724962722304c21b08c91646859821b1be601641218f9f0002186c02694eb0c12420496685831a4d013631f8df31fa642cc0008d53004e013485685610bee02b47878a2a809b19bc2c8804d0801186e05689c68b2315e40da40599fa601642c886210c3618741c18d528c433f4c2c8861d1aa61824b80461d83ba420430dcf2706ce0a622c8c05904363f4c30d85910c39180618292308b2307840ee90ad210219bc18591ed0801016610d8df3216618042c88fd30c36016430ecd530c3618847e94059833e0784856866f0cca15e48528edd216a516402c82531c69180630e85919fa6163c6a982990b22180485681df0c4b0bb484046018af2349a2c8c6010531163e66a8cd303a607840ee8f9f215a420448585910b1e5bcc793461d843637cc30d8fd30c3a354c310d4eb215a077c30490808c3b000400681e103ba42b4840866f214a036c79383671412283450284b1252e20ea30dcfd31f3e5c040e986091aa50e0e69394eb0b061be21a3c4e1264d0b2e0ca82c7824e062a10dc2cb2166092c85a8fd301260efc9ec80470076092410d8f9f213a354c71a85b103a60b1c85642cb868e54247e990b329fa0114ab885f7215a06d484e85610b6206dc29f8d5307060b2c0ef908084371cd4287957104363e7a304c1471e4d0d1e3048fd3049642d4859809327b202c47cf8047007615ac84e8d5303a60d1c856866f02924292304d5091fa617dc84e94fd215a42cc9ec81b70b6219c46a9844d0b6d05f60ca817c8c030bb4b8045ef84723e7a2f5c1951d5516ee01d95588b173fd483d82391f0d16062c086a31f8116062c081d320b23e1a2c0cd1903a234fa29ec53d212e0ea46a3453d87420e8c6a5452b9a32353411c8d2c895712ac85045198ee2213a289ce2f1aca090c70a44d59c2a08e470e44aba00208e47ca44a584c210aa24cc1fb03f2112a248c0d51c41120e19e967b22b10f56353915683830f540e04479a9c606c40da83050d721be2225d4f106d50f5606f80d91bd1014e0298d4901ae33d21d7c6870551032e022804d0809016e065805b225907c67e88fc908c239920e0cceb01ba356a02dc05b019506ee6688cc708c231920cbc1971a9607bc83c419783e607c469f40e38b261bd422540af8b0e162c7e6405381be034c71540338b163d64a654001800200cc07186630bce014c259857f1aa618440dd90ad015e07841d840af800200cc071866300a615fc2f38611037642b42598d53032e37cc044802704a23f4c02881c107d6429406d83a9015e4cbc03741c1800200cc07180530966354c331857f0bce18440dd90ad04a212147e941bb8b1a14620cbc4b31aa60fe4a7e8c6d213a42b40fb87011fa61fac2c4869c80a700cc00080e30cc6334c66a8f9f00a607341d781971aa609447e981d5215a15cc24c876b290a0f1c37881390949065e7cf81d30761014e7cf80e3006600040298d530376065c80483d504a23f4c7cf83e904ae38d423c90ad0b12120cb5081c088f3179c33185730b1a08646248005093254a4210863c87871c9ca0141c3849651d2029cf9f0066000407180531fa6070c852819720120f54028802b07f242742b883a306fe1fd43ba806f01aa11e20e1cf9f0377038c1f98df3032e51d2071c001006642cc07190ad036e0f0c6f941b78ac2092c804819b0bc202147cf8045036e0734ab881b10bee42dc84e837104a23f4c2c481c2836f02147cf824b201217840dd8d5304a23f4c2c4820b0bee4274ac690b704a23f4c1259009121a095471a808b03821ed43e087ed045644c420381b71d3d06ee1288fd3092206ec852449187da12162d8909c81c742cc019800101c637cc00080330787092c59441978002092c01940e3a16653f47cf8085849651e2029c03304a20002019c001216a038c01984b31aa6014c85680851fa607840808df30112009c2d894cb213a1ed41f58779214a036c05741018b0e) (ReplayFast.packedGroup 6 0x7cc7cf90ad18da164c32f86691be642d485281c1010e38d412d8742810f31b42bf863f009e021c20680bb0f0220443a185ef087e0e7c2ec41878202022403981871c6a09a40f1867704b608120c3c101011218fc81c8d53000200340698187216a0a3c3e287c30ee21df411090ad2d32133a110c04f009a19a4852840d0be202ec1d180870cb5061e069804f0c7e0004006804d0cc2197c85290ad075217c43b987c7051d04060398265039a022481c8073009a38d40c390ad020242d433b819787d6133a080c187032d022681c80731aa6013404490ad03e608841338269216a192408089c484cf088481c8d53011242b40f980731c6a034c13390b50c9227121c1d00912de08cc6368df284cf09744b7804d0afe31b4241422180e60884132c25b04ca0dac0fc896e844340e46a98089215a07cc000800d1c6a034c11090b50b0e1924267828f0f8a1f0c421882104ce42941d4840d0a72531a133c3eb00990886044819700e5081681c804d07e61d0a0cbc25d093225ba044d03900e6354c66a8cd3009a164c2b98089039a07bc2ea80e381c64202044c0730b2602240cb82212c2e08140394221a07242d4852864b009a15cc2c98e35081a061c59391130bad0816102826506d5065e02685730ac2061e0fe8205166e0daa044c04d032e099a039c073052a01cc31f8fd31aa60004006804d2072076404490ad030e42d4b0e91270f860a3c080c0d90201061e7e98d5300e640e404490ad03b218fc000800d009a198485280df1446107471a408983b20004006804d0cbe19a485a8221214901ce7e98d53009a061c0398089215a078429e90b50b1e38d41249009070604060808df2870708dc1c18f9e8b1f078402894c308121eec852877301aa0ea42f8453d84ae354c0f080511c6a074c85280d507524da42f841d3809a0fcc6f98d53019a078429e804c811301cc0c38d531fa60144026857303a609248048257216a163c85285ad1be6022401382371f3e06d42fb8049213a3a7c09a8f270f6a0d9ca6581dd210116b60268c6d26e23e7c02381492139163e02682492012000400683f31be608dc7cf96f905563c9c1b3908103ba532c3dc82fc83a7013403981871fa6354c71a8633216a163c852867103a607743108f9f21024544a7e93c90a9247642fb85ac8ce3103406a8051009a532c3dd87730efe17c405d83a30112196e84e864587f237ca2c7c4090c42163a204c04d07e637cc066808900a2532c3dd87730efe5b1c05d839f0812114a319c04d030e1dac879858d0bce18f4a9480048c43074c0ee8f9f21020c14b7c4073830e3f4c6a98001001a013481c81d900e642d4b0e82210f7a42944118633215a18842af857d1e1e531a319c04d0ae61886026856187e6120e310804c80e73f4c0c384831aa640e40268073083b098c4b785610e8501ce026841d00e642922f8c04d1dfa01bc6f9802b18da3e7a241cd5320720764000800d009a38d42f890ad0ae6120c85a8221214a0fcc310c98b21de4b3a2f8d0391aa6034c0ec8001001a01347fc84e70a6f1eec852877307e6354c6f992cf2d8e17dc7874483809a179c3b5858d21e6120a1bfc39f03b20eec310909d0eda1dbc01691270fda52fc29b837e830f0a440c341b78752014402687fb0b621eec84e877307f23bf46f94187830e07346a98fd30002003481c81b7214a121611080732169088606f860880e740e4026826312de01cc3a141b7809a40e40c381cd1fa6354c000800d036e42b411085611be6036424290b52c3a1924891448584c6262a0dbd039009a0fcc96781b70e8510762f3841d0b1a120e241863c830f0a440c3426b87d612120c3c001001a3f4c0e68e352072354c06985f1214a139c8568609216a01340c3826b0c65182632586088c430e7c1dd8f8f005a42722f8ce350be2354c0268187039a09ac31086338bce120c2c685d321e618f2310ce351fa640e402690b504e258748a687bb1be61dcc79a45f19fa640e46a980d3039a013485682210ac237cc29ec7b3061f0fac787426ba0720134187821d0c6608942de853d04e209ac3a1453d8bda08bc00e86452795130e29e862088b3123c2f84267a9ce005c2c991510ae6175c26181a10bce1164a5d82668cb3387411b8e148a9b15346754381805a0e0231ac57f274a18d42ae4645874a45cc6c64643a9421c02252c63b0826068c25246378782059a241c33d06d6120c1869484889703dc150426b861e0dac13585e7089618cc00283a507e60ddc9a14635ab661e32310d09f1a920e9c84a454d9a5a08dc68c40cf8c42033c31a437786ee0de42a646218c42359213ac33d04e918d671080d120611896124831d0346091ca2c46219b8a035c6f4461d80160a822f7c5730b9a43ba067c0dd019e38aa2efc5cd0b96020a2d6c50f1a2e241a2b0d3a5277a31b2264cd6f1bce11846f841c1838234c46e280db206112d62e6830f043d12466848ecf1e3616c478f43a58d4a1e32168d48121bd04a62bd936282134f4c6c14059a2e64bfa026c04d02520974084804d00b207f485690b30252091433990390c9e030202cc04d02520974859804d0252091481c90b50c8a03048598245207201643394267a3ca0182084cf9f216604240948245009906f60fa8624832f0814133836a80af015c09c82d082530134094950903ee)) (q (ReplayFast.packedGroup 6 0x4ac07e8881235a25cc5d987fd161e49745d3437f8e0e057c0c68ae719ce26c20b7c16f06fe05742818077171620ec414916f232e57bc452925b052a0c3c1cfc703009a33ba1bfc37f0713582495c8dd519dd0dfe0b783030cf20d941bf8cef0707496c18784e12a2d0dfe1ac83650e0e05742818077095a1a4c93e80fd13d624d449c86eb2ace1e842a088830c5a4eec391848f094617ec0aa84d129d615d410382751b4905be0ae850306fe20ec414916f232e57bc96080fd02de27e42ff8383099505beb0492b902de33ba1bfc07706fe27dc5f985c5070702f4349850b19dd0dfe03b89eb06ef1c1c0ae8d14824301dc53382850dba048453243198d260c621a8d5e9105a216441491970bfe10f426591990cb90d2e03b8a5a851310a414443238bfe59acaf4431f80063d0a18cccef061f18b419e8319051f18b492d833d277610ac270845885130cf479c862d06310a0e829822d202d09ae383815f0a065824af492b919de209c414868b0a161f4c8b7919727e24b1439080fd047611d418f83890662559a133c4330f3109964bb882922de465c62a425f80ee2f2a12dc077179108866f1902d048242220ebc1d7147d086e33786f8840b1cb48294077840a01dc0068507098214b4214947123ee0d44144407786a2141c74e8077040b0d445298507098251c48fb8e9d06a228bc1028283131e295c05c8c1314a1081610d8a6914f20a04ae841ef950a003460e41e5958a53820f1c0ad050a17fc6e883f31d990766384831e83a71ec40d541c3809e2e7a0dec00d14a106de1cb898e832f28040068994830f0ce46c240bd8dc202f20bfcddd1fee08dc7c541358e125912096c12b025904062d0865481c7003452a40bb801a291a044c1192385021e52a812114b101ce5f384b717e101be006898e80b300345314053801a0a044c7404f801a297a026c4ff27b500060298001004e0a62000c0271aa60004006804d009e016403790a5180a036c32283cc80df0134037804e80b3354c029804f00b238d40138001001a085c03990a5180a036c7938df3032a05fc0479311221101ce026806f8696000202cc1010099013e029804f049e014c0138001001a3f4c02c90a500e642d40378f9f041a42b43238a0680df354c0e68fd300e642d4a6587bb0ee601648528051004e0004006802b00de15ac5034073809e095c02940599aa6014c026804f049240241f98df300b242b41878b7080b301341f98df3041a110a027c053004e354c000800d1c6a013c7e98203215a016485a8073214a191c1d4840d180e444c606407380a6013c7e98203215a07dc7cf8d5300560734044405980a60ec4027c1cd009e42b46a98059036e429202cc1d31c69013e6a98e35009e0734029820d1f3e00ac02c90b5298653a43dd40599c6a014c54a8059214a354c029820d1f3e00ac026804f039a08dc6f983f9213a0e8c1ee405980a608347cf804d039a354c1f984091be6070c85a40539aa6013481c808700a640e40138d530002003402c80731fa609a485a80bb215a07cc3248b1e81770164029807303c63f4a039c027000200340298d53207207644df405980a640e40138d5300020034026805900e642b40f98b1f0c9242d412e838280e7014c02680590b2645446698cd52072354c03981ef01c501ce0298027000200344df40599aa638d40299039004e0004006804d1fa6076458f8059215a3fe4329853680b3354c81c8fd303b2009c000800d00a623e447d804d0ae601cc2f3858d0ed6016413090f3116d014e81c8d53009a014c043c0d901be02ea029c053026a096c0c38087214a40e48568653004e00040068d530752301c1e6804d07f21d0a0c3c053026a07f412d896e826b021c8528053039a40e46a98001001a12147e9408780a640e40138001001a021c13490b5026a42b43248a06826b014c043825b010e07f44b740879aa601347e9808704d642b2043c04d00a640e404385ed013208ba043c96f0e8608442134053a072009c6a98001001a38d40698053215a021c8528653140d021e02990ad207238d40e6804d010e065c85a4087810e0974102408780a642b481c8d531c6a034c0e68001001a01347e984e704d64292029c1cd2072014c85a807303fa021c12f90a4810f14bc0264073a07238d485a804d1aa6034c000800d1fa6530c30487bb214a1dcc1f98f351be5014e0298fd303fa09744b740538b1a01342f385731c6a014c1bb805903461574002878d074a438c87984a50c7901662c6804d0bce40e43a1896f000a067c31a4053a072163402685e70ae6354c0698027000200341bf85d3040a068c002850f114e0162013c087052a021c039824f1aa6013471a810100e6021c1229009004e021c6a98053037a42b2029c187010e01cc6a98cd519a601342b99147271e3e7c0f480e2804f354c0398087030e38d40f290b500a642b40278027214a0ea420d85190be1009e0c380871aa601cc71a81e5216a014c856804d07e637cc013808880a7013c02685731da60e7c12290090116014c852840d0be212fc23f405381160e7c0268573009e0fcc1dd8df3213a014cb63876f046e3e7c09a81b500923a7a0f2c08704a201ca0c3c291010d040606a80cd01770c8c85240899aa638d4027804d07d642747878642810f01cc6a9804d20720224080818703ca) (q (ReplayFast.packedGroup 6 0x9d40f18a8684eb05841a88bd681c305941b2808d06061c1c27d805900b6338467780e12e0a0b342e6868b0d5223c4314867304ea19da070c18d00ee23dc171806714c613ec0af89f30e8e02b413e879d0f321e1c219843901c22eec2248bae85c7298c0af89f3015a1e6421c88e5175d0b7e0f394db12e109be17082df2516099692c94eb283d0596046805900b609bc0b282078606081c13285cd0b9653ac2db9265052a0a3e60895831d4509be181879500b1072618188c122f6099402a81150bbd0596085816114c62f5c1a889f2821728ec57988ef1371023638384fb02ca4e9c08590d72bd233bc67081c9136a023451b410b905245bc0858a2e84d7523c90f8c251d99099e982826e84cb529c94582e32695081e263934129da053a0e4c339156628bc47789a68353487c350948e82e706a40e48df682cb0c0c27d8059024e06341bf8cef21ae20a48cb96870006068c19d83b5182e04544824123824e1af4988814e817b36fc1218f66811b05943a3405980ee01645e5808d00b6016403b8bcc814705cc1a5408d8182023402c8077171601dc52d807718ae21dc98f8aae811b0304046807700b2025e05e8122811b016403b8303031a0dfc677808d2da203245c584ff00ee337c5e493211765023602c8077012d016602c80a3011a2982051c05900b6081c051805904ca2a0c5fc929115dd099613280a300b2099c5368bfd04d62b0a133ca61252235fc4db426580b2016c5ec80a300b22e446708cef09f209949d38a3884cb4a4455a40a380b2016c05182079512310c5ff8d7f1451028e093818d00b2028c541898513062fe419d96d1025a0324510811512e6307c3d340a38606049c0c68d7119de028cb6880c901662cec5f540a3824e0634051833b031203240598b3b14f5028e093818d1afe0cec0c480b31676032450a405981460164060800d09f617fcb43888123aa4fbc4c7405980b60164051c05b04ca028c103826701821c14670828f19dd099e5378bfb024227fa103c0c100b609940518bdf0e0a33841478b9881470994051826701820e246708cef0952081c4c7929107610e260608ce119de12a41c48207131d099e02d8ce119de12a41334389961a33ba191cd1d2ba5028e02d80a317462a9c9488a528147016c13280c10646294c38384fb0a22057c4928921061633845cc89e308aa12a44bb843d2ad6209c67287990d1646843ed85fd01465a5c36887410c32185c1eb881e864729d40af8c1b09f633840938a0d182a25dc21e84a9105220ac67287992ad645bc3fc85fb01421a2c0b6928b01fa11842ce941f00ce4cfc1d98401078a3022137cab32522297a133c26f14c5099602d8267018213ec5c9870506460994535426781820e242588266871327bc6bf8a5e8707049c6bb437f824e35c2133c2672ba50b3618486b9276902f60068a5a80b701dc19580bd28021aa402d8eed181e24d41cd405b865602f4ab1832b017a50041668eed149a546c36b84c70a3a4eb419e8c0f08261a7c3a984a5003613b402d84d306ca52344518959118e04844b043779cf6411c2309050863312a4601428f89f217fcb3590d6851313ec8bb4275885217ec8f1872284df556c133c829232e5a7c0604073a1ae40d40394173801a048e03b8b9a820303f408c922519dd02f605e8bd5017a298405e810102462e440af8295070633bc14a89f1015a0a243cc4123820202f4147826f1252063409384e302b6048c677817317f25b544fe4173817a0404147826f1252138c093818d024633bc0ad817304ea288461980ad04cd09d605e827502010a3e13580c104eb35fc4f8426f95de26dc6bf8ac284d7057427e89fd015a335a080c25f017b02f452f80bd171e040405e830300ee2f2433c836506b227bc0af85032bde45bc4a28949105210ac83f85c31755040605e807702022fdc5fa8265824227ea12dc0fd02324b049f18cee8243140c13241018202140c05e830304d6096c0908a1f116622d44da969f067e24a4093818911025b3c8ea84c50a46283a090cd7f024225fc4c08aed098a0cfc494812707bd09ae0c6825b15da35fc4da425b86ee27ba090cd7f18521e9a080c25b017b02f40808121118e232403b8a672bd220a48cb925b052a0a3c1cf412186960c0c33c870706ca486445e8318820302f40808a69132217fc03b8a67096213ec21e85251052465c2658693024233ba080c70703c60402103c4fb23fe5a7a0f1d21902df1a2c349820682030d2c05ec16f017a040403b853b13522af405695e906a220a426b916f232e48640b4804d0d1603f490e8cee820302f40b7853b03c60402103d1c519dd078e0af8351112622541354101817a05bc1818077136219e403b88e711d21c1c0af850306ca0d643a395670f421504441862d27760a3c24784a319de25a4256927d0e4603f42fd815509a2081c13a826e817b05bc181837f017a04040f1892902b627841a8c503192e57a20f1cabf06a226a2080c365031a2afc4d48285087a078c82640bd860601dc55e89f712ae25545f9833f1252063409381890bfe0a1427184f52d9e02f424784c509961d645f2887f0c2604021bfc38906fd0ec60608d7f134d0dfe03b816f06fe0c0c1d88cef1ae2049c55743b180ee05bc1bf833d0e0e140c03b8935155e24e44f5922527b6049c8aa8c1702e6) (ReplayFast.packedGroup 6 0x356c083864903e62c0a08ac33b022a0634093851f07c204ac0c4915509de048c0a6805502a20dbc127817f106e0bfe01f95fe82ff09e4059803d09fa032405694b5266105460bf85da829b06340938189016600f427e910706de09e406480ad183e4cc2091c18d009e0db208ac33b22f603f401e83e102b60304082c4fd22e225da01ec33b007a0c341488150807b045401e889d0182049c28f8123020a0534ac8833b05e6063409383e1025606248aa84e300aa008c876807f076233ba082c33b024600f444e818d024e147c095818922aa015417f807f098a041217fc123031a049c0c48389007a26f412780550bb6020c01f883682ff24c4a3082fe82a306341b74123937a05440c68127076a048c1b0835b07c206241398d232792093cb174123876a045401e89bd018206340938157220e053c25d85db23a633bc65483bb06765b44064824f049202cc1c881232c6205fc2f98f611efe0c5c6aa43bb938216921dac33b022a00f44de80c1031a049c1f0812b0312138c05980c90186104c2a787ab21da33bc30a8107280a27ba1d8c9ef139a27049074389831a2d7a08ac18d024e0c0c6b88cef022a58040c6833b02560e2208ac3b1031a049c1818d7119de0c0c0c6812706765b44061812b022a054c2628083001600fc19743b1831a049c1818d7119de053c0878115822a0e26b6880c90166016445c88af167622aa0a8c03d076205441c48141061a05341da8d870f6e11cc50b82df216d0ed60a88389076205040c6833b02560a8416f916913990e260c682df23e50546290803d076206340938389004e0c340a889bd024e147c0a29591061a06341aa836107c204ac0c484e3076603242a7871f142e1b2457e43b3ab161edc0248e8082a3054425d84c519de285c36485db1d52433c0838afb13b50e260c6812709fa055c883814f094e12ec07e8cef142e1b246b184670b6620a44f7852513e24ff424383a90712274a1d8c303031a013c8f942e3834a151c0cf85590d8a0b8a01ed17b118200f40c6833b2da204ac44e8058871312a41c443ab8db24b521cfc3330afe0baa1c8c9ff13f22cec4fa438996f24f344ff438392de2354967437f88ae254a1acc10721d10d4e0278f26869f4b3484042ed85da40e202bc30d00ad0d2e0488636866b011423c41c986f207220bbcd7d02ed02fe05f919e82f309040bc4333809e379203cc2b700f10cbe02790fa85d7013c175430f852a0c3a04fc04f013d0cb602787668657013ca314329809e528a193c2010b750c9690287d685e31b541ea42ef809e25f2174c04f05dd0b9e02782f085c7013c17442e1809e0b9a16fc04f06590b660278326859b013c194428d8ab60ed213ac04f082d09be0278f7a84bf013ca39425b809e44a2103c04f19a9076615588cc83af09e443841c9822e14ca0bbc11702ed02fe6be80be837b0c4434241799ea6111a0b7c04f2b31000e001952e82d30c9469540a390a21ea2046c5032bdd021e0068e8c80b30324209935280a713f4056843d1221013e001832500ee025c0438003011a0164006920529ee49bc02784b114b213e40299632811b01640068a51011a01640068003240a297c5318a5d14b10236001832500b2003420a80872e0e4814185928d014609bc1a7827903ad021e02c800d14a205a40019205010e030402c816f2c79021e04381690006481402c94cf001a01dc198833314be28bc46280c1118629648af84b1024e23cc0b790d7131e295c1a9882b105a10f41798e8d0ff221640468a5508a61684955828d24fe0e4430985fb00ce0eac3ab837b0a1e123c19a815482df016400687e523aa435c53f84b1188d05a60608003064a53dc02c800d082a4814051963c810f01640068003064a105462e87e50146475422f8059001a030472c808681471f948ea9626811b049cb2d810f022a4d4c2784059800601641928a5280b30164001920509fa18c486b882922de1d1c001832513c5016e414916f0e8e278a02cc003064a2e0a001c0590006097a02cc05b00b2000c5ec405980b2000c530808d0006028c0b2d2911721028e0018ab4811b000c0b28ba080b300340018a60809b4de43a34003809a016c03b80031799013600180a3000601dc5c58165011a1c14001805900ee05a40bc8a3302c20ce4ab088890faa465c14a81d9009a33bc0b784bb0232132c8ee823504720b847bb417980ee05e4056816f0a6905e636989b102de46120b4ca8115d233cc50c416580b2042e1818e26811b023400180a281c3233c0068966811b000c03b8b8b00b2000c046829500b601dc52d89eb155e057c375957f0f2e081c88d87d306b24d740bc81d9176602cc11496c8811b063409381c9283901ceb4b86f90b820b62001c0e1011a06f4001808d00b205941958705021601cc0f18a6a80e71c1412d8073065e48644fd407382de27ec37590ff00e5042e181870500ee131c670826f0b6a33bc25482890d165c1408588f682cb1c1455c830303c62b042638ce104de16d467784a905121a2cb828a8f02170a5416f400380060386046805b1725000e04681bd011a2e0c001818d0705000e070832b0e0a023427d8cef0952063486b828910521a4c8b7919714d65124b438169000603f448240e180b203840468b8281c30c2c713408d86561c1c02d808d02ca0634070810b13e6))))) (q (q (q (ReplayFast.packedGroup 6 0x15c061804f00b254a4054833100b6133420884a909fa149c41391a1007a099c48d80bf170d016e01e8ab709fa149c414916f104e468402d40a9809e0c0c91b405b89fa047c981405999de12a427e80c301f600f4a948bd70a4e209c559931f171d015e02d8cef095213f429388290b66015c92f80fb2a52016408a405b80ae016467784a909fa149c41485b324be040202bccef0952028c27e8527105245bc02b80c3167a016667784a909fa149c414916f009a4b0406080fb2a52042c5c9810b009a33bc25484fd0146149c413880522360aac0618ed9170e2e3c3698919123a10f407f84a909fa149c414916f02ba02a4416885910661e2c41587f910060034056828500b603a405b80b50eb61db43e78059018a01c202cc43d258e016430984411709031617e920080b312a421c91f90b4e0162026c0a319de00f455284a909fa0132061c10f01f633bc0738121020e131c18880c301f60c4408780e70d0a33bc090810700260312061ce9f109a09fc08880c2824303ec08780e72ac600f408a8a928223003c029410f99de043c9ee80fb19de028c08782ab02221a2c1889697037a1be436c86d5007a0d6455088dd11be15e41db4111820e12a401e92ef220a10f455f410f8222043c07d9529022b2cbc9488b4082230404087c11101f633bc05183111132043c07e84a92171044607d8cef0146525c2fd88990b3a12a427e8527105220b48b78859007a13f43a38abf087a1972087c6b51a161b541328332820b4a445ec40fb81f6042c5c840fb99de12a427e80a30a4e20a48b786eb020a03ea046c08d09ae078a085ccef095213f402680a2820b33bc25484fd0146149c414803d20e62a92080c03d152503ee01e8ab481cf0c140b486b5292e342cb83810f0daa0aa41cf40a393c233bc05183591399028e051952919de039c4f8960913dd039e0518cef280253dc34596b713e1039615d8e3a81bb00f44d340c5909a3c5c1588f0a814727844f9803d2522269a033c03d1549016e21e8c8480af041c49e403d801a00f45c180a309fa331401e800d1246031402d806702ee031402d8067007a049c28f80dd08ae13141d58057089a142c1c2846d03921a9c2bb40dd91d607ba062c0a309fa18c466190d680b713f402d8cc50145016e01e800d173e00f402d8397097613f41c784af20fe20a48b791d101fa47ac00691dd0d1655ac5d040c38d164932051c03d072d016e01e800d063213f402d852680cf0304006803d1afe278a02cc0692709015e006892680a700841ba8627023900f601e853b00ae00f402c805300ce33bc48d818d024e24a427190ed05c9019e08392f3018210f44f0405380ae2cbc0c6803d067e0c0c027836904f201642588057024e062405980c100a6278202cc057007a2934b0c8bfd13f604845fb4057807a24a427a925b031a049c01e833f0312015c181861f061a0bcc059892902c613d42718a4d2c3213f4060806709620164677951721da028c4bb843d282e209c4a5921b100a03145b984811771028e4de89f10b461a543794067962627bc1458065893e0bb202ccb7901c9015e0c68127007a0cfc0c4892902b6138c526961909fa14ec02b861f06b233bc25d806502a6565c07e862b22de20a441d88b3020a25fa02bc18d024e35c467790d710661e2c01e833f009e0da413c853b031202cc494816302b62934b0c80c100b210f4073806700ad01660c681271ae20b8c02c88a1029e0cbc01f805c807b00f40c680c301ba0bcc1868101014603ec258883b105220ac2d988030216497c67781110b922e4a088c50d09761a2c23891d302220ecc099410b81f60bcc5a385c90d162e3404f827281f70c34188818d13f62d1458d8b8d09c613d414a954701f5028e08080c30216028c5c9410b8202037418880c3031a049c5fe895d168a257c32b8cef00ba145c5c6410181ba0c4406184fd0202042c59e883b19862732085c18d024e0d646778f270a1a43b41aa8989239904060af80dd0622030c01e818d024e13f4080883b105245bc0b680fd051a2e34271810b06b233bc1e890ed0ab20172085c03d051a040441d882b100612c406180dd05e621d43748b8d09c6063409388ff0582599a080c0dd0622030c01e818d024e0a345c684e3167a0d6467790ed128a017206ece270079030e085803c81472e4491d8b2e80ff2d04a0b8bd880bb0cec096405993de04044f8403d867600f4148818d290e00f202bc12709fa055c0a784a701fa3e0a01ec33b022a00f402ac27906c20bb201ec115060601740c6812b024e45540c4805505fe0a840a08311007a148402b80c90a9e52d402c807f0bb6114c7818ebb1e623924159928080af0454181805d031a04ac09391550312015417f851f07c213bc02b868880bb0cec08a8311031a049c28f83e1031213bc02e824f02fe3b5cb178d1303c2048c79e405d831a04ac0939155031200f429080c90186104c2a7802300ba52d4051804500922ddc4b98452814752d42908f3708a625cc021828e80bb063409383e1031203242a78413025645540618023007a045402e84ef0622147c29095c3024601140248137014625cc06c80dd1da1048e2ed84c52b5901761f084ef09c60634093818902560c0c28f8521034209a402e805901925bd4ac990ed098a05146778c1f08a639247988f331de6) (ReplayFast.packedGroup 6 0x41e67882411a7504160ce80fd055e03b2070c0e1020a416c15b9086820b038415e82af20d903f680f8dd704663fba076c2d31cd903867528e8705623a3a05acabb203e08f46eb40759576398c1578aea80cf391c0eb87d901da378415a8d9880a73f8c6dc401d80a600744914053801a230a00fc1a304f5007600e806706aa0d8402980290346067c0b9900d0a1e01d400f8f771fce0ad411c820520ad007e0d1819f28fe01dc0cf801f003608b411883170e560fa46458c8d12aa231c27b803d02cd01d60d1819f034a3e147f982312045019e00e80530052068c0cf81a515421cb4033827906ae161403a8f851fe608e483740758346067c392891a80cf014c00e8029033e0694550872d034648d4a35905d055a08b4a22405391fe01d400e806706aa014c0cf81a103ce23d203ac19f003a019c1aa80530342087c2aa854701c2173403a406780a6067c0d080b500ce12d4070c94b0ab2151c36380e11289019e0d1819f034223d41368173121a019a070c1a3033e1a5482b901904623eca05ac0530aaa151c03ac6110346067c4a580c10bfe0a0a029c01d0aaa067c2a381a506c2252c14a8611018217fc8379089055a3eba00ec01d11fe068c0cf81a51f3e419c4b782ad06b6420200ec91b03460694203401786660bacb7d81b4801f231400b800f0a1a0dd425d846f01fa0074029803d11b50076029801d096252dc05688a080a7003c09590911271003e00b800f1e0d00861358365020900760078948802f23140068927118a01dc0268938801f005c00784c72bba104a007c01706a604ac1ba801d0c4e33bc188950b001e155c0108545054a014c0dc89011d8e013403f81230e5e20c200ec0b5002f003c010801d002e01d40c7818d01c101d6083812d0326542c0098075115a0494467407586ea189c0078021003a005c03a4123915a233c48480ad2d5d041e09681932a16003c2a98545026a06e40918611020d04d61ba800f0042007400b8ec1127201d60268074820f041c1b2826a825b04b40ca41078602041c4ad412daa1604b2099c4c72292529a096c41306ea0de40c040e181c200f403a412b801e008400e8017124e003403a412388261114317841e82430ce409a9304823f10d42178c068237243c82a90cd0ca6431a08ac2f505ee2912089c95b1f32143c46a40e581ca3912088cec51e5608c4774410b9d46042c3b4410f84763f9a085c0932621041e1258249063904167628f4304863642080c50b077103feb6591fb054503ee4ce804d143103c636080e9a3f60cca073c9a1009a287206ecfc51a5207a47aa40c58c9a40ca061c5bd2d1d02fe36686fe816f074469040b39f5642140f48d5c815318746b340a380ae00ba03fc04d005d01ce01e802e80cf01cc033929501e101ce0338d21039e34a2033cd3b252a3dda02dc431087a265a02cc74b02a9015e02d8b9100e601640ac925b00b6016402b804d165e12ec033883b0d2a20a44158d890182200c3fc80fd087a12dc1be8b8480cf019c051407380e6016c5c8407380b6019c0398b8f24762e4a033c0592326016c5c8807f009a016c033805900ae2cbc188868501661a2c0548b928167409c9ac87b7154102a60ae84fd0e0a59bc16b828910ee220423d911b23aa5a340ba407f80b62e4402d806700ae013403f84b708da03f434592c11b121e84414888312ee59bc5fd407f89722e4c0ae84fd0e0a03045c289770b520d342578829170e0dfc19b828880e7016c02c8b2e80b7016402d8ce300fd016e02684bb00e6016c033805709fa02a425b80fd23a245bc4148977018102a65ea883b105603045d6913910061fe42d080a9160901fe039805b00ce0164948807f1889023675882af1d6501ce02d806700b2464c082405b80e6013447584bb00b612c42b3407380ce016402b804d09724a3c0ae803d11d6016c046847b095e1e94414936f02ea25dc19880b322b230ac9a88ada80cf019c01e8ab500ae013425d850b007a13f4475805b096212bc56b88e311c20c44046882912ee14a456a8429086616d456982f1190601cc969868b2be502368b79197258a114493a4059809a02fc05b8f07011a030c02c80c3011a013402b80bf016e3c1c27e9291198a01341878c44818702340268119096e00f402b8ac315b210e43d3408d80ae02fc046815d06a2013405b84bb0a1649143458119096e2e3c026805b2572159a046c04d0232142c25d84b7248a1a2c01e80b701862b0441d882922de0232061c03d00b64ae421240bf817e0134670850b248a1a2c08c84b7097611bc1bd8bd5107620ac06091391fd62eb205fc057009a142c25d8ce1248a046434584b7017e2e3c060883b1056013425d81190a16491425b846f06f61a2c21e8feb170902fe02d9275293222048ea8976816f3b7c35d83050f965c1417582f102260aa202bc9e1009a015c25d84b100b627c205ac2df1e4d02a607e91c280b305941878bfe80af015c02c80a3971e2f5402684bb11d6159c02d4059809a046c8c9405780ae0164513405baad60e2c191405980ae2e3c02b803d25222aca02bc04d00ae27fc51488eb00b603f4b3f868b00b255aa02dc32300b312bc5d7405781ba4a444f0404d99de12a427e8527009a03eca948057105216cc413805924be2d0498f8b2e80af33bc25484fd0146149c414916f01f6)) (q (ReplayFast.packedGroup 6 0x4b6249848905d204b489493a30af2436a096c2e905ce11340cf84eb08b6124c26e8489080a4ffca33803f079e5be40bf860702590ba60278cd2825b4f2c09642e7892612241e594eb07910b9606c89a285c70b6463742d7804e12cc86e42d3861a014a168c2e910de00a207ed3ff01f90b0608c8eb8857f0d2c89f42b58af64dd489f42b385ce396c014419d9d6a3c8c0ce8f1a851f0e9c380802d295d00de01b80ec80b70a3c02d843514ed0a8e16790d2852f0a5c216843716c50a5e5ae843116b10a3e02d8998851b12cc0c2814e851708bc2a08551002d0a2626a8e2e84f719646b2419d807207ac07641858afe01240da412181762922089c27b12dd00a6089802904fe0a5404f896e8227027c014827f0226519c14b827a822700a413f809f052a3e64014809f04f500a613f8029061a2bdc4e6827f04fa027cb78402984fe0a5401440a38076010c0a740298226180413f811323da027c00e80a300a60c940ce8a9900120124ac1822f286200a2051c27f19c6028a014c121030a00a2141c00927fd044e13f809f06d6027c13f828312b6044c19e80a28507027c2f6914b259d028e13f80a3148d044e14a80932b06044a017c0bb005e292213fc0bb166109ee78493a5131503b632380ec826b150409a41db855611da0d2c1db09cd01960328f1680433af40104165834a1a0c0b242738bee526c200426d859e561a135d0d527b108e66408ccf047e326a110cc95199e08e464041d78616075a108c99f133a26840b189e8832300f4520412385be0416397872d02460844179804f23da463c04f940d223e06440824123844217ec108804f231e027ca068583223e048a132ca73007a3062110cd410012363c108804f231e503404f826504820882132c2f328d6027a110cdd9055e35d2108c26d009e463c6a0803f0fe208ec11081f9042209ac8f6904f04ca4122136c04f231e350401f87f1047608840fc82111a7609ae13581071abd09ae02791ed04d6380406c8fd92196268c860426b848237f46fc824104d316c46d74267994a329c27b42658b623ef2121cdbf046a3802110c04f231e088411dc72d05bd08c61079230843f2e6c01e8a52840b281401e899283e707cc15d82ad196d07ce64482b118f507be66082b518fd07b63438716829b5a0c0a641e983d2302c21a8a0483d310f42188a0282d3013c9154115801a04520a0c1690685027e04f814103d1064e3168192828300340a041e9809e2cc20f3c0011a4e40e20c6c309031a1be20f1c653215904d62a483db0301042e2cd816481fb47b41fe40ed8ac60e842c3965881cb37646ba82b71c0502361488052805311cc014405f9f8e351484685b1211d014e029858329ba002c848802680a7002c029857f29ba01dc013405380161cd2014c12119dd0086a06858329ba053a005c04f0026003c010800f0016004c027808d00be31a46338eb100523a8c64c8c108053004c6338c6900520d2c02982ef1c763d2439687292b0a1da2046d22b05420f04608405f801e004c014805f1dd60ad41598ef91c821cb4085405f8052003c0058013047a46bc009810b0e561cc40298c1118a63144a4140538026042c395834b04de4534635913e8043519c894897917a1003e02f8053001e0d8401480211541017e0298361002600a4027805f0d06474c072405f809e0a8a007c04f22520d8400980290782003c02180e5054e0232007c00b0696001c1e082ef009e44a41b0801d002600a44688023012a0a8418f804f0e561cb41fc848b1bda3834a32400b8016004c027801d001e010c19d91290052017c1b094330119017e07680130016017c177804f003a003c021804722521cb4895813519dd03b6009800b00be013c894876880bf024c98889048017002c02f824903c5017e00583610026013c1ab943300a600a402f872d1541017e005801316d2014e1b08013009e017a005c029009e079c2fb9467036606c4b188fad12f217442a1800b19de0a94029837701fa03b454d82b704660c820f3c0130d6e3a8c19d834883c7004c1ab896c83074c44486813b012204c40c1416181f20cbc15041219cee13241208e9b21321184858405d82c20482007c00f00b9077600782d083af003c1ce41c7801e071a0e8c00f0aed073e0078c828083003c02041c9801e47920dec00f0855068600783b6833b003c5f74193801e16aa0bdc00f02f5063600793428303003c98e417f801e16fa0bcc00f254505de00791b882eb003c8b9416d801e48520b4c00f23c1059e00790de82cb003c2ae4023801e008a05ecf2f2ce608e405e416389fe1c6a010c72d004104461988110826f151cb0640b3816604dc0f581ed1a8504de9388f90826b04dc09a415f80fe291a0adc2f9173d0396072815b05721c2a0adcf15057e3aca046c15b12d602320adce431c8a0ab471d40e581ca393a063c0c7147d054652982f5147d05360a68c7d197e0ad4657414d829a31e4643414d855a0aec65a41459f520aec8644141809e291a09bc22902e644ac6778c3f04623ecc7d384611cc504d680c8e7108c24042096cc95195608cc62f412b8ae200e40f583a10f625b7a06ecdfd1f5608dc80940b781ba261c0ee80b680a704ac190805308c211f2095c23504763722091c12302560abc0bc8e66825716646d8412385a608d411d82af1b81) (q (ReplayFast.packedGroup 6 0x357c1728fd8810f027c02480868153027c02781b11c0a021e16480e480f3016c00681e880eb01d411e823f1bbe0ab405a406f80de0af4157902080df39f41588e7280db15ec0de816d2311018e16f830d0015018666e8cad047e323202ec003053101062638313018500860fd94da802f047c606843b1801000e01080030afe005a001c0410492091c0bf8295000601dc2a0822f01360b1c7cb404180ba00840bf8295008a4f649b88077012205f402082c6804300843058002804301bc01083ad000501061a0804080b313d4a41402180b219b4335817f052a0a4c86e8249048a42b46f98f9f214a38d47e980d103aa008202ec17f1655010603b817f0082000c2a0860b00ba452ca84405d800601040bf860b08c90106149829502fe000c2bf85830af2010402e85f7251602a4b18806280bb15fc2a0805d024e0184595824722aa08ba030c04527b24dc433f405d8a7e150c36f80ef016642042bc85f70a3e14fc0a5814700c200d2020c07702fe0a547cb40379c5a386467a85b11c51000e0208293036a06cc01b8017000605fc14a8077009201742fb808721020b741628063a166419c85b909d00f23a7a02eca531f2e04941024041802e016401bc2932222005c0bf95090492091404983bf24ca011c01a866f2166429484e8e3500da354a01ad0ad213a3f4c2d88d52802f010403b829322220a540018017062a081c33686630cd605fc1fc80071f2e049c01b8035028e1af201bc127049e093403181cb0b2e062c0c484ef2de500d601a813d1e4d00d68568037006a429485a909d165a03b201bce631f623e9c7d481bb006d010614a82930006005c18a82ab0cda198c335817f215a429485a8df3006217dca6e83cd1e1e02fc6a940319be643747cf8249048a00c42b28e3518823f4a00bc0170081000e02e800306160102037c17f2a1101760bf8293005206ccab482950526031a020c17f2101000e149829505e6000c014801d032606cc00b817f00ee010423282f3077e0544051807303290106149829505e6000c014817f00ee00740c981b3002e054403985ea804301bc4df400385e6005c02e8003004201dc149911102fe0a54a8482470492024c1df931101460b840b082ca804305fc23282930bee5374a0684010cde04ca001c05d00ee005c020817f052a0a4c0018059004202ce04381e080b305fc2324003840e444402c80b3000612ec1ff40b3840e010c0438007077e045a02cc4e10d021b1408c84bb096e3ae419482a901ee016202ec293002e017408a80b301260a2a08ac05d0436005c0bf8293080217dc23240b3852601dc0bf829522220acc1108207098e001c755813b025e0454ac9800d0b0228fa02ec077040e005c0bf82950526017405991110566021c00381179d5604ec08ac221027e04bc0e295930b0102ce1758077060217dca6e82cf0802053c337834f010e07d202ec29302fe017423281b500120a2a02ed11101264c44159401780820a5414980b3034609142f68131022a00a41038141091a1284249860b00ba045c2a580168283182c14a82930166068c12285ed0262045401482070cc619ac020805d0a96166c24784a3092a045c00bcf13002d045e08c84b7022e142c0aa81b51d721d2c1708161075e1f2202ec293052a02cc0d182450bda04c4335817f00ba452c0438141069e5c04590405d8166068c2f681cf08b60a54149824502620454014820702ca1a0402e8c6d07f63d94170405d85260a5405981a3048a17b409886630c4a01dc114817f010e0504b808b1d032201720a0c66d052640a413941318cc619ac9e08129262a072410f859b02ee00a2059c66b016604a40ad860503ad02fe06d8196816701dc1498087052a02cc0bf90dd03c20a32059c293052a0a3c020866b02b602fc103826518da19b4331817f000e01dc30583fb07f20b040b7804326e202cc0c1813b29b2050c09882e30792564c7b28395028209da059c19d016607120cecf1d033a3c7a147c293052a0104335815b017e04a4302815c817f00a408a8129098e529c10f80bf093617a41ff426582b60a4c33582950c0a182c10f802902ba021a10fc11503af0724a53415d898e075a0adc17f2902067c86e404182fe0a541498041033e068c00e832d02b6021c491415b8c1a162a020c17f21020a4c14a817f008200a4196815b240a278c5cc8a53015a140403b8b9b043e2a9c0ae85e282b70a4c04340418082045608a815a8083010438886032495056e0ad8b0a83eb09940ca41e1843e06520e2c19503222c720ddcfab1eaa0784690405d96422c8c548805d1631061683782b71d4d05fe14a82d881df04b414781c5051e0114077817f009e3eea0bfc28f29fa01140c280ef08ae04b43c984ed09ba403c7dd940d02fe1cec6678cbd198e313466681bb19a21b8c0fa428f825a115c3c9818509d613742024185830a03bc259900e830b06140fb820d039a21b42598457025a1e4c6638c4d199a323c028828e83eb0e9c2c885ff185906ee0fa81df189a0c9c64740ef81de082412d8c6d199e03bc104825b22520b146d0957108ae04b43c98cd11966319403c8cc681df082422b812d0f2613ac26e80ef28ce1012077c457025a1e4c155804f05b60b1416e8cd1198e06ec6598c650ada03bc2fc412d825a0b9e669804f23d905fe24a848921f1) (ReplayFast.packedGroup 6 0x1ab400ec3f303ba030403c80c9003901b600590dd00ca0fcc45d402f80161834087401d87b218e2000c00b00ee01b48cf850f2496029c017801d00164374051800119a6030c7b2913f020603e40ec406d801600bc387950921ba1c9ca0183c10549016e0058f1c805f007402d801d00da1484017405b801602ec7cb401d8016019402d8727003a01b430680770a1e4374051815f08ae4354932800080b7002c86e800b09be0074032806d07e602a41fc83f300ee143c0af912b08da383402180f7091a4dc4210401d8016019430680c10c1e01dc00e90dd07e60fa40548073004e33546699265121a016c0488423084216540c0407380164374032806d0a1e01cc66a8cd301fe0f0c15f40a380163352036c06d002a029c1af811080db029c005812100ba01b4061821703fe3aac08483f9092101b6005805d024201dc386801d0a1e3aac08486070c1e01b41f980a302da47a478e817b023e5c2c07b41218016048403b870d003a02ec1a081230c0e183c036816d21ee1d64150825721c9048e00593ae824301dc0ca411f8c76108c1298756823b002c86e4119853e294208bc00b2169045600180c0821f000c7cc40bb824202ec01e8b4e821b002c0d340d79fa6035c0d2410b8016354a082c00b207103d600584631f3d03ce0058fd28173289461a80b915e101c6104805c80d71eb489381be8067532c3dd87730bca0144038806b085e10ec0194021807e00840fd853f036903ae00590b281cb065403340e180163e4a065c00b259d02fe00584c2816b125407240b38016334a057c00b199102a600590a4814f002c4b740a18016186c710409f8016597a03ec00b215900b60058045274a463c0d88f2d037247b40e690ab0a86157c03e947303ee352c01693711c59021e15e810c805b002c84b8fcd00a200b41b883bf00163f340cc90a720061784045808704aa42a405794c30f6a1d7c40e80eb0cfa0a9483140878016400c04590a70bc20664a6087b50f821d7c11580eb054a0e1a03ec00b1e5a4e948539033046a1804801407580163c22037c00b2a12002c03e809326220b441e0804e80cf002c793406580165422031c00b1d55013e1548551045d012e00584648093002c595401380160002007c515001703cc0058ee9001e364404f804f05be0b6418f8f4104661cb4ac380651e8e0af4728400f85b2021c007804f0026463c12d91ed27b20c34070814e80270f04025800f013e013c033931128ca025404884bb0a1601240ab849d2e1a2a84009806280cf002c04f804f063e4e949c9804986c20282007c2d900ce003c005804f013e01bc6f180491b4e0aec15c82ad1c0635d48a780f5054d0126024806f80ce002c04f804f00ea463c12f93a5274647b42a193d907820384152806e80eb01d4031c00b00c60d9418f407580ce0fec1fc823b013e336405f8aa080cf019c03a82d906c20d8c05040638016100c031840a8143002c774953d1df501d602795da80cf003c0a38d90801f0284033800b02e602f40078215013e013c16f872d15be3362007c05d001e0b7a033c0a10093097c01f804f27fe0122031c00b080608b463a404980160124829810f1ba1004e027872d04ea0ad2005c2d900260a44005401385b2004c027806700c60b7c03a82832b0501d6009809f0e621cb4059948302d202a2033c72b05bd004e025800b061a0b7c009800b009e0dbc28780cb020a042c00c8067054e029c3994067813e013c03380b500e9042e16f850f013a002c009836f020a101402780cb013e17d4117925302d215042a886cb08d601d2082c04f05be143c06582592dc60872065c09d23da032c20280932a9904064dd80ad1479012e025800b05b102d600c8ca910c6470203ec0030351012e263809f0626012c03e86f924b205541098cd880fb0b64025831300fa0d94a09829c80fb012c18984c7013e013c09182df0e5a1ca400980b52362053c9b08075093a01f4b7f40f385b2021e00982de809704041488115059a013c359872f0e5a021c02584f301e6218c202404b8e5e1acc39480870e5a0104027801d02ea0f6c202831b00964e5cabd952282030c4c08082df021604543778105044d045616f81010daa013c0208313003a0452085c2df02021b5402780410626007403e810b022b1be42e381a08217126c24a804f003a1acc0ba811d01e604d2080c2df272e131c18986fb06364d6c020804f003a189c39781750e5a1ca4080946504de010c0bd80f302162ac400994ad0269042e09d851b07b614c41fe4101898e0c4c37d872d0e5e4e5c18d935b00ee59d207dc607074a1ad40c640e7841e5372062c0e70ca20312073d09f0c9e40c202bccef01ce03ec108816300ae286a07bc297005103860808ca880df01bc07040ed807e4ffa072c49308b6042a068c0ef04d501be037823509b1030e10a805c817f013c1dc82d48017002c16f40b58896054a059c09f009e0532037c06f15fd01d603a89d8815307cc0f78cb0810f013c6549310805300a4060404984f2487c02482431be6013c04f812323da380c05480871bf206e42a185791cbe37f46ec82b11bc608c40fc826919e1012613c8241046642cc80b809f02464344059804905920612059c2412166013c8f690c104f2048c868809f0466405c0dc81b10a8615e472f90cb20de0ac4844823103f2)))) (q (q (ReplayFast.packedGroup 6 0x4200ac07b001a29da008c01500de06dc0228011011e4f640864045802a0fcc037401580de0054022860126e203ac05181b70142034c08240f589ca081c07e40a3814608d402640d98a12004a004c57f0bda08bca418009040e06e2037c1b701b2060c05180f5020e0a0414280ad01d601bc1f58669089a062c042403587da00d208fc163016e0e8408840ff81fe047c1d0815a836306d405c407187260212000c00100e10696000827e802f000400b41a3800207920cec00129590176000805c810300045cb407b8002302a037c00114e101860008b9a804701841fc8003004613d427484ef09c6520c0ba40618006003c1f680030cea188c8a58060804701ec01180030219008e8f6807b07d601bc011819d0f260c1c2e780030cee05d412e8081044906768f6807b07ea15f41f5806f00ee0c1c0ce8d27248a0004a068469233506760cf92450d5e16e40e7407b8046000c007406f8bee06c2011c02307f228d4030c00300e9008e00083f907ce0fb402383f709160184249845d08ae0b9c0d2819d0346024c037805d00464d7c03d944280c30fe41f383f709ee081c8f6800300c102fe05f81c3879a02120e0c175001e4f2c0654177861205da0dec0810109046600081c28213177471f4101887655f2071c0010231021607180011729009e0008ba08043047c013808503be07ac0848021020106560008194836f00040db41bb8002294a0d8c003036106d67eb83a71fa9039600080e481b3041406c8006818f000406341b382ba00cc0aa40978002025a00ec001033e068c00e41b1821a00520d6c5411c1d05de37c86ff0db205da03ec0eb00fa190408b41a989ee1c9c1de40c596de3bc2000c0770001002e00580c481f7002c07d4037801600da0d3c00b089d00d60058034834b002c11c41a180160e1a0cec00b04410666005852a832f002c2894011801600420c9c00b0a99064600584aa831b002c46a405f8016017a0c5c00b081d062600587cc803f002c00f41878016076a0c2c00b069d060e00581c0819f002c0674085801602120c0c00b03e105fe0058fde82fb002c787417b80160a220bcc00b200905d6005898a82e7002c6d5416f80163d3a0b6c00b1f9905a60058fd082cf002c7e34165801638a20b1c00b20e90586005908c82bf002c6a3415d80163ffa0adc00b205d0566005906082af002c84b415580163f220a9c00b212905460058e2a829f002c84d414d8016428a0a1c00b1a9d050600590a8827f002c718413d801641f209dc00b1f9d04e60058f9e826b002c7ae413380163a52098c00b199504be0058cfa8257002c74b412780163132092c00b189d048e0058c608243002c6a5411f801640ca089c00b215504460059078821f002c6a8410980163ee2080c00b1ed903fe005903081f3002c7e540f7801637a207ac00b19d503c60058f9481d3002c74c40d780163862061c00b1f7d02ee0058fc08173002c69240b7801641da051c00b1a6102760058c628137002c719408d801638b2041c00b1c2901fe005900080af002c7da40558016400a029c00b1b6901360058d2c8063002c71240278016409200cc00b1a7d001e0058df2800b002c71a4001800a0004003801580161412003c00b0002001478486010a290016005800500020054024804529fa000c1488053225255c419a800726e203ac0138e3501060c0cb689681069e30c42ff80b8802b002c00280010496000c0758027216a53ac85686410181001600580012a1211940499265004d000600580050556009c000914d2b06002400c93ff259e09e479382ed02760762000c00b000a334c66a80270556044c16b926509660fec000809121aa44940ac957703da500a002c015000a00c4005802719aa334c16b926509660fe41f983fb01223e7c84e80a9224a0154840812b215a19ac8ec40318016001400a85ed229a092c001913323b242b401890b4800b002c00a85fb000a01340d185ed229a560c9678009013215fc9e593ff036a0cac1988261067a5a6433b83ef02ba0b0402b8079801640e46c08df2809b002c002898b12de31b402283f326e2009c81c8e35215a42940fd804c800b002c00a800500f2262c4b78c6d008a07f403f40798016453496794eb004d0136005834501ad0056005850f002a0e0c0268a992052044a026c00b0c1e143c00a838300a61834060804d07e601e203fd37104e101e6005802703ce429410981e2809b002c306860f0a1e00541c1819f01460b4c1b5898b2b0609841cc800b0a1e0e0c4c5809d00a606b49028079010222c200ac60f0c1a01341b3835b05a601cc060824506924534ac1809b06060054186808d00fe294465d89ce80ff01fc4c68a4b149e327c516407f80160b4c039809d034601fc0138cd519a63f4c25d81390302502407a408d95f22c1c080818715150136046800b0a1e01cc1488247048a4534ac1836d003202ec0268a3f016e04ec197404d80160134b808df3015a270a05dc00b2e0204046f9404d801603c402640a38016143c0bc80a30d5a1cda051c00b02f2059c925407380163c9c005807321b901e6005802680e7002c000801d00ca081c28783c1014e0d9c19780e90e4e02cc7b2406d8016427a017c00b04f50076005801d00da3e5a00ec065023a0fcc036802f000202a4039870f003901ce005850f0e6e) (ReplayFast.packedGroup 6 0x46a2032c05102e90136063804d05f649a202cc263019d0056054843d086a0052006c00d14b1013600681ba808315f4026403d8182007404f8026806b10bc035400d80ee0032018c0c900b10036006803d01c9003600680608037004401a803700ba00c49328219042a067400d809501221be405980650082529c1f983fb07f204a40d486d503a101ae21c8014806b00d41f9803700ba00b40324035823204540db805d006a040402f4047808e0302022c045018101661ec805880bf06f4008405980e2108202bc01d0381015626d80f480a700740b54051803a5a2a027c01d2265013600e86108097007409b4049803a0dca023c5cf010901162e5808480870f1c042402b803a009a005c00b01d50076021801d0a1e00ac0c6807480570074021800e803b06dc021801d005617b4117809900f100ae0218175003b0044b718011007606dc021850f003a1834039860f07e60fe41f494eb01da31b401580f5002e02c404880fb0352046406082851395005ea758493025a3d8c2108085008a0a0400b80ae808b13bc2768ca119460e841334019879a02140228047003234da023c3a1075234d2022c3cd010a412c69c83a32089010e021802f00e5010e03b850f048e092402180e50a3e0b1c02c84970ec9010e017804b006f024c9328010806b0864008403184160172017c05d005b082c008402794c20034013402b841e31b2012c5cd02ee275c0e34019a0860e9c8254011808a0304000c0250002004400c802f29fa01f2012c02f0022009400c94fd008d00060128011005e0064a7e80bf07e600440178025003253f412a8257049601740fb81cd01d600dc000815f009a02e409083710ad2066c2f0808b0b124b743da87c10fda2074115867b0312447c151810f226204ba000c011003200bc01294fd017e199c07780012746081c01584e109ea00b42a58713221e4adc009402d802200bc00c802529fa02fc02e81f704ae00049d18207005613d412a805f033e0e6c16381a280570fc40684001802200bc1258019004a53f402e81f704ae00dc12a805f0002150c2c181af005a00d4021802b0061010e0b185b1017500d60ae85b100ad00ae045802a806300640178011004a53f402e81af005a160c0fb80010f6a1fec0d88169010a1b8c8c08118805703ac2f0802d0f821fb4115831700560a6c0ac402b8b620e0406182a303010066008801904a200ac0088019049619940328573010d00ae0178025006100660158011048a0062015c02f004a00ac018c035017d00ae0088019005e017410b802b01264c4402e821700620b840d240318782024c027402b81264c441558cd902e2040a00cc02f004a004409c80650032050c0a780310ae200ac02e81cd04060fcc09d814d00a20e8c1a34031804a0194023802e8033019409c802f004a00c4023802502be00e42b88125024e0124017801100ba073410b820307f601cc00c80b923b217a47b2812f057201ac0d54031827200940088053017e010c015805d039a085c101803100aa0ae40a980f90ae20144a5c91412db901560158031057206cc01585710746074a021c065004a014c05f8049005e010c02a807b074602141fd806e80f70544095808f262101560db80d5026202bc095931101220fec0398e068087054c0998043036e03549b8816480a701941f9802e808f0fcc05f402f800e042c0518047005e02840414031816e058c09e8149017500be046807b005e17b4051800700aa042c0238011036e017406d80cd048a092c02980d702460274018813f044606fc2b991d90f6a03641f187af0ade026cb0881a8811b00bc05180070216009400881b700ba0314066821703fe035c2d8808c805f001c08580a3008e028401740a3808e0044124811c810f01cc89b407b808e042c0088007017a06dc0668249032d0156023804b00930094008866d0cd602fa023c0070022042c023804901a601ec012801101ba06c40128011036e017403480a5015a082407b815701460234088805504ae094c6b085e529961ed43e0822b034209b488f80e9010e044a07bc02502f9037602e820900ba07340db80a501ba055406b816d0176158c12b824904a61c0409d805702ce1fac3f985870bca0f4c422822b0b5e0c5c37180c3223e05a206ec05d039a06dc052805101ba028c046805504ae094c0a085e529961ed43dd87c10ee608ac1ae81a104da03a206ec05100ba07340db80a50ff616c43da87bb018a05943e0877302ba095c129835d029e058409985e504da08ac18b815881a7042c050c0cd036d012601280a10092011c0858011036e092400380a3019a05942d880d6818b06dc066824902c9028e0db80cd04920232050c01100f7083402e4047802207dc02e4025821600940238006804b06dc0668025002209240024025804a011c02440539ab601ec0a8404780a60fb40238025077e06dc0cc819101aa4dc40bd40538022000c00990f1018a1e4a012c025008a0e1404281b707d60304019c43b0151009602283f90afa004405080850f260e3401283eb07ea0f940198249018206dc21d8d5b00f610ec0a84033810a00440bc807303260ea4b09913701ba06b40d38419039a028c0198057046e05ca019c03300a6036c0db40a3826a00cc0b740a187d601141fa806e80f7035406680f680df12f400940458006)) (q (ReplayFast.packedGroup 4 0xfec007801300aa005c2f49386800b000c0db800500b205d2002c0010006046a000c001000a051c0334005821606dc00280030152037c08a8104800b019c002818f0002051c00440058002052c001893f0329000600380010009001e0028003036e00cc0db80050006010c49f80e500620052002c1150b3a00bc0068005008a031c08281b700d200740138077050e001c01a806a801b06dc08c804d005e01dc0db8047001a001c01a400d80ee025c08c8047003a009c071859d282e46a401488291056465c40187f9006e4884006403789760222017c07701c9006e00d805a802f18fc00b40258c7e0102011c0230181007e31f8052802718fc027400f8c7e012a004c63f0025001e68280c0800b17340604003800e0fac1f7800f05820044007800700060014017857f293a07ec0048119003e05d403285ed0cc20092004c02f000e52740fd857f01ce53ac1f7801d0006001400f86e1006e181433080b502ea0614ab68681001100de002800300ad00be00280030195003e00380050006004407680ca800f000c0078005806e0fcc03a8003805e00141f980030239001600180bd0036018a001c245049609240db8003007a0fcc024805100a6157c02e81cd0022001c08b8005027203cc10a80ab030e0b0a01ec003007901ae04080610212) (q (ReplayFast.packedGroup 3 0x1740018007269a080410a837b022a167c21d81cd0002092412580f101f205440bf814d023e00e4161801f0289001e0028115036e10ec003800504960454000800302a605fc2f68024800f000c0bc819107f2054a002c005000e000c01180010386019c0a381bd018e008400180050046000400381c3036e09f40de80c6800f00140118001000603fc0158077036e0a0403084392d3620a48cb80e30056001403b81b70502018427d802300061c1c0088721000e17ec11a8401077e01fa003c03f00760382002c0030002002c0028003036e0a1400083f9003200ec1df80a7000a000c0db828500020fe400c803b07d2) (ReplayFast.packedGroup 1 0x1000a017c02e4001800a01740168005022a06dc21d8001000601b40028115036e10ec0018007003605e2003c005036e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34039 : (runProg 6 (evenMask 217) (s34039,get4 s34039 0) p34039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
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
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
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
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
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
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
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
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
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
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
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
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h64 h72 h76 h78 h87 h91 h93 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34039 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3668,(R Z7599 u30 30),(R u1 Z3 1)⟩,⟨Z1021,(R Z4859 u72 72),Z1021,Z1021⟩,⟨(R u102 Z1992 102),Z5754,(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨(R Z2755 u38 38),(R (R Z7033 u64 64) u128 128),(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨(R u76 Z187 76),Z3878,(R (R (R Z7740 u30 30) u64 64) u128 128),(R u76 Z187 76)⟩,⟨(R u22 Z1215 22),(R Z5184 u78 78),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨(R u43 Z2222 43),(R Z6314 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2924 113),Z7238,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z469,(R (R Z4424 u27 27) u91 91),Z469,Z469⟩,⟨Z1450,Z5347,Z1450,Z1450⟩,⟨(R u45 Z2336 45),(R Z6766 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3104 u128 128),(R Z7345 u16 16),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z758,Z4712,Z758,Z758⟩,⟨Z1755,Z5652,Z1755,Z1755⟩,⟨(R u113 Z2556 113),(R Z6922 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3390,Z7440,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,Z7641,(R u65 Z32 65)⟩,⟨Z1038,(R Z4899 u72 72),Z1038,Z1038⟩,⟨Z2044,Z5799,Z2044,Z2044⟩,⟨Z2816,(R Z7109 u30 30),Z2816,Z2816⟩⟩,⟨⟨Z247,(R (R (R Z4004 u27 27) u72 72) u91 91),(R Z7783 u30 30),Z247⟩,⟨(R (R Z1301 u91 91) u93 93),Z5244,(R (R Z1301 u91 91) u93 93),(R (R Z1301 u91 91) u93 93)⟩,⟨(R u107 Z2239 107),Z6466,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2971,(R (R Z7271 u64 64) u128 128),Z2971,Z2971⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4473 u27 27) u91 91),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1491 u30 30),Z5379,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨Z2435,(R (R Z6792 u64 64) u128 128),Z2435,Z2435⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7366 u16 16) u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4767 u72 72) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1849,(R (R Z5670 u27 27) u91 91),Z1849,Z1849⟩,⟨Z2645,Z6940,Z2645,Z2645⟩,⟨Z3458,Z7463,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3794,(R (R Z7666 u64 64) u128 128),(R u65 Z65 65)⟩,⟨(R u22 Z1111 22),(R Z5078 u78 78),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u102 Z2076 102),Z5869,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2841,(R Z7176 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R u87 Z342 87),(R Z4140 u78 78),(R (R Z7829 u64 64) u128 128),(R u87 Z342 87)⟩,⟨(R Z1333 u30 30),(R Z5265 u93 93),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6564,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z2991,(R Z7304 u16 16),Z2991,Z2991⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4500 u27 27) u91 91),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u87 Z1618 87),(R (R Z5597 u27 27) u91 91),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2507 113),Z6843,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3232 u64 64),(R Z7393 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z959 u23 23),(R Z4790 u72 72),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1879,(R (R Z5695 u27 27) u91 91),Z1879,Z1879⟩,⟨Z2665,Z6971,Z2665,Z2665⟩,⟨Z3519,(R Z7522 u30 30),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3847,(R Z7698 u30 30),(R u65 Z128 65)⟩,⟨(R u87 Z1189 87),(R (R (R Z5136 u27 27) u78 78) u91 91),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2175,(R Z6134 u30 30),Z2175,Z2175⟩,⟨Z2869,Z7200,Z2869,Z2869⟩⟩,⟨⟨(R Z374 u16 16),Z4218,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1351,Z5300,Z1351,Z1351⟩,⟨(R u109 Z2316 109),(R Z6715 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3052,(R Z7325 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R u45 Z634 45),(R Z4546 u93 93),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1662,Z5623,Z1662,Z1662⟩,⟨(R u49 Z2523 49),(R (R Z6882 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3321,Z7418,Z3321,Z3321⟩⟩,⟨⟨Z999,(R (R (R (R Z4838 u27 27) u72 72) u91 91) u93 93),Z999,Z999⟩,⟨(R u109 Z1931 109),(R Z5718 u93 93),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2688 49),Z6999,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3616,Z7570,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,(R (R (R Z7604 u30 30) u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1026,(R Z4865 u72 72),Z1026,Z1026⟩,⟨Z1996,Z5760,Z1996,Z1996⟩,⟨Z2771,(R Z7055 u16 16),Z2771,Z2771⟩⟩,⟨⟨(R u1 Z200 1),Z3882,(R (R Z7765 u64 64) u128 128),(R u1 Z200 1)⟩,⟨Z1219,(R Z5192 u78 78),Z1219,Z1219⟩,⟨(R u107 Z2226 107),Z6344,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2942,Z7246,Z2942,Z2942⟩⟩,⟨⟨(R Z480 u12 12),Z4452,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1454,(R (R (R Z5352 u27 27) u91 91) u93 93),Z1454,Z1454⟩,⟨(R u109 Z2358 109),(R (R Z6770 u16 16) u30 30),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 Z3121 45),(R Z7351 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z775,Z4724,Z775,Z775⟩,⟨(R u102 Z1774 102),(R (R (R Z5657 u27 27) u91 91) u93 93),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u49 Z2579 49),(R Z6926 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3397,Z7445,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,Z7648,(R u1 Z37 1)⟩,⟨Z1042,(R Z4903 u72 72),Z1042,Z1042⟩,⟨Z2049,Z5811,Z2049,Z2049⟩,⟨(R u87 Z2820 87),(R Z7138 u30 30),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z258,(R Z4016 u72 72),(R Z7788 u30 30),Z258⟩,⟨(R (R Z1306 u91 91) u93 93),(R (R Z5249 u27 27) u91 91),(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨(R u43 Z2243 43),Z6486,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2976,(R (R Z7292 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R Z4480 u27 27) u91 91),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R (R Z1568 u78 78) u93 93),Z5405,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6805 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3191,(R Z7375 u16 16),Z3191,Z3191⟩⟩,⟨⟨(R u22 Z895 22),(R (R Z4773 u72 72) u93 93),(R u22 Z895 22),(R u22 Z895 22)⟩,⟨Z1856,(R (R Z5676 u27 27) u91 91),Z1856,Z1856⟩,⟨Z2649,Z6947,Z2649,Z2649⟩,⟨Z3465,(R (R Z7478 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3810,(R (R Z7672 u64 64) u128 128),(R u65 Z69 65)⟩,⟨(R u87 Z1177 87),(R Z5117 u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2081,Z5984,Z2081,Z2081⟩,⟨Z2847,(R Z7182 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4148 u78 78) u93 93),(R (R Z7842 u64 64) u128 128),(R u87 Z346 87)⟩,⟨Z1338,Z5270,Z1338,Z1338⟩,⟨(R u45 Z2299 45),(R Z6578 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2995,(R Z7308 u16 16),Z2995,Z2995⟩⟩,⟨⟨(R u76 Z609 76),(R (R Z4504 u27 27) u91 91),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5608,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2511 113),(R Z6850 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3237,Z7398,Z3237,Z3237⟩⟩,⟨⟨(R u87 Z969 87),(R Z4797 u72 72),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1884,(R (R Z5699 u27 27) u91 91),Z1884,Z1884⟩,⟨Z2670,Z6975,Z2670,Z2670⟩,⟨Z3553,(R Z7532 u30 30),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z160,Z3859,Z7708,Z160⟩,⟨(R u87 Z1193 87),(R (R Z5144 u78 78) u93 93),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2195,(R Z6236 u16 16),Z2195,Z2195⟩,⟨Z2878,Z7216,Z2878,Z2878⟩⟩,⟨⟨(R Z379 u16 16),Z4236,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1355,Z5304,Z1355,Z1355⟩,⟨(R u109 Z2321 109),Z6721,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3075 u64 64),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4604,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1672,Z5639,Z1672,Z1672⟩,⟨(R u49 Z2528 49),Z6902,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3327,Z7423,Z3327,Z3327⟩⟩,⟨⟨Z1003,(R (R (R Z4843 u27 27) u72 72) u91 91),Z1003,Z1003⟩,⟨(R u102 Z1979 102),(R Z5735 u93 93),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u113 Z2712 113),(R Z7003 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3620,Z7578,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3696,(R (R Z7617 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1030,(R Z4874 u72 72),Z1030,Z1030⟩,⟨Z2017,Z5776,Z2017,Z2017⟩,⟨(R Z2782 u86 86),(R Z7066 u16 16),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R u65 Z225 65),Z3886,(R Z7772 u30 30),(R u65 Z225 65)⟩,⟨(R u87 Z1232 87),Z5198,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u107 Z2230 107),Z6412,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2956,Z7255,Z2956,Z2956⟩⟩,⟨⟨(R u76 Z489 76),Z4462,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u76 Z1458 76),(R (R Z5359 u27 27) u91 91),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6777 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3139 109),(R Z7356 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z813,(R (R (R Z4757 u72 72) u78 78) u93 93),Z813,Z813⟩,⟨(R u43 Z1789 43),(R (R (R Z5661 u27 27) u91 91) u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2604 113),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3417,(R (R Z7452 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R Z7654 u30 30),(R u1 Z41 1)⟩,⟨(R u22 Z1096 22),(R Z5067 u78 78),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2057,Z5847,Z2057,Z2057⟩,⟨Z2827,(R Z7142 u30 30),Z2827,Z2827⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R Z4036 u72 72),(R Z7792 u30 30),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1311,(R (R Z5254 u27 27) u91 91),Z1311,Z1311⟩,⟨(R u43 Z2248 43),Z6496,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2983,(R Z7296 u16 16),Z2983,Z2983⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4492 u27 27) u91 91),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1572,(R (R Z5588 u27 27) u91 91),Z1572,Z1572⟩,⟨(R Z2484 u128 128),(R Z6820 u30 30),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3204,(R Z7383 u16 16),Z3204,Z3204⟩⟩,⟨⟨(R Z930 u86 86),(R Z4779 u72 72),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1862,(R (R Z5687 u27 27) u91 91),Z1862,Z1862⟩,⟨Z2653,Z6960,Z2653,Z2653⟩,⟨Z3496,(R (R Z7487 u64 64) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,Z7683,(R u1 Z91 1)⟩,⟨(R u87 Z1181 87),(R (R (R (R Z5127 u27 27) u78 78) u91 91) u93 93),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2092,(R Z6038 u16 16),Z2092,Z2092⟩,⟨Z2856,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨Z357,(R Z4174 u78 78),(R (R Z7851 u64 64) u128 128),Z357⟩,⟨Z1342,Z5275,Z1342,Z1342⟩,⟨(R u45 Z2307 45),(R Z6594 u30 30),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2999,(R Z7315 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u76 Z613 76),(R (R Z4512 u27 27) u91 91),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5613,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),(R Z6854 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3258 u128 128),Z7403,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z991,(R Z4828 u72 72),Z991,Z991⟩,⟨Z1888,(R (R Z5703 u27 27) u91 91),Z1888,Z1888⟩,⟨Z2674,(R (R Z6981 u64 64) u128 128),Z2674,Z2674⟩,⟨Z3585,(R Z7537 u30 30),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3863,(R (R Z7732 u64 64) u128 128),(R Z165 u12 12)⟩,⟨(R u87 Z1197 87),(R Z5153 u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2204,(R (R (R Z6290 u16 16) u64 64) u128 128),Z2204,Z2204⟩,⟨(R Z2887 u128 128),(R (R Z7226 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u65 Z434 65),Z4262,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1359,Z5310,Z1359,Z1359⟩,⟨(R u109 Z2325 109),(R (R Z6730 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3087,(R Z7336 u16 16),Z3087,Z3087⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4620,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5644,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2532 49),Z6910,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3353,Z7429,Z3353,Z3353⟩⟩,⟨⟨Z1007,(R (R (R Z4847 u27 27) u72 72) u91 91),Z1007,Z1007⟩,⟨(R u102 Z1984 102),(R Z5740 u93 93),(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨(R u113 Z2719 113),(R Z7007 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3637,Z7586,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3715,(R (R Z7632 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1034,(R Z4895 u72 72),Z1034,Z1034⟩,⟨Z2022,Z5780,Z2022,Z2022⟩,⟨Z2795,(R Z7086 u30 30),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z232 65),(R Z4000 u72 72),(R Z7778 u30 30),(R u65 Z232 65)⟩,⟨(R (R Z1253 u72 72) u86 86),Z5238,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u107 Z2235 107),Z6456,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2963,(R Z7260 u30 30),Z2963,Z2963⟩⟩,⟨⟨(R u76 Z501 76),(R (R (R Z4469 u27 27) u91 91) u93 93),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R Z1487 u30 30),(R Z5363 u93 93),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6784 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3158,(R (R Z7362 u16 16) u30 30),Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4763 u72 72) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1827 107),(R (R Z5666 u27 27) u91 91),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2617 113),Z6936,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3452,(R Z7457 u30 30),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3769,(R (R (R Z7659 u30 30) u64 64) u128 128),(R u1 Z45 1)⟩,⟨(R u22 Z1102 22),(R Z5071 u78 78),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2067,Z5856,Z2067,Z2067⟩,⟨(R u87 Z2832 87),(R (R Z7151 u64 64) u128 128),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z309,(R Z4046 u72 72),(R (R Z7807 u64 64) u128 128),Z309⟩,⟨Z1321,(R Z5258 u93 93),Z1321,Z1321⟩,⟨(R u107 Z2271 107),(R (R Z6530 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2987,(R Z7300 u16 16),Z2987,Z2987⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4496 u27 27) u91 91),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1588,(R (R Z5593 u27 27) u91 91),Z1588,Z1588⟩,⟨(R u49 Z2491 49),Z6824,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3208 u128 128),(R Z7388 u16 16),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z934 u86 86),(R Z4783 u72 72),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1873,(R (R Z5691 u27 27) u91 91),Z1873,Z1873⟩,⟨Z2661,Z6964,Z2661,Z2661⟩,⟨Z3503,(R Z7503 u30 30),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3829,(R Z7688 u30 30),(R u65 Z118 65)⟩,⟨(R u87 Z1185 87),(R (R (R Z5132 u27 27) u78 78) u91 91),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6070,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2864 u64 64),Z7192,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z365,(R (R Z4206 u27 27) u91 91),Z365,Z365⟩,⟨Z1346,Z5283,Z1346,Z1346⟩,⟨(R u45 Z2312 45),(R (R Z6626 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3033 107),(R Z7320 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u76 Z617 76),(R Z4538 u93 93),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1654,Z5618,Z1654,Z1654⟩,⟨(R u113 Z2519 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3263,Z7412,Z3263,Z3263⟩⟩,⟨⟨Z995,(R Z4834 u72 72),Z995,Z995⟩,⟨(R u109 (R u102 Z1918 102) 109),(R (R Z5707 u27 27) u91 91),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2678,(R (R Z6991 u64 64) u128 128),Z2678,Z2678⟩,⟨Z3596,(R (R Z7563 u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3874,(R Z7736 u30 30),(R u76 Z176 76)⟩,⟨Z1201,(R Z5174 u78 78),Z1201,Z1201⟩,⟨(R u43 Z2213 43),Z6306,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2892 u128 128),Z7230,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u65 Z449 65),Z4274,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1428,(R Z5341 u93 93),Z1428,Z1428⟩,⟨(R u45 Z2330 45),Z6752,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3100 u128 128),(R Z7341 u16 16),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4696,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5648,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2552 113),(R Z6918 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3373,Z7434,Z3373,Z3373⟩⟩,⟨⟨Z1017,(R (R Z4855 u72 72) u93 93),Z1017,Z1017⟩,⟨(R u102 Z1988 102),(R Z5748 u93 93),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2731,(R (R Z7021 u64 64) u128 128),Z2731,Z2731⟩,⟨Z3654,Z7593,Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3670,(R Z7600 u30 30),(R u1 Z9 1)⟩,⟨Z1022,(R Z4861 u72 72),Z1022,Z1022⟩,⟨(R u102 Z1993 102),Z5755,(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨Z2762,(R (R Z7036 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R Z190 u72 72),Z3879,(R (R Z7747 u64 64) u128 128),(R Z190 u72 72)⟩,⟨(R u22 Z1216 22),(R Z5188 u78 78),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u43 Z2223 43),Z6318,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2928 113),(R Z7239 u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z476,Z4442,Z476,Z476⟩,⟨(R u76 Z1451 76),Z5348,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2339 45),(R Z6767 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3105,(R Z7347 u16 16),Z3105,Z3105⟩⟩,⟨⟨Z772,Z4714,Z772,Z772⟩,⟨(R Z1756 u38 38),(R (R (R Z5653 u27 27) u91 91) u93 93),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2557 113),(R (R Z6923 u16 16) u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3392,Z7442,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3741,(R (R Z7642 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1039,(R Z4900 u72 72),Z1039,Z1039⟩,⟨Z2046,Z5801,Z2046,Z2046⟩,⟨(R u87 Z2817 87),(R Z7119 u30 30),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z249,(R (R Z4006 u72 72) u93 93),(R Z7784 u30 30),Z249⟩,⟨(R (R Z1302 u91 91) u93 93),Z5246,(R (R Z1302 u91 91) u93 93),(R (R Z1302 u91 91) u93 93)⟩,⟨(R u107 Z2240 107),Z6470,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2972,(R (R Z7277 u64 64) u128 128),Z2972,Z2972⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4474 u27 27) u91 91),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1492,Z5381,Z1492,Z1492⟩,⟨(R Z2456 u64 64),Z6794,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3183 u30 30),(R (R Z7367 u16 16) u30 30),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4768 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1850,(R (R Z5671 u27 27) u91 91),Z1850,Z1850⟩,⟨Z2646,Z6942,Z2646,Z2646⟩,⟨Z3460,Z7464,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3795,Z7667,(R u65 Z66 65)⟩,⟨(R u22 Z1114 22),(R Z5081 u78 78),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u102 Z2077 102),Z5871,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2843,(R Z7177 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R u87 Z343 87),(R (R (R Z4142 u27 27) u78 78) u91 91),(R (R Z7831 u64 64) u128 128),(R u87 Z343 87)⟩,⟨Z1334,(R Z5266 u93 93),Z1334,Z1334⟩,⟨(R u107 Z2276 107),(R (R Z6566 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2992,(R Z7305 u16 16),Z2992,Z2992⟩⟩,⟨⟨(R u76 Z606 76),(R (R Z4501 u27 27) u91 91),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R (R Z1621 u91 91) u93 93),(R Z5603 u93 93),(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R u113 Z2508 113),(R (R Z6847 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3234 u64 64),(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z960 u27 27),(R Z4794 u72 72),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1880,(R (R Z5696 u27 27) u91 91),Z1880,Z1880⟩,⟨Z2666,Z6972,Z2666,Z2666⟩,⟨Z3545,Z7526,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3849,(R Z7700 u30 30),(R u65 Z130 65)⟩,⟨(R u87 Z1190 87),(R (R (R Z5137 u27 27) u78 78) u91 91),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2176,(R Z6136 u30 30),Z2176,Z2176⟩,⟨Z2870,(R (R Z7201 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨(R Z375 u16 16),Z4220,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1352,Z5301,Z1352,Z1352⟩,⟨(R u109 Z2317 109),Z6716,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3067,(R Z7327 u16 16),Z3067,Z3067⟩⟩,⟨⟨(R u109 Z657 109),(R Z4550 u93 93),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1663,Z5633,Z1663,Z1663⟩,⟨(R u49 Z2525 49),(R (R Z6883 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3322,Z7419,Z3322,Z3322⟩⟩,⟨⟨Z1000,(R (R (R Z4839 u27 27) u72 72) u91 91),Z1000,Z1000⟩,⟨(R u102 Z1972 102),(R Z5719 u93 93),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u49 Z2693 49),(R (R Z7000 u64 64) u128 128),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3617,Z7571,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3688,Z7608,(R u65 Z21 65)⟩,⟨Z1027,(R Z4866 u72 72),Z1027,Z1027⟩,⟨Z2000,Z5769,Z2000,Z2000⟩,⟨(R u102 Z2772 102),(R Z7056 u16 16),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u1 Z206 1),Z3883,(R (R Z7768 u64 64) u128 128),(R u1 Z206 1)⟩,⟨Z1220,Z5195,Z1220,Z1220⟩,⟨(R u107 Z2227 107),(R (R Z6346 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2946,(R (R Z7247 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R Z483 u12 12),Z4454,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u76 Z1455 76),(R (R Z5353 u27 27) u91 91),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z6773 u16 16),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R u45 Z3124 45),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨Z776,(R (R Z4751 u72 72) u78 78),Z776,Z776⟩,⟨(R u102 Z1775 102),(R (R (R Z5658 u27 27) u91 91) u93 93),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u49 Z2588 49),(R Z6927 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3399,Z7448,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3760,Z7650,(R u1 Z38 1)⟩,⟨(R Z1068 u23 23),(R Z5057 u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2054,Z5813,Z2054,Z2054⟩,⟨Z2821,(R Z7139 u30 30),Z2821,Z2821⟩⟩,⟨⟨(R u22 Z259 22),(R Z4022 u72 72),(R Z7789 u30 30),(R u22 Z259 22)⟩,⟨Z1307,(R (R Z5251 u27 27) u91 91),Z1307,Z1307⟩,⟨(R u43 Z2244 43),(R (R Z6490 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2978,(R Z7293 u16 16),Z2978,Z2978⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4486 u27 27) u91 91),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),Z5411,(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6808,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3193,(R (R (R Z7376 u16 16) u64 64) u128 128),Z3193,Z3193⟩⟩,⟨⟨Z907,(R Z4774 u72 72),Z907,Z907⟩,⟨Z1858,(R (R Z5677 u27 27) u91 91),Z1858,Z1858⟩,⟨Z2650,(R Z6950 u30 30),Z2650,Z2650⟩,⟨Z3467,(R (R Z7482 u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3811,Z7673,(R u65 Z70 65)⟩,⟨(R u87 Z1178 87),(R Z5122 u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u102 Z2086 102),Z5992,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2850,(R Z7183 u16 16),Z2850,Z2850⟩⟩,⟨⟨(R Z348 u72 72),(R Z4166 u78 78),(R (R Z7845 u64 64) u128 128),(R Z348 u72 72)⟩,⟨Z1339,Z5271,Z1339,Z1339⟩,⟨(R u45 Z2300 45),(R Z6580 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2996,(R Z7309 u16 16),Z2996,Z2996⟩⟩,⟨⟨(R u76 Z610 76),(R (R Z4506 u27 27) u91 91),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5610,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2512 113),(R Z6851 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3250,Z7399,Z3250,Z3250⟩⟩,⟨⟨(R Z986 u91 91),(R Z4798 u72 72),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1885,(R (R Z5700 u27 27) u91 91),Z1885,Z1885⟩,⟨Z2671,Z6976,Z2671,Z2671⟩,⟨Z3560,(R Z7533 u30 30),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3860,(R (R Z7711 u64 64) u128 128),(R Z162 u12 12)⟩,⟨(R u87 Z1194 87),(R (R Z5145 u78 78) u93 93),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2201,(R Z6244 u16 16),Z2201,Z2201⟩,⟨Z2879,Z7217,Z2879,Z2879⟩⟩,⟨⟨Z406,Z4240,Z406,Z406⟩,⟨Z1356,Z5305,Z1356,Z1356⟩,⟨(R u109 Z2322 109),(R Z6722 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3077 u64 64),(R Z7332 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4608,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1673 u128 128),Z5640,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u49 Z2529 49),Z6904,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3328,Z7424,Z3328,Z3328⟩⟩,⟨⟨Z1004,(R (R (R Z4844 u27 27) u72 72) u91 91),Z1004,Z1004⟩,⟨(R u102 Z1981 102),(R Z5736 u93 93),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R u113 Z2713 113),(R Z7004 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3632,(R Z7579 u30 30),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,(R (R Z7626 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1031,(R Z4875 u72 72),Z1031,Z1031⟩,⟨Z2018,Z5777,Z2018,Z2018⟩,⟨Z2787,Z7070,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z226 65),(R Z3982 u72 72),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u65 Z226 65)⟩,⟨(R u87 Z1234 87),(R (R Z5235 u27 27) u91 91),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u107 Z2232 107),Z6420,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2958,(R (R Z7256 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨Z495,Z4464,Z495,Z495⟩,⟨(R u76 Z1459 76),(R (R Z5360 u27 27) u91 91),(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3143 109),(R Z7357 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u76 Z822 76),(R (R Z4758 u72 72) u78 78),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R u107 Z1815 107),(R (R (R Z5662 u27 27) u91 91) u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2605 113),Z6933,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3418,(R Z7453 u30 30),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3764,(R Z7655 u30 30),(R u1 Z42 1)⟩,⟨(R u22 Z1098 22),(R Z5068 u78 78),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2058,Z5848,Z2058,Z2058⟩,⟨(R u87 Z2828 87),(R Z7143 u30 30),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z300,(R Z4038 u72 72),(R (R (R Z7793 u30 30) u64 64) u128 128),Z300⟩,⟨Z1315,(R (R Z5255 u27 27) u91 91),Z1315,Z1315⟩,⟨(R u43 Z2250 43),(R Z6498 u30 30),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2984,(R Z7297 u16 16),Z2984,Z2984⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4493 u27 27) u91 91),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1575,(R (R Z5589 u27 27) u91 91),Z1575,Z1575⟩,⟨(R Z2485 u128 128),Z6821,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R Z3205 u128 128),(R Z7385 u16 16),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z931 u86 86),(R Z4780 u72 72),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1863,(R (R Z5688 u27 27) u91 91),Z1863,Z1863⟩,⟨Z2654,Z6961,Z2654,Z2654⟩,⟨Z3498,(R (R Z7488 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3825,(R (R Z7684 u64 64) u128 128),(R u1 Z100 1)⟩,⟨(R u87 Z1182 87),(R (R (R Z5128 u27 27) u78 78) u91 91),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R Z2100 u72 72),(R Z6040 u16 16),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2859,Z7189,Z2859,Z2859⟩⟩,⟨⟨Z359,(R Z4184 u78 78),Z359,Z359⟩,⟨Z1343,Z5278,Z1343,Z1343⟩,⟨(R u45 Z2309 45),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 Z3005 43),(R Z7316 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u76 Z614 76),(R Z4530 u93 93),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5614,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2516 113),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3260 u128 128),Z7406,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z992,(R Z4829 u72 72),Z992,Z992⟩,⟨Z1889,(R (R Z5704 u27 27) u91 91),Z1889,Z1889⟩,⟨Z2675,(R Z6983 u30 30),Z2675,Z2675⟩,⟨Z3589,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3866,(R Z7733 u30 30),(R Z166 u12 12)⟩,⟨(R u87 Z1198 87),(R Z5154 u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2205,Z6300,Z2205,Z2205⟩,⟨(R Z2888 u128 128),Z7227,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u65 Z437 65),Z4264,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1413,Z5311,Z1413,Z1413⟩,⟨(R u109 Z2326 109),(R Z6732 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3093,(R Z7337 u16 16),Z3093,Z3093⟩⟩,⟨⟨Z724,Z4676,Z724,Z724⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5645,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2549 113),Z6913,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3357,Z7430,Z3357,Z3357⟩⟩,⟨⟨Z1008,(R (R (R Z4848 u27 27) u72 72) u91 91),Z1008,Z1008⟩,⟨(R u102 Z1985 102),(R Z5743 u93 93),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u113 Z2720 113),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3639,(R (R Z7587 u64 64) u128 128),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3716,Z7633,(R u65 Z29 65)⟩,⟨Z1035,(R Z4896 u72 72),Z1035,Z1035⟩,⟨Z2028,Z5785,Z2028,Z2028⟩,⟨(R Z2809 u23 23),Z7087,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4001 u27 27) u72 72) u91 91),(R Z7779 u30 30),(R u65 Z237 65)⟩,⟨Z1254,Z5241,Z1254,Z1254⟩,⟨(R u107 Z2236 107),(R Z6458 u30 30),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2965,(R Z7261 u30 30),Z2965,Z2965⟩⟩,⟨⟨Z505,(R (R (R Z4470 u27 27) u91 91) u93 93),Z505,Z505⟩,⟨(R Z1488 u30 30),(R Z5370 u93 93),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6785,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3179 u64 64),(R (R Z7363 u16 16) u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4764 u72 72) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1828 107),(R (R Z5667 u27 27) u91 91),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2626,(R Z6937 u30 30),Z2626,Z2626⟩,⟨Z3454,(R Z7458 u30 30),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3773,Z7660,(R u65 Z62 65)⟩,⟨(R u22 Z1105 22),(R Z5072 u78 78),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2068,Z5857,Z2068,Z2068⟩,⟨(R u87 Z2833 87),(R Z7173 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z323 u23 23),(R Z4048 u72 72),(R (R Z7811 u64 64) u128 128),(R Z323 u23 23)⟩,⟨Z1322,(R Z5262 u93 93),Z1322,Z1322⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (R Z6532 u64 64) u128 128),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z2988,(R Z7301 u16 16),Z2988,Z2988⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4497 u27 27) u91 91),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u87 Z1606 87),(R (R Z5594 u27 27) u91 91),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2496 49),(R (R Z6828 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3209,(R Z7390 u16 16),Z3209,Z3209⟩⟩,⟨⟨Z936,(R Z4786 u72 72),Z936,Z936⟩,⟨Z1875,(R (R Z5692 u27 27) u91 91),Z1875,Z1875⟩,⟨Z2662,Z6967,Z2662,Z2662⟩,⟨Z3505,Z7507,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3830,Z7693,(R u65 Z125 65)⟩,⟨(R u87 Z1186 87),(R (R (R Z5133 u27 27) u78 78) u91 91),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6072,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2865 u64 64),(R Z7193 u30 30),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z366,(R (R Z4208 u27 27) u91 91),Z366,Z366⟩,⟨Z1347,Z5284,Z1347,Z1347⟩,⟨(R u109 Z2313 109),(R (R Z6628 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3037 107),(R Z7321 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z618,(R Z4540 u93 93),Z618,Z618⟩,⟨Z1656,Z5619,Z1656,Z1656⟩,⟨(R u113 Z2520 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3317,Z7413,Z3317,Z3317⟩⟩,⟨⟨Z996,(R Z4835 u72 72),Z996,Z996⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z5708 u93 93),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2679,(R Z6992 u30 30),Z2679,Z2679⟩,⟨Z3613,Z7567,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z177,Z3875,(R Z7737 u30 30),Z177⟩,⟨(R u22 Z1212 22),(R Z5176 u78 78),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u43 Z2214 43),Z6308,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2893,Z7234,Z2893,Z2893⟩⟩,⟨⟨Z455,Z4276,Z455,Z455⟩,⟨Z1431,Z5343,Z1431,Z1431⟩,⟨(R u45 Z2332 45),(R Z6755 u30 30),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3101 u128 128),(R (R (R Z7342 u16 16) u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z749 u16 16),Z4700,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1731,Z5649,Z1731,Z1731⟩,⟨(R u113 Z2553 113),(R Z6919 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3375,(R Z7435 u30 30),Z3375,Z3375⟩⟩,⟨⟨Z1018,(R (R Z4856 u72 72) u93 93),Z1018,Z1018⟩,⟨(R u102 Z1989 102),(R Z5749 u93 93),(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨Z2734,Z7023,Z2734,Z2734⟩,⟨Z3656,Z7595,Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3680,(R Z7601 u30 30),(R u1 Z18 1)⟩,⟨Z1024,(R Z4863 u72 72),Z1024,Z1024⟩,⟨(R u102 Z1994 102),Z5756,(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨(R u102 Z2763 102),(R Z7037 u16 16),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z194,Z3880,(R (R Z7762 u64 64) u128 128),Z194⟩,⟨(R u22 Z1217 22),(R Z5190 u78 78),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨(R u43 Z2224 43),Z6320,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2934 113),Z7240,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z477,Z4448,Z477,Z477⟩,⟨Z1452,Z5350,Z1452,Z1452⟩,⟨(R u109 Z2356 109),(R Z6768 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 Z3108 45),(R Z7348 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z773,Z4716,Z773,Z773⟩,⟨(R u102 Z1768 102),(R (R (R Z5654 u27 27) u91 91) u93 93),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2558 113),(R Z6924 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3393,(R (R Z7443 u64 64) u128 128),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z35,Z3756,(R Z7643 u30 30),Z35⟩,⟨Z1040,(R Z4901 u72 72),Z1040,Z1040⟩,⟨Z2047,Z5802,Z2047,Z2047⟩,⟨Z2818,(R Z7128 u30 30),Z2818,Z2818⟩⟩,⟨⟨(R u22 Z250 22),(R (R Z4008 u72 72) u93 93),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u22 Z250 22)⟩,⟨(R Z1304 u91 91),(R (R (R Z5247 u27 27) u91 91) u93 93),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u107 Z2241 107),Z6474,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2973,Z7288,Z2973,Z2973⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z4475 u27 27) u91 91),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1558,Z5389,Z1558,Z1558⟩,⟨(R Z2457 u16 16),(R Z6797 u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7368 u16 16) u30 30),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4771 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1852,(R (R Z5673 u27 27) u91 91),Z1852,Z1852⟩,⟨Z2647,Z6944,Z2647,Z2647⟩,⟨Z3462,(R (R Z7467 u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3799,Z7668,(R u65 Z67 65)⟩,⟨(R u87 Z1175 87),(R Z5085 u78 78),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u102 Z2078 102),Z5872,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2844,(R Z7178 u16 16),Z2844,Z2844⟩⟩,⟨⟨Z344,(R (R (R Z4144 u27 27) u78 78) u91 91),(R (R Z7836 u64 64) u128 128),Z344⟩,⟨Z1335,(R Z5267 u93 93),Z1335,Z1335⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R Z6568 u64 64) u128 128),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z2993,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨(R u76 Z607 76),(R (R Z4502 u27 27) u91 91),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1625,(R Z5605 u93 93),Z1625,Z1625⟩,⟨(R u113 Z2509 113),(R Z6848 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3235 u64 64),(R Z7395 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z962 u23 23) u27 27),(R Z4795 u72 72),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1882,(R (R Z5697 u27 27) u91 91),Z1882,Z1882⟩,⟨Z2668,(R Z6973 u30 30),Z2668,Z2668⟩,⟨Z3547,(R (R Z7530 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z139,Z3854,(R Z7703 u30 30),Z139⟩,⟨(R u87 Z1191 87),(R (R Z5139 u78 78) u93 93),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2177,(R Z6198 u30 30),Z2177,Z2177⟩,⟨Z2873,(R Z7206 u30 30),Z2873,Z2873⟩⟩,⟨⟨(R Z377 u16 16),Z4232,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1353,Z5302,Z1353,Z1353⟩,⟨(R u109 Z2319 109),Z6717,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3073 u64 64),(R Z7328 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4552 u93 93),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1665,Z5636,Z1665,Z1665⟩,⟨(R u49 Z2526 49),(R Z6892 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3325,Z7421,Z3325,Z3325⟩⟩,⟨⟨Z1001,(R (R (R Z4840 u27 27) u72 72) u91 91),Z1001,Z1001⟩,⟨(R u102 Z1975 102),(R Z5720 u93 93),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2694 49),(R Z7001 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3618,Z7576,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,(R (R Z7611 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1028,(R Z4867 u72 72),Z1028,Z1028⟩,⟨Z2006,Z5770,Z2006,Z2006⟩,⟨(R u102 Z2774 102),(R Z7058 u16 16),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R u1 Z207 1),Z3884,(R Z7769 u30 30),(R u1 Z207 1)⟩,⟨Z1221,(R (R Z5196 u27 27) u91 91),Z1221,Z1221⟩,⟨(R u107 Z2228 107),(R (R Z6348 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2947,(R Z7248 u30 30),Z2947,Z2947⟩⟩,⟨⟨(R Z485 u12 12),Z4458,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u76 Z1456 76),(R (R Z5357 u27 27) u91 91),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u109 Z2361 109),(R Z6774 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 Z3134 109),(R (R Z7353 u16 16) u30 30),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u76 Z809 76),(R (R Z4755 u72 72) u78 78),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1781,(R (R (R Z5659 u27 27) u91 91) u93 93),Z1781,Z1781⟩,⟨(R u113 Z2602 113),(R Z6928 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3412,Z7449,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3761,(R (R Z7651 u64 64) u128 128),(R u1 Z39 1)⟩,⟨(R u87 Z1084 87),(R Z5060 u78 78),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2055,Z5814,Z2055,Z2055⟩,⟨(R u87 Z2822 87),(R Z7140 u30 30),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u22 Z261 22),(R Z4032 u72 72),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u22 Z261 22)⟩,⟨Z1309,(R (R Z5252 u27 27) u91 91),Z1309,Z1309⟩,⟨(R u43 Z2245 43),(R (R Z6492 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2979,(R Z7294 u16 16),Z2979,Z2979⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4488 u27 27) u91 91),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),Z5414,(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨(R Z2482 u128 128),(R Z6809 u30 30),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3202,(R Z7379 u16 16),Z3202,Z3202⟩⟩,⟨⟨Z923,(R Z4775 u72 72),Z923,Z923⟩,⟨Z1859,(R (R Z5678 u27 27) u91 91),Z1859,Z1859⟩,⟨Z2651,Z6954,Z2651,Z2651⟩,⟨Z3488,Z7484,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3818,(R (R Z7677 u64 64) u128 128),(R u65 Z71 65)⟩,⟨(R u87 Z1179 87),(R Z5124 u78 78),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u102 Z2087 102),(R Z5994 u30 30),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2852,(R Z7184 u16 16),Z2852,Z2852⟩⟩,⟨⟨Z354,(R Z4168 u78 78),(R (R Z7847 u64 64) u128 128),Z354⟩,⟨Z1340,Z5273,Z1340,Z1340⟩,⟨(R u45 Z2301 45),(R Z6582 u30 30),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2997,(R Z7310 u16 16),Z2997,Z2997⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z4508 u27 27) u91 91),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5611,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2513 113),(R Z6852 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3252,Z7401,Z3252,Z3252⟩⟩,⟨⟨Z989,(R (R (R Z4826 u27 27) u72 72) u91 91),Z989,Z989⟩,⟨Z1886,(R (R Z5701 u27 27) u91 91),Z1886,Z1886⟩,⟨Z2672,Z6977,Z2672,Z2672⟩,⟨Z3569,(R Z7534 u30 30),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3861,Z7728,(R Z163 u12 12)⟩,⟨(R u87 Z1195 87),(R (R Z5146 u78 78) u93 93),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2202,(R Z6248 u16 16),Z2202,Z2202⟩,⟨Z2882,Z7223,Z2882,Z2882⟩⟩,⟨⟨(R u1 Z408 1),Z4248,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1357,Z5307,Z1357,Z1357⟩,⟨(R u109 Z2323 109),Z6726,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3078 u64 64),(R Z7333 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4612,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1674 u128 128),Z5642,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u49 Z2530 49),Z6905,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3351,(R Z7425 u30 30),Z3351,Z3351⟩⟩,⟨⟨Z1005,(R (R (R Z4845 u27 27) u72 72) u91 91),Z1005,Z1005⟩,⟨(R u102 Z1982 102),(R Z5737 u93 93),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u113 Z2714 113),(R Z7005 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3633,Z7580,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3710,Z7628,(R u65 Z26 65)⟩,⟨Z1032,(R Z4887 u72 72),Z1032,Z1032⟩,⟨Z2020,Z5778,Z2020,Z2020⟩,⟨Z2789,(R Z7073 u30 30),Z2789,Z2789⟩⟩,⟨⟨(R u65 Z227 65),(R Z3984 u72 72),(R Z7776 u30 30),(R u65 Z227 65)⟩,⟨(R u87 Z1236 87),(R Z5236 u93 93),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u107 Z2233 107),(R (R Z6446 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2959,(R Z7258 u30 30),Z2959,Z2959⟩⟩,⟨⟨(R u76 Z499 76),Z4466,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R Z1461 u91 91),(R (R Z5361 u27 27) u91 91),(R Z1461 u91 91),(R Z1461 u91 91)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6779,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3145 109),(R Z7360 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R Z4759 u72 72) u78 78),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R u107 Z1818 107),(R (R Z5663 u27 27) u91 91),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2613 113),Z6934,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3420,(R Z7455 u30 30),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3765,(R Z7656 u30 30),(R u1 Z43 1)⟩,⟨(R u22 Z1099 22),(R Z5069 u78 78),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2059,Z5850,Z2059,Z2059⟩,⟨Z2830,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨Z302,(R Z4040 u72 72),(R (R (R Z7795 u30 30) u64 64) u128 128),Z302⟩,⟨Z1316,(R (R Z5256 u27 27) u91 91),Z1316,Z1316⟩,⟨(R u107 Z2269 107),Z6526,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2985,(R (R Z7298 u16 16) u30 30),Z2985,Z2985⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4494 u27 27) u91 91),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1576,(R (R Z5591 u27 27) u91 91),Z1576,Z1576⟩,⟨(R Z2486 u128 128),Z6822,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R Z3206 u128 128),(R Z7386 u16 16),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z932 u86 86),(R Z4781 u72 72),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1866,(R (R Z5689 u27 27) u91 91),Z1866,Z1866⟩,⟨Z2659,(R Z6962 u30 30),Z2659,Z2659⟩,⟨Z3500,(R Z7492 u30 30),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3826,(R (R Z7686 u64 64) u128 128),(R u65 Z115 65)⟩,⟨(R u87 Z1183 87),(R (R (R Z5129 u27 27) u78 78) u91 91),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6062,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2862 u64 64),Z7190,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z360,Z4202,Z360,Z360⟩,⟨Z1344,Z5281,Z1344,Z1344⟩,⟨(R u45 Z2310 45),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3028 107),(R Z7318 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u76 Z615 76),(R Z4534 u93 93),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1652,Z5615,Z1652,Z1652⟩,⟨(R u113 Z2517 113),Z6858,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3261 u128 128),(R (R Z7410 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z993,(R Z4831 u72 72),Z993,Z993⟩,⟨Z1890,(R (R Z5705 u27 27) u91 91),Z1890,Z1890⟩,⟨Z2676,Z6984,Z2676,Z2676⟩,⟨Z3591,(R (R Z7551 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3868,(R Z7734 u30 30),(R Z167 u12 12)⟩,⟨(R u87 Z1199 87),(R Z5156 u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2206,Z6302,Z2206,Z2206⟩,⟨(R Z2890 u128 128),Z7228,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4266 u27 27) u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1424,Z5312,Z1424,Z1424⟩,⟨(R u109 Z2327 109),(R Z6739 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3098,(R Z7338 u16 16),Z3098,Z3098⟩⟩,⟨⟨(R Z746 u16 16),Z4678,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5646,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2550 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3359,Z7432,Z3359,Z3359⟩⟩,⟨⟨Z1009,(R (R Z4852 u72 72) u93 93),Z1009,Z1009⟩,⟨(R u102 Z1986 102),(R Z5744 u93 93),(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨(R u113 Z2725 113),Z7012,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3641,(R Z7588 u30 30),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3719,Z7635,(R u65 Z30 65)⟩,⟨Z1036,(R Z4897 u72 72),Z1036,Z1036⟩,⟨Z2032,Z5786,Z2032,Z2032⟩,⟨(R Z2810 u23 23),(R Z7098 u30 30),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4002 u27 27) u72 72) u91 91),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u65 Z239 65)⟩,⟨(R Z1275 u27 27),Z5242,(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u107 Z2237 107),Z6462,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2968,(R Z7263 u30 30),Z2968,Z2968⟩⟩,⟨⟨(R Z510 u78 78),(R (R (R Z4471 u27 27) u91 91) u93 93),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1489 u30 30),Z5377,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6788,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7364 u16 16) u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4765 u72 72) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1833,(R (R Z5668 u27 27) u91 91),Z1833,Z1833⟩,⟨Z2628,Z6938,Z2628,Z2628⟩,⟨Z3455,(R Z7459 u30 30),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3774,Z7663,(R u65 Z63 65)⟩,⟨(R u22 Z1107 22),(R Z5075 u78 78),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2069,Z5858,Z2069,Z2069⟩,⟨Z2834,(R Z7174 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R u87 Z340 87),(R Z4124 u78 78),(R (R Z7814 u64 64) u128 128),(R u87 Z340 87)⟩,⟨Z1323,(R Z5263 u93 93),Z1323,Z1323⟩,⟨(R u107 Z2273 107),(R Z6534 u30 30),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2989,(R Z7302 u16 16),Z2989,Z2989⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z4498 u27 27) u91 91),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u87 Z1607 87),(R (R Z5595 u27 27) u91 91),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2505 49),(R Z6830 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3210 u128 128),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R (R (R Z4787 u27 27) u72 72) u91 91),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1876,(R (R Z5693 u27 27) u91 91),Z1876,Z1876⟩,⟨Z2663,Z6969,Z2663,Z2663⟩,⟨Z3506,(R (R Z7511 u64 64) u128 128),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3831,Z7695,(R u65 Z126 65)⟩,⟨(R u87 Z1187 87),(R (R (R Z5134 u27 27) u78 78) u91 91),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6094,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2866 u64 64),Z7194,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z369,(R Z4210 u93 93),Z369,Z369⟩,⟨Z1348,Z5295,Z1348,Z1348⟩,⟨(R u109 Z2314 109),(R (R Z6700 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3042 107),(R Z7322 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4542 u93 93),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1657,Z5620,Z1657,Z1657⟩,⟨(R u113 Z2521 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3318,(R Z7414 u30 30),Z3318,Z3318⟩⟩,⟨⟨Z997,(R Z4836 u72 72),Z997,Z997⟩,⟨(R u109 (R u102 Z1925 102) 109),(R Z5710 u93 93),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2680,Z6996,Z2680,Z2680⟩,⟨Z3614,Z7568,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3876,(R Z7738 u30 30),(R u76 Z181 76)⟩,⟨(R u22 Z1213 22),(R Z5178 u78 78),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨(R u43 Z2218 43),Z6310,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u49 Z2902 49),Z7236,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z459,Z4292,Z459,Z459⟩,⟨(R (R Z1434 u12 12) u27 27),Z5345,(R (R Z1434 u12 12) u27 27),(R (R Z1434 u12 12) u27 27)⟩,⟨(R u45 Z2333 45),(R Z6764 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3102,(R Z7343 u16 16),Z3102,Z3102⟩⟩,⟨⟨Z753,Z4704,Z753,Z753⟩,⟨(R Z1752 u38 38),Z5650,(R Z1752 u38 38),(R Z1752 u38 38)⟩,⟨(R u113 Z2554 113),(R Z6920 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3382,Z7436,Z3382,Z3382⟩⟩,⟨⟨Z1019,(R (R Z4857 u72 72) u93 93),Z1019,Z1019⟩,⟨(R u102 Z1990 102),(R Z5750 u93 93),(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨Z2736,(R (R Z7030 u64 64) u128 128),Z2736,Z2736⟩,⟨Z3658,(R (R Z7596 u64 64) u128 128),Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3683,(R Z7602 u30 30),(R u65 Z19 65)⟩,⟨Z1025,(R Z4864 u72 72),Z1025,Z1025⟩,⟨(R u102 Z1995 102),Z5757,(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨(R u102 Z2768 102),(R Z7053 u16 16),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u1 Z195 1),Z3881,Z7764,(R u1 Z195 1)⟩,⟨Z1218,(R Z5191 u78 78),Z1218,Z1218⟩,⟨(R u43 Z2225 43),Z6342,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2937 113),Z7244,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z478,Z4450,Z478,Z478⟩,⟨(R u76 Z1453 76),Z5351,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z6769 u16 16),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R u45 Z3115 45),(R Z7349 u16 16),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z774,Z4720,Z774,Z774⟩,⟨Z1771,(R (R (R Z5656 u27 27) u91 91) u93 93),Z1771,Z1771⟩,⟨(R u49 Z2576 49),(R Z6925 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3395,(R Z7444 u30 30),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,Z7647,(R u1 Z36 1)⟩,⟨Z1041,(R Z4902 u72 72),Z1041,Z1041⟩,⟨Z2048,Z5803,Z2048,Z2048⟩,⟨Z2819,Z7129,Z2819,Z2819⟩⟩,⟨⟨(R u22 Z255 22),(R Z4012 u72 72),(R Z7787 u30 30),(R u22 Z255 22)⟩,⟨(R Z1305 u93 93),(R (R Z5248 u27 27) u91 91),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2242,Z6476,Z2242,Z2242⟩,⟨Z2975,(R (R Z7289 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R (R Z4476 u27 27) u91 91),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),Z5399,(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6801,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3189,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z3189,Z3189⟩⟩,⟨⟨(R u22 Z894 22),(R (R (R Z4772 u27 27) u72 72) u91 91),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1853,(R (R Z5675 u27 27) u91 91),Z1853,Z1853⟩,⟨Z2648,(R (R Z6945 u64 64) u128 128),Z2648,Z2648⟩,⟨Z3464,(R (R Z7473 u64 64) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3800,Z7669,(R u65 Z68 65)⟩,⟨(R u87 Z1176 87),(R (R (R Z5115 u27 27) u78 78) u91 91),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2080,Z5972,Z2080,Z2080⟩,⟨Z2846,(R (R Z7179 u16 16) u30 30),Z2846,Z2846⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z4146 u78 78) u93 93),(R (R Z7841 u64 64) u128 128),(R u87 Z345 87)⟩,⟨Z1337,Z5268,Z1337,Z1337⟩,⟨(R u107 (R u76 Z2278 76) 107),(R Z6574 u30 30),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z2994,(R Z7307 u16 16),Z2994,Z2994⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z4503 u27 27) u91 91),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1630,(R Z5607 u93 93),Z1630,Z1630⟩,⟨(R u113 Z2510 113),(R Z6849 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3236 u64 64),(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u87 Z968 87),(R Z4796 u72 72),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1883,(R (R Z5698 u27 27) u91 91),Z1883,Z1883⟩,⟨Z2669,Z6974,Z2669,Z2669⟩,⟨Z3550,(R Z7531 u30 30),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z141,Z3858,(R (R (R Z7704 u30 30) u64 64) u128 128),Z141⟩,⟨(R u87 Z1192 87),(R (R Z5143 u78 78) u93 93),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2178,(R Z6234 u16 16),Z2178,Z2178⟩,⟨Z2876,Z7215,Z2876,Z2876⟩⟩,⟨⟨(R Z378 u16 16),Z4234,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1354,Z5303,Z1354,Z1354⟩,⟨(R u109 Z2320 109),Z6719,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3074 u64 64),(R Z7330 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4572,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1668,Z5638,Z1668,Z1668⟩,⟨(R u49 Z2527 49),(R Z6901 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3326,(R (R Z7422 u64 64) u128 128),Z3326,Z3326⟩⟩,⟨⟨Z1002,(R (R (R Z4842 u27 27) u72 72) u91 91),Z1002,Z1002⟩,⟨(R u102 Z1976 102),(R Z5722 u93 93),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u113 Z2708 113),(R Z7002 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3619,(R (R Z7577 u64 64) u128 128),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3694,Z7614,(R u65 Z23 65)⟩,⟨Z1029,(R Z4873 u72 72),Z1029,Z1029⟩,⟨Z2008,Z5773,Z2008,Z2008⟩,⟨(R u102 Z2777 102),(R Z7064 u16 16),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u65 Z221 65),Z3885,(R Z7771 u30 30),(R u65 Z221 65)⟩,⟨(R Z1226 u23 23),(R Z5197 u93 93),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u107 Z2229 107),(R Z6366 u30 30),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2952,Z7253,Z2952,Z2952⟩⟩,⟨⟨(R u76 Z488 76),Z4460,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1457,(R (R Z5358 u27 27) u91 91),Z1457,Z1457⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z6775 u16 16),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R u109 Z3137 109),(R Z7354 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u76 Z810 76),(R (R (R (R Z4756 u27 27) u72 72) u78 78) u91 91),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1784,(R (R (R Z5660 u27 27) u91 91) u93 93),Z1784,Z1784⟩,⟨(R u113 Z2603 113),(R Z6930 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3413,Z7451,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,(R Z7653 u30 30),(R u1 Z40 1)⟩,⟨(R (R Z1093 u86 86) u93 93),(R (R (R Z5061 u27 27) u78 78) u91 91),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2056,Z5839,Z2056,Z2056⟩,⟨(R u87 Z2823 87),(R Z7141 u30 30),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4034 u72 72),(R Z7791 u30 30),(R Z269 u38 38)⟩,⟨Z1310,(R (R Z5253 u27 27) u91 91),Z1310,Z1310⟩,⟨(R u43 Z2247 43),Z6494,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2982,(R Z7295 u16 16),Z2982,Z2982⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4490 u27 27) u91 91),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1571 u78 78) u86 86),(R (R (R Z5587 u27 27) u91 91) u93 93),(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨Z2483,Z6818,Z2483,Z2483⟩,⟨Z3203,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨Z924,(R Z4777 u72 72),Z924,Z924⟩,⟨Z1861,(R (R Z5679 u27 27) u91 91),Z1861,Z1861⟩,⟨Z2652,(R (R Z6958 u64 64) u128 128),Z2652,Z2652⟩,⟨Z3489,(R (R Z7485 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3821,(R (R Z7681 u64 64) u128 128),(R u1 Z89 1)⟩,⟨(R u87 Z1180 87),(R Z5126 u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u102 Z2089 102),(R Z5996 u30 30),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2853,(R Z7186 u16 16),Z2853,Z2853⟩⟩,⟨⟨Z356,(R Z4172 u78 78),(R (R Z7848 u64 64) u128 128),Z356⟩,⟨Z1341,Z5274,Z1341,Z1341⟩,⟨(R u45 Z2306 45),(R Z6586 u30 30),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2998,(R (R Z7311 u16 16) u30 30),Z2998,Z2998⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z4510 u27 27) u91 91),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5612,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2514 113),(R Z6853 u30 30),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3255,(R Z7402 u30 30),Z3255,Z3255⟩⟩,⟨⟨Z990,(R (R Z4827 u72 72) u93 93),Z990,Z990⟩,⟨Z1887,(R (R Z5702 u27 27) u91 91),Z1887,Z1887⟩,⟨Z2673,Z6980,Z2673,Z2673⟩,⟨Z3581,(R Z7536 u30 30),Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z164,Z3862,(R (R Z7729 u64 64) u128 128),Z164⟩,⟨(R u87 Z1196 87),(R (R Z5147 u78 78) u93 93),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2203,(R (R Z6258 u16 16) u30 30),Z2203,Z2203⟩,⟨Z2885,Z7225,Z2885,Z2885⟩⟩,⟨⟨(R u1 Z414 1),Z4252,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1358,Z5308,Z1358,Z1358⟩,⟨(R u109 Z2324 109),Z6727,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3080,(R (R Z7334 u16 16) u30 30),Z3080,Z3080⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4616,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R Z1676 u128 128),Z5643,(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u49 Z2531 49),(R Z6908 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3352,Z7426,Z3352,Z3352⟩⟩,⟨⟨Z1006,(R (R (R Z4846 u27 27) u72 72) u91 91),Z1006,Z1006⟩,⟨(R u102 Z1983 102),(R Z5738 u93 93),(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨(R u113 Z2718 113),(R Z7006 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3635,Z7584,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3713,(R (R Z7629 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1033,(R Z4891 u72 72),Z1033,Z1033⟩,⟨Z2021,Z5779,Z2021,Z2021⟩,⟨Z2792,Z7074,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z231 65),(R Z3998 u72 72),(R Z7777 u30 30),(R u65 Z231 65)⟩,⟨Z1245,Z5237,Z1245,Z1245⟩,⟨(R u107 Z2234 107),Z6454,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2962,(R Z7259 u30 30),Z2962,Z2962⟩⟩,⟨⟨(R u76 Z500 76),Z4468,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1477,(R (R Z5362 u27 27) u91 91),Z1477,Z1477⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6781,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3153 u93 93),(R (R (R Z7361 u16 16) u64 64) u128 128),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4761 u72 72) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1819 107),(R (R Z5665 u27 27) u91 91),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2616 113),Z6935,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3451,(R Z7456 u30 30),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3767,(R Z7658 u30 30),(R u1 Z44 1)⟩,⟨(R u22 Z1101 22),(R Z5070 u78 78),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2066,Z5855,Z2066,Z2066⟩,⟨(R u87 Z2831 87),Z7148,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z305,(R Z4044 u72 72),(R (R (R Z7796 u30 30) u64 64) u128 128),Z305⟩,⟨Z1317,(R (R Z5257 u27 27) u91 91),Z1317,Z1317⟩,⟨(R u107 Z2270 107),Z6528,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2986,(R Z7299 u16 16),Z2986,Z2986⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z4495 u27 27) u91 91),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1582,(R (R Z5592 u27 27) u91 91),Z1582,Z1582⟩,⟨(R u49 Z2490 49),Z6823,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3207 u128 128),(R (R (R Z7387 u16 16) u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z933,(R Z4782 u72 72),Z933,Z933⟩,⟨Z1869,(R (R Z5690 u27 27) u91 91),Z1869,Z1869⟩,⟨Z2660,Z6963,Z2660,Z2660⟩,⟨Z3501,Z7502,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3827,(R (R Z7687 u64 64) u128 128),(R u65 Z117 65)⟩,⟨(R u87 Z1184 87),(R (R (R Z5131 u27 27) u78 78) u91 91),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6064,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2863,Z7191,Z2863,Z2863⟩⟩,⟨⟨Z363,Z4204,Z363,Z363⟩,⟨Z1345,Z5282,Z1345,Z1345⟩,⟨(R u45 Z2311 45),Z6616,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3031 107),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u76 Z616 76),(R Z4536 u93 93),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1653,Z5616,Z1653,Z1653⟩,⟨(R u113 Z2518 113),Z6859,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3262 u128 128),Z7411,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z994,(R Z4833 u72 72),Z994,Z994⟩,⟨(R Z1913 u38 38),(R (R Z5706 u27 27) u91 91),(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨Z2677,Z6988,Z2677,Z2677⟩,⟨Z3595,(R (R Z7560 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3873,(R Z7735 u30 30),(R u76 Z175 76)⟩,⟨(R u87 Z1200 87),(R Z5173 u78 78),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u43 Z2212 43),Z6304,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2891 u128 128),(R Z7229 u30 30),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4268 u27 27) u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1426,(R (R Z5340 u27 27) u91 91),Z1426,Z1426⟩,⟨(R u109 Z2328 109),(R Z6748 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3099 u128 128),(R Z7339 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4680,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5647,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2551 113),(R Z6917 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3372,(R (R Z7433 u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨Z1016,(R (R Z4854 u72 72) u93 93),Z1016,Z1016⟩,⟨(R u102 Z1987 102),(R Z5747 u93 93),(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨(R u113 Z2726 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3653,Z7592,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3733,Z7639,(R u65 Z31 65)⟩,⟨Z1037,(R Z4898 u72 72),Z1037,Z1037⟩,⟨Z2043,Z5798,Z2043,Z2043⟩,⟨Z2815,Z7107,Z2815,Z2815⟩⟩,⟨⟨Z244,(R (R (R Z4003 u27 27) u72 72) u91 91),(R Z7782 u30 30),Z244⟩,⟨(R Z1278 u27 27),Z5243,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u107 Z2238 107),Z6464,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2970,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨Z512,(R (R (R Z4472 u27 27) u91 91) u93 93),Z512,Z512⟩,⟨(R Z1490 u30 30),Z5378,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6789,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7365 u16 16) u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4766 u72 72) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1837,(R (R Z5669 u27 27) u91 91),Z1837,Z1837⟩,⟨Z2640,Z6939,Z2640,Z2640⟩,⟨Z3456,(R (R (R Z7460 u30 30) u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3793,Z7665,(R u65 Z64 65)⟩,⟨(R u22 Z1108 22),(R (R (R Z5076 u27 27) u78 78) u91 91),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R Z2072 u38 38),Z5860,(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨Z2840,(R Z7175 u16 16),Z2840,Z2840⟩⟩,⟨⟨Z341,(R Z4128 u78 78),(R (R Z7817 u64 64) u128 128),Z341⟩,⟨Z1327,(R Z5264 u93 93),Z1327,Z1327⟩,⟨(R u107 Z2274 107),Z6562,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2990,(R Z7303 u16 16),Z2990,Z2990⟩⟩,⟨⟨(R u76 Z604 76),(R (R Z4499 u27 27) u91 91),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1608,(R (R Z5596 u27 27) u91 91),Z1608,Z1608⟩,⟨(R u113 Z2506 113),(R Z6839 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3211,(R Z7392 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R Z4789 u72 72),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1877,(R (R Z5694 u27 27) u91 91),Z1877,Z1877⟩,⟨Z2664,(R (R Z6970 u64 64) u128 128),Z2664,Z2664⟩,⟨Z3517,(R Z7513 u30 30),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3832,(R (R Z7696 u64 64) u128 128),(R u65 Z127 65)⟩,⟨(R u87 Z1188 87),(R (R (R Z5135 u27 27) u78 78) u91 91),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2155,(R (R Z6098 u64 64) u128 128),Z2155,Z2155⟩,⟨Z2867,Z7195,Z2867,Z2867⟩⟩,⟨⟨Z372,(R Z4212 u93 93),Z372,Z372⟩,⟨Z1350,Z5298,Z1350,Z1350⟩,⟨(R u109 Z2315 109),(R (R Z6712 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3047 u91 91),(R (R Z7323 u16 16) u30 30),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4544 u93 93),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1659,Z5621,Z1659,Z1659⟩,⟨Z2522,(R (R Z6880 u64 64) u128 128),Z2522,Z2522⟩,⟨Z3319,Z7415,Z3319,Z3319⟩⟩,⟨⟨Z998,(R Z4837 u72 72),Z998,Z998⟩,⟨(R u109 Z1930 109),(R Z5716 u93 93),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2682 49),Z6997,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3615,(R Z7569 u30 30),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3877,(R Z7739 u30 30),(R u76 Z182 76)⟩,⟨(R u22 Z1214 22),(R Z5180 u78 78),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u43 Z2221 43),Z6312,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2921 113),(R (R Z7237 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z466,(R (R Z4422 u27 27) u91 91),Z466,Z466⟩,⟨(R (R Z1437 u12 12) u27 27),Z5346,(R (R Z1437 u12 12) u27 27),(R (R Z1437 u12 12) u27 27)⟩,⟨(R u45 Z2335 45),(R Z6765 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3103 u128 128),(R (R Z7344 u16 16) u30 30),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z755,Z4710,Z755,Z755⟩,⟨(R Z1754 u38 38),Z5651,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2555 113),(R Z6921 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3388,Z7439,Z3388,Z3388⟩⟩,⟨⟨Z1020,(R (R Z4858 u72 72) u93 93),Z1020,Z1020⟩,⟨(R u102 Z1991 102),(R Z5752 u93 93),(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨(R u22 Z2749 22),Z7032,(R u22 Z2749 22),(R u22 Z2749 22)⟩,⟨Z3665,(R Z7598 u30 30),Z3665,Z3665⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34039 ok34039)
